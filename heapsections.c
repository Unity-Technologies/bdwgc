#include "private/gc_priv.h"

// GC memory is organized in heap sections, which are split in heap blocks.
// Each block has header (can get via HDR(ptr)) and it's size is aligned to HBLKSIZE
// Block headers are kept separately from memory their points to, and quickly address
// headers GC maintains 2-level cache structure which uses address as a hash key.
typedef void (*GC_heap_block_visitor)(void* context, ptr_t blockStart, hdr* hhdr);

static void GC_foreach_raw_heap_block(void* context, GC_heap_block_visitor visitor)
{
	GC_ASSERT(I_HOLD_LOCK());

	for (unsigned i = 0; i < GC_n_heap_sects; i++)
	{
		ptr_t sectionStart = GC_heap_sects[i].hs_start;
		ptr_t sectionEnd = sectionStart + GC_heap_sects[i].hs_bytes;

		// Merge in contiguous sections.
		// A heap block might start in one heap section and extend
		// into the next one.
		while (i + 1 < GC_n_heap_sects && GC_heap_sects[i + 1].hs_start == sectionEnd)
		{
			++i;
			sectionEnd = GC_heap_sects[i].hs_start + GC_heap_sects[i].hs_bytes;
		}

		ptr_t blockStart = sectionStart;
		while (blockStart < sectionEnd)
		{
			// This does lookup into 2 level tree data structure,
			// which uses address as hash key to find block header.
			hdr* hhdr = HDR(blockStart);

			if (IS_FORWARDING_ADDR_OR_NIL(hhdr))
			{
				// This pointer has no header registered in headers cache.
				// We skip one HBLKSIZE and attempt to get header for it.
				// We don't report it, as we don't know is mapped or not.
				blockStart = blockStart + HBLKSIZE;
				continue;
			}

			visitor(context, blockStart, hhdr);

			// Note: for "free" blocks "hb_sz" = the size in bytes of the whole block.
			// For used blocks "hb_sz" = size in bytes of objects in the block.
			if (HBLK_IS_FREE(hhdr))
				blockStart = blockStart + hhdr->hb_sz;
			else
				blockStart = blockStart + HBLKSIZE * OBJ_SZ_TO_BLOCKS(hhdr->hb_sz);
		}
	}
}

typedef struct
{
	void* user_data;
	GC_heap_section_proc callback;
} heap_section_context;

static void report_heap_section(void* context, ptr_t blockStart, hdr* hhdr)
{
	heap_section_context* ctx = (heap_section_context*)context;

	if (HBLK_IS_FREE(hhdr))
	{
		ptr_t blockEnd = blockStart + hhdr->hb_sz;

#ifdef USE_MUNMAP
		// Only report the mapped parts of a free block.
		if ((hhdr->hb_flags & WAS_UNMAPPED) != 0)
		{
			ptr_t unmappedStart, unmappedEnd;
			if (GC_get_unmapped_range(blockStart, hhdr->hb_sz, &unmappedStart, &unmappedEnd))
			{
				if (blockStart < unmappedStart)
					ctx->callback(ctx->user_data, blockStart, unmappedStart, GC_HEAP_SECTION_TYPE_FREE);
				if (unmappedEnd < blockEnd)
					ctx->callback(ctx->user_data, unmappedEnd, blockEnd, GC_HEAP_SECTION_TYPE_FREE);
				return;
			}
		}
#endif
		ctx->callback(ctx->user_data, blockStart, blockEnd, GC_HEAP_SECTION_TYPE_FREE);
	}
	else
	{
		ptr_t blockEnd = blockStart + HBLKSIZE * OBJ_SZ_TO_BLOCKS(hhdr->hb_sz);
		ptr_t usedBlocknEnd = blockStart + hhdr->hb_sz;

		if (usedBlocknEnd > blockStart)
			ctx->callback(ctx->user_data, blockStart, usedBlocknEnd, GC_HEAP_SECTION_TYPE_USED);
		if (blockEnd > usedBlocknEnd)
			ctx->callback(ctx->user_data, usedBlocknEnd, blockEnd, GC_HEAP_SECTION_TYPE_PADDING);
	}
}

void GC_foreach_heap_section(void* user_data, GC_heap_section_proc callback)
{
	if (callback == NULL)
		return;

	heap_section_context ctx = { user_data, callback };
	GC_foreach_raw_heap_block(&ctx, report_heap_section);
}

typedef struct
{
	void* user_data;
	GC_heap_block_proc callback;
} heap_block_info_context;

static void report_heap_block_info(void* context, ptr_t blockStart, hdr* hhdr)
{
	heap_block_info_context* ctx = (heap_block_info_context*)context;
	unsigned char kind = (unsigned char)(hhdr->hb_obj_kind & GC_HEAP_BLOCK_KIND_MASK);
	GC_word size, objectSize = 0;

	if (HBLK_IS_FREE(hhdr))
	{
		size = hhdr->hb_sz;
		kind |= GC_HEAP_BLOCK_FREE;
		if ((hhdr->hb_flags & WAS_UNMAPPED) != 0)
			kind |= GC_HEAP_BLOCK_WAS_UNMAPPED;
	}
	else
	{
		unsigned int blocks = OBJ_SZ_TO_BLOCKS(hhdr->hb_sz);
		size = (GC_word)HBLKSIZE * blocks;
		if (blocks > 1)
			// A single object spans the whole run; report it via size, not objectSize.
			kind |= GC_HEAP_BLOCK_LARGE_OBJECT;
		else
			objectSize = hhdr->hb_sz;
	}

	// Mark-bit validity across the capture's GC-then-stop-the-world sequence is unverified
	// (see InternalDocs~/ManagedHeap-V21-DeferredFormatBundle-Design.md in com.unity.memoryprofiler),
	// so GC_HEAP_BLOCK_MARKS_VALID is deliberately never set here.
	ctx->callback(ctx->user_data, blockStart, size, objectSize, kind, 0);
}

void GC_foreach_heap_block(void* user_data, GC_heap_block_proc callback)
{
	if (callback == NULL)
		return;

	heap_block_info_context ctx = { user_data, callback };
	GC_foreach_raw_heap_block(&ctx, report_heap_block_info);
}

#if defined(USE_MUNMAP) && defined(GC_UNMAP_KEEPS_COMMIT)
typedef struct
{
	void* user_data;
	GC_unmapped_range_proc callback;
	ptr_t pendingStart;
	ptr_t pendingEnd;
} unmapped_range_context;

static void collect_unmapped_range(void* context, ptr_t blockStart, hdr* hhdr)
{
	unmapped_range_context* ctx = (unmapped_range_context*)context;
	ptr_t rangeStart, rangeEnd;

	if (!HBLK_IS_FREE(hhdr) || (hhdr->hb_flags & WAS_UNMAPPED) == 0
		|| !GC_get_unmapped_range(blockStart, hhdr->hb_sz, &rangeStart, &rangeEnd))
		return;

	if (ctx->pendingEnd == rangeStart)
	{
		ctx->pendingEnd = rangeEnd;
		return;
	}

	if (ctx->pendingStart != NULL)
		ctx->callback(ctx->user_data, ctx->pendingStart, ctx->pendingEnd);
	ctx->pendingStart = rangeStart;
	ctx->pendingEnd = rangeEnd;
}
#endif

void GC_foreach_unmapped_committed_range(void* user_data, GC_unmapped_range_proc callback)
{
	if (callback == NULL)
		return;

#if defined(USE_MUNMAP) && defined(GC_UNMAP_KEEPS_COMMIT)
	unmapped_range_context ctx = { user_data, callback, NULL, NULL };
	GC_foreach_raw_heap_block(&ctx, collect_unmapped_range);

	if (ctx.pendingStart != NULL)
		callback(user_data, ctx.pendingStart, ctx.pendingEnd);
#endif
}
