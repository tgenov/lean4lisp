/* gpu/l4l_gpu.c -- Zero-dependency CUDA Driver API + PTX GPU SoA Expr Engine.
 *
 * Uses dlopen("libcuda.so.1") and the NVIDIA driver's built-in PTX JIT compiler
 * (no nvcc required). Designed for Ada Lovelace (RTX 2000E Ada, SM 8.9, 16 GB VRAM).
 *
 * Untrusted advice/pre-pass layer (0 GPU code in the soundness TCB):
 *   Kernel 1 (ndjson_parse_ie):
 *     Lock-free parallel NDJSON parser across GPU threads. Each thread locates
 *     line starts, identifies all 11 Lean 4 export 3.1.0 expression kinds
 *     (BVar, Sort, Const, App, Lam, Pi, Let, Proj, NatLit, StrLit, MData),
 *     parses the unique ExprId `ie` and child IDs, and writes directly to
 *     GPU-resident SoA arrays:
 *       d_tag[ie], d_a0[ie], d_a1[ie], d_a2[ie]
 *     with zero atomic contention on the SoA writes.
 *
 *   Kernel 2 (expr_dag_meta_init / expr_dag_meta_step):
 *     Parallel GPU wavefront fixed-point pass over the SoA DAG in VRAM,
 *     computing exact `bvar_range[ie]` and saturated `subtree_size[ie]` for
 *     every expression node in milliseconds.
 */
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef uint64_t CUdeviceptr;

typedef CUresult (*fn_cuInit)(unsigned int);
typedef CUresult (*fn_cuDeviceGet)(CUdevice *, int);
typedef CUresult (*fn_cuDeviceGetName)(char *, int, CUdevice);
typedef CUresult (*fn_cuCtxCreate_v2)(CUcontext *, unsigned int, CUdevice);
typedef CUresult (*fn_cuCtxDestroy_v2)(CUcontext);
typedef CUresult (*fn_cuCtxSynchronize)(void);
typedef CUresult (*fn_cuModuleLoadDataEx)(CUmodule *, const void *, unsigned int, int *, void **);
typedef CUresult (*fn_cuModuleUnload)(CUmodule);
typedef CUresult (*fn_cuModuleGetFunction)(CUfunction *, CUmodule, const char *);
typedef CUresult (*fn_cuMemAlloc_v2)(CUdeviceptr *, size_t);
typedef CUresult (*fn_cuMemFree_v2)(CUdeviceptr);
typedef CUresult (*fn_cuMemcpyHtoD_v2)(CUdeviceptr, const void *, size_t);
typedef CUresult (*fn_cuMemcpyDtoH_v2)(void *, CUdeviceptr, size_t);
typedef CUresult (*fn_cuMemsetD8_v2)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuMemsetD32_v2)(CUdeviceptr, unsigned int, size_t);
typedef CUresult (*fn_cuLaunchKernel)(CUfunction,
    unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int,
    unsigned int, void *, void **, void **);
typedef CUresult (*fn_cuGetErrorString)(CUresult, const char **);

enum {
    TAG_NONE   = 0,
    TAG_BVAR   = 1,
    TAG_SORT   = 2,
    TAG_CONST  = 3,
    TAG_APP    = 4,
    TAG_LAM    = 5,
    TAG_PI     = 6,
    TAG_LET    = 7,
    TAG_PROJ   = 8,
    TAG_NATLIT = 9,
    TAG_STRLIT = 10,
    TAG_MDATA  = 11
};

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

#define CU_CHECK(call) do { \
    CUresult _r = (call); \
    if (_r != 0) { \
        const char *_es = "unknown"; \
        if (p_cuGetErrorString) p_cuGetErrorString(_r, &_es); \
        fprintf(stderr, "CUDA error %d (%s) at %s:%d\n", _r, _es, __FILE__, __LINE__); \
        exit(1); \
    } \
} while (0)

/* PTX 7.8 / SM 8.0+ (JIT-compiled natively to SM 8.9 Ada by Driver 580). */
static const char *PTX_SRC =
".version 7.8\n"
".target sm_80\n"
".address_size 64\n"
"\n"
"/* Device helper: parse unsigned decimal uint32 starting at ptr; return (val, next_ptr) */\n"
".func (.reg .u32 r_val, .reg .u64 r_end) parse_u32(.reg .u64 p, .reg .u64 lim)\n"
"{\n"
"    .reg .pred %p0, %p1;\n"
"    .reg .u32 %v, %ch, %d;\n"
"    mov.u32 %v, 0;\n"
"PU_LOOP:\n"
"    setp.ge.u64 %p0, p, lim;\n"
"    @%p0 bra PU_DONE;\n"
"    ld.global.u8 %ch, [p];\n"
"    sub.u32 %d, %ch, 48;\n"
"    setp.gt.u32 %p1, %d, 9;\n"
"    @%p1 bra PU_DONE;\n"
"    mul.lo.u32 %v, %v, 10;\n"
"    add.u32 %v, %v, %d;\n"
"    add.u64 p, p, 1;\n"
"    bra PU_LOOP;\n"
"PU_DONE:\n"
"    mov.u32 r_val, %v;\n"
"    mov.u64 r_end, p;\n"
"    ret;\n"
"}\n"
"\n"
"/* Device helper: find '\"' c0 c1 ... ':' in [p, lim) and parse u32 after ':' */\n"
".func (.reg .u32 r_val) find2_u32(.reg .u64 p, .reg .u64 lim, .reg .u32 c0, .reg .u32 c1)\n"
"{\n"
"    .reg .pred %p0, %p1, %p2, %p3;\n"
"    .reg .u32 %b0, %b1, %b2, %b3, %v;\n"
"    .reg .u64 %q, %endp;\n"
"    mov.u32 %v, 0;\n"
"F2_LOOP:\n"
"    add.u64 %q, p, 4;\n"
"    setp.ge.u64 %p0, %q, lim;\n"
"    @%p0 bra F2_DONE;\n"
"    ld.global.u8 %b0, [p];\n"
"    setp.ne.u32 %p1, %b0, 34;\n" /* '\"' */
"    @%p1 bra F2_NEXT;\n"
"    ld.global.u8 %b1, [p+1];\n"
"    ld.global.u8 %b2, [p+2];\n"
"    setp.eq.u32 %p2, %b1, c0;\n"
"    setp.eq.u32 %p3, %b2, c1;\n"
"    and.pred %p2, %p2, %p3;\n"
"    @!%p2 bra F2_NEXT;\n"
"    /* advance to ':' */\n"
"    add.u64 p, p, 3;\n"
"F2_COLON:\n"
"    setp.ge.u64 %p0, p, lim;\n"
"    @%p0 bra F2_DONE;\n"
"    ld.global.u8 %b3, [p];\n"
"    add.u64 p, p, 1;\n"
"    setp.ne.u32 %p1, %b3, 58;\n" /* ':' */
"    @%p1 bra F2_COLON;\n"
"    call (%v, %endp), parse_u32, (p, lim);\n"
"    bra F2_DONE;\n"
"F2_NEXT:\n"
"    add.u64 p, p, 1;\n"
"    bra F2_LOOP;\n"
"F2_DONE:\n"
"    mov.u32 r_val, %v;\n"
"    ret;\n"
"}\n"
"\n"
"/* Kernel 1: Parallel lock-free NDJSON -> SoA Expr parser */\n"
".visible .entry ndjson_parse_ie(\n"
"    .param .u64 p_buf,\n"
"    .param .u64 p_len,\n"
"    .param .u32 p_cap,\n"
"    .param .u64 p_tag,\n"
"    .param .u64 p_a0,\n"
"    .param .u64 p_a1,\n"
"    .param .u64 p_a2,\n"
"    .param .u64 p_stats\n"
")\n"
"{\n"
"    .reg .pred %p<16>;\n"
"    .reg .u32 %rtid, %rntid, %rctaid, %gid, %nthreads, %cap;\n"
"    .reg .u32 %b, %b1, %b2, %b3, %tag, %id, %v0, %v1, %v2, %tmp32;\n"
"    .reg .u32 %l_ie, %l_max, %l_ovf, %c0, %c1, %c2;\n"
"    .reg .u64 %buf, %len, %ptag, %pa0, %pa1, %pa2, %pstats;\n"
"    .reg .u64 %idx, %stride, %ls, %le, %ptr, %endp, %off64, %off4;\n"
"\n"
"    ld.param.u64 %buf, [p_buf];\n"
"    ld.param.u64 %len, [p_len];\n"
"    ld.param.u32 %cap, [p_cap];\n"
"    ld.param.u64 %ptag, [p_tag];\n"
"    ld.param.u64 %pa0, [p_a0];\n"
"    ld.param.u64 %pa1, [p_a1];\n"
"    ld.param.u64 %pa2, [p_a2];\n"
"    ld.param.u64 %pstats, [p_stats];\n"
"\n"
"    mov.u32 %rtid, %tid.x;\n"
"    mov.u32 %rntid, %ntid.x;\n"
"    mov.u32 %rctaid, %ctaid.x;\n"
"    mad.lo.u32 %gid, %rctaid, %rntid, %rtid;\n"
"    mov.u32 %nthreads, %nctaid.x;\n"
"    mul.lo.u32 %nthreads, %nthreads, %rntid;\n"
"\n"
"    mov.u32 %l_ie, 0;\n"
"    mov.u32 %l_max, 0;\n"
"    mov.u32 %l_ovf, 0;\n"
"\n"
"    cvt.u64.u32 %idx, %gid;\n"
"    cvt.u64.u32 %stride, %nthreads;\n"
"\n"
"LOOP:\n"
"    setp.ge.u64 %p0, %idx, %len;\n"
"    @%p0 bra DONE;\n"
"\n"
"    /* Trigger on byte 0 or immediately after '\\n' (10) */\n"
"    setp.eq.u64 %p1, %idx, 0;\n"
"    @%p1 bra AT_LINE;\n"
"    add.u64 %ptr, %buf, %idx;\n"
"    sub.u64 %ptr, %ptr, 1;\n"
"    ld.global.u8 %b, [%ptr];\n"
"    setp.ne.u32 %p2, %b, 10;\n"
"    @%p2 bra NEXT;\n"
"\n"
"AT_LINE:\n"
"    add.u64 %ls, %buf, %idx;\n"
"    add.u64 %ptr, %idx, 6;\n"
"    setp.ge.u64 %p3, %ptr, %len;\n"
"    @%p3 bra NEXT;\n"
"\n"
"    /* Check first key: ls[0]=='{' ls[1]=='\"' */\n"
"    ld.global.u8 %b1, [%ls+2];\n"
"    ld.global.u8 %b2, [%ls+3];\n"
"    ld.global.u8 %b3, [%ls+4];\n"
"\n"
"    /* Quick filter: only ie, app, bvar, const, forallE, mdata can be Expr records */\n"
"    mov.u32 %tag, 0;\n"
"    setp.eq.u32 %p4, %b1, 105;\n" /* 'i' */
"    setp.eq.u32 %p5, %b2, 101;\n" /* 'e' */
"    setp.eq.u32 %p6, %b3, 34;\n"  /* '\"' */
"    and.pred %p4, %p4, %p5;\n"
"    and.pred %p4, %p4, %p6;\n"
"    @%p4 bra KIND_IE_FIRST;\n"
"\n"
"    /* app: 'a'(97) 'p'(112) */\n"
"    setp.eq.u32 %p4, %b1, 97;\n"
"    setp.eq.u32 %p5, %b2, 112;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 4;\n"
"    @%p4 bra FIND_END;\n"
"\n"
"    /* bvar: 'b'(98) 'v'(118) */\n"
"    setp.eq.u32 %p4, %b1, 98;\n"
"    setp.eq.u32 %p5, %b2, 118;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 1;\n"
"    @%p4 bra FIND_END;\n"
"\n"
"    /* const: 'c'(99) 'o'(111) */\n"
"    setp.eq.u32 %p4, %b1, 99;\n"
"    setp.eq.u32 %p5, %b2, 111;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 3;\n"
"    @%p4 bra FIND_END;\n"
"\n"
"    /* forallE: 'f'(102) 'o'(111) */\n"
"    setp.eq.u32 %p4, %b1, 102;\n"
"    setp.eq.u32 %p5, %b2, 111;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 6;\n"
"    @%p4 bra FIND_END;\n"
"\n"
"    /* mdata: 'm'(109) 'd'(100) */\n"
"    setp.eq.u32 %p4, %b1, 109;\n"
"    setp.eq.u32 %p5, %b2, 100;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 11;\n"
"    @%p4 bra FIND_END;\n"
"    bra NEXT;\n"
"\n"
"KIND_IE_FIRST:\n"
"    /* Find line end first */\n"
"FIND_END:\n"
"    mov.u64 %le, %ls;\n"
"    add.u64 %ptr, %buf, %len;\n"
"FE_LOOP:\n"
"    setp.ge.u64 %p7, %le, %ptr;\n"
"    @%p7 bra FE_DONE;\n"
"    ld.global.u8 %b, [%le];\n"
"    setp.eq.u32 %p8, %b, 10;\n"
"    @%p8 bra FE_DONE;\n"
"    add.u64 %le, %le, 1;\n"
"    bra FE_LOOP;\n"
"FE_DONE:\n"
"\n"
"    /* Parse ie ID */\n"
"    setp.ne.u32 %p9, %tag, 0;\n"
"    @%p9 bra PARSE_IE_LATE;\n"
"\n"
"    /* Starts with {\"ie\":ID,\"KIND\":...} */\n"
"    add.u64 %ptr, %ls, 6;\n"
"    call (%id, %endp), parse_u32, (%ptr, %le);\n"
"    /* endp points to ',' ; endp+1 is '\"' ; endp+2,3 are kind chars */\n"
"    add.u64 %ptr, %endp, 4;\n"
"    setp.ge.u64 %p9, %ptr, %le;\n"
"    @%p9 bra NEXT;\n"
"    ld.global.u8 %b1, [%endp+2];\n"
"    ld.global.u8 %b2, [%endp+3];\n"
"\n"
"    /* sort: 's'(115) 'o'(111) */\n"
"    setp.eq.u32 %p4, %b1, 115;\n"
"    setp.eq.u32 %p5, %b2, 111;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 2;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* strVal: 's'(115) 't'(116) */\n"
"    setp.eq.u32 %p4, %b1, 115;\n"
"    setp.eq.u32 %p5, %b2, 116;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 10;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* lam: 'l'(108) 'a'(97) */\n"
"    setp.eq.u32 %p4, %b1, 108;\n"
"    setp.eq.u32 %p5, %b2, 97;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 5;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* letE: 'l'(108) 'e'(101) */\n"
"    setp.eq.u32 %p4, %b1, 108;\n"
"    setp.eq.u32 %p5, %b2, 101;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 7;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* proj: 'p'(112) 'r'(114) */\n"
"    setp.eq.u32 %p4, %b1, 112;\n"
"    setp.eq.u32 %p5, %b2, 114;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 8;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* natVal: 'n'(110) 'a'(97) */\n"
"    setp.eq.u32 %p4, %b1, 110;\n"
"    setp.eq.u32 %p5, %b2, 97;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 9;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* mdata: 'm'(109) 'd'(100) */\n"
"    setp.eq.u32 %p4, %b1, 109;\n"
"    setp.eq.u32 %p5, %b2, 100;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 11;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* app: 'a'(97) 'p'(112) (when \"ie\" is emitted first) */\n"
"    setp.eq.u32 %p4, %b1, 97;\n"
"    setp.eq.u32 %p5, %b2, 112;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 4;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* bvar: 'b'(98) 'v'(118) */\n"
"    setp.eq.u32 %p4, %b1, 98;\n"
"    setp.eq.u32 %p5, %b2, 118;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 1;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* const: 'c'(99) 'o'(111) */\n"
"    setp.eq.u32 %p4, %b1, 99;\n"
"    setp.eq.u32 %p5, %b2, 111;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 3;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"\n"
"    /* forallE: 'f'(102) 'o'(111) */\n"
"    setp.eq.u32 %p4, %b1, 102;\n"
"    setp.eq.u32 %p5, %b2, 111;\n"
"    and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %tag, 6;\n"
"    @%p4 bra PARSE_FIELDS;\n"
"    bra NEXT;\n"
"\n"
"PARSE_IE_LATE:\n"
"    /* Find \"ie\": near end of line */\n"
"    mov.u32 %c0, 105;\n"
"    mov.u32 %c1, 101;\n"
"    call (%id), find2_u32, (%ls, %le, %c0, %c1);\n"
"\n"
"PARSE_FIELDS:\n"
"    mov.u32 %v0, 0;\n"
"    mov.u32 %v1, 0;\n"
"    mov.u32 %v2, 0;\n"
"\n"
"    /* BVar (1): \"bv\" -> a0 */\n"
"    setp.eq.u32 %p4, %tag, 1;\n"
"    @!%p4 bra PF_SORT;\n"
"    mov.u32 %c0, 98; mov.u32 %c1, 118;\n"
"    call (%v0), find2_u32, (%ls, %le, %c0, %c1);\n"
"    bra STORE;\n"
"\n"
"PF_SORT:\n"
"    /* Sort (2): \"so\" -> a0 */\n"
"    setp.eq.u32 %p4, %tag, 2;\n"
"    @!%p4 bra PF_CONST;\n"
"    mov.u32 %c0, 115; mov.u32 %c1, 111;\n"
"    call (%v0), find2_u32, (%ls, %le, %c0, %c1);\n"
"    bra STORE;\n"
"\n"
"PF_CONST:\n"
"    /* Const (3): \"na\" -> a0 */\n"
"    setp.eq.u32 %p4, %tag, 3;\n"
"    @!%p4 bra PF_APP;\n"
"    mov.u32 %c0, 110; mov.u32 %c1, 97;\n"
"    call (%v0), find2_u32, (%ls, %le, %c0, %c1);\n"
"    bra STORE;\n"
"\n"
"PF_APP:\n"
"    /* App (4): \"fn\" -> a0, \"ar\" -> a1 */\n"
"    setp.eq.u32 %p4, %tag, 4;\n"
"    @!%p4 bra PF_LAMPI;\n"
"    mov.u32 %c0, 102; mov.u32 %c1, 110;\n"
"    call (%v0), find2_u32, (%ls, %le, %c0, %c1);\n"
"    mov.u32 %c0, 97; mov.u32 %c1, 114;\n"
"    call (%v1), find2_u32, (%ls, %le, %c0, %c1);\n"
"    bra STORE;\n"
"\n"
"PF_LAMPI:\n"
"    /* Lam (5) or Pi (6): \"ty\" -> a0, \"bo\" -> a1 */\n"
"    setp.eq.u32 %p4, %tag, 5;\n"
"    setp.eq.u32 %p5, %tag, 6;\n"
"    or.pred %p4, %p4, %p5;\n"
"    @!%p4 bra PF_LET;\n"
"    mov.u32 %c0, 116; mov.u32 %c1, 121;\n"
"    call (%v0), find2_u32, (%ls, %le, %c0, %c1);\n"
"    mov.u32 %c0, 98; mov.u32 %c1, 111;\n"
"    call (%v1), find2_u32, (%ls, %le, %c0, %c1);\n"
"    bra STORE;\n"
"\n"
"PF_LET:\n"
"    /* Let (7): \"ty\" -> a0, \"va\" -> a1, \"bo\" -> a2 */\n"
"    setp.eq.u32 %p4, %tag, 7;\n"
"    @!%p4 bra PF_PROJ;\n"
"    mov.u32 %c0, 116; mov.u32 %c1, 121;\n"
"    call (%v0), find2_u32, (%ls, %le, %c0, %c1);\n"
"    mov.u32 %c0, 118; mov.u32 %c1, 97;\n"
"    call (%v1), find2_u32, (%ls, %le, %c0, %c1);\n"
"    mov.u32 %c0, 98; mov.u32 %c1, 111;\n"
"    call (%v2), find2_u32, (%ls, %le, %c0, %c1);\n"
"    bra STORE;\n"
"\n"
"PF_PROJ:\n"
"    /* Proj (8): \"ty\" -> a0, \"id\" -> a1, \"st\" -> a2 */\n"
"    setp.eq.u32 %p4, %tag, 8;\n"
"    @!%p4 bra PF_MDATA;\n"
"    mov.u32 %c0, 116; mov.u32 %c1, 121;\n"
"    call (%v0), find2_u32, (%ls, %le, %c0, %c1);\n"
"    mov.u32 %c0, 105; mov.u32 %c1, 100;\n"
"    call (%v1), find2_u32, (%ls, %le, %c0, %c1);\n"
"    mov.u32 %c0, 115; mov.u32 %c1, 116;\n"
"    call (%v2), find2_u32, (%ls, %le, %c0, %c1);\n"
"    bra STORE;\n"
"\n"
"PF_MDATA:\n"
"    /* MData (11): \"ex\" -> a0 */\n"
"    setp.eq.u32 %p4, %tag, 11;\n"
"    @!%p4 bra STORE;\n"
"    mov.u32 %c0, 101; mov.u32 %c1, 120;\n"
"    call (%v0), find2_u32, (%ls, %le, %c0, %c1);\n"
"\n"
"STORE:\n"
"    setp.ge.u32 %p10, %id, %cap;\n"
"    @%p10 add.u32 %l_ovf, %l_ovf, 1;\n"
"    @%p10 bra NEXT;\n"
"    cvt.u64.u32 %off64, %id;\n"
"    mul.wide.u32 %off4, %id, 4;\n"
"    add.u64 %ptr, %ptag, %off64;\n"
"    st.global.u8 [%ptr], %tag;\n"
"    add.u64 %ptr, %pa0, %off4;\n"
"    st.global.u32 [%ptr], %v0;\n"
"    add.u64 %ptr, %pa1, %off4;\n"
"    st.global.u32 [%ptr], %v1;\n"
"    add.u64 %ptr, %pa2, %off4;\n"
"    st.global.u32 [%ptr], %v2;\n"
"    add.u32 %l_ie, %l_ie, 1;\n"
"    max.u32 %l_max, %l_max, %id;\n"
"\n"
"NEXT:\n"
"    add.u64 %idx, %idx, %stride;\n"
"    bra LOOP;\n"
"\n"
"DONE:\n"
"    setp.ne.u32 %p11, %l_ie, 0;\n"
"    @%p11 atom.global.add.u32 %tmp32, [%pstats+0], %l_ie;\n"
"    setp.ne.u32 %p11, %l_max, 0;\n"
"    @%p11 atom.global.max.u32 %tmp32, [%pstats+4], %l_max;\n"
"    setp.ne.u32 %p11, %l_ovf, 0;\n"
"    @%p11 atom.global.add.u32 %tmp32, [%pstats+8], %l_ovf;\n"
"    ret;\n"
"}\n"
"\n"
"/* Kernel 2: Wavefront bottom-up bvar_range + saturated subtree_size */\n"
".visible .entry expr_dag_meta_step(\n"
"    .param .u32 p_n,\n"
"    .param .u64 p_tag,\n"
"    .param .u64 p_a0,\n"
"    .param .u64 p_a1,\n"
"    .param .u64 p_a2,\n"
"    .param .u64 p_bv,\n"
"    .param .u64 p_sz,\n"
"    .param .u64 p_changed\n"
")\n"
"{\n"
"    .reg .pred %p<12>;\n"
"    .reg .u32 %rtid, %rntid, %rctaid, %gid, %nthreads, %n, %i;\n"
"    .reg .u32 %tag, %cur, %a0, %a1, %a2, %bv0, %bv1, %bv2, %sz0, %sz1, %sz2;\n"
"    .reg .u32 %nbv, %nsz, %l_chg, %tmp32;\n"
"    .reg .u64 %ptag, %pa0, %pa1, %pa2, %pbv, %psz, %pchg, %off64, %off4, %ptr;\n"
"\n"
"    ld.param.u32 %n, [p_n];\n"
"    ld.param.u64 %ptag, [p_tag];\n"
"    ld.param.u64 %pa0, [p_a0];\n"
"    ld.param.u64 %pa1, [p_a1];\n"
"    ld.param.u64 %pa2, [p_a2];\n"
"    ld.param.u64 %pbv, [p_bv];\n"
"    ld.param.u64 %psz, [p_sz];\n"
"    ld.param.u64 %pchg, [p_changed];\n"
"\n"
"    mov.u32 %rtid, %tid.x;\n"
"    mov.u32 %rntid, %ntid.x;\n"
"    mov.u32 %rctaid, %ctaid.x;\n"
"    mad.lo.u32 %gid, %rctaid, %rntid, %rtid;\n"
"    mov.u32 %nthreads, %nctaid.x;\n"
"    mul.lo.u32 %nthreads, %nthreads, %rntid;\n"
"\n"
"    mov.u32 %l_chg, 0;\n"
"    mov.u32 %i, %gid;\n"
"\n"
"MLOOP:\n"
"    setp.ge.u32 %p0, %i, %n;\n"
"    @%p0 bra MDONE;\n"
"\n"
"    mul.wide.u32 %off4, %i, 4;\n"
"    add.u64 %ptr, %pbv, %off4;\n"
"    ld.global.u32 %cur, [%ptr];\n"
"    setp.ne.u32 %p1, %cur, 0xFFFFFFFF;\n"
"    @%p1 bra MNEXT;\n"
"\n"
"    cvt.u64.u32 %off64, %i;\n"
"    add.u64 %ptr, %ptag, %off64;\n"
"    ld.global.u8 %tag, [%ptr];\n"
"    setp.eq.u32 %p2, %tag, 0;\n"
"    @%p2 bra MNEXT;\n"
"\n"
"    /* BVar (1) */\n"
"    setp.eq.u32 %p3, %tag, 1;\n"
"    @!%p3 bra M_LEAF;\n"
"    add.u64 %ptr, %pa0, %off4;\n"
"    ld.global.u32 %a0, [%ptr];\n"
"    add.u32 %nbv, %a0, 1;\n"
"    mov.u32 %nsz, 1;\n"
"    bra MSTORE;\n"
"\n"
"M_LEAF:\n"
"    /* Sort(2), Const(3), NatLit(9), StrLit(10) -> bv=0, sz=1 */\n"
"    setp.eq.u32 %p3, %tag, 2;\n"
"    setp.eq.u32 %p4, %tag, 3;\n"
"    or.pred %p3, %p3, %p4;\n"
"    setp.eq.u32 %p4, %tag, 9;\n"
"    or.pred %p3, %p3, %p4;\n"
"    setp.eq.u32 %p4, %tag, 10;\n"
"    or.pred %p3, %p3, %p4;\n"
"    @!%p3 bra M_APP;\n"
"    mov.u32 %nbv, 0;\n"
"    mov.u32 %nsz, 1;\n"
"    bra MSTORE;\n"
"\n"
"M_APP:\n"
"    /* App(4), Lam(5), Pi(6): children a0, a1 */\n"
"    setp.eq.u32 %p3, %tag, 4;\n"
"    setp.eq.u32 %p4, %tag, 5;\n"
"    or.pred %p3, %p3, %p4;\n"
"    setp.eq.u32 %p4, %tag, 6;\n"
"    or.pred %p3, %p3, %p4;\n"
"    @!%p3 bra M_LET;\n"
"    add.u64 %ptr, %pa0, %off4; ld.global.u32 %a0, [%ptr];\n"
"    add.u64 %ptr, %pa1, %off4; ld.global.u32 %a1, [%ptr];\n"
"    mul.wide.u32 %ptr, %a0, 4; add.u64 %ptr, %pbv, %ptr; ld.global.u32 %bv0, [%ptr];\n"
"    setp.eq.u32 %p5, %bv0, 0xFFFFFFFF; @%p5 bra MNEXT;\n"
"    mul.wide.u32 %ptr, %a1, 4; add.u64 %ptr, %pbv, %ptr; ld.global.u32 %bv1, [%ptr];\n"
"    setp.eq.u32 %p5, %bv1, 0xFFFFFFFF; @%p5 bra MNEXT;\n"
"    /* If Lam/Pi (tag != 4) and bv1 > 0, bv1-- */\n"
"    setp.ne.u32 %p6, %tag, 4;\n"
"    setp.gt.u32 %p7, %bv1, 0;\n"
"    and.pred %p6, %p6, %p7;\n"
"    @%p6 sub.u32 %bv1, %bv1, 1;\n"
"    max.u32 %nbv, %bv0, %bv1;\n"
"    mul.wide.u32 %ptr, %a0, 4; add.u64 %ptr, %psz, %ptr; ld.global.u32 %sz0, [%ptr];\n"
"    mul.wide.u32 %ptr, %a1, 4; add.u64 %ptr, %psz, %ptr; ld.global.u32 %sz1, [%ptr];\n"
"    add.u32 %nsz, %sz0, %sz1;\n"
"    add.u32 %nsz, %nsz, 1;\n"
"    min.u32 %nsz, %nsz, 0x3FFFFFFF;\n"
"    bra MSTORE;\n"
"\n"
"M_LET:\n"
"    /* Let(7): children a0, a1, a2 */\n"
"    setp.eq.u32 %p3, %tag, 7;\n"
"    @!%p3 bra M_PROJ;\n"
"    add.u64 %ptr, %pa0, %off4; ld.global.u32 %a0, [%ptr];\n"
"    add.u64 %ptr, %pa1, %off4; ld.global.u32 %a1, [%ptr];\n"
"    add.u64 %ptr, %pa2, %off4; ld.global.u32 %a2, [%ptr];\n"
"    mul.wide.u32 %ptr, %a0, 4; add.u64 %ptr, %pbv, %ptr; ld.global.u32 %bv0, [%ptr];\n"
"    setp.eq.u32 %p5, %bv0, 0xFFFFFFFF; @%p5 bra MNEXT;\n"
"    mul.wide.u32 %ptr, %a1, 4; add.u64 %ptr, %pbv, %ptr; ld.global.u32 %bv1, [%ptr];\n"
"    setp.eq.u32 %p5, %bv1, 0xFFFFFFFF; @%p5 bra MNEXT;\n"
"    mul.wide.u32 %ptr, %a2, 4; add.u64 %ptr, %pbv, %ptr; ld.global.u32 %bv2, [%ptr];\n"
"    setp.eq.u32 %p5, %bv2, 0xFFFFFFFF; @%p5 bra MNEXT;\n"
"    setp.gt.u32 %p7, %bv2, 0;\n"
"    @%p7 sub.u32 %bv2, %bv2, 1;\n"
"    max.u32 %nbv, %bv0, %bv1;\n"
"    max.u32 %nbv, %nbv, %bv2;\n"
"    mul.wide.u32 %ptr, %a0, 4; add.u64 %ptr, %psz, %ptr; ld.global.u32 %sz0, [%ptr];\n"
"    mul.wide.u32 %ptr, %a1, 4; add.u64 %ptr, %psz, %ptr; ld.global.u32 %sz1, [%ptr];\n"
"    mul.wide.u32 %ptr, %a2, 4; add.u64 %ptr, %psz, %ptr; ld.global.u32 %sz2, [%ptr];\n"
"    add.u32 %nsz, %sz0, %sz1;\n"
"    min.u32 %nsz, %nsz, 0x3FFFFFFF;\n"
"    add.u32 %nsz, %nsz, %sz2;\n"
"    add.u32 %nsz, %nsz, 1;\n"
"    min.u32 %nsz, %nsz, 0x3FFFFFFF;\n"
"    bra MSTORE;\n"
"\n"
"M_PROJ:\n"
"    /* Proj(8): child a2 */\n"
"    setp.eq.u32 %p3, %tag, 8;\n"
"    @!%p3 bra M_MDATA;\n"
"    add.u64 %ptr, %pa2, %off4; ld.global.u32 %a2, [%ptr];\n"
"    mul.wide.u32 %ptr, %a2, 4; add.u64 %ptr, %pbv, %ptr; ld.global.u32 %bv2, [%ptr];\n"
"    setp.eq.u32 %p5, %bv2, 0xFFFFFFFF; @%p5 bra MNEXT;\n"
"    mov.u32 %nbv, %bv2;\n"
"    mul.wide.u32 %ptr, %a2, 4; add.u64 %ptr, %psz, %ptr; ld.global.u32 %sz2, [%ptr];\n"
"    add.u32 %nsz, %sz2, 1;\n"
"    min.u32 %nsz, %nsz, 0x3FFFFFFF;\n"
"    bra MSTORE;\n"
"\n"
"M_MDATA:\n"
"    /* MData(11): child a0 */\n"
"    setp.eq.u32 %p3, %tag, 11;\n"
"    @!%p3 bra MNEXT;\n"
"    add.u64 %ptr, %pa0, %off4; ld.global.u32 %a0, [%ptr];\n"
"    mul.wide.u32 %ptr, %a0, 4; add.u64 %ptr, %pbv, %ptr; ld.global.u32 %bv0, [%ptr];\n"
"    setp.eq.u32 %p5, %bv0, 0xFFFFFFFF; @%p5 bra MNEXT;\n"
"    mov.u32 %nbv, %bv0;\n"
"    mul.wide.u32 %ptr, %a0, 4; add.u64 %ptr, %psz, %ptr; ld.global.u32 %sz0, [%ptr];\n"
"    mov.u32 %nsz, %sz0;\n"
"\n"
"MSTORE:\n"
"    add.u64 %ptr, %pbv, %off4; st.global.u32 [%ptr], %nbv;\n"
"    add.u64 %ptr, %psz, %off4; st.global.u32 [%ptr], %nsz;\n"
"    mov.u32 %l_chg, 1;\n"
"\n"
"MNEXT:\n"
"    add.u32 %i, %i, %nthreads;\n"
"    bra MLOOP;\n"
"\n"
"MDONE:\n"
"    setp.ne.u32 %p8, %l_chg, 0;\n"
"    @%p8 atom.global.add.u32 %tmp32, [%pchg], %l_chg;\n"
"    ret;\n"
"}\n"
"\n"
"/* Kernel 3: Parallel declaration scanner + VRAM subtree_size weight lookup */\n"
".visible .entry ndjson_parse_decls(\n"
"    .param .u64 p_buf,\n"
"    .param .u64 p_len,\n"
"    .param .u32 p_nnodes,\n"
"    .param .u64 p_sz,\n"
"    .param .u32 p_dcap,\n"
"    .param .u64 p_doff,\n"
"    .param .u64 p_dkind,\n"
"    .param .u64 p_dweight,\n"
"    .param .u64 p_ndecls\n"
")\n"
"{\n"
"    .reg .pred %p<12>;\n"
"    .reg .u32 %rtid, %rntid, %rctaid, %gid, %nthreads, %nnodes, %dcap;\n"
"    .reg .u32 %b, %b1, %b2, %b3, %kind, %val_ie, %w, %slot, %c0, %c1;\n"
"    .reg .u64 %buf, %len, %psz, %pdoff, %pdkind, %pdw, %pnd;\n"
"    .reg .u64 %idx, %stride, %ls, %le, %ptr, %off4, %off8;\n"
"\n"
"    ld.param.u64 %buf, [p_buf];\n"
"    ld.param.u64 %len, [p_len];\n"
"    ld.param.u32 %nnodes, [p_nnodes];\n"
"    ld.param.u64 %psz, [p_sz];\n"
"    ld.param.u32 %dcap, [p_dcap];\n"
"    ld.param.u64 %pdoff, [p_doff];\n"
"    ld.param.u64 %pdkind, [p_dkind];\n"
"    ld.param.u64 %pdw, [p_dweight];\n"
"    ld.param.u64 %pnd, [p_ndecls];\n"
"\n"
"    mov.u32 %rtid, %tid.x;\n"
"    mov.u32 %rntid, %ntid.x;\n"
"    mov.u32 %rctaid, %ctaid.x;\n"
"    mad.lo.u32 %gid, %rctaid, %rntid, %rtid;\n"
"    mov.u32 %nthreads, %nctaid.x;\n"
"    mul.lo.u32 %nthreads, %nthreads, %rntid;\n"
"\n"
"    cvt.u64.u32 %idx, %gid;\n"
"    cvt.u64.u32 %stride, %nthreads;\n"
"\n"
"DLOOP:\n"
"    setp.ge.u64 %p0, %idx, %len;\n"
"    @%p0 bra DDONE;\n"
"    setp.eq.u64 %p1, %idx, 0;\n"
"    @%p1 bra DAT_LINE;\n"
"    add.u64 %ptr, %buf, %idx;\n"
"    sub.u64 %ptr, %ptr, 1;\n"
"    ld.global.u8 %b, [%ptr];\n"
"    setp.ne.u32 %p2, %b, 10;\n"
"    @%p2 bra DNEXT;\n"
"\n"
"DAT_LINE:\n"
"    add.u64 %ls, %buf, %idx;\n"
"    add.u64 %ptr, %idx, 6;\n"
"    setp.ge.u64 %p3, %ptr, %len;\n"
"    @%p3 bra DNEXT;\n"
"    ld.global.u8 %b1, [%ls+2];\n"
"    ld.global.u8 %b2, [%ls+3];\n"
"    ld.global.u8 %b3, [%ls+4];\n"
"\n"
"    mov.u32 %kind, 0;\n"
"    /* thm: 't'(116) 'h'(104) */\n"
"    setp.eq.u32 %p4, %b1, 116; setp.eq.u32 %p5, %b2, 104; and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %kind, 1; @%p4 bra D_FOUND;\n"
"    /* def: 'd'(100) 'e'(101) */\n"
"    setp.eq.u32 %p4, %b1, 100; setp.eq.u32 %p5, %b2, 101; and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %kind, 2; @%p4 bra D_FOUND;\n"
"    /* opaque: 'o'(111) 'p'(112) */\n"
"    setp.eq.u32 %p4, %b1, 111; setp.eq.u32 %p5, %b2, 112; and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %kind, 3; @%p4 bra D_FOUND;\n"
"    /* axiom: 'a'(97) 'x'(120) */\n"
"    setp.eq.u32 %p4, %b1, 97; setp.eq.u32 %p5, %b2, 120; and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %kind, 4; @%p4 bra D_FOUND;\n"
"    /* inductive: 'i'(105) 'n'(110) 'd'(100) */\n"
"    setp.eq.u32 %p4, %b1, 105; setp.eq.u32 %p5, %b2, 110; and.pred %p4, %p4, %p5;\n"
"    setp.eq.u32 %p6, %b3, 100; and.pred %p4, %p4, %p6;\n"
"    @%p4 mov.u32 %kind, 5; @%p4 bra D_FOUND;\n"
"    /* quot: 'q'(113) 'u'(117) */\n"
"    setp.eq.u32 %p4, %b1, 113; setp.eq.u32 %p5, %b2, 117; and.pred %p4, %p4, %p5;\n"
"    @%p4 mov.u32 %kind, 6; @%p4 bra D_FOUND;\n"
"    bra DNEXT;\n"
"\n"
"D_FOUND:\n"
"    mov.u32 %w, 0;\n"
"    setp.gt.u32 %p7, %kind, 3;\n"
"    @%p7 bra D_EMIT;\n"
"    /* Find line end and parse \"va\" (value) expr ID */\n"
"    mov.u64 %le, %ls;\n"
"    add.u64 %ptr, %buf, %len;\n"
"DFE_LOOP:\n"
"    setp.ge.u64 %p8, %le, %ptr; @%p8 bra DFE_DONE;\n"
"    ld.global.u8 %b, [%le];\n"
"    setp.eq.u32 %p9, %b, 10; @%p9 bra DFE_DONE;\n"
"    add.u64 %le, %le, 1;\n"
"    bra DFE_LOOP;\n"
"DFE_DONE:\n"
"    mov.u32 %c0, 118; mov.u32 %c1, 97;\n"
"    call (%val_ie), find2_u32, (%ls, %le, %c0, %c1);\n"
"    setp.lt.u32 %p10, %val_ie, %nnodes;\n"
"    @!%p10 bra D_EMIT;\n"
"    mul.wide.u32 %off4, %val_ie, 4;\n"
"    add.u64 %ptr, %psz, %off4;\n"
"    ld.global.u32 %w, [%ptr];\n"
"\n"
"D_EMIT:\n"
"    atom.global.add.u32 %slot, [%pnd], 1;\n"
"    setp.ge.u32 %p11, %slot, %dcap;\n"
"    @%p11 bra DNEXT;\n"
"    mul.wide.u32 %off8, %slot, 8;\n"
"    mul.wide.u32 %off4, %slot, 4;\n"
"    add.u64 %ptr, %pdoff, %off8; st.global.u64 [%ptr], %idx;\n"
"    add.u64 %ptr, %pdkind, %off4; st.global.u32 [%ptr], %kind;\n"
"    add.u64 %ptr, %pdw, %off4; st.global.u32 [%ptr], %w;\n"
"\n"
"DNEXT:\n"
"    add.u64 %idx, %idx, %stride;\n"
"    bra DLOOP;\n"
"\n"
"DDONE:\n"
"    ret;\n"
"}\n"
"\n"
"/* Kernel 4 (OP-6): Parallel GPU wavefront expression reachability & constant extraction.\n"
" * d_reach[i]: 0 = unreached, 1 = active frontier, 2 = expanded.\n"
" * Propagates reachability top-down in O(depth) wavefronts and marks referenced\n"
" * Const/Proj name_ids in d_nmark[] plus NatLit/StrLit flags in d_lits[0..1]. */\n"
".visible .entry expr_reach_step(\n"
"    .param .u32 p_n,\n"
"    .param .u64 p_tag,\n"
"    .param .u64 p_a0,\n"
"    .param .u64 p_a1,\n"
"    .param .u64 p_a2,\n"
"    .param .u64 p_reach,\n"
"    .param .u32 p_ncap,\n"
"    .param .u64 p_nmark,\n"
"    .param .u64 p_lits,\n"
"    .param .u64 p_changed\n"
")\n"
"{\n"
"    .reg .pred %p<10>;\n"
"    .reg .u32 %rtid, %rntid, %rctaid, %gid, %nthreads, %n, %ncap, %i;\n"
"    .reg .u32 %r, %cr, %tag, %a0, %a1, %a2, %l_chg, %tmp32;\n"
"    .reg .u64 %ptag, %pa0, %pa1, %pa2, %preach, %pnmark, %plits, %pchg, %ptr, %off64, %off4;\n"
"\n"
"    ld.param.u32 %n, [p_n];\n"
"    ld.param.u64 %ptag, [p_tag];\n"
"    ld.param.u64 %pa0, [p_a0];\n"
"    ld.param.u64 %pa1, [p_a1];\n"
"    ld.param.u64 %pa2, [p_a2];\n"
"    ld.param.u64 %preach, [p_reach];\n"
"    ld.param.u32 %ncap, [p_ncap];\n"
"    ld.param.u64 %pnmark, [p_nmark];\n"
"    ld.param.u64 %plits, [p_lits];\n"
"    ld.param.u64 %pchg, [p_changed];\n"
"\n"
"    mov.u32 %rtid, %tid.x;\n"
"    mov.u32 %rntid, %ntid.x;\n"
"    mov.u32 %rctaid, %ctaid.x;\n"
"    mad.lo.u32 %gid, %rctaid, %rntid, %rtid;\n"
"    mov.u32 %nthreads, %nctaid.x;\n"
"    mul.lo.u32 %nthreads, %nthreads, %rntid;\n"
"\n"
"    mov.u32 %l_chg, 0;\n"
"    mov.u32 %i, %gid;\n"
"\n"
"RLOOP:\n"
"    setp.ge.u32 %p0, %i, %n;\n"
"    @%p0 bra RDONE;\n"
"\n"
"    cvt.u64.u32 %off64, %i;\n"
"    add.u64 %ptr, %preach, %off64;\n"
"    ld.global.u8 %r, [%ptr];\n"
"    setp.ne.u32 %p1, %r, 1;\n"
"    @%p1 bra RNEXT;\n"
"\n"
"    /* Mark expanded (2) */\n"
"    st.global.u8 [%ptr], 2;\n"
"    add.u64 %ptr, %ptag, %off64;\n"
"    ld.global.u8 %tag, [%ptr];\n"
"    mul.wide.u32 %off4, %i, 4;\n"
"\n"
"    /* Const (3) */\n"
"    setp.eq.u32 %p2, %tag, 3;\n"
"    @!%p2 bra R_NAT;\n"
"    add.u64 %ptr, %pa0, %off4; ld.global.u32 %a0, [%ptr];\n"
"    setp.ge.u32 %p3, %a0, %ncap; @%p3 bra RNEXT;\n"
"    cvt.u64.u32 %ptr, %a0; add.u64 %ptr, %pnmark, %ptr; st.global.u8 [%ptr], 1;\n"
"    bra RNEXT;\n"
"\n"
"R_NAT:\n"
"    setp.eq.u32 %p2, %tag, 9;\n"
"    @%p2 st.global.u32 [%plits+0], 1;\n"
"    @%p2 bra RNEXT;\n"
"    setp.eq.u32 %p2, %tag, 10;\n"
"    @%p2 st.global.u32 [%plits+4], 1;\n"
"    @%p2 bra RNEXT;\n"
"\n"
"    /* App(4), Lam(5), Pi(6): children a0, a1 */\n"
"    setp.eq.u32 %p2, %tag, 4;\n"
"    setp.eq.u32 %p3, %tag, 5; or.pred %p2, %p2, %p3;\n"
"    setp.eq.u32 %p3, %tag, 6; or.pred %p2, %p2, %p3;\n"
"    @!%p2 bra R_LET;\n"
"    add.u64 %ptr, %pa0, %off4; ld.global.u32 %a0, [%ptr];\n"
"    setp.ge.u32 %p4, %a0, %n; @%p4 bra R_A1;\n"
"    cvt.u64.u32 %ptr, %a0; add.u64 %ptr, %preach, %ptr; ld.global.u8 %cr, [%ptr];\n"
"    setp.eq.u32 %p5, %cr, 0; @%p5 st.global.u8 [%ptr], 1; @%p5 mov.u32 %l_chg, 1;\n"
"R_A1:\n"
"    add.u64 %ptr, %pa1, %off4; ld.global.u32 %a1, [%ptr];\n"
"    setp.ge.u32 %p4, %a1, %n; @%p4 bra RNEXT;\n"
"    cvt.u64.u32 %ptr, %a1; add.u64 %ptr, %preach, %ptr; ld.global.u8 %cr, [%ptr];\n"
"    setp.eq.u32 %p5, %cr, 0; @%p5 st.global.u8 [%ptr], 1; @%p5 mov.u32 %l_chg, 1;\n"
"    bra RNEXT;\n"
"\n"
"R_LET:\n"
"    /* Let(7): children a0, a1, a2 */\n"
"    setp.eq.u32 %p2, %tag, 7;\n"
"    @!%p2 bra R_PROJ;\n"
"    add.u64 %ptr, %pa0, %off4; ld.global.u32 %a0, [%ptr];\n"
"    setp.ge.u32 %p4, %a0, %n; @%p4 bra R_L1;\n"
"    cvt.u64.u32 %ptr, %a0; add.u64 %ptr, %preach, %ptr; ld.global.u8 %cr, [%ptr];\n"
"    setp.eq.u32 %p5, %cr, 0; @%p5 st.global.u8 [%ptr], 1; @%p5 mov.u32 %l_chg, 1;\n"
"R_L1:\n"
"    add.u64 %ptr, %pa1, %off4; ld.global.u32 %a1, [%ptr];\n"
"    setp.ge.u32 %p4, %a1, %n; @%p4 bra R_L2;\n"
"    cvt.u64.u32 %ptr, %a1; add.u64 %ptr, %preach, %ptr; ld.global.u8 %cr, [%ptr];\n"
"    setp.eq.u32 %p5, %cr, 0; @%p5 st.global.u8 [%ptr], 1; @%p5 mov.u32 %l_chg, 1;\n"
"R_L2:\n"
"    add.u64 %ptr, %pa2, %off4; ld.global.u32 %a2, [%ptr];\n"
"    setp.ge.u32 %p4, %a2, %n; @%p4 bra RNEXT;\n"
"    cvt.u64.u32 %ptr, %a2; add.u64 %ptr, %preach, %ptr; ld.global.u8 %cr, [%ptr];\n"
"    setp.eq.u32 %p5, %cr, 0; @%p5 st.global.u8 [%ptr], 1; @%p5 mov.u32 %l_chg, 1;\n"
"    bra RNEXT;\n"
"\n"
"R_PROJ:\n"
"    /* Proj(8): a0 = typeName, a2 = struct */\n"
"    setp.eq.u32 %p2, %tag, 8;\n"
"    @!%p2 bra R_MDATA;\n"
"    add.u64 %ptr, %pa0, %off4; ld.global.u32 %a0, [%ptr];\n"
"    setp.ge.u32 %p4, %a0, %ncap; @%p4 bra R_P2;\n"
"    cvt.u64.u32 %ptr, %a0; add.u64 %ptr, %pnmark, %ptr; st.global.u8 [%ptr], 1;\n"
"R_P2:\n"
"    add.u64 %ptr, %pa2, %off4; ld.global.u32 %a2, [%ptr];\n"
"    setp.ge.u32 %p4, %a2, %n; @%p4 bra RNEXT;\n"
"    cvt.u64.u32 %ptr, %a2; add.u64 %ptr, %preach, %ptr; ld.global.u8 %cr, [%ptr];\n"
"    setp.eq.u32 %p5, %cr, 0; @%p5 st.global.u8 [%ptr], 1; @%p5 mov.u32 %l_chg, 1;\n"
"    bra RNEXT;\n"
"\n"
"R_MDATA:\n"
"    /* MData(11): child a0 */\n"
"    setp.eq.u32 %p2, %tag, 11;\n"
"    @!%p2 bra RNEXT;\n"
"    add.u64 %ptr, %pa0, %off4; ld.global.u32 %a0, [%ptr];\n"
"    setp.ge.u32 %p4, %a0, %n; @%p4 bra RNEXT;\n"
"    cvt.u64.u32 %ptr, %a0; add.u64 %ptr, %preach, %ptr; ld.global.u8 %cr, [%ptr];\n"
"    setp.eq.u32 %p5, %cr, 0; @%p5 st.global.u8 [%ptr], 1; @%p5 mov.u32 %l_chg, 1;\n"
"\n"
"RNEXT:\n"
"    add.u32 %i, %i, %nthreads;\n"
"    bra RLOOP;\n"
"\n"
"RDONE:\n"
"    setp.ne.u32 %p8, %l_chg, 0;\n"
"    @%p8 atom.global.add.u32 %tmp32, [%pchg], %l_chg;\n"
"    ret;\n"
"}\n";

typedef struct {
    uint64_t off;
    uint32_t kind;
    uint32_t weight;
} DeclRec;

static int cmp_decl_off(const void *a, const void *b) {
    uint64_t oa = ((const DeclRec *)a)->off, ob = ((const DeclRec *)b)->off;
    return (oa < ob) ? -1 : ((oa > ob) ? 1 : 0);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s FILE.ndjson [--verify] [--advice OUT.bin] [--reach-roots E1,E2,...] [--reach-out OUT.json]\n", argv[0]);
        return 1;
    }
    int verify = 0;
    const char *advice_path = NULL;
    const char *reach_roots_csv = NULL;
    const char *reach_out_path = NULL;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--verify") == 0) verify = 1;
        else if (strcmp(argv[i], "--advice") == 0 && i + 1 < argc) advice_path = argv[++i];
        else if (strcmp(argv[i], "--reach-roots") == 0 && i + 1 < argc) reach_roots_csv = argv[++i];
        else if (strcmp(argv[i], "--reach-out") == 0 && i + 1 < argc) reach_out_path = argv[++i];
    }

    void *lib = dlopen("libcuda.so.1", RTLD_NOW);
    if (!lib) { fprintf(stderr, "dlopen(libcuda.so.1) failed: %s\n", dlerror()); return 1; }

    #define LOAD(name) fn_##name p_##name = (fn_##name)dlsym(lib, #name); \
        if (!p_##name) { fprintf(stderr, "dlsym(%s) failed\n", #name); return 1; }
    LOAD(cuInit); LOAD(cuDeviceGet); LOAD(cuDeviceGetName);
    LOAD(cuCtxCreate_v2); LOAD(cuCtxDestroy_v2); LOAD(cuCtxSynchronize);
    LOAD(cuModuleLoadDataEx); LOAD(cuModuleUnload); LOAD(cuModuleGetFunction);
    LOAD(cuMemAlloc_v2); LOAD(cuMemFree_v2);
    LOAD(cuMemcpyHtoD_v2); LOAD(cuMemcpyDtoH_v2); LOAD(cuMemsetD8_v2); LOAD(cuMemsetD32_v2);
    LOAD(cuLaunchKernel); LOAD(cuGetErrorString);
    #undef LOAD

    CU_CHECK(p_cuInit(0));
    CUdevice dev;
    CU_CHECK(p_cuDeviceGet(&dev, 0));
    char dname[128] = {0};
    CU_CHECK(p_cuDeviceGetName(dname, sizeof(dname), dev));
    CUcontext ctx;
    CU_CHECK(p_cuCtxCreate_v2(&ctx, 0, dev));

    double t_jit0 = now_sec();
    CUmodule mod;
    char errlog[4096] = {0};
    int opts[2] = { 5, 6 };
    void *ovals[2] = { errlog, (void *)(uintptr_t)sizeof(errlog) };
    CUresult jr = p_cuModuleLoadDataEx(&mod, PTX_SRC, 2, opts, ovals);
    if (jr != 0) { fprintf(stderr, "PTX JIT error %d:\n%s\n", jr, errlog); return 1; }
    CUfunction fn_parse, fn_meta, fn_decls, fn_reach;
    CU_CHECK(p_cuModuleGetFunction(&fn_parse, mod, "ndjson_parse_ie"));
    CU_CHECK(p_cuModuleGetFunction(&fn_meta, mod, "expr_dag_meta_step"));
    CU_CHECK(p_cuModuleGetFunction(&fn_decls, mod, "ndjson_parse_decls"));
    CU_CHECK(p_cuModuleGetFunction(&fn_reach, mod, "expr_reach_step"));
    double t_jit = now_sec() - t_jit0;

    /* Read file into host RAM */
    double t_io0 = now_sec();
    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror(argv[1]); return 1; }
    fseek(f, 0, SEEK_END);
    size_t fsize = (size_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *hbuf = (uint8_t *)malloc(fsize);
    if (!hbuf || fread(hbuf, 1, fsize, f) != fsize) { fprintf(stderr, "read failed\n"); return 1; }
    fclose(f);
    double t_io = now_sec() - t_io0;

    /* Conservative SoA capacity: fsize / 20 + 65536 (every ie line >= 20 bytes) */
    uint32_t cap = (uint32_t)(fsize / 20 + 65536);

    CUdeviceptr d_buf = 0, d_tag = 0, d_a0 = 0, d_a1 = 0, d_a2 = 0, d_bv = 0, d_sz = 0, d_stats = 0, d_chg = 0;
    CU_CHECK(p_cuMemAlloc_v2(&d_buf, fsize));
    CU_CHECK(p_cuMemAlloc_v2(&d_tag, cap));
    CU_CHECK(p_cuMemAlloc_v2(&d_a0, (size_t)cap * 4));
    CU_CHECK(p_cuMemAlloc_v2(&d_a1, (size_t)cap * 4));
    CU_CHECK(p_cuMemAlloc_v2(&d_a2, (size_t)cap * 4));
    CU_CHECK(p_cuMemAlloc_v2(&d_bv, (size_t)cap * 4));
    CU_CHECK(p_cuMemAlloc_v2(&d_sz, (size_t)cap * 4));
    CU_CHECK(p_cuMemAlloc_v2(&d_stats, 3 * sizeof(uint32_t)));
    CU_CHECK(p_cuMemAlloc_v2(&d_chg, sizeof(uint32_t)));
    CU_CHECK(p_cuMemsetD8_v2(d_tag, 0, cap));
    CU_CHECK(p_cuMemsetD32_v2(d_stats, 0, 3));

    double t_h2d0 = now_sec();
    CU_CHECK(p_cuMemcpyHtoD_v2(d_buf, hbuf, fsize));
    CU_CHECK(p_cuCtxSynchronize());
    double t_h2d = now_sec() - t_h2d0;

    /* Kernel 1: Lock-free parallel NDJSON -> SoA Expr parse */
    uint64_t len64 = (uint64_t)fsize;
    void *p1[8] = { &d_buf, &len64, &cap, &d_tag, &d_a0, &d_a1, &d_a2, &d_stats };
    double t_p0 = now_sec();
    CU_CHECK(p_cuLaunchKernel(fn_parse, 256, 1, 1, 256, 1, 1, 0, NULL, p1, NULL));
    CU_CHECK(p_cuCtxSynchronize());
    double t_parse = now_sec() - t_p0;

    uint32_t stats[3] = {0};
    CU_CHECK(p_cuMemcpyDtoH_v2(stats, d_stats, sizeof(stats)));
    uint32_t n_ie = stats[0], max_ie = stats[1], ovf = stats[2];
    uint32_t n_nodes = (n_ie > 0) ? (max_ie + 1) : 0;

    /* Kernel 2: Wavefront bottom-up bvar_range + subtree_size in VRAM */
    CU_CHECK(p_cuMemsetD32_v2(d_bv, 0xFFFFFFFFU, n_nodes));
    CU_CHECK(p_cuMemsetD32_v2(d_sz, 0, n_nodes));
    void *p2[8] = { &n_nodes, &d_tag, &d_a0, &d_a1, &d_a2, &d_bv, &d_sz, &d_chg };
    double t_m0 = now_sec();
    int passes = 0;
    for (;;) {
        CU_CHECK(p_cuMemsetD32_v2(d_chg, 0, 1));
        CU_CHECK(p_cuLaunchKernel(fn_meta, 256, 1, 1, 256, 1, 1, 0, NULL, p2, NULL));
        uint32_t chg = 0;
        CU_CHECK(p_cuMemcpyDtoH_v2(&chg, d_chg, sizeof(chg)));
        passes++;
        if (chg == 0 || passes > 65536) break;
    }
    double t_meta = now_sec() - t_m0;

    /* Kernel 3: Parallel declaration scan + VRAM weight lookup */
    uint32_t dcap = (uint32_t)(fsize / 64 + 65536);
    CUdeviceptr d_doff = 0, d_dkind = 0, d_dw = 0, d_nd = 0;
    CU_CHECK(p_cuMemAlloc_v2(&d_doff, (size_t)dcap * 8));
    CU_CHECK(p_cuMemAlloc_v2(&d_dkind, (size_t)dcap * 4));
    CU_CHECK(p_cuMemAlloc_v2(&d_dw, (size_t)dcap * 4));
    CU_CHECK(p_cuMemAlloc_v2(&d_nd, sizeof(uint32_t)));
    CU_CHECK(p_cuMemsetD32_v2(d_nd, 0, 1));
    void *p3[9] = { &d_buf, &len64, &n_nodes, &d_sz, &dcap, &d_doff, &d_dkind, &d_dw, &d_nd };
    double t_d0 = now_sec();
    CU_CHECK(p_cuLaunchKernel(fn_decls, 256, 1, 1, 256, 1, 1, 0, NULL, p3, NULL));
    uint32_t ndecls = 0;
    CU_CHECK(p_cuMemcpyDtoH_v2(&ndecls, d_nd, sizeof(ndecls)));
    if (ndecls > dcap) ndecls = dcap;
    DeclRec *drecs = ndecls ? (DeclRec *)malloc((size_t)ndecls * sizeof(DeclRec)) : NULL;
    uint64_t *hdoff = ndecls ? (uint64_t *)malloc((size_t)ndecls * 8) : NULL;
    uint32_t *hdkind = ndecls ? (uint32_t *)malloc((size_t)ndecls * 4) : NULL;
    uint32_t *hdw = ndecls ? (uint32_t *)malloc((size_t)ndecls * 4) : NULL;
    if (ndecls > 0) {
        CU_CHECK(p_cuMemcpyDtoH_v2(hdoff, d_doff, (size_t)ndecls * 8));
        CU_CHECK(p_cuMemcpyDtoH_v2(hdkind, d_dkind, (size_t)ndecls * 4));
        CU_CHECK(p_cuMemcpyDtoH_v2(hdw, d_dw, (size_t)ndecls * 4));
        for (uint32_t i = 0; i < ndecls; i++) drecs[i] = (DeclRec){ hdoff[i], hdkind[i], hdw[i] };
        qsort(drecs, ndecls, sizeof(DeclRec), cmp_decl_off);
    }
    double t_decls = now_sec() - t_d0;

    uint32_t n_heavy = 0, max_w = 0;
    for (uint32_t i = 0; i < ndecls; i++) {
        if (drecs[i].weight >= 4096) n_heavy++;
        if (drecs[i].weight > max_w) max_w = drecs[i].weight;
    }

    double mb = (double)fsize / (1024.0 * 1024.0);
    printf("GPU: %s (PTX JIT %.2f ms)\n", dname, t_jit * 1000.0);
    printf("File: %s (%.1f MB)\n", argv[1], mb);
    printf("  host I/O:     %6.2f ms (%.1f GB/s)\n", t_io * 1000.0, (mb / 1024.0) / t_io);
    printf("  PCIe H2D:     %6.2f ms (%.1f GB/s)\n", t_h2d * 1000.0, (mb / 1024.0) / t_h2d);
    printf("  GPU parse ie: %6.2f ms (%.1f GB/s) -> %u exprs (max_id=%u, ovf=%u)\n",
           t_parse * 1000.0, (mb / 1024.0) / t_parse, n_ie, max_ie, ovf);
    printf("  GPU DAG meta: %6.2f ms (%d wavefront passes -> %.1fM nodes/s)\n",
           t_meta * 1000.0, passes, (double)n_ie / (t_meta * 1e6));
    printf("  GPU decls:    %6.2f ms -> %u decls (%u heavy >= 4096, max_weight=%u)\n",
           t_decls * 1000.0, ndecls, n_heavy, max_w);

    if (advice_path) {
        FILE *af = fopen(advice_path, "wb");
        if (!af) { perror(advice_path); return 1; }
        uint32_t hdr[2] = { 0x4C344C41U, ndecls };
        fwrite(hdr, sizeof(uint32_t), 2, af);
        for (uint32_t i = 0; i < ndecls; i++) fwrite(&drecs[i].weight, sizeof(uint32_t), 1, af);
        fclose(af);
        printf("  wrote advice: %s (%u bytes)\n", advice_path, (unsigned)(8 + 4 * ndecls));
    }
    free(drecs); free(hdoff); free(hdkind); free(hdw);
    p_cuMemFree_v2(d_doff); p_cuMemFree_v2(d_dkind); p_cuMemFree_v2(d_dw); p_cuMemFree_v2(d_nd);

    if ((reach_roots_csv || verify) && n_nodes > 0) {
        uint32_t ncap = (uint32_t)(fsize / 24 + 65536);
        CUdeviceptr d_reach = 0, d_nmark = 0, d_lits = 0;
        CU_CHECK(p_cuMemAlloc_v2(&d_reach, n_nodes));
        CU_CHECK(p_cuMemAlloc_v2(&d_nmark, ncap));
        CU_CHECK(p_cuMemAlloc_v2(&d_lits, 2 * sizeof(uint32_t)));
        CU_CHECK(p_cuMemsetD8_v2(d_reach, 0, n_nodes));
        CU_CHECK(p_cuMemsetD8_v2(d_nmark, 0, ncap));
        CU_CHECK(p_cuMemsetD32_v2(d_lits, 0, 2));

        uint8_t *hseed = (uint8_t *)calloc(n_nodes, 1);
        uint32_t n_seeds = 0;
        if (reach_roots_csv) {
            char *cp = strdup(reach_roots_csv);
            for (char *tok = strtok(cp, ","); tok; tok = strtok(NULL, ",")) {
                uint32_t r = (uint32_t)strtoul(tok, NULL, 10);
                if (r < n_nodes && !hseed[r]) { hseed[r] = 1; n_seeds++; }
            }
            free(cp);
        } else {
            /* Default --verify seed: top root node max_ie */
            hseed[max_ie] = 1;
            n_seeds = 1;
        }
        CU_CHECK(p_cuMemcpyHtoD_v2(d_reach, hseed, n_nodes));
        void *pr[10] = { &n_nodes, &d_tag, &d_a0, &d_a1, &d_a2, &d_reach, &ncap, &d_nmark, &d_lits, &d_chg };
        double t_r0 = now_sec();
        int rpasses = 0;
        for (;;) {
            CU_CHECK(p_cuMemsetD32_v2(d_chg, 0, 1));
            CU_CHECK(p_cuLaunchKernel(fn_reach, 256, 1, 1, 256, 1, 1, 0, NULL, pr, NULL));
            uint32_t chg = 0;
            CU_CHECK(p_cuMemcpyDtoH_v2(&chg, d_chg, sizeof(chg)));
            rpasses++;
            if (chg == 0 || rpasses > 65536) break;
        }
        double t_reach = now_sec() - t_r0;
        uint8_t *hreach = (uint8_t *)malloc(n_nodes);
        uint8_t *hnmark = (uint8_t *)malloc(ncap);
        uint32_t hlits[2] = {0, 0};
        CU_CHECK(p_cuMemcpyDtoH_v2(hreach, d_reach, n_nodes));
        CU_CHECK(p_cuMemcpyDtoH_v2(hnmark, d_nmark, ncap));
        CU_CHECK(p_cuMemcpyDtoH_v2(hlits, d_lits, sizeof(hlits)));

        uint32_t reached_ie = 0, reached_names = 0;
        for (uint32_t i = 0; i < n_nodes; i++) if (hreach[i]) reached_ie++;
        for (uint32_t i = 0; i < ncap; i++) if (hnmark[i]) reached_names++;
        printf("  GPU reach:    %6.2f ms (%d wavefronts, %u seeds -> %u exprs, %u consts, nat=%u, str=%u)\n",
               t_reach * 1000.0, rpasses, n_seeds, reached_ie, reached_names, hlits[0], hlits[1]);

        if (reach_out_path) {
            FILE *rf = fopen(reach_out_path, "w");
            if (!rf) { perror(reach_out_path); return 1; }
            fprintf(rf, "{\"reached_exprs\":%u,\"has_natlit\":%s,\"has_strlit\":%s,\"name_ids\":[",
                    reached_ie, hlits[0] ? "true" : "false", hlits[1] ? "true" : "false");
            int first = 1;
            for (uint32_t i = 0; i < ncap; i++) {
                if (hnmark[i]) {
                    fprintf(rf, "%s%u", first ? "" : ",", i);
                    first = 0;
                }
            }
            fprintf(rf, "]}\n");
            fclose(rf);
        }

        if (verify) {
            /* Bit-exact CPU DFS cross-check of Kernel 4 reachability + constant extraction */
            uint8_t *htag2 = (uint8_t *)malloc(n_nodes);
            uint32_t *ha0_2 = (uint32_t *)malloc((size_t)n_nodes * 4);
            uint32_t *ha1_2 = (uint32_t *)malloc((size_t)n_nodes * 4);
            uint32_t *ha2_2 = (uint32_t *)malloc((size_t)n_nodes * 4);
            CU_CHECK(p_cuMemcpyDtoH_v2(htag2, d_tag, n_nodes));
            CU_CHECK(p_cuMemcpyDtoH_v2(ha0_2, d_a0, (size_t)n_nodes * 4));
            CU_CHECK(p_cuMemcpyDtoH_v2(ha1_2, d_a1, (size_t)n_nodes * 4));
            CU_CHECK(p_cuMemcpyDtoH_v2(ha2_2, d_a2, (size_t)n_nodes * 4));
            uint8_t *creach = (uint8_t *)calloc(n_nodes, 1);
            uint8_t *cnmark = (uint8_t *)calloc(ncap, 1);
            uint32_t *cstk = (uint32_t *)malloc((size_t)n_nodes * sizeof(uint32_t));
            size_t csp = 0;
            for (uint32_t i = 0; i < n_nodes; i++) {
                if (hseed[i]) { creach[i] = 1; cstk[csp++] = i; }
            }
            while (csp > 0) {
                uint32_t u = cstk[--csp];
                uint8_t t = htag2[u];
                if (t == TAG_CONST) {
                    if (ha0_2[u] < ncap) cnmark[ha0_2[u]] = 1;
                } else if (t == TAG_APP || t == TAG_LAM || t == TAG_PI) {
                    uint32_t c0 = ha0_2[u], c1 = ha1_2[u];
                    if (c0 < n_nodes && !creach[c0]) { creach[c0] = 1; cstk[csp++] = c0; }
                    if (c1 < n_nodes && !creach[c1]) { creach[c1] = 1; cstk[csp++] = c1; }
                } else if (t == TAG_LET) {
                    uint32_t c0 = ha0_2[u], c1 = ha1_2[u], c2 = ha2_2[u];
                    if (c0 < n_nodes && !creach[c0]) { creach[c0] = 1; cstk[csp++] = c0; }
                    if (c1 < n_nodes && !creach[c1]) { creach[c1] = 1; cstk[csp++] = c1; }
                    if (c2 < n_nodes && !creach[c2]) { creach[c2] = 1; cstk[csp++] = c2; }
                } else if (t == TAG_PROJ) {
                    if (ha0_2[u] < ncap) cnmark[ha0_2[u]] = 1;
                    uint32_t c2 = ha2_2[u];
                    if (c2 < n_nodes && !creach[c2]) { creach[c2] = 1; cstk[csp++] = c2; }
                } else if (t == TAG_MDATA) {
                    uint32_t c0 = ha0_2[u];
                    if (c0 < n_nodes && !creach[c0]) { creach[c0] = 1; cstk[csp++] = c0; }
                }
            }
            uint32_t rmism = 0, nmism = 0;
            for (uint32_t i = 0; i < n_nodes; i++) if ((hreach[i] != 0) != (creach[i] != 0)) rmism++;
            for (uint32_t i = 0; i < ncap; i++) if ((hnmark[i] != 0) != (cnmark[i] != 0)) nmism++;
            printf("  Reach verify: expr_mismatches=%u  const_mismatches=%u\n", rmism, nmism);
            if (rmism != 0 || nmism != 0) return 2;
            free(cstk); free(cnmark); free(creach);
            free(htag2); free(ha0_2); free(ha1_2); free(ha2_2);
        }

        free(hnmark); free(hreach); free(hseed);
        p_cuMemFree_v2(d_lits); p_cuMemFree_v2(d_nmark); p_cuMemFree_v2(d_reach);
    }

    if (verify && n_nodes > 0) {
        uint8_t *htag = (uint8_t *)malloc(n_nodes);
        uint32_t *ha0 = (uint32_t *)malloc((size_t)n_nodes * 4);
        uint32_t *ha1 = (uint32_t *)malloc((size_t)n_nodes * 4);
        uint32_t *ha2 = (uint32_t *)malloc((size_t)n_nodes * 4);
        uint32_t *hbv = (uint32_t *)malloc((size_t)n_nodes * 4);
        uint32_t *hsz = (uint32_t *)malloc((size_t)n_nodes * 4);
        CU_CHECK(p_cuMemcpyDtoH_v2(htag, d_tag, n_nodes));
        CU_CHECK(p_cuMemcpyDtoH_v2(ha0, d_a0, (size_t)n_nodes * 4));
        CU_CHECK(p_cuMemcpyDtoH_v2(ha1, d_a1, (size_t)n_nodes * 4));
        CU_CHECK(p_cuMemcpyDtoH_v2(ha2, d_a2, (size_t)n_nodes * 4));
        CU_CHECK(p_cuMemcpyDtoH_v2(hbv, d_bv, (size_t)n_nodes * 4));
        CU_CHECK(p_cuMemcpyDtoH_v2(hsz, d_sz, (size_t)n_nodes * 4));
        uint32_t unresolved = 0, closed = 0, max_sz = 0, bad_bv = 0;
        for (uint32_t i = 0; i < n_nodes; i++) {
            if (htag[i] == TAG_NONE) continue;
            if (hbv[i] == 0xFFFFFFFFU) { unresolved++; continue; }
            if (hbv[i] == 0) closed++;
            if (hsz[i] > max_sz) max_sz = hsz[i];
            /* CPU cross-check of bvar_range recurrence */
            uint32_t exp = 0;
            if (htag[i] == TAG_BVAR) exp = ha0[i] + 1;
            else if (htag[i] == TAG_APP) exp = hbv[ha0[i]] > hbv[ha1[i]] ? hbv[ha0[i]] : hbv[ha1[i]];
            else if (htag[i] == TAG_LAM || htag[i] == TAG_PI) {
                uint32_t b1 = hbv[ha1[i]] > 0 ? hbv[ha1[i]] - 1 : 0;
                exp = hbv[ha0[i]] > b1 ? hbv[ha0[i]] : b1;
            } else if (htag[i] == TAG_LET) {
                uint32_t b2 = hbv[ha2[i]] > 0 ? hbv[ha2[i]] - 1 : 0;
                exp = hbv[ha0[i]] > hbv[ha1[i]] ? hbv[ha0[i]] : hbv[ha1[i]];
                if (b2 > exp) exp = b2;
            } else if (htag[i] == TAG_PROJ) exp = hbv[ha2[i]];
            else if (htag[i] == TAG_MDATA) exp = hbv[ha0[i]];
            if (hbv[i] != exp) bad_bv++;
        }
        printf("  CPU verify:   unresolved=%u  closed=%u/%u  max_subtree_sz=%u  bvar_mismatches=%u\n",
               unresolved, closed, n_ie, max_sz, bad_bv);
        free(htag); free(ha0); free(ha1); free(ha2); free(hbv); free(hsz);
    }

    p_cuMemFree_v2(d_buf); p_cuMemFree_v2(d_tag);
    p_cuMemFree_v2(d_a0); p_cuMemFree_v2(d_a1); p_cuMemFree_v2(d_a2);
    p_cuMemFree_v2(d_bv); p_cuMemFree_v2(d_sz);
    p_cuMemFree_v2(d_stats); p_cuMemFree_v2(d_chg);
    p_cuModuleUnload(mod);
    p_cuCtxDestroy_v2(ctx);
    free(hbuf);
    dlclose(lib);
    return 0;
}
