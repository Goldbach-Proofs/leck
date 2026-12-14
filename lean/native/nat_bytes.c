// The optional fast path is confined to the Lean worker. The Rust kernel
// receives the same little-endian 64-bit words with either encoder.
#include <lean/lean.h>

#ifdef LECK_GMP_EXPORT
#ifndef LEAN_USE_GMP
#define LEAN_USE_GMP
#endif
// The bundled Windows toolchain links libgmp.a. MinGW headers otherwise
// default to DLL import stubs even when no GMP DLL is installed.
#if defined(_WIN32) && !defined(GMP_STATICLIB)
#define GMP_STATICLIB
#endif
#include <lean/lean_gmp.h>
#endif

// The input is borrowed. An empty result requests the portable Lean path.
LEAN_EXPORT lean_obj_res leck_nat_limbs(b_lean_obj_arg n) {
#ifdef LECK_GMP_EXPORT
    if (!lean_is_scalar(n) && lean_is_mpz(n)) {
        mpz_t value;
        mpz_init(value);
        lean_extract_mpz_value(n, value);

        // Compute the size from the value itself before letting GMP write.
        // The wire format allows at most 128 MiB per literal.
        const size_t bits = mpz_sizeinbase(value, 2);
        if (mpz_sgn(value) > 0 && bits <= ((size_t)1 << 30)) {
            const size_t words = (bits + 63) / 64;
            lean_obj_res out = lean_alloc_sarray(1, words * 8, words * 8);
            size_t count = 0;
            mpz_export(lean_sarray_cptr(out), &count, -1, 8, -1, 0, value);
            mpz_clear(value);
            if (count == words) return out;
            lean_dec(out);
        } else {
            mpz_clear(value);
        }
    }
#else
    (void)n;
#endif
    return lean_alloc_sarray(1, 0, 0);
}
