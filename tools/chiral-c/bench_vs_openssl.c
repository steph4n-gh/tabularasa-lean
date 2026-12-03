#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#else
#define _POSIX_C_SOURCE 200809L
#endif

#include "chiral.h"
#include "sha3.h"

#include <inttypes.h>
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/opensslv.h>
#include <openssl/params.h>
#include <openssl/provider.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void die_ossl(const char *msg, const char *alg) {
    fprintf(stderr, "OpenSSL error (%s): %s\n", alg ? alg : "global", msg);
    exit(1);
}

static uint64_t now_ns(void) {
    struct timespec ts;
#if defined(CLOCK_MONOTONIC_RAW)
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
#else
    clock_gettime(CLOCK_MONOTONIC, &ts);
#endif
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t ua = *(const uint64_t *)a;
    uint64_t ub = *(const uint64_t *)b;
    return (ua > ub) - (ua < ub);
}

static void bench_openssl_kem(const char *alg,
                              OSSL_LIB_CTX *nopct_ctx,
                              int warmup,
                              int iters,
                              volatile uint64_t *sink) {
    uint64_t *t_kg          = malloc((size_t)iters * sizeof(uint64_t));
    uint64_t *t_enc_cached  = malloc((size_t)iters * sizeof(uint64_t));
    uint64_t *t_dec_cached  = malloc((size_t)iters * sizeof(uint64_t));
    uint64_t *t_enc_raw     = malloc((size_t)iters * sizeof(uint64_t));
    uint64_t *t_dec_nopct   = malloc((size_t)iters * sizeof(uint64_t));
    uint64_t *t_dec_pct     = malloc((size_t)iters * sizeof(uint64_t));
    if (!t_kg || !t_enc_cached || !t_dec_cached || !t_enc_raw || !t_dec_nopct || !t_dec_pct) {
        die_ossl("malloc failed", alg);
    }

    uint8_t ct[2048], ss_enc[64], ss_dec[64], pk_buf[2048], sk_buf[4096];
    size_t pk_len = 0, sk_len = 0, ct_len = 0, ss_len = 0, ss_dec_len = 0;
    uint64_t chk = 0;

    for (int i = -warmup; i < iters; i++) {
        uint64_t t0 = now_ns();
        EVP_PKEY *pkey = EVP_PKEY_Q_keygen(nopct_ctx, NULL, alg);
        uint64_t t1 = now_ns();
        if (!pkey) die_ossl("EVP_PKEY_Q_keygen", alg);

        pk_len = sizeof(pk_buf);
        sk_len = sizeof(sk_buf);
        if (EVP_PKEY_get_octet_string_param(pkey, OSSL_PKEY_PARAM_PUB_KEY,
                                            pk_buf, sizeof(pk_buf), &pk_len) <= 0) {
            die_ossl("get pub", alg);
        }
        if (EVP_PKEY_get_octet_string_param(pkey, OSSL_PKEY_PARAM_PRIV_KEY,
                                            sk_buf, sizeof(sk_buf), &sk_len) <= 0) {
            die_ossl("get priv", alg);
        }

        /* 1. Cached EVP_PKEY handle Encaps/Decaps */
        EVP_PKEY_CTX *ectx = EVP_PKEY_CTX_new_from_pkey(nopct_ctx, pkey, NULL);
        if (!ectx || EVP_PKEY_encapsulate_init(ectx, NULL) <= 0) die_ossl("cached enc init", alg);
        ct_len = sizeof(ct);
        ss_len = sizeof(ss_enc);
        uint64_t t2 = now_ns();
        if (EVP_PKEY_encapsulate(ectx, ct, &ct_len, ss_enc, &ss_len) <= 0) die_ossl("cached enc", alg);
        uint64_t t3 = now_ns();
        EVP_PKEY_CTX_free(ectx);

        EVP_PKEY_CTX *dctx = EVP_PKEY_CTX_new_from_pkey(nopct_ctx, pkey, NULL);
        if (!dctx || EVP_PKEY_decapsulate_init(dctx, NULL) <= 0) die_ossl("cached dec init", alg);
        ss_dec_len = sizeof(ss_dec);
        uint64_t t4 = now_ns();
        if (EVP_PKEY_decapsulate(dctx, ss_dec, &ss_dec_len, ct, ct_len) <= 0) die_ossl("cached dec", alg);
        uint64_t t5 = now_ns();
        EVP_PKEY_CTX_free(dctx);
        if (ss_dec_len != ss_len || memcmp(ss_enc, ss_dec, ss_len) != 0) die_ossl("cached ss mismatch", alg);

        /* 2. Raw wire-bytes pk import + Encaps (no-PCT ctx) */
        uint64_t t6 = now_ns();
        EVP_PKEY *rpk = EVP_PKEY_new_raw_public_key_ex(nopct_ctx, alg, NULL, pk_buf, pk_len);
        if (!rpk) die_ossl("raw pk import", alg);
        EVP_PKEY_CTX *ectx2 = EVP_PKEY_CTX_new_from_pkey(nopct_ctx, rpk, NULL);
        if (!ectx2 || EVP_PKEY_encapsulate_init(ectx2, NULL) <= 0) die_ossl("raw enc init", alg);
        ct_len = sizeof(ct);
        ss_len = sizeof(ss_enc);
        if (EVP_PKEY_encapsulate(ectx2, ct, &ct_len, ss_enc, &ss_len) <= 0) die_ossl("raw enc", alg);
        uint64_t t7 = now_ns();
        EVP_PKEY_CTX_free(ectx2);
        EVP_PKEY_free(rpk);

        /* 3. Raw wire-bytes dk import + Decaps with ml-kem.import_pct_type=none */
        uint64_t t8 = now_ns();
        EVP_PKEY *rsk_np = EVP_PKEY_new_raw_private_key_ex(nopct_ctx, alg, NULL, sk_buf, sk_len);
        if (!rsk_np) die_ossl("raw sk no-PCT import", alg);
        EVP_PKEY_CTX *dctx_np = EVP_PKEY_CTX_new_from_pkey(nopct_ctx, rsk_np, NULL);
        if (!dctx_np || EVP_PKEY_decapsulate_init(dctx_np, NULL) <= 0) die_ossl("raw no-PCT dec init", alg);
        ss_dec_len = sizeof(ss_dec);
        if (EVP_PKEY_decapsulate(dctx_np, ss_dec, &ss_dec_len, ct, ct_len) <= 0) die_ossl("raw no-PCT dec", alg);
        uint64_t t9 = now_ns();
        EVP_PKEY_CTX_free(dctx_np);
        EVP_PKEY_free(rsk_np);
        if (ss_dec_len != ss_len || memcmp(ss_enc, ss_dec, ss_len) != 0) die_ossl("raw no-PCT mismatch", alg);

        /* 4. Raw wire-bytes dk import + Decaps with OpenSSL default provider (includes PCT) */
        uint64_t t10 = now_ns();
        EVP_PKEY *rsk_pct = EVP_PKEY_new_raw_private_key_ex(NULL, alg, NULL, sk_buf, sk_len);
        if (!rsk_pct) die_ossl("raw sk PCT import", alg);
        EVP_PKEY_CTX *dctx_pct = EVP_PKEY_CTX_new_from_pkey(NULL, rsk_pct, NULL);
        if (!dctx_pct || EVP_PKEY_decapsulate_init(dctx_pct, NULL) <= 0) die_ossl("raw PCT dec init", alg);
        ss_dec_len = sizeof(ss_dec);
        if (EVP_PKEY_decapsulate(dctx_pct, ss_dec, &ss_dec_len, ct, ct_len) <= 0) die_ossl("raw PCT dec", alg);
        uint64_t t11 = now_ns();
        EVP_PKEY_CTX_free(dctx_pct);
        EVP_PKEY_free(rsk_pct);
        EVP_PKEY_free(pkey);
        if (ss_dec_len != ss_len || memcmp(ss_enc, ss_dec, ss_len) != 0) die_ossl("raw PCT mismatch", alg);

        chk ^= ((uint64_t)ct[0] << 8) ^ (uint64_t)ss_dec[0];
        if (i >= 0) {
            t_kg[i]         = t1 - t0;
            t_enc_cached[i] = t3 - t2;
            t_dec_cached[i] = t5 - t4;
            t_enc_raw[i]    = t7 - t6;
            t_dec_nopct[i]  = t9 - t8;
            t_dec_pct[i]    = t11 - t10;
        }
    }
    *sink ^= chk;

    qsort(t_kg,         (size_t)iters, sizeof(uint64_t), cmp_u64);
    qsort(t_enc_cached, (size_t)iters, sizeof(uint64_t), cmp_u64);
    qsort(t_dec_cached, (size_t)iters, sizeof(uint64_t), cmp_u64);
    qsort(t_enc_raw,    (size_t)iters, sizeof(uint64_t), cmp_u64);
    qsort(t_dec_nopct,  (size_t)iters, sizeof(uint64_t), cmp_u64);
    qsort(t_dec_pct,    (size_t)iters, sizeof(uint64_t), cmp_u64);

    double med_kg      = (double)t_kg[iters / 2] / 1000.0;
    double med_enc_c   = (double)t_enc_cached[iters / 2] / 1000.0;
    double med_dec_c   = (double)t_dec_cached[iters / 2] / 1000.0;
    double med_enc_r   = (double)t_enc_raw[iters / 2] / 1000.0;
    double med_dec_np  = (double)t_dec_nopct[iters / 2] / 1000.0;
    double med_dec_pct = (double)t_dec_pct[iters / 2] / 1000.0;

    char l1[40], l2[40], l3[40], l4[40];
    snprintf(l1, sizeof(l1), "%s (cached)", alg);
    snprintf(l2, sizeof(l2), "%s (TLS-like)", alg);
    snprintf(l3, sizeof(l3), "%s (raw no-PCT)", alg);
    snprintf(l4, sizeof(l4), "%s (raw w/PCT)", alg);

    printf("%-26s | %5zu | %5zu | %8.2f us | %8.2f us | %8.2f us | %8.2f us | %9.0f\n",
           l1, pk_len, ct_len, med_kg, med_enc_c, med_dec_c, med_enc_c + med_dec_c,
           1e6 / (med_enc_c + med_dec_c));
    printf("%-26s | %5zu | %5zu | %8.2f us | %8.2f us | %8.2f us | %8.2f us | %9.0f\n",
           l2, pk_len, ct_len, med_kg, med_enc_r, med_dec_c, med_enc_r + med_dec_c,
           1e6 / (med_enc_r + med_dec_c));
    printf("%-26s | %5zu | %5zu | %8.2f us | %8.2f us | %8.2f us | %8.2f us | %9.0f\n",
           l3, pk_len, ct_len, med_kg, med_enc_r, med_dec_np, med_enc_r + med_dec_np,
           1e6 / (med_enc_r + med_dec_np));
    printf("%-26s | %5zu | %5zu | %8.2f us | %8.2f us | %8.2f us | %8.2f us | %9.0f\n",
           l4, pk_len, ct_len, med_kg, med_enc_r, med_dec_pct, med_enc_r + med_dec_pct,
           1e6 / (med_enc_r + med_dec_pct));

    free(t_kg);
    free(t_enc_cached);
    free(t_dec_cached);
    free(t_enc_raw);
    free(t_dec_nopct);
    free(t_dec_pct);
}

static void bench_chiral_kem(chiral_param_id id, int warmup, int iters, volatile uint64_t *sink) {
    const chiral_params *p = chiral_get_params(id);
    uint64_t *t_kg  = malloc((size_t)iters * sizeof(uint64_t));
    uint64_t *t_enc = malloc((size_t)iters * sizeof(uint64_t));
    uint64_t *t_dec = malloc((size_t)iters * sizeof(uint64_t));
    if (!t_kg || !t_enc || !t_dec) exit(1);

    uint8_t pk[4096], sk[4096], ct[4096], ss_enc[32], ss_dec[32];
    uint64_t chk = 0;

    for (int i = -warmup; i < iters; i++) {
        uint64_t t0 = now_ns();
        if (chiral_keygen(p, pk, sk) != 0) exit(1);
        uint64_t t1 = now_ns();
        if (chiral_encaps(p, ct, ss_enc, pk) != 0) exit(1);
        uint64_t t2 = now_ns();
        chiral_decaps(p, ss_dec, ct, sk);
        uint64_t t3 = now_ns();

        if (memcmp(ss_enc, ss_dec, 32) != 0) {
            fprintf(stderr, "Chiral ss mismatch for %s\n", p->name);
            exit(1);
        }
        chk ^= ((uint64_t)ct[0] << 8) ^ (uint64_t)ss_dec[0];
        if (i >= 0) {
            t_kg[i]  = t1 - t0;
            t_enc[i] = t2 - t1;
            t_dec[i] = t3 - t2;
        }
    }
    *sink ^= chk;

    qsort(t_kg,  (size_t)iters, sizeof(uint64_t), cmp_u64);
    qsort(t_enc, (size_t)iters, sizeof(uint64_t), cmp_u64);
    qsort(t_dec, (size_t)iters, sizeof(uint64_t), cmp_u64);

    double med_kg  = (double)t_kg[iters / 2] / 1000.0;
    double med_enc = (double)t_enc[iters / 2] / 1000.0;
    double med_dec = (double)t_dec[iters / 2] / 1000.0;
    double med_ed  = med_enc + med_dec;

    printf("%-26s | %5zu | %5zu | %8.2f us | %8.2f us | %8.2f us | %8.2f us | %9.0f\n",
           p->name, p->pk_bytes, p->ct_bytes, med_kg, med_enc, med_dec, med_ed, 1e6 / med_ed);

    free(t_kg);
    free(t_enc);
    free(t_dec);
}

static void bench_chiral_micro(volatile uint64_t *sink) {
    const chiral_params *p = chiral_get_params(CHIRAL_753);
    int16_t a[CHIRAL_N];
    int8_t b[CHIRAL_N];
    uint16_t out[CHIRAL_N];
    uint8_t in[35] = {0}, buf[168 * 5];
    for (size_t i = 0; i < CHIRAL_N; i++) {
        a[i] = (int16_t)((int)(i * 37 % p->q) - (p->q / 2));
        b[i] = (int8_t)((int)(i % 5) - 2);
    }
    const int N_ITERS = 10000;
    uint64_t t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++) {
        a[0] = (int16_t)((a[0] + 1) & 1023);
        chiral_ring_mul(p, out, a, b);
    }
    uint64_t t1 = now_ns();
    uint64_t t2 = now_ns();
    for (int i = 0; i < N_ITERS; i++) {
        in[0] = (uint8_t)i;
        shake128(buf, sizeof(buf), in, sizeof(in));
    }
    uint64_t t3 = now_ns();
    *sink ^= out[0] ^ buf[0];
    printf("\n=== Chiral Micro-Profile (Limiter Breakdown, %d iters) ===\n", N_ITERS);
    printf("  1x full ring_mul (2x fwd NTT + MAC + inv NTT + fold): %.2f us\n",
           (double)(t1 - t0) / ((double)N_ITERS * 1000.0));
    printf("  1x SHAKE128 matrix poly squeeze (5 blocks = 840 B):   %.2f us\n",
           (double)(t3 - t2) / ((double)N_ITERS * 1000.0));
}

int main(void) {
    const int WARMUP = 200;
    const int ITERS = 2000;
    volatile uint64_t sink = 0;

    OSSL_LIB_CTX *nopct_ctx = OSSL_LIB_CTX_new();
    if (!nopct_ctx) die_ossl("OSSL_LIB_CTX_new", NULL);
    OSSL_PARAM prov_params[] = {
        OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_ML_KEM_IMPORT_PCT_TYPE, "none", 0),
        OSSL_PARAM_END
    };
    OSSL_PROVIDER *nopct_prov = OSSL_PROVIDER_load_ex(nopct_ctx, "default", prov_params);
    if (!nopct_prov) die_ossl("OSSL_PROVIDER_load_ex(no-PCT)", NULL);

    printf("=== Head-to-Head Native Benchmark on Same Core (warmup=%d, iters=%d) ===\n",
           WARMUP, ITERS);
    printf("OpenSSL library: %s\n", OpenSSL_version(OPENSSL_VERSION));
    printf("Notes:\n");
    printf("  - Both Chiral and OpenSSL time OS CSPRNG inside KeyGen and Encaps.\n");
    printf("  - Chiral is portable C99 (zero hand-written SIMD/assembly; check build flags for auto-vec).\n");
    printf("  - OpenSSL modes: cached EVP_PKEY, TLS-like (raw-pk Enc + cached-dk Dec),\n");
    printf("    raw no-PCT (import_pct_type=none), and raw w/PCT (default pairwise consistency test).\n\n");

    printf("%-26s | %5s | %5s | %11s | %11s | %11s | %11s | %9s\n",
           "Scheme", "pk(B)", "ct(B)", "KeyGen med", "Encaps med", "Decaps med", "Total E+D", "E+D ops/s");
    printf("---------------------------|-------|-------|-------------|-------------|-------------|-------------|----------\n");

    bench_openssl_kem("ML-KEM-512", nopct_ctx, WARMUP, ITERS, &sink);
    bench_openssl_kem("ML-KEM-768", nopct_ctx, WARMUP, ITERS, &sink);
    bench_openssl_kem("ML-KEM-1024", nopct_ctx, WARMUP, ITERS, &sink);
    printf("---------------------------|-------|-------|-------------|-------------|-------------|-------------|----------\n");
    for (int id = 0; id < CHIRAL_PARAM_COUNT; id++) {
        bench_chiral_kem((chiral_param_id)id, WARMUP, ITERS, &sink);
    }

    bench_chiral_micro(&sink);
    printf("Anti-DCE sink: 0x%016" PRIx64 "\n", (uint64_t)sink);

    OSSL_PROVIDER_unload(nopct_prov);
    OSSL_LIB_CTX_free(nopct_ctx);
    return 0;
}
