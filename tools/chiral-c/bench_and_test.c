#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#else
#define _POSIX_C_SOURCE 200809L
#endif
#include "chiral.h"
#include "sha3.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Simple deterministic xorshift64* PRNG for reproducible tests & benchmarks. */
static uint64_t prng_state = 0x9E3779B97F4A7C15ULL;

static uint64_t prng_next(void) {
    uint64_t x = prng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    prng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static void prng_bytes(uint8_t *out, size_t len) {
    size_t i = 0;
    while (i + 8 <= len) {
        uint64_t v = prng_next();
        memcpy(out + i, &v, 8);
        i += 8;
    }
    if (i < len) {
        uint64_t v = prng_next();
        memcpy(out + i, &v, len - i);
    }
}

/* Reference schoolbook multiplication in Z_q[t]/(t^251 - t^96 - 1). */
static void schoolbook_ring_mul(uint16_t q,
                                uint16_t out[CHIRAL_N],
                                const int16_t a[CHIRAL_N],
                                const int8_t b[CHIRAL_N]) {
    int64_t conv[2 * CHIRAL_N] = {0};
    for (size_t i = 0; i < CHIRAL_N; i++) {
        for (size_t j = 0; j < CHIRAL_N; j++) {
            conv[i + j] += (int64_t)a[i] * (int64_t)b[j];
        }
    }
    /* Exact 2-term reduction t^251 -> t^96 + 1 from degree 500 down to 251: */
    for (int d = 2 * CHIRAL_N - 2; d >= CHIRAL_N; d--) {
        int64_t c = conv[d];
        conv[d - CHIRAL_N] += c;
        conv[d - CHIRAL_N + CHIRAL_A] += c;
        conv[d] = 0;
    }
    for (size_t k = 0; k < CHIRAL_N; k++) {
        int64_t r = conv[k] % (int64_t)q;
        if (r < 0) r += (int64_t)q;
        out[k] = (uint16_t)r;
    }
}

static void print_hex(const uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; i++) {
        printf("%02x", buf[i]);
    }
}

static int run_kat_mode(void) {
    /* 1. SHA3 / SHAKE test vectors */
    const char msg[] = "Chiral-251-96-KAT!!";
    uint8_t h256[32], h512[64], s128[64], s256[64];
    sha3_256(h256, (const uint8_t *)msg, 19);
    sha3_512(h512, (const uint8_t *)msg, 19);
    shake128(s128, sizeof(s128), (const uint8_t *)msg, 19);
    shake256(s256, sizeof(s256), (const uint8_t *)msg, 19);
    printf("SHA3_256 "); print_hex(h256, 32); printf("\n");
    printf("SHA3_512 "); print_hex(h512, 64); printf("\n");
    printf("SHAKE128 "); print_hex(s128, 64); printf("\n");
    printf("SHAKE256 "); print_hex(s256, 64); printf("\n");

    /* 2. Ring multiplication vector for q=5419 and q=6337 */
    for (int idx = 0; idx < 2; idx++) {
        const chiral_params *p = chiral_get_params(idx == 0 ? CHIRAL_753 : CHIRAL_1004);
        int16_t a[CHIRAL_N];
        int8_t b[CHIRAL_N];
        uint16_t out[CHIRAL_N];
        for (size_t i = 0; i < CHIRAL_N; i++) {
            a[i] = (int16_t)(((int)(i * 37 + 13) % p->q) - (p->q / 2));
            b[i] = (int8_t)(((int)(i * 7 + 3) % 5) - 2);
        }
        chiral_ring_mul(p, out, a, b);
        printf("RINGMUL_%u", p->q);
        for (size_t i = 0; i < CHIRAL_N; i++) printf(" %u", out[i]);
        printf("\n");
    }

    /* 3. Full deterministic KEM vectors for all 6 parameter sets */
    uint8_t pk[4096], sk[4096], ct[4096], ct_bad[4096];
    uint8_t ss_enc[32], ss_dec[32], ss_rej[32];
    for (int id = 0; id < CHIRAL_PARAM_COUNT; id++) {
        const chiral_params *p = chiral_get_params((chiral_param_id)id);
        uint8_t coins[64], m[32];
        for (size_t i = 0; i < 64; i++) coins[i] = (uint8_t)((id * 71 + i * 13 + 5) & 0xFFU);
        for (size_t i = 0; i < 32; i++) m[i] = (uint8_t)((id * 43 + i * 29 + 11) & 0xFFU);

        chiral_keygen_derand(p, pk, sk, coins);
        if (chiral_encaps_derand(p, ct, ss_enc, pk, m) != 0) {
            fprintf(stderr, "KAT encaps failed on %s\n", p->name);
            return 1;
        }
        chiral_decaps(p, ss_dec, ct, sk);
        if (memcmp(ss_enc, ss_dec, 32) != 0) {
            fprintf(stderr, "KAT decaps mismatch on %s\n", p->name);
            return 1;
        }
        memcpy(ct_bad, ct, p->ct_bytes);
        ct_bad[0] ^= 0x01U;
        chiral_decaps(p, ss_rej, ct_bad, sk);

        printf("KEM %d %s\n", id, p->name);
        printf("  COINS "); print_hex(coins, 64); printf("\n");
        printf("  MSG ");   print_hex(m, 32); printf("\n");
        printf("  PK ");    print_hex(pk, p->pk_bytes); printf("\n");
        printf("  SK ");    print_hex(sk, p->sk_bytes); printf("\n");
        printf("  CT ");    print_hex(ct, p->ct_bytes); printf("\n");
        printf("  SS ");    print_hex(ss_enc, 32); printf("\n");
        printf("  SS_REJ "); print_hex(ss_rej, 32); printf("\n");
    }
    return 0;
}

static int run_tests(void) {
    printf("=== Chiral / Chiral-ZF Constant-Time C99 Test Suite ===\n");

    /* 1. Exhaustive constant-time arithmetic checks */
    for (int idx = 0; idx < 2; idx++) {
        const chiral_params *p = chiral_get_params(idx == 0 ? CHIRAL_753 : CHIRAL_1004);
        /* Barrett mod q across dense range and ±35,000,000 extremes */
        for (int32_t x = -100000; x <= 100000; x++) {
            int32_t ref = x % (int32_t)p->q;
            if (ref < 0) ref += (int32_t)p->q;
            uint16_t got = chiral_barrett_mod_q(p, x);
            if (got != (uint16_t)ref) {
                fprintf(stderr, "FAIL barrett_mod_q q=%u x=%d got=%u ref=%d\n", p->q, x, got, ref);
                return 1;
            }
        }
        int32_t extremes[8] = {-35000000, -31806720, -16760833, -1, 0, 16760833, 31806720, 35000000};
        for (int i = 0; i < 8; i++) {
            int32_t x = extremes[i];
            int32_t ref = x % (int32_t)p->q;
            if (ref < 0) ref += (int32_t)p->q;
            uint16_t got = chiral_barrett_mod_q(p, x);
            if (got != (uint16_t)ref) {
                fprintf(stderr, "FAIL barrett extreme q=%u x=%d got=%u ref=%d\n", p->q, x, got, ref);
                return 1;
            }
        }
        /* Exhaustive compress_d for d = 1, 5, 11 */
        unsigned int ds[3] = {1, 5, 11};
        for (int di = 0; di < 3; di++) {
            unsigned int d = ds[di];
            uint32_t mask = (1U << d) - 1U;
            for (uint16_t x = 0; x < p->q; x++) {
                uint16_t ref = (uint16_t)(((((uint64_t)x << d) + (p->q >> 1)) / p->q) & mask);
                uint16_t got = chiral_compress(p, x, d);
                if (got != ref) {
                    fprintf(stderr, "FAIL compress q=%u d=%u x=%u got=%u ref=%u\n", p->q, d, x, got, ref);
                    return 1;
                }
            }
        }
    }
    printf("  [PASS] 1. Exhaustive Barrett mod q & constant-time compress_d (q=5419, 6337)\n");

    /* 2. Schoolbook balMul vs 512-point NTT + 2-term fold (1,000 pairs per q incl. |b|=10 boundary) */
    prng_state = 0x123456789ABCDEF0ULL;
    for (int idx = 0; idx < 2; idx++) {
        const chiral_params *p = chiral_get_params(idx == 0 ? CHIRAL_753 : CHIRAL_1004);
        int16_t a[CHIRAL_N];
        int8_t b[CHIRAL_N];
        uint16_t out_ntt[CHIRAL_N], out_ref[CHIRAL_N];
        for (int trial = 0; trial < 1000; trial++) {
            for (size_t i = 0; i < CHIRAL_N; i++) {
                if (trial == 0) {
                    a[i] = (int16_t)(p->q / 2);
                    b[i] = 10;
                } else if (trial == 1) {
                    a[i] = (int16_t)(-(int)(p->q / 2));
                    b[i] = 10;
                } else if (trial == 2) {
                    a[i] = (int16_t)(p->q / 2);
                    b[i] = -10;
                } else if (trial < 200) {
                    a[i] = (int16_t)((int)(prng_next() % p->q) - (int)(p->q / 2));
                    b[i] = (int8_t)((int)(prng_next() % 21) - 10);
                } else {
                    a[i] = (int16_t)((int)(prng_next() % p->q) - (int)(p->q / 2));
                    b[i] = (int8_t)((int)(prng_next() % 5) - 2);
                }
            }
            chiral_ring_mul(p, out_ntt, a, b);
            schoolbook_ring_mul(p->q, out_ref, a, b);
            if (memcmp(out_ntt, out_ref, sizeof(out_ntt)) != 0) {
                fprintf(stderr, "FAIL NTT vs schoolbook q=%u trial=%d\n", p->q, trial);
                return 1;
            }
        }
    }
    printf("  [PASS] 2. Single 512-pt NTT + 2-term fold matches schoolbook balMul (2,000 pairs incl. |b|<=10 boundary)\n");

    /* 3. 10,000 KEM round-trips + 100 implicit rejection + ZF weight checks per parameter set */
    uint8_t pk[4096], sk[4096], ct[4096], ct_bad[4096];
    uint8_t ss_enc[32], ss_dec[32], ss_rej[32], ss_expected_rej[32];
    uint8_t coins[64], m[32];

    for (int id = 0; id < CHIRAL_PARAM_COUNT; id++) {
        const chiral_params *p = chiral_get_params((chiral_param_id)id);
        size_t s_bytes = (size_t)p->k * CHIRAL_N;
        uint8_t id_byte = (uint8_t)p->id;
        for (int t = 0; t < 10000; t++) {
            prng_bytes(coins, 64);
            prng_bytes(m, 32);
            chiral_keygen_derand(p, pk, sk, coins);

            /* Verify Chiral-ZF exact secret weight invariant on every generated key */
            if (p->is_zf) {
                const int8_t *sk_s = (const int8_t *)sk;
                for (size_t j = 0; j < p->k; j++) {
                    size_t wt = 0;
                    for (size_t c = 0; c < CHIRAL_N; c++) {
                        int8_t v = sk_s[j * CHIRAL_N + c];
                        if (v < -1 || v > 1) {
                            fprintf(stderr, "FAIL ZF coeff out of {-1,0,1} on %s\n", p->name);
                            return 1;
                        }
                        if (v != 0) wt++;
                    }
                    if (wt != p->w) {
                        fprintf(stderr, "FAIL ZF weight=%zu != %u on %s\n", wt, p->w, p->name);
                        return 1;
                    }
                }
            }

            if (chiral_encaps_derand(p, ct, ss_enc, pk, m) != 0) {
                fprintf(stderr, "FAIL encaps_derand rejected valid pk on %s trial %d\n", p->name, t);
                return 1;
            }
            chiral_decaps(p, ss_dec, ct, sk);
            if (memcmp(ss_enc, ss_dec, 32) != 0) {
                fprintf(stderr, "FAIL KEM round-trip mismatch on %s at trial %d\n", p->name, t);
                return 1;
            }

            /* Corrupted ciphertext implicit rejection check across u, v, and trailing padding bytes */
            if (t < 100) {
                memcpy(ct_bad, ct, p->ct_bytes);
                size_t pos;
                if (t % 3 == 0) {
                    pos = (size_t)t % p->ct_u_bytes;
                } else if (t % 3 == 1) {
                    pos = p->ct_u_bytes + ((size_t)t % p->ct_v_bytes);
                } else {
                    pos = p->ct_bytes - 1;
                }
                ct_bad[pos] ^= (uint8_t)(1U << (t & 7));
                chiral_decaps(p, ss_rej, ct_bad, sk);

                const uint8_t *z = sk + s_bytes + p->pk_bytes + 32;
                keccak_state st;
                shake256_init(&st);
                keccak_absorb(&st, &id_byte, 1);
                keccak_absorb(&st, z, 32);
                keccak_absorb(&st, ct_bad, p->ct_bytes);
                keccak_finalize(&st, 0x1F);
                keccak_squeeze(&st, ss_expected_rej, 32);

                if (memcmp(ss_rej, ss_expected_rej, 32) != 0 ||
                    memcmp(ss_rej, ss_enc, 32) == 0) {
                    fprintf(stderr, "FAIL implicit rejection on %s trial %d pos=%zu\n", p->name, t, pos);
                    return 1;
                }
            }
        }
        printf("  [PASS] 3.%d %-16s: 10,000/10,000 round-trips + 100/100 FO-rejection (u/v/tail) OK "
               "(pk=%zu B, ct=%zu B, sk=%zu B)\n",
               id + 1, p->name, p->pk_bytes, p->ct_bytes, p->sk_bytes);

        /* 4. Public-key validation negative tests + OS-CSPRNG API smoke test */
        uint8_t pk_bad[4096], ct_tmp[4096], ss_tmp[32];
        memcpy(pk_bad, pk, p->pk_bytes);
        /* (a) Set first 13-bit coefficient to q (out-of-range) */
        pk_bad[32] = (uint8_t)(p->q & 0xFFU);
        pk_bad[33] = (uint8_t)((pk_bad[33] & 0xE0U) | ((p->q >> 8) & 0x1FU));
        if (chiral_pk_validate(p, pk_bad) == 0 ||
            chiral_encaps_derand(p, ct_tmp, ss_tmp, pk_bad, m) == 0) {
            fprintf(stderr, "FAIL pk_validate accepted coeff==q on %s\n", p->name);
            return 1;
        }
        /* (b) Set unused MSB padding bit of last polynomial to 1 */
        memcpy(pk_bad, pk, p->pk_bytes);
        pk_bad[p->pk_bytes - 1] |= 0x80U;
        if (chiral_pk_validate(p, pk_bad) == 0 ||
            chiral_encaps_derand(p, ct_tmp, ss_tmp, pk_bad, m) == 0) {
            fprintf(stderr, "FAIL pk_validate accepted nonzero MSB pad on %s\n", p->name);
            return 1;
        }
        /* (c) OS-CSPRNG wrapper end-to-end test (100 trials) */
        for (int r = 0; r < 100; r++) {
            if (chiral_keygen(p, pk, sk) != 0 ||
                chiral_encaps(p, ct, ss_enc, pk) != 0) {
                fprintf(stderr, "FAIL OS-CSPRNG keygen/encaps on %s\n", p->name);
                return 1;
            }
            chiral_decaps(p, ss_dec, ct, sk);
            if (memcmp(ss_enc, ss_dec, 32) != 0) {
                fprintf(stderr, "FAIL OS-CSPRNG decaps mismatch on %s\n", p->name);
                return 1;
            }
        }
    }
    printf("  [PASS] 4. Public-key canonical validation (coeff>=q, MSB pad) + 600 OS-CSPRNG round-trips OK\n");
    printf("=== ALL TESTS PASSED (60,600 KEM round-trips, 600 FO-rejections, 12 pk-rejections, 0 failures) ===\n");
    return 0;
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

static int run_benchmarks(void) {
    const int WARMUP = 200;
    const int ITERS = 2000;
    uint64_t t_kg[2000], t_enc[2000], t_dec[2000];
    uint8_t pk[4096], sk[4096], ct[4096];
    uint8_t ss_enc[32], ss_dec[32];
    volatile uint64_t sink = 0;

    printf("=== Chiral / Chiral-ZF Native CPU Benchmarks (warmup=%d, iters=%d) ===\n",
           WARMUP, ITERS);
    printf("%-16s | %5s | %5s | %5s | %11s | %11s | %11s | %11s | %10s\n",
           "Parameter Set", "pk(B)", "ct(B)", "sk(B)",
           "KeyGen med", "Encaps med", "Decaps med", "Total E+D", "E+D ops/s");
    printf("-----------------|-------|-------|-------|-------------|-------------|-------------|-------------|-----------\n");

    prng_state = 0xCAFEBABE12345678ULL;

    for (int id = 0; id < CHIRAL_PARAM_COUNT; id++) {
        const chiral_params *p = chiral_get_params((chiral_param_id)id);
        uint64_t acc_checksum = 0;

        for (int i = 0; i < WARMUP; i++) {
            if (chiral_keygen(p, pk, sk) != 0 ||
                chiral_encaps(p, ct, ss_enc, pk) != 0) {
                fprintf(stderr, "BENCH ERROR: OS-CSPRNG keygen/encaps failed on %s\n", p->name);
                return 1;
            }
            chiral_decaps(p, ss_dec, ct, sk);
            acc_checksum ^= (uint64_t)ss_dec[0];
        }

        uint64_t sum_kg = 0, sum_enc = 0, sum_dec = 0;
        for (int i = 0; i < ITERS; i++) {
            uint64_t t0 = now_ns();
            if (chiral_keygen(p, pk, sk) != 0) return 1;
            uint64_t t1 = now_ns();
            if (chiral_encaps(p, ct, ss_enc, pk) != 0) return 1;
            uint64_t t2 = now_ns();
            chiral_decaps(p, ss_dec, ct, sk);
            uint64_t t3 = now_ns();

            if (memcmp(ss_enc, ss_dec, 32) != 0) {
                fprintf(stderr, "BENCH ERROR: ss mismatch on %s iter %d\n", p->name, i);
                return 1;
            }
            t_kg[i]  = t1 - t0;
            t_enc[i] = t2 - t1;
            t_dec[i] = t3 - t2;
            sum_kg  += t_kg[i];
            sum_enc += t_enc[i];
            sum_dec += t_dec[i];

            /* Fold outputs into anti-DCE checksum */
            acc_checksum ^= ((uint64_t)pk[i % p->pk_bytes] << 16)
                          ^ ((uint64_t)ct[i % p->ct_bytes] << 8)
                          ^ (uint64_t)ss_dec[i & 31];
        }
        sink ^= acc_checksum;

        qsort(t_kg,  (size_t)ITERS, sizeof(uint64_t), cmp_u64);
        qsort(t_enc, (size_t)ITERS, sizeof(uint64_t), cmp_u64);
        qsort(t_dec, (size_t)ITERS, sizeof(uint64_t), cmp_u64);

        double med_kg  = (double)t_kg[ITERS / 2] / 1000.0;
        double med_enc = (double)t_enc[ITERS / 2] / 1000.0;
        double med_dec = (double)t_dec[ITERS / 2] / 1000.0;
        double med_ed  = med_enc + med_dec;
        double ops_sec = 1e6 / med_ed;
        double mean_kg = (double)sum_kg / ((double)ITERS * 1000.0);
        double mean_enc = (double)sum_enc / ((double)ITERS * 1000.0);
        double mean_dec = (double)sum_dec / ((double)ITERS * 1000.0);
        double p95_dec = (double)t_dec[(ITERS * 95) / 100] / 1000.0;

        printf("%-16s | %5zu | %5zu | %5zu | %8.2f us | %8.2f us | %8.2f us | %8.2f us | %10.0f\n",
               p->name, p->pk_bytes, p->ct_bytes, p->sk_bytes,
               med_kg, med_enc, med_dec, med_ed, ops_sec);
        printf("  (means: KG=%.2f us, Enc=%.2f us, Dec=%.2f us | Dec p95=%.2f us | chk=0x%016" PRIx64 ")\n",
               mean_kg, mean_enc, mean_dec, p95_dec, (uint64_t)acc_checksum);
    }
    printf("Anti-DCE sink: 0x%016" PRIx64 "\n", (uint64_t)sink);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--kat") == 0) {
        return run_kat_mode();
    }
    if (argc > 1 && strcmp(argv[1], "--bench") == 0) {
        return run_benchmarks();
    }
    if (argc > 1 && strcmp(argv[1], "--all") == 0) {
        int rc = run_tests();
        if (rc != 0) return rc;
        return run_benchmarks();
    }
    return run_tests();
}
