#!/usr/bin/env python3
"""Independent pure-Python reference verifier for Chiral & Chiral-ZF C99.

Uses ONLY Python stdlib (hashlib) and direct schoolbook polynomial arithmetic
in Z_q[t]/(t^251 - t^96 - 1) — zero NTT, zero Montgomery, zero Barrett — to
bit-exact cross-verify every byte emitted by `./bench_and_test --kat`.
"""
import hashlib
import subprocess
import sys

N = 251
A = 96
POLY13_BYTES = 408

PARAMS = [
    dict(id=0, name="Chiral-753",  k=3, q=5419, w=0,  is_zf=False, du=11, dv=5,  ct_u=1036, ct_v=157),
    dict(id=1, name="Chiral-1004", k=4, q=6337, w=0,  is_zf=False, du=11, dv=5,  ct_u=1381, ct_v=157),
    dict(id=2, name="Chiral-1255", k=5, q=6337, w=0,  is_zf=False, du=11, dv=5,  ct_u=1726, ct_v=157),
    dict(id=3, name="Chiral-ZF-753",    k=3, q=6337, w=87, is_zf=True,  du=13, dv=13, ct_u=3*408, ct_v=408),
    dict(id=4, name="Chiral-ZF-1004",   k=4, q=6337, w=65, is_zf=True,  du=13, dv=13, ct_u=4*408, ct_v=408),
    dict(id=5, name="Chiral-ZF-1255",   k=5, q=6337, w=52, is_zf=True,  du=13, dv=13, ct_u=5*408, ct_v=408),
]


def center_q(x, q):
    x %= q
    return x - q if x > q // 2 else x


def ring_mul_schoolbook(a, b, q):
    conv = [0] * (2 * N - 1)
    for i in range(N):
        ai = a[i]
        for j in range(N):
            conv[i + j] += ai * b[j]
    for d in range(2 * N - 2, N - 1, -1):
        c = conv[d]
        conv[d - N] += c
        conv[d - N + A] += c
        conv[d] = 0
    return [conv[k] % q for k in range(N)]


def compress_d(x, d, q):
    return (((x << d) + (q // 2)) // q) & ((1 << d) - 1)


def decompress_d(y, d, q):
    return (q * y + (1 << (d - 1))) >> d


def pack_bits(vals, bits, out_len):
    out = bytearray()
    acc = 0
    acc_bits = 0
    mask = (1 << bits) - 1
    for v in vals:
        acc |= (v & mask) << acc_bits
        acc_bits += bits
        while acc_bits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            acc_bits -= 8
    if acc_bits > 0:
        out.append(acc & 0xFF)
    while len(out) < out_len:
        out.append(0)
    return bytes(out)


def unpack_bits(data, count, bits):
    out = []
    acc = 0
    acc_bits = 0
    pos = 0
    mask = (1 << bits) - 1
    for _ in range(count):
        while acc_bits < bits:
            b = data[pos] if pos < len(data) else 0
            pos += 1
            acc |= b << acc_bits
            acc_bits += 8
        out.append(acc & mask)
        acc >>= bits
        acc_bits -= bits
    return out


def sample_matrix_poly(p, rho, row, col):
    xof = hashlib.shake_128(rho + bytes([p["id"], row, col]))
    # Squeeze enough blocks (168 B each, matching C SHAKE128_RATE)
    stream = xof.digest(168 * 12)
    out = []
    for off in range(0, len(stream), 2):
        val = (stream[off] | (stream[off + 1] << 8)) & 0x1FFF
        if val < p["q"]:
            out.append(center_q(val, p["q"]))
            if len(out) == N:
                return out
    raise RuntimeError("Insufficient XOF bytes")


def sample_cbd2(seed, nonce):
    buf = hashlib.shake_256(seed + bytes([nonce])).digest(126)
    out = []
    for i in range(125):
        b = buf[i]
        out.append(((b & 1) + ((b >> 1) & 1)) - (((b >> 2) & 1) + ((b >> 3) & 1)))
        out.append((((b >> 4) & 1) + ((b >> 5) & 1)) - (((b >> 6) & 1) + ((b >> 7) & 1)))
    last = buf[125]
    out.append(((last & 1) + ((last >> 1) & 1)) - (((last >> 2) & 1) + ((last >> 3) & 1)))
    return out


def sample_ternary_err(seed, nonce):
    buf = hashlib.shake_256(seed + bytes([nonce])).digest(N * 4)
    out = []
    for i in range(N):
        u = int.from_bytes(buf[4 * i:4 * i + 4], "little")
        out.append(((u * 3) >> 32) - 1)
    return out


def sample_fixed_weight_ternary(w, seed, nonce):
    buf = hashlib.shake_256(seed + bytes([nonce])).digest(N * 4)
    keys = []
    for i in range(N):
        u = int.from_bytes(buf[4 * i:4 * i + 4], "little")
        code = (1 + (u & 1)) if i < w else 0
        keys.append((u & ~3) | code)
    keys.sort()
    out = []
    for k in keys:
        code = k & 3
        out.append((code & 1) - ((code >> 1) & 1))
    return out


def ref_pke_keygen(p, seed):
    h = hashlib.sha3_512(seed + bytes([p["id"]])).digest()
    rho, sigma = h[:32], h[32:]
    s = []
    nonce = 0
    for _ in range(p["k"]):
        s.append(sample_fixed_weight_ternary(p["w"], sigma, nonce) if p["is_zf"] else sample_cbd2(sigma, nonce))
        nonce += 1
    pk = bytearray(rho)
    for i in range(p["k"]):
        acc = [0] * N
        for j in range(p["k"]):
            Aij = sample_matrix_poly(p, rho, i, j)
            prod = ring_mul_schoolbook(Aij, s[j], p["q"])
            acc = [(acc[c] + prod[c]) % p["q"] for c in range(N)]
        e = sample_ternary_err(sigma, nonce) if p["is_zf"] else sample_cbd2(sigma, nonce)
        nonce += 1
        t_i = [(acc[c] + e[c]) % p["q"] for c in range(N)]
        pk.extend(pack_bits(t_i, 13, POLY13_BYTES))
    sk_s = bytes(c & 0xFF for poly in s for c in poly)
    return bytes(pk), sk_s


def ref_pke_encrypt(p, pk, msg, r_seed):
    rho = pk[:32]
    r = []
    nonce = 0
    for _ in range(p["k"]):
        r.append(sample_fixed_weight_ternary(p["w"], r_seed, nonce) if p["is_zf"] else sample_cbd2(r_seed, nonce))
        nonce += 1

    u_all = []
    for j in range(p["k"]):
        acc = [0] * N
        for i in range(p["k"]):
            Aij = sample_matrix_poly(p, rho, i, j)
            prod = ring_mul_schoolbook(Aij, r[i], p["q"])
            acc = [(acc[c] + prod[c]) % p["q"] for c in range(N)]
        e1 = sample_ternary_err(r_seed, nonce) if p["is_zf"] else sample_cbd2(r_seed, nonce)
        nonce += 1
        uj = [(acc[c] + e1[c]) % p["q"] for c in range(N)]
        if not p["is_zf"]:
            uj = [compress_d(x, p["du"], p["q"]) for x in uj]
        u_all.append(uj)

    ct = bytearray()
    if p["is_zf"]:
        for uj in u_all:
            ct.extend(pack_bits(uj, 13, POLY13_BYTES))
    else:
        flat_u = [x for uj in u_all for x in uj]
        ct.extend(pack_bits(flat_u, p["du"], p["ct_u"]))

    acc_v = [0] * N
    for i in range(p["k"]):
        t_raw = unpack_bits(pk[32 + i * POLY13_BYTES:32 + (i + 1) * POLY13_BYTES], N, 13)
        t_cent = [center_q(x % p["q"], p["q"]) for x in t_raw]
        prod = ring_mul_schoolbook(t_cent, r[i], p["q"])
        acc_v = [(acc_v[c] + prod[c]) % p["q"] for c in range(N)]
    e2 = sample_ternary_err(r_seed, nonce) if p["is_zf"] else sample_cbd2(r_seed, nonce)
    half_up = (p["q"] + 1) // 2
    v = []
    for c in range(N):
        bit = (msg[c >> 3] >> (c & 7)) & 1
        val = (acc_v[c] + e2[c] + half_up * bit) % p["q"]
        if not p["is_zf"]:
            val = compress_d(val, p["dv"], p["q"])
        v.append(val)
    ct.extend(pack_bits(v, p["dv"], p["ct_v"]))
    return bytes(ct)


def ref_pke_decrypt(p, ct, sk_s):
    s = []
    for i in range(p["k"]):
        poly = [b - 256 if b >= 128 else b for b in sk_s[i * N:(i + 1) * N]]
        s.append(poly)
    if p["is_zf"]:
        u_all = [unpack_bits(ct[j * POLY13_BYTES:(j + 1) * POLY13_BYTES], N, 13) for j in range(p["k"])]
        u_cent = [[center_q(x % p["q"], p["q"]) for x in uj] for uj in u_all]
    else:
        flat_u = unpack_bits(ct[:p["ct_u"]], p["k"] * N, p["du"])
        u_cent = [
            [center_q(decompress_d(flat_u[j * N + c], p["du"], p["q"]), p["q"]) for c in range(N)]
            for j in range(p["k"])
        ]
    v_raw = unpack_bits(ct[p["ct_u"]:p["ct_u"] + p["ct_v"]], N, p["dv"])
    if p["is_zf"]:
        v_mod = [x % p["q"] for x in v_raw]
    else:
        v_mod = [decompress_d(x, p["dv"], p["q"]) for x in v_raw]

    acc = [0] * N
    for j in range(p["k"]):
        prod = ring_mul_schoolbook(u_cent[j], s[j], p["q"])
        acc = [(acc[c] + prod[c]) % p["q"] for c in range(N)]

    msg = bytearray(32)
    for c in range(N):
        diff = (v_mod[c] - acc[c]) % p["q"]
        bit = compress_d(diff, 1, p["q"])
        msg[c >> 3] |= bit << (c & 7)
    return bytes(msg)


def ref_decaps(p, ct, sk):
    s_bytes = p["k"] * N
    pk_bytes = 32 + p["k"] * POLY13_BYTES
    sk_s = sk[:s_bytes]
    pk = sk[s_bytes:s_bytes + pk_bytes]
    h_pk = sk[s_bytes + pk_bytes:s_bytes + pk_bytes + 32]
    z = sk[s_bytes + pk_bytes + 32:s_bytes + pk_bytes + 64]
    id_b = bytes([p["id"]])

    m_prime = ref_pke_decrypt(p, ct, sk_s)
    kr = hashlib.sha3_512(id_b + m_prime + h_pk).digest()
    ct_prime = ref_pke_encrypt(p, pk, m_prime, kr[32:])
    if ct == ct_prime:
        return hashlib.shake_256(id_b + kr[:32] + hashlib.sha3_256(ct).digest()).digest(32)
    return hashlib.shake_256(id_b + z + ct).digest(32)


def ref_kem_run(p, coins, msg_coins):
    id_b = bytes([p["id"]])
    pk, sk_s = ref_pke_keygen(p, coins[:32])
    h_pk = hashlib.sha3_256(pk).digest()
    z = coins[32:]
    sk = sk_s + pk + h_pk + z

    m = bytearray(msg_coins)
    m[31] &= 0x07
    m = bytes(m)
    kr = hashlib.sha3_512(id_b + m + h_pk).digest()
    ct = ref_pke_encrypt(p, pk, m, kr[32:])
    ss = hashlib.shake_256(id_b + kr[:32] + hashlib.sha3_256(ct).digest()).digest(32)
    assert ref_decaps(p, ct, sk) == ss, f"Python ref_decaps valid mismatch on {p['name']}"

    ct_bad = bytearray(ct)
    ct_bad[0] ^= 0x01
    ct_bad_bytes = bytes(ct_bad)
    ss_rej = hashlib.shake_256(id_b + z + ct_bad_bytes).digest(32)
    assert ref_decaps(p, ct_bad_bytes, sk) == ss_rej, f"Python ref_decaps reject mismatch on {p['name']}"
    return pk, sk, ct, ss, ss_rej


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else "./bench_and_test"
    out = subprocess.check_output([binary, "--kat"], text=True)
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    idx = 0

    # 1. Verify SHA3/SHAKE
    msg = b"Chiral-251-96-KAT!!"
    expected_hashes = {
        "SHA3_256": hashlib.sha3_256(msg).hexdigest(),
        "SHA3_512": hashlib.sha3_512(msg).hexdigest(),
        "SHAKE128": hashlib.shake_128(msg).hexdigest(64),
        "SHAKE256": hashlib.shake_256(msg).hexdigest(64),
    }
    for key in ["SHA3_256", "SHA3_512", "SHAKE128", "SHAKE256"]:
        tag, val = lines[idx].split()
        assert tag == key and val == expected_hashes[key], f"Hash mismatch for {key}"
        idx += 1
    print("[PASS] SHA3-256, SHA3-512, SHAKE128, SHAKE256 match Python hashlib bit-for-bit")

    # 2. Verify ring_mul
    for q in [5419, 6337]:
        parts = lines[idx].split()
        assert parts[0] == f"RINGMUL_{q}"
        got = [int(x) for x in parts[1:]]
        a = [((i * 37 + 13) % q) - (q // 2) for i in range(N)]
        b = [((i * 7 + 3) % 5) - 2 for i in range(N)]
        ref = ring_mul_schoolbook(a, b, q)
        assert got == ref, f"ring_mul mismatch for q={q}"
        idx += 1
    print("[PASS] chiral_ring_mul (512-pt NTT + 2-term fold) matches Python schoolbook bit-for-bit (q=5419, 6337)")

    # 3. Verify all 6 KEM parameter sets bit-for-bit
    for p in PARAMS:
        hdr = lines[idx].split()
        assert hdr[0] == "KEM" and int(hdr[1]) == p["id"] and hdr[2] == p["name"]
        idx += 1
        fields = {}
        for _ in range(7):
            k, v = lines[idx].split()
            fields[k] = bytes.fromhex(v)
            idx += 1
        pk, sk, ct, ss, ss_rej = ref_kem_run(p, fields["COINS"], fields["MSG"])
        assert fields["PK"] == pk, f"PK mismatch on {p['name']}"
        assert fields["SK"] == sk, f"SK mismatch on {p['name']}"
        assert fields["CT"] == ct, f"CT mismatch on {p['name']}"
        assert fields["SS"] == ss, f"SS mismatch on {p['name']}"
        assert fields["SS_REJ"] == ss_rej, f"SS_REJ mismatch on {p['name']}"
        print(f"[PASS] {p['name']:16s}: PK ({len(pk)} B), SK ({len(sk)} B), CT ({len(ct)} B), SS, SS_REJ BIT-EXACT!")

    print("=== PYTHON INDEPENDENT REFERENCE CROSS-VERIFICATION 100% PASSED ===")


if __name__ == "__main__":
    main()
