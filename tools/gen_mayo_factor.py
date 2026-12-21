#!/usr/bin/env python3
# Copyright 2026 The vole-mole Authors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Find an irreducible quadratic factor of MAYO's f(z) over the VOLEitH field GF(2^128).

Usage: gen_mayo_factor.py src/voleith/gf128.rs

MAYO_2's f(z) = z^64 + x^3 z^3 + x z^2 + x^3 is irreducible over GF(16) = GF(2)[x]/(x^4 + x + 1),
so over GF(2^128) = GF(16^32) it splits into 32 irreducible quadratics. GF(16) is embedded into
GF(2^128) through the root of x^4 + x + 1 in GF(256) (AES) and the GF(256) embedding of
`gf128.rs`, exactly as `EMBED16_BASIS` does. The factor z^2 + c1 z + c0 is found by equal-degree
factorization (Cantor-Zassenhaus with the absolute trace of GF(2^256)), and printed as the two
u128 constants of `src/circuit/mayo.rs`. The factor found depends on the random seed, but any
factor works; the Rust tests check that it divides f and is irreducible.
"""
import random
import re
import sys

R = (1 << 128) | 0x87


def gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    for i in range(r.bit_length() - 1, 127, -1):
        if (r >> i) & 1:
            r ^= R << (i - 128)
    return r


def ginv(a):
    assert a
    r, e = 1, (1 << 128) - 2
    while e:
        if e & 1:
            r = gmul(r, a)
        a = gmul(a, a)
        e >>= 1
    return r


def gf256_mul(a, b):
    r = 0
    for i in range(8):
        if (b >> i) & 1:
            r ^= a
        a = (a << 1) ^ (0x11B if a & 0x80 else 0)
    return r


src = open(sys.argv[1]).read()
block = re.search(r"const GF8_IN_GF128: \[u128; 7\] = \[(.*?)\];", src, re.S).group(1)
basis8 = [1] + [
    int.from_bytes(bytes(int(x, 16) for x in m.split(",") if x.strip()), "little")
    for m in re.findall(r"from_le_bytes\(\[(.*?)\]\)", block, re.S)
]
assert len(basis8) == 8


def embed8(b):
    r = 0
    for j in range(8):
        if (b >> j) & 1:
            r ^= basis8[j]
    return r


beta4 = min(b for b in range(2, 256) if gf256_mul(gf256_mul(b, b), gf256_mul(b, b)) ^ b ^ 1 == 0)
pows = [1, beta4, gf256_mul(beta4, beta4), gf256_mul(beta4, gf256_mul(beta4, beta4))]
basis16 = [embed8(p) for p in pows]


def embed4(n):
    r = 0
    for j in range(4):
        if (n >> j) & 1:
            r ^= basis16[j]
    return r


# f(z) = z^64 + t3 z^3 + t2 z^2 + t1 z + t0, F_TAIL_64 = {8, 0, 2, 8}.
M = 64
TAIL = [embed4(t) for t in (8, 0, 2, 8)]
F = TAIL + [0] * (M - 4) + [1]


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def sq_mod_f(p):
    q = [0] * (2 * M)
    for i, c in enumerate(p):
        q[2 * i] = gmul(c, c)
    for d in range(2 * M - 1, M - 1, -1):
        c = q[d]
        if c:
            q[d] = 0
            for t, tc in enumerate(TAIL):
                if tc:
                    q[d - M + t] ^= gmul(c, tc)
    return q[:M]


def divmod_poly(a, b):
    a, b = trim(list(a)), trim(list(b))
    inv = ginv(b[-1])
    q = [0] * max(len(a) - len(b) + 1, 1)
    while len(a) >= len(b) and a:
        c = gmul(a[-1], inv)
        s = len(a) - len(b)
        q[s] = c
        for i, bc in enumerate(b):
            a[s + i] ^= gmul(c, bc)
        trim(a)
    return trim(q), a


def monic(p):
    inv = ginv(p[-1])
    return [gmul(c, inv) for c in p]


def gcd(a, b):
    a, b = trim(list(a)), trim(list(b))
    while b:
        a, b = b, divmod_poly(a, b)[1]
    return monic(a)


rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
h = trim(list(F))
while len(h) - 1 > 2:
    a = [rng.getrandbits(128) for _ in range(M)]
    t, cur = list(a), a
    for _ in range(255):
        cur = sq_mod_f(cur)
        t = [x ^ y for x, y in zip(t, cur)]
    g = gcd(h, divmod_poly(t, h)[1])
    if 0 < len(g) - 1 < len(h) - 1:
        other = divmod_poly(h, g)[0]
        h = g if len(g) <= len(other) else monic(other)
        assert (len(h) - 1) % 2 == 0
        print(f"degree {len(h) - 1}", file=sys.stderr)

c0, c1, one = h
assert one == 1
print(f"const Q_C0: u128 = 0x{c0:032x};")
print(f"const Q_C1: u128 = 0x{c1:032x};")
