# /// script
# requires-python = ">=3.10"
# dependencies = ["z3-solver==5.5.0.0"]
# ///
"""Check all infinite families in certificate.json. Run with uv run verify.py."""

import hashlib
import json
import time
from itertools import combinations_with_replacement
from pathlib import Path

import z3 as z

DATA = Path(__file__).with_name("certificate.json").read_bytes()
D = json.loads(DATA)
a, b, u, t, i, x = z.Ints("a b u t i x")


def require(msg, *conditions):
    s = z.SolverFor("QF_LIA")
    s.add(*conditions)
    status = s.check()
    if status != z.unsat:
        raise ValueError(
            msg, status, s.model() if status == z.sat else s.reason_unknown()
        )


def xi(c):
    return z.simplify(c[0] + c[1] * a + c[2] * b)


def ku(l):
    return None if l is None else z.simplify(l[0] + l[1] * u)


class Tile:
    def __init__(self, d):
        (p, q), (self.d, self.e), l, h, m, n = d
        self.p, self.q = xi(p), xi(q)
        self.l, self.h, self.m, self.n = map(ku, (l, h, m, n))
        if self.h is None and (self.d or self.e):
            raise ValueError("moving infinite strip")

    def inside(self, t, i, x):
        return z.And(
            self.l <= t,
            True if self.h is None else t <= self.h,
            self.m + self.d * t <= i,
            i <= self.n + self.e * t,
            self.p <= x,
            x <= self.q,
        )


def projects(v, w, T, I, X):
    # X is sum of digits, T sum of cycle indices, I sum of column indices
    # eliminate j (first cycle index), expressing every bound cj<=E.
    lo = [v.l]
    hi = [T - w.l]
    tests = [v.p <= v.q, w.p <= w.q, v.p + w.p <= X, X <= v.q + w.q]
    if v.h is not None:
        hi.append(v.h)
    if w.h is not None:
        lo.append(T - w.h)

    def bound(c, E):
        if c > 0:
            hi.append(E if c == 1 else E / c)
        elif c < 0:
            lo.append(-E if c == -1 else -(E / (-c)))
        else:
            tests.append(E >= 0)

    bound(v.d - v.e, v.n - v.m)
    bound(w.e - w.d, w.n - w.m + (w.e - w.d) * T)
    L = v.m + w.m + w.d * T
    H = v.n + w.n + w.e * T
    bound(v.d - w.d, I - L)
    bound(w.e - v.e, H - I)
    tests.extend(l <= h for l in lo for h in hi)
    if v is w:
        tests.append(
            z.Or(
                z.And([2 * l < T for l in lo]),
                z.And(L < I, I < H),
                z.And(v.p + w.p < X, X < v.q + w.q),
            )
        )
    return z.simplify(z.And(tests))


def coverage():
    """Construct inverse substitutions. Equality is checked even for rays and points."""
    F, G, K = z.Ints("F G K")  # G is the residue, not the second seed
    hits = []
    for j, k0, d, *_ in D["cases"]:
        f0, g0, p, q, r, s = D["families"][j]
        det = p * s - q * r
        if det:
            l = ((F - f0) * s - (G - g0) * r) / det
            m = ((G - g0) * p - (F - f0) * q) / det
        else:
            l = (F - f0) / p if p else 0
            m = 0
        h = (K - k0) / d if d else 0
        hits.append(
            z.And(
                l >= 0,
                m >= 0,
                h >= 0,
                F == f0 + p * l + r * m,
                G == g0 + q * l + s * m,
                K == k0 + d * h,
            )
        )
    require(
        "seed coverage",
        F > 0,
        G >= 0,
        G < 2 * F,
        K >= 0,
        z.Or(K > 0, G > F),
        z.Not(z.Or(hits)),
    )


def check_width(fam, start, step, params, k, f, r, A, R):
    """Compare the certificate period to the piecewise closed formula."""
    f0, r0, *rays = fam
    fixed = not any(rays)
    M = 2 * f * A + R
    if start == 0 and step == 0:
        target = 2 * f + r - 1
    elif fixed and (f0, r0) == (1, 0):
        target = z.If(k == 1, 3, z.If(k == 2, 12, z.If(k == 3, 9, 8 * k + 3)))
    elif fixed and f0 == 2 and r0 in (1, 2):
        target = 12 * k + (3 if r0 == 1 else 9)
    elif fixed and (f0, r0) == (3, 0):
        target = z.If(k <= 2, 18 * k - 4, z.If(k == 3, 122, 24 * k))
    elif fixed and (f0, r0) == (3, 1):
        target = z.If(k <= 2, 18 * k - 2, 24 * k + 3)
    elif fixed and (f0, r0) == (4, 0):
        target = z.If(k <= 5, 24 * k - 5, 32 * k + 1)
    else:
        minus = 2 * r0 <= f0 + 1
        require("branch", params, z.Or(k < 1, (2 * r <= f + 1) != minus))
        target = (6 * k + (-1 if minus else 1)) * f + 2 * r - 1
    # Expand and cancel equal mixed terms before the LIA check.
    diff = z.simplify(M - target, som=True)
    require("width", params, diff != 0)


def prove(case):
    j, start, step, aq, rq, rects = case
    fam = D["families"][j]
    f = xi(fam[::2])
    r = xi(fam[1::2])
    k = ku([start, step])
    B = 2 * f
    A = ku(aq)
    R = xi(rq)
    tiles = [Tile(d) for d in rects]
    params = z.And(a >= 0, b >= 0, u >= 0)
    require(
        "parameters",
        params,
        z.Not(
            z.And(
                f > 0,
                k >= 0,
                z.Or(k > 0, r > f),
                r >= 0,
                r < B,
                A >= k,
                R > 0,
                R <= B,
                z.Or(A > k, R > r),
            )
        ),
    )
    check_width(fam, start, step, params, k, f, r, A, R)
    # Above this row only the constant tails can survive.
    cut = 2 * k + 3
    bad = [v.l > cut if v.h is None else v.h >= cut for v in tiles]
    require("stability", params, z.Or(bad))
    canonical = z.And(t >= 0, i >= 0, x >= 0, x < B, z.Or(i < A, z.And(i == A, x < R)))
    ge_g = z.Or(t >= 1, i > k, z.And(i == k, x >= r))
    is_f = z.And(t == 0, i == 0, x == f)
    is_g = z.And(t == 0, i == k, x == r)
    Q = [v.inside(t, i, x) for v in tiles]
    S = z.Or(Q)
    require(
        "tiles",
        params,
        z.Or(
            z.And(S, z.Not(z.And(canonical, z.Or(ge_g, is_f)))),
            z.And(z.Or(is_f, is_g), z.Not(S)),
            z.Not(z.AtMost(*Q, 1)),
        ),
    )
    ans = []
    for delta in (0, 1):
        for h in (0, 1) if delta == 0 else (-1, 0, 1):
            X = x + delta * R + h * B
            I = i + delta * A - h
            T = t - delta
            for v, w in combinations_with_replacement(tiles, 2):
                e = projects(v, w, T, I, X)
                if not z.is_false(e):
                    ans.append(e)
    forbidden = z.Or(ans)
    require("excluded", params, S, forbidden)
    require("covered", params, canonical, ge_g, z.Not(S), z.Not(forbidden))
    return len(ans)


if __name__ == "__main__":
    now = time.monotonic()
    print("SHA256", hashlib.sha256(DATA).hexdigest(), "Z3", z.get_version_string())
    coverage()
    print("All seed triples covered.", flush=True)
    count = 0
    for idx, case in enumerate(D["cases"], 1):
        count += prove(case)
        print(
            "Pass",
            idx,
            "family",
            case[0],
            "k =",
            case[1],
            "+",
            case[2],
            "u",
            flush=True,
        )
    print(
        "Verified",
        len(D["cases"]),
        "cases,",
        sum(len(c[-1]) for c in D["cases"]),
        "tiles,",
        count,
        "projected sums.",
    )
    print("Elapsed %.1f s" % (time.monotonic() - now))
