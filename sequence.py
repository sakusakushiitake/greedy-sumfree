"""Access a strict greedy two-sumfree sequence using the verified table."""

import json
from pathlib import Path
from sys import argv

data = json.loads(Path(__file__).with_name("certificate.json").read_bytes())


def locate(f, g):
    if not (isinstance(f, int) and isinstance(g, int) and 0 < f < g):
        raise ValueError("Expected integers 0 < f < g.")
    k, r = divmod(g, 2 * f)
    for j, start, step, aq, rq, tiles in data["cases"]:
        f0, r0, p, q, s, t = data["families"][j]
        det = p * t - q * s
        a, b = (
            (((f - f0) * t - (r - r0) * s) // det, ((r - r0) * p - (f - f0) * q) // det)
            if det
            else (((f - f0) // p if p else 0), 0)
        )
        u = (k - start) // step if step else 0
        if min(a, b, u) < 0 or (
            f0 + p * a + s * b,
            r0 + q * a + t * b,
            start + step * u,
        ) != (f, r, k):
            continue

        def digit(z, a=a, b=b):
            return z[0] + a * z[1] + b * z[2]

        def line(z, u=u):
            return None if z is None else z[0] + u * z[1]

        M = 2 * f * line(aq) + digit(rq)
        rects = [
            (digit(low), digit(high), d, e, line(l), line(h), line(m), line(n))
            for (low, high), (d, e), l, h, m, n in tiles
        ]
        return M, rects
    raise RuntimeError("Certificate does not cover the input")


class Sequence:
    def __init__(self, f, g):
        self.M, self.tiles = locate(f, g)
        self.B = 2 * f

    def rank(self, N):
        """Number of terms at most N."""
        if N < 0:
            return 0
        t, z = divmod(N, self.M)
        i, x = divmod(z, self.B)
        ans = 0
        for p, q, d, e, l, h, m, n in self.tiles:
            if p > q:
                continue
            # Count complete rows where (n-m+1)+(e-d)*row is positive.
            lo = l
            hi = t - 1 if h is None else min(t - 1, h)
            if e > d:
                lo = max(lo, (m - n - 1) // (e - d) + 1)
            if e < d:
                hi = min(hi, (n - m) // (d - e))
            if lo <= hi:
                ans += (
                    (q - p + 1)
                    * (hi - lo + 1)
                    * max(0, 2 * (n - m + 1) + (e - d) * (lo + hi))
                    // 2
                )
            if l <= t and (h is None or t <= h):
                v, w = m + d * t, n + e * t
                ans += max(0, min(w + 1, i) - v) * (q - p + 1)
                if v <= i <= w:
                    ans += max(0, min(x, q) - p + 1)
        return ans

    def __contains__(self, N):
        return self.rank(N) != self.rank(N - 1)

    def term(self, j):
        """The j-th term, indexed from one."""
        if j < 1:
            raise ValueError("Use a positive index.")
        l, h = 0, 1
        while self.rank(h) < j:
            h *= 2
        while h - l > 1:
            v = (h + l) // 2
            if self.rank(v) < j:
                l = v
            else:
                h = v
        return h


if __name__ == "__main__":
    f, g, j = map(int, argv[1:])
    seq = Sequence(f, g)
    print("An eventual period of the indicator is", seq.M)
    print("Term", j, "is", seq.term(j))
