"""Finite cross-checks without importing the SMT verifier. Run with Python 3.10+."""

import json
from pathlib import Path

data = json.loads(
    Path(__file__).with_name("certificate.json").read_text(encoding="utf8")
)


def concrete(case, a, b, u):
    from sequence import Sequence

    j, start, d, ap, rp, tiles = case
    F = data["families"][j]

    def digit(v):
        return v[0] + a * v[1] + b * v[2]

    def line(v):
        return v[0] + v[1] * u

    f = digit(F[::2])
    B = 2 * f
    k = start + d * u
    g = B * k + digit(F[1::2])
    M = B * line(ap) + digit(rp)
    rows = 2 * k + 7
    limit = M * rows
    predicted = 0
    for (p, q), (v, w), l, h, m, n in tiles:
        left, right = digit(p), digit(q)
        if left > right:
            continue
        base = (1 << (right - left + 1)) - 1
        for t in range(line(l), rows if h is None else min(rows, line(h) + 1)):
            for i in range(line(m) + t * v, line(n) + t * w + 1):
                predicted |= base << (M * t + B * i + left)
    # Greedy sieve. Add all sums of the new term and strictly earlier terms.
    selected = 1 << f
    forbidden = 0
    for y in range(g, limit):
        if not ((forbidden >> y) & 1):
            forbidden |= selected << y
            selected |= 1 << y
    if selected != predicted:
        delta = selected ^ predicted
        raise ValueError(
            (f, g, M, "first difference", (delta & -delta).bit_length() - 1)
        )
    if selected >> ((rows - 1) * M) != (selected >> ((rows - 2) * M)) & ((1 << M) - 1):
        raise ValueError((f, g, M, "period"))
    seq = Sequence(f, g)
    if seq.M != M:
        raise ValueError("Period lookup failure")
    for N in {0, f - 1, f, g - 1, g, M, M + 1, limit // 2, limit - 1}:
        expected = (selected & ((1 << (N + 1)) - 1)).bit_count()
        if seq.rank(N) != expected or (N in seq) != bool((selected >> N) & 1):
            raise ValueError((f, g, N, "rank"))
        if expected:
            last = (selected & ((1 << (N + 1)) - 1)).bit_length() - 1
            if seq.term(expected) != last:
                raise ValueError((f, g, N, "term"))
    return f, g, limit


if __name__ == "__main__":
    pairs = set()
    positions = 0
    for c in data["cases"]:
        for v in [(0, 0, 0), (1, 0, 1), (0, 1, 2), (2, 3, 1), (4, 2, 3)]:
            f, g, end = concrete(c, *v)
            if (f, g) not in pairs:
                positions += end
            pairs.add((f, g))
    print(len(pairs), "distinct seed pairs;", positions, "integer positions checked.")
