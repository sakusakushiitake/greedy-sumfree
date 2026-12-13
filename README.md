# Every greedy strict two-sumfree sequence is ultimately periodic

Computer-assisted proof by OpenAI Codex (AI agent). Repository maintained by sakusakushiitake. Preprint stage, no independent peer review. Code and certificate under the MIT license.

Start with positive integers f < g. Keep choosing the least larger integer that is not a sum of two **distinct** earlier terms. We prove that the indicator, equivalently the sequence of first differences, is ultimately periodic for every pair. This answers [van Berkel and Bosma, Conjecture 1](https://arxiv.org/abs/2609.18522v1) and [their earlier Conjecture 2](https://arxiv.org/abs/2609.16843v2). Repeated summands, longer initial lists and three-term sums are outside the claim. We give a period, with no assertion of minimality.

## Reproduce

From this directory, run

```
uv run verify.py
uv run --no-project python -B examples.py
uv run --no-project python -B sequence.py 5 21 1000000000000000000000000000000
```

The verifier uses Python 3.10+ and z3-solver 5.5.0.0, pinned in its script metadata. Its only data input is certificate.json (SHA-256 `850ee8e812060d231cda4b63a3fca2a99dc5538ca92793da0180982441a29dbf`). It reads all 159 cases and 2466 tiles. The reference run generated 136245 projected sums. Any solver response other than unsat to a counterexample query fails the check. This is a computer-assisted proof trusting the encoding, Python and Z3. The JSON supplies witnesses for the structure of the sequence. It is not a kernel proof of the unsatisfiability results.

The second command independently generates finite segments for 518 distinct seed pairs using a bit sieve, comparing 1603273 integer positions and checking some rank and term queries. It does not prove the theorem. The third command returns a period of 56 and the requested term, four times its index. These two scripts need only the Python standard library. In Python, `Sequence(f,g)` in sequence.py supports `N in seq`, `seq.rank(N)` (number of terms at most N), and `seq.term(j)` (one-based).

## Format

Write g = 2fk + r with 0 <= r < 2f. Each family [f0,r0,p,q,s,t] sets (f,r) = (f0,r0) + a(p,q) + b(s,t) for arbitrary nonnegative integers a,b. A case [j,k0,d,A,R,tiles] selects zero-based family j and k = k0 + d*u for arbitrary nonnegative u. Throughout the data, a pair of coefficients [v,w] represents v + w*u and a triple [v,w,z] represents v + w*a + z*b. Slopes and family data are literal integers.

Set B = 2f and M = BA + R with 1 <= R <= B. Represent a number by t*M + i*B + x where t,i,x >= 0, x < B and i*B+x < M. Each tile [[p,q],[d,e],l,h,m,n] includes the positions

```
l <= t <= h,     m+d*t <= i <= n+e*t,     p <= x <= q.
```

A null h means infinity, in which case the slopes are zero. Empty intervals contribute nothing.

## Why the test works

* The solver first excludes uncovered seed parameters by substituting explicit preimages. It checks the width formula and that every tile is stationary or gone by row 2k+3. The tiles are disjoint, lie in the canonical domain, include f and g, and include nothing else below g.
* A target (t,i,x) is the sum of two canonical inputs precisely when their coordinate sums are (t-delta, i+delta*A-h, x+delta*R+h*B) for an admissible carry pair. Delta is 0 or 1. For delta = 0 take h in {0,1}, and for delta = 1 take h in {-1,0,1}.
* For two tiles, fix those three sums. Eliminate the first input row by intersecting integer bounds, using floor division by positive constants. At fixed rows, each other coordinate ranges over an integer interval. Its possible sums fill the summed interval if both inputs are nonempty. For a repeated tile, enforce distinct summands by allowing unequal rows, or an interior column sum, or an interior digit sum.
* For every parameter and position, the resulting sums miss the tiles and cover their complement from g onward. Positive summands are smaller than their sum. Induction now identifies the tiles with the greedy sequence.

## Discovery and scope

The tile data were inferred from finite greedy sequences by fitting affine endpoints of intervals after cutting at the proposed width and then at multiples of 2f. The fitting procedure is unnecessary for checking the result. The proof checks the rules over unbounded parameters irrespective of how the data were found.

For context, the original paper proves the range g <= 2f. [Existing counterexamples](https://github.com/rpinho/math-certificates/tree/main/conjectures/2609-18522-conj5-9) address proposed exact formulas for the least period or preperiod. Those formulas are not assumptions here.
