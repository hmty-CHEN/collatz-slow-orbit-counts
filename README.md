# Counting slow Collatz orbits

For the shortcut Collatz map `T(n) = n/2` (even), `(3n+1)/2` (odd), let `τ(n)` be the first time the orbit of `n` reaches 1. Logarithms are natural.

**Theorem.** Let `2/log(4/3) = 6.952… ≤ c < Γ = 41.677…` and put

```math
E(c)=1-c\,\bigl(\log 2-H(\theta)\bigr),\qquad \theta=\frac{\log 2-1/c}{\log 3},
```

with `H` the natural binary entropy. For every `α < E(c)`, every `A > 1` and every sufficiently large `X`, the interval `[X, AX)` contains at least `X^α` odd integers `b`, not divisible by 3, with

```math
c\log b<\tau(b)<\infty .
```

Here `Γ = u/(u log 2 − log 3)`, where `u = 1.6417…` solves `u log u − (u−1) log(u−1) = log 3`.

The proof is checked in Lean 4 and has no unproved hypotheses. `E(c)` is the exponent that the random walk model of Lagarias and Weiss predicts for this count.

**More generally** (Theorem 3), the same lower bound holds for the integers in every residue class modulo any fixed `q` (there not required to be odd or prime to 3), and for the first visit to any fixed `a ≥ 1` not divisible by 3 in place of 1. For `a = 1` and some unspecified positive exponent, the residue-class result is AxelHu's (`every_class_slow`).

**What is new here:** the explicit statement, a second and fairly short proof, and the formal verification. The key estimate behind it is not new: [Garcia-Labiad](https://doi.org/10.5281/zenodo.25466522) and [Skryl](https://github.com/skryl/collatz) proved versions of it on paper earlier this month. Details are [below](#relation-to-earlier-work).

| `c` | 7.2 | 7.65 | 8 | 10 | 15 | 20 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `E(c)` | 0.99971 | 0.99782 | 0.99529 | 0.96812 | 0.85147 | 0.70672 | 0.38876 |

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Main theorem in Lean](SlowCounts/Exponent.lean)

## What this does not say

- It does not prove the Collatz conjecture, and does not decide whether some orbit fails to reach 1.
- It is a lower bound. No matching upper bound on the count is proved.
- The threshold for `X` is not effective, so no explicit starting value is given. The bound is asymptotic. At `X = 2^26` and `c = 7.65` the actual count, 23.6 million, is still below `X^E(c)`, about 64.5 million.

## Relation to earlier work

**The estimate.** The proof needs many cheap inverse paths from *every* 3-adic target, at the full entropy rate `G(v) − log 3`, where `G(v) = v log v − (v−1) log(v−1)`.

- [Skryl](https://github.com/skryl/collatz/blob/main/notes/CollatzFullEntropy.md) proved this on paper in an exponentially weighted form, uniformly over targets (Theorem 2, 12 December 2026).
- [Garcia-Labiad](https://doi.org/10.5281/zenodo.25466522) proved it on paper for exact totals (Theorems 1.1 and 5.1, 20 December 2026). Theorem 5.1 there implies the count above in a few lines, although the paper does not state it. Our paper includes that deduction.

**This proof** takes another route. It refines [AxelHu's machine-checked proof](https://github.com/AxelHu/collatz-extreme-stopping-times) that every coefficient below 41.677… occurs with *some* positive counting exponent. Skryl's repository also proves this in Lean (`common_clocks`), with an explicit exponent below 1/6. AxelHu's project is a pinned dependency and supplies most of the machinery. We replace its small unspecified rate by any rate below the entropy bound, use many branches per block instead of two, and keep the whole rate when passing to intervals.

**Explicit exponents at `c = 7.65`:**

| Source | Exponent | Status |
|---|---:|---|
| [El Jaouhari](https://zenodo.org/records/24143728) | 0.8968 | stated |
| [Leen's formula](https://doi.org/10.5281/zenodo.23268829) with the [W = 22 certificate](https://rstation.ai/problems/collatz/papers/154) | 0.9124 | follows from the two sources |
| Leen's formula with the optimal frequency of Skryl and Garcia-Labiad | 0.9799 | follows from the sources |
| Garcia-Labiad, Theorem 5.1 | 0.9978 | follows, not stated |
| This repository | 0.9978 | stated, checked in Lean |

At the single coefficient `c = 2/log(4/3)`, El Jaouhari has a larger count, also [checked in Lean](https://github.com/neljaouh/uniform-syracuse-atoms-lean): a positive proportion of all integers.

**Proportion of odd steps.** The theorem also gives a lower bound for the number of convergent odd integers with at least a prescribed proportion of odd steps, for proportions from 1/2 up to 0.609 (Corollary 2, `ones_ratio_count`). It improves the exponents of [Winkler](https://zenodo.org/records/25106985), for example 0.99977 instead of 0.99315 at proportion 0.504. Winkler's sharper lower bounds for proportions tending to 1/2 are not covered.

We searched Zenodo, arXiv, rStation and GitHub on 22 December 2026 and found no earlier statement of the count with this exponent, on paper or in Lean. A search cannot establish priority. Corrections are welcome as issues.

## Check it

Install [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.29.0), Mathlib and the dependency are pinned.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) restates the theorems with every definition written out, and prints the axioms they use. No others than `propext`, `Classical.choice` and `Quot.sound` should appear.

`python3 exponents.py` prints the floating-point comparison table. It is not part of the proof.

## Files

| File | Content |
|---|---|
| [Quota/Rate.lean](SlowCounts/Quota/Rate.lean) | the quota `⌈exp(r n)⌉` at any real rate `0 < r ≤ log 2` |
| [Quota/Typical.lean](SlowCounts/Quota/Typical.lean) | average price of the quota, for every rate below the menu's entropy surplus |
| [Menu.lean](SlowCounts/Menu.lean) | finite menus of nearly entropic size |
| [Reserve.lean](SlowCounts/Reserve.lean) | `uniform_reserve`: every target has `exp(r l)` cheap legal words |
| [Branch.lean](SlowCounts/Branch.lean), [Supply.lean](SlowCounts/Supply.lean) | many integer inverse paths with an exact first hitting time |
| [Interval.lean](SlowCounts/Interval.lean) | placement in `[X, AX)` without losing the rate |
| [Exponent.lean](SlowCounts/Exponent.lean) | `slow_orbit_count`: the main theorem |
| [Ratio.lean](SlowCounts/Ratio.lean) | `ones_ratio_count`: the count by proportion of odd steps |
| [Target.lean](SlowCounts/Target.lean), [Progression.lean](SlowCounts/Progression.lean) | `slow_orbit_count_class`: every residue class, any target prime to 3 |
| [ClassRatio.lean](SlowCounts/ClassRatio.lean) | `ones_ratio_count_class`: the same for the proportion of odd steps |
| [Numbers.lean](SlowCounts/Numbers.lean) | `count_at_765`: exponent 0.9978 at `c = 7.65` |

The remaining files in `SlowCounts/Quota` are adaptations of AxelHu's modules to the real-rate quota. Each names its source.

## Credits and license

The mathematics builds on AxelHu's project, released under the MIT license. The refinement, the Lean code and the text were produced by Claude (Anthropic) under the direction of the repository owner. The manuscript has not been peer reviewed.

[MIT license](LICENSE)
