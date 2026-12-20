# Reviewing the lower bound in Lean

[Supplement](../paper/scale.pdf) · [Final statements](../lean/Scale.lean#L156-L180) · [Axiom audit](../lean/ScaleAudit.lean) · [Verification output](../evidence/scale.txt)

The theorem takes a nonempty finite set of positive integers. There is no size condition, regularity assumption or restriction on the distribution of its prime factors.

~~~lean
theorem cofactor_scale {A : Finset ℕ} (hA : A.Nonempty) (hp : ∀ a ∈ A, 0 < a) :
    Real.sqrt ((A.card : ℝ)/2) *
      (2 : ℝ)^Real.sqrt ((Real.log A.card / Real.log 2) / 2080) ≤
    (((A ×ˢ A).image fun p => p.1 / Nat.gcd p.1 p.2).card : ℝ)
~~~

This is `GcdFans.cofactor_scale`. The image ranges over all ordered pairs, including the diagonal. The expression uses real powers and base-two logarithms. The second endpoint `GcdFans.threshold_scale` uses the [zero-inclusive definition](../lean/Erdos539/Threshold.lean). Its bound for the threshold at $n+1$ uses $n$ on the left. Every set of size $n+1$ has at least $n$ positive elements.

## What this proves

The new lower bound supplies the missing direction in [Sarfraz and Ahmed, Conjecture 1.5](https://github.com/sarimsarfraz/erdos539-results/blob/3d11824d437fb9d4e8a11d93a18145404573bf74/paper/main.tex#L156-L160). After taking base-two logarithms, the correction is at least $\sqrt{(\log_2 n)/2080}-1/2$. For $\log_2 n\ge2080$ this is at least half the square-root term. Combine with the known upper bound of [Schmitt et al., Appendix A](https://arxiv.org/pdf/2607.09474#page=11) to obtain the order of the logarithmic correction. The upper construction and this asymptotic comparison are outside this Lean statement.

The [original article](../paper/fans.pdf) gives a stronger numerical bound with 184 in the denominator of the exponent, by weighting the two fan sizes. Its full proof is written. The present argument uses two equal weights and 2080. Neither estimate determines the order of $h(n)$ up to a constant multiplier.

## Replay

Install Lean 4.37.1 through Elan and use the exact Mathlib revision in the manifest. Run from the repository root with Python 3.10 or later.

~~~sh
lake exe cache get $(cat review/mathlib.txt)
lake --wfail build
lake env lean lean/ScaleAudit.lean
lake env leanchecker --fresh -v ScaleAudit
~~~

For the finite checks, 14 internal axiom checks, two final endpoint checks, four negative controls and three fresh replays, run `python3 verify.py --fresh` after the build. The verifier checks the roster for each audit and rejects any reported dependency outside `propext`, `Classical.choice` and `Quot.sound`. The clean source must compile before a negative control can pass. The new controls change the exponent denominator to one and replace the threshold at $n+1$ with the empty-set threshold. A rejected edit shows the supplied proof fails on the changed statement.

## Proof map

| Files | Review question |
|---|---|
| [Orthants](../lean/Orthants.lean) | Does one anchor produce a large set of points with a common mask? Are tied coordinates recovered in the second block? |
| [Rows](../lean/Rows.lean) and [Assembly](../lean/Assembly.lean) | Can different anchors maximize the two signs? Are the horizontal targets still allowed to come from the full row? |
| [FanLogs](../lean/FanLogs.lean) | Is the endpoint $16d^2$ included? Does restricting to a common class cost at most $11d$ bits? |
| [Unweighted](../lean/Unweighted.lean) | Does the recurrence absorb the interval width? This file proves the full induction including the empty first block. |
| [ElementaryDimension](../lean/Erdos539/ElementaryDimension.lean) and [Factorization](../lean/Erdos539/Factorization.lean) | Does the selected set have the required cardinality and dimension? Do prime exponents give exactly the required quotient count? |
| [Scale](../lean/Scale.lean) | Does eliminating the dimension give the claimed bound for all nonempty sets? Is the shift by one handled when zero is permitted? |

The [third-party record](../vendor/NOTICE.md) gives authors, license texts, source revisions, hashes and compatibility changes. The ported dependencies are Lean source files included in the replay. The project imports no conjecture declaration or conjectured estimate.
