# Checking the weighted proof from v1.0.0

For the complete Lean proof of the lower scale with constant 2080, read the [supplement guide](scale.md). The scope statements below concern the original article and its five audited declarations.

This release contains a written proof of the logarithmic correction scale conjectured by [Sarfraz and Ahmed](https://doi.org/10.5281/zenodo.23481037). The main comparison up to constant factors in $h(n)$ remains open here.

## How to read the proof

1. **Section 2.** Reflect the point set first, exchanging the signs when needed. Ties go in the second block. The two projections are bounded by different fans of the same anchor.
2. **Section 3.** Measure horizontal fans in the full row. The median is taken over a single ratio class. The large row in the lower half and the large column in the upper half can be selected independently. The coefficient $\gamma$ in the row differs from the coefficient $\beta$ used in the column. This change compensates for the cost of the ratio class.
3. **Section 4.** For each vertical output choose one witness row. Its entire horizontal fan is available. The concatenation uses the one-sided argument of [Sarfraz and Ahmed, Lemma 4.1](https://github.com/sarimsarfraz/erdos539-results/blob/3d11824d437fb9d4e8a11d93a18145404573bf74/paper/main.tex#L250-L264) separately in each sign. The maximizing vertical anchors may differ.
4. **Sections 5 and 6.** Compress the set and its reflection in the same order. Only the coordinates yet to be processed remain reflected, so the two compressed sets coincide. The projection comparison concerns cardinalities. Coordinatewise positive differences are taken after projecting the original set.
5. **Section 7.** Keep the constant in the upper construction as the dimension grows. The upper bound is due to [Schmitt et al.](https://arxiv.org/pdf/2607.09474#page=11).

## Formal checks

Use Lean 4.37.1 with the Mathlib revision in the manifest and Python 3.10 or later. Run the [commands at the root](../README.md#verification). To repeat the kernel checks individually, run

~~~sh
lake env leanchecker --fresh -v Assembly
lake env leanchecker --fresh -v Budget
lake env leanchecker --fresh -v Audit539
~~~

| Lean declaration in namespace GcdFans | What is established |
|---|---|
| [concatenate](../lean/Assembly.lean) | Counting each horizontal output over distinct vertical values works for arbitrary maps |
| [peak_transfer](../lean/Assembly.lean) | The column anchor can be chosen to maximize the vertical fan. Apply once per sign to obtain (7) |
| [signed_product](../lean/Assembly.lean) | The ordinary product of both inequalities for the positive-part maps. The weighted argument uses the inequalities separately |
| [weighted_step](../lean/Budget.lean) | Given the logarithmic class, median and column bounds, the last weighted induction inequality follows |
| [projection_budget](../lean/Budget.lean) | The numerical conclusion $X\le 46T^2$ follows from the inequalities in Section 6 |

In the weighted step, $x,a,b,m,h$ stand for $\log N,\log M_+,\log M_-,\log |T|,\log\lambda$, respectively. $R=|r|$, $u=u_p$, $v=u_s$ and $w=u_d$. In the projection budget, $m$ denotes log cardinality of the projected set and $Q=\log q$. All these logarithms have base two.

The [audit](../lean/Audit539.lean) reports the assumptions of each declaration. The verifier checks the roster and allows only the standard axioms of Lean. Two negative controls change a product factor and the quadratic budget in temporary copies. Each unaltered file must compile first. A failed check is never used as a proof of the opposite statement.

## Independent finite checks

The [Python script](check.py) uses the standard library. Run it without optimization so its assertions are active. It checks all nonempty subsets of the grids $3\times3$, $2\times2\times3$ and $\{0,1\}^4$, plus deterministic examples in higher dimensions and layered constructions. Every grid set is tested using a selected admissible anchor and mask. All admissible pairs of anchor and mask are tested on the planar grid. It checks median inequalities by exact integer powers in small dimensions. It also tests an alternative partition into a fixed number of intervals.

The compression and projection tests cover every nonempty subset of the two smaller grids. Independent quotient checks cover all nonempty subsets of the integers 1 through 12, including the effect of adjoining zero. The [recorded run](../evidence/replay.txt) lists the counts. No finite search is used to infer the asymptotic result.

## Building the paper

Compile the [source](../paper/fans.tex) from the paper directory with Tectonic or with XeLaTeX twice. The layout uses TeX Gyre Pagella. The mathematical article and TeX are under CC BY 4.0. The software is under Apache-2.0.
