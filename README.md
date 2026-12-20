# Gcd quotients in Erdős Problem 539

**Palomar comparison for [release v1.1.0](https://github.com/juankysoriano/erdos-539-fans/releases/tag/v1.1.0)** · [Juan Soriano](https://github.com/juankysoriano), project lead · New mathematics, formalization, checks and writing by OpenAI Codex (GPT-6).

[Statements](lean/FansChallenge.lean) · [Proofs](lean/FansSolution.lean) · [Four-page supplement](paper/scale.pdf) · [Sources and credit](formalization.yaml)

The comparison covers two lower bounds with exponent denominator **2080**. In the first, the inputs are all ordered pairs of a nonempty finite set of positive integers. In the second, zero is permitted. A set of size $n+1$ with $n\ge1$ then has at least $n$ positive elements, so we apply the formula with $n$ in the bound. Natural-number division evaluates $0/0$ to zero in Lean.

The project includes the proofs. The two deliberate placeholders are confined to the separate statement file that Comparator reads. The solution imports the proved development and has no dependency on that statement file. This branch uses Lean 4.37.1 and the module system. The attached papers describe the original releases. The proof with 184 and the cited upper bound are outside the comparison. Novelty is unknown.

## Result

Given a set of $n$ positive integers, how few distinct numbers $a/\gcd(a,b)$ can appear as $a,b$ range over the set? Write $h(n)$ for that minimum. For every $n\ge1$ we obtain the following estimate with $C=184$ in the paper and $C=2080$ in the Lean proof.

$$
 h(n)\ \ge\ \sqrt{n/2}\ 2^{\sqrt{(\log_2 n)/C}} .
$$

Together with the upper bound of [Schmitt et al., Appendix A](https://arxiv.org/pdf/2607.09474#page=11), this proves [Conjecture 1.5 of Sarfraz and Ahmed](https://github.com/sarimsarfraz/erdos539-results/blob/3d11824d437fb9d4e8a11d93a18145404573bf74/paper/main.tex#L156-L160).

$$
 \log\!\big(h(n)/\sqrt n\big)=\Theta(\sqrt{\log n}).
$$

**Scope.** This is a proposed proof of the conjecture about the logarithmic correction and a partial result on [Erdős Problem 539](https://www.erdosproblems.com/539). [Erdős, 1973, §5](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=9) requested improved bounds and discussed a limit which Schmitt et al. have since determined. The [Formal Conjectures version](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/539.lean) asks for the order of $h(n)$ up to a constant multiplier. That question and the leading constant in the logarithmic correction remain open here. Section 6 covers the convention allowing zero.

## How the proofs work

Prime-exponent vectors turn the quotient into a coordinatewise positive difference. Fix an anchor and count the distinct positive differences going forwards and backwards. The two maxima over anchors may occur at opposite ends of the set. We use a weighted product of the maxima.

For a fixed pattern of coordinate signs, split points into rows and columns. Group points by the ratio of the two fan sizes in their row. The lower half of a group gives an upper bound on the maxima in a large row. The upper half gives a lower bound that holds throughout a large column. Changing the weight of the two signs makes up for a small group. This proves a dimension bound with the sharp exponent of [Sarfraz and Ahmed](https://doi.org/10.5281/zenodo.23481037) and loss $2^{7d}$.

A compression argument finds a large projection onto a small number of original coordinates. It uses two reflected input sets and the disjoint cells from the proof of [Sarfraz and Ahmed, Theorem 7.1](https://github.com/sarimsarfraz/erdos539-results/blob/3d11824d437fb9d4e8a11d93a18145404573bf74/paper/main.tex#L379-L405).

The [formal proof](review/scale.md) uses equal weights and groups the points by two integers. It trades a smaller exponent in fixed dimension for a uniform bound without an extra logarithmic factor in the exponent. The last step applies the elementary dimension estimate in the [Lean development of Sarfraz and Ahmed](https://doi.org/10.5281/zenodo.23481106).

## Verification

| Claim | Evidence |
| --- | --- |
| Explicit lower bound with $C=2080$ | [Complete Lean proof for positive integers and the corresponding zero-inclusive bound](lean/Scale.lean#L156-L180) |
| Stronger lower bound with $C=184$ | [Written proof](paper/fans.pdf) with [Lean checks of selected steps](review/README.md) |
| Matching upper scale | [Schmitt et al., Appendix A](https://arxiv.org/pdf/2607.09474#page=11) and the exposition in Section 7 of the article |
| The order of the logarithmic correction | Combine the lower bound with the cited upper bound. This last comparison is written. |

Use Lean 4.37.1 with Elan and Python 3.10 or later. From the repository root run

~~~sh
lake exe cache get $(cat review/mathlib.txt)
lake --wfail build
python3 verify.py --fresh
~~~

For just the finite tests, run `python3 review/check.py`. The [supplement guide](review/scale.md) maps the formal proof to the code and describes the new negative controls. The [original guide](review/README.md) covers the weighted proof. See the [verification output](evidence/scale.txt). Checks on finite examples do not establish an asymptotic inequality.

## Credit and citation

Juan Soriano initiated and directs the project. OpenAI Codex (GPT-6) developed the new argument, formalization, tests and papers. The dimension reduction and integer encoding build on the [credited work](vendor/NOTICE.md) of Sarim Sarfraz, Wali Ahmed, Kenta Kitamura and the Formal Conjectures Authors. Separate Codex work contributed to the proofs and internal review. No personal proof check by Juan, external endorsement, human peer review or priority claim is implied. Corrections and dated references are welcome.

Please cite the [versioned release](https://github.com/juankysoriano/erdos-539-fans/releases/tag/v1.1.0) with the contribution statement. The articles, TeX and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE). See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE).
