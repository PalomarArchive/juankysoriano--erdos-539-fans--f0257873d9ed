# The logarithmic correction in Erdős Problem 539

**Juan Soriano ([@juankysoriano](https://github.com/juankysoriano)), project lead** · 20 December 2026

Mathematics, Lean proofs, checks and writing by OpenAI Codex (GPT-6).

[Paper](paper/fans.pdf) · [TeX](paper/fans.tex) · [Review guide](review/README.md) · [Replay](evidence/replay.txt) · [Release](https://github.com/juankysoriano/erdos-539-fans/releases/tag/v1.0.0)

## Result

Given a set of $n$ positive integers, how few distinct numbers $a/\gcd(a,b)$ can appear as $a,b$ range over the set? Write $h(n)$ for that minimum. We prove that for every $n\ge1$,

$$
 h(n)\ \ge\ \sqrt{n/2}\ 2^{\sqrt{(\log_2 n)/184}} .
$$

Together with the upper bound of [Schmitt et al., Appendix A](https://arxiv.org/pdf/2607.09474#page=11), this proves [Conjecture 1.5 of Sarfraz and Ahmed](https://github.com/sarimsarfraz/erdos539-results/blob/3d11824d437fb9d4e8a11d93a18145404573bf74/paper/main.tex#L156-L160).

$$
 \log\!\big(h(n)/\sqrt n\big)=\Theta(\sqrt{\log n}).
$$

**Scope.** This is a proposed proof of the conjecture about the logarithmic correction and a partial result on [Erdős Problem 539](https://www.erdosproblems.com/539). [Erdős, 1973, §5](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=9) requested improved bounds and discussed a limit which Schmitt et al. have since determined. The [Formal Conjectures version](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/539.lean) asks for the order of $h(n)$ up to a constant multiplier. That question and the leading constant in the logarithmic correction remain open here. Section 6 covers the convention allowing zero.

## How the proof works

Prime-exponent vectors turn the quotient into a coordinatewise positive difference. Fix an anchor and count the distinct positive differences going forwards and backwards. The two maxima over anchors may occur at opposite ends of the set. We use a weighted product of the maxima.

For a fixed pattern of coordinate signs, split points into rows and columns. Group points by the ratio of the two fan sizes in their row. The lower half of a group gives an upper bound on the maxima in a large row. The upper half gives a lower bound that holds throughout a large column. Changing the weight of the two signs makes up for a small group. This proves a dimension bound with the sharp exponent of [Sarfraz and Ahmed](https://doi.org/10.5281/zenodo.23481037) and loss $2^{7d}$.

A compression argument finds a large projection onto a small number of original coordinates. It uses two reflected input sets and the disjoint cells from the proof of [Sarfraz and Ahmed, Theorem 7.1](https://github.com/sarimsarfraz/erdos539-results/blob/3d11824d437fb9d4e8a11d93a18145404573bf74/paper/main.tex#L379-L405).

## Verification

The full result is a written proof. Lean verifies the finite concatenation of outputs, the scalar induction step and the final numerical bound under their stated hypotheses. The choice of classes and median, the complete induction, the compression lemma and the passage to integers are proved in the paper. These parts have no end-to-end formal certificate in this version.

Use Lean 4.34.1 with Elan and Python 3.10 or later. From the repository root run

~~~sh
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Finset.Prod Mathlib.Basic.Real.Basic Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Finset.Max Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake --wfail build
python3 verify.py --fresh
~~~

For just the finite tests, run `python3 review/check.py`. The [review guide](review/README.md) maps the proof to the code and describes the negative controls. Checks on finite examples do not establish an asymptotic inequality.

## Credit and citation

Juan Soriano initiated and directs the project. OpenAI Codex (GPT-6) developed and wrote the mathematics, Lean code, tests and paper. Separate Codex work contributed to the proofs and internal review. No personal proof check by Juan, external endorsement, human peer review or priority claim is implied. Corrections and dated references are welcome.

Please cite the [versioned release](https://github.com/juankysoriano/erdos-539-fans/releases/tag/v1.0.0) with the contribution statement. The article, TeX and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE). See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE).
