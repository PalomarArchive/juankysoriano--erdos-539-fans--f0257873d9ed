# Sources of the Lean dependencies

The 22 files in [lean/Erdos539](../lean/Erdos539) are a subset of [Sarim Sarfraz and Wali Ahmed, *Gcd quotients and positive differences*, Lean sources](https://github.com/sarimsarfraz/erdos539-results/tree/3d11824d437fb9d4e8a11d93a18145404573bf74/Erdos539) ([software DOI](https://doi.org/10.5281/zenodo.23481106), [paper DOI](https://doi.org/10.5281/zenodo.23481037)). The original copyright headers are retained.

* [Authors and citation](upstream.cff) · [License](Sarfraz-Ahmed-Apache-2.0.txt) · [Original SHA-256 manifest](ORIGINAL_SHA256SUMS)
* [Upstream notices](UPSTREAM_NOTICES.md) · [Kitamura license](Kitamura-Apache-2.0.txt)
* The adapted sources include work by Kenta Kitamura and definitions by the Formal Conjectures Authors, distributed under Apache-2.0. The upstream notices refer to the layout of the complete original project. This subset includes no PFR source files. Mathlib is a separate pinned dependency.
* OpenAI Codex (GPT-6), working for the project led by Juan Soriano, first updated seven files for Lean 4.34.1 and marked them in their headers. The affected files were ElementaryDimension.lean, Factorization.lean, PositiveDiff.lean, Restricted.lean, ScalarConvolution.lean, TensorConvolution.lean, Threshold.lean. The changes concern imports, decidable equality instances and proof syntax. For the Lean 4.37.1 comparison all 22 files also receive module headers and public export annotations. No statements were strengthened by those changes.
* The entry point [lean/Erdos539.lean](../lean/Erdos539.lean) is a new import list for this subset. The [v1.0.0 release](https://github.com/juankysoriano/erdos-539-fans/releases/tag/v1.0.0) does not bundle this port. Its audit has a narrower scope.

The manifest records the original bytes at commit `3d11824d437fb9d4e8a11d93a18145404573bf74`, before compatibility edits. Compare against that tree to review the changes.
