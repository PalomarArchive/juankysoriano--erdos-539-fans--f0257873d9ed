/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Proof and code by OpenAI Codex (GPT-6).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# A lower bound for distinct gcd quotients

For positive inputs the number of distinct quotients exceeds the
square-root scale by a factor exponential in the square root of the
logarithm, up to explicit constants. The second version also permits zero.

This is the lower-bound direction of Sarfraz and Ahmed's Conjecture 1.5
about the scale of the logarithmic correction in Erdős Problem 539.
The background upper construction and the comparison up to constant factors
for the original minimum itself are outside these declarations.
-/

namespace Palomar539

/-- For every nonempty finite set of positive integers, a lower bound for
the number of distinct quotients from all ordered pairs, including the diagonal.
The square root, logarithm and power of two in the bound are real. -/
theorem positive_lower {A : Finset ℕ} (hA : A.Nonempty) (hp : ∀ a ∈ A, 0 < a) :
    Real.sqrt ((A.card : ℝ) / 2) *
      (2 : ℝ) ^ Real.sqrt ((Real.log A.card / Real.log 2) / 2080) ≤
    (((A ×ˢ A).image fun p => p.1 / Nat.gcd p.1 p.2).card : ℝ) := by
  sorry

/-- When zero is permitted, any set of cardinality n + 1 contains at least
n positive integers. The estimate uses n in the lower bound. On natural
numbers Lean evaluates zero divided by zero as zero. -/
theorem including_zero {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (hA : A.card = n + 1) :
    Real.sqrt ((n : ℝ) / 2) *
      (2 : ℝ) ^ Real.sqrt ((Real.log n / Real.log 2) / 2080) ≤
    (((A ×ˢ A).image fun p => p.1 / Nat.gcd p.1 p.2).card : ℝ) := by
  sorry

end Palomar539
