/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Proof and code by OpenAI Codex (GPT-6).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Logarithmic inequalities in the weighted fan induction and final projection.
All quantities standing for logarithms in the paper have base two. -/

namespace GcdFans

/-- Absorb the choice of a ratio class and two median halves.
Here x is log N, a and b are the two log maxima, m is log class size,
h is the logarithm of the median, and R is the absolute bin index. -/
theorem weighted_step {p s d u v w η ε β α a b x R m h : ℝ}
    (hd : d = p+s) (hp : 1 ≤ p) (hs : 1 ≤ s)
    (huv : v ≤ u) (ht : 1 ≤ u+v) (htu : u+v ≤ 2)
    (hw : (1+u+v)*w ≤ u+v) (he : 0 ≤ ε) (hη : 0 ≤ η)
    (hβ : β ≤ 1/2-4*ε) (hα : 1/2-ε ≤ α)
    (hab : b ≤ a) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hbin : x-d-3*s-5-η*R ≤ m)
    (hrow : -7*p-1+2*η*R+u*(m-1-b) ≤ h)
    (hcol : h-1-7*s+v*(m-1-a) ≤ β*a+(1-β)*b) :
    w*x-7*d ≤ α*a+(1-α)*b := by
  have ht0 : 0 ≤ u+v := by linarith
  have hcost : 2 + (u+v)*(d+3*s+6) ≤ 7*d*(u+v) := by
    have hc : 2 ≤ 7*d-(d+3*s+6) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hc)]
  have hwgt : β+v ≤ α*(1+u+v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hα) ht0,
      mul_nonneg (sub_nonneg.mpr htu) he]
  have work : (u+v)*x - 7*d*(1+u+v) ≤ (β+v)*a+(1-β+u)*b := by
    have hr := mul_nonneg (sub_nonneg.mpr htu) (mul_nonneg hη hR)
    have hm := mul_le_mul_of_nonneg_left hbin ht0
    linarith only [hm, hr, hrow, hcol, hcost, hd]
  have out : (1+u+v)*(w*x-7*d) ≤ (1+u+v)*(α*a+(1-α)*b) := by
    linarith only [work, mul_le_mul_of_nonneg_right hw hx,
      mul_nonneg (sub_nonneg.mpr hwgt) (sub_nonneg.mpr hab)]
  exact le_of_mul_le_mul_left out (by linarith)

/-- The last estimate before exponentiation. The dimension is at most T,
the loss in log cardinality is at most 4T, and 4d−2 is the reciprocal gain
allowed by the dimension estimate. -/
theorem projection_budget {X T d u m Q : ℝ}
    (hx : 0 ≤ X) (ht : 1 ≤ T) (hk : T = 1+2*Q-X)
    (hd : 1 ≤ d) (hdT : d ≤ T)
    (hu : 1/2 ≤ u) (hu' : u ≤ 1) (gain : 1 ≤ (4*d-2)*(u-1/2))
    (hm : X-4*T ≤ m) (hq : u*m-7*d ≤ Q) :
    X ≤ 46*T^2 := by
  have ht0 : 0 ≤ T := by linarith
  have h1 : (u-1/2)*X ≤ 23/2*T := by
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ u by linarith),
      mul_le_mul_of_nonneg_right hu' ht0, hq, hk, hdT]
  calc
    X ≤ ((4*d-2)*(u-1/2))*X := by simpa using mul_le_mul_of_nonneg_right gain hx
    _ = (4*d-2)*((u-1/2)*X) := mul_assoc _ _ _
    _ ≤ (4*d-2)*(23/2*T) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ 46*T^2 := by nlinarith [mul_le_mul_of_nonneg_right hdT ht0]

end GcdFans
