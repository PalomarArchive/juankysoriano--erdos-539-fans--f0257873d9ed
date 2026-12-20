/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Proof and code by OpenAI Codex (GPT-6).
-/
module

public import Unweighted
public import Erdos539

@[expose] public section

/-! Dimension reduction followed by the two-sided fan estimate.
The explicit constant is weaker than in the weighted proof. -/

namespace GcdFans

open Finset
open scoped Classical
noncomputable section

open Erdos539Geometry

theorem dimension_cost {X T d Q m : ℝ} (ht : 1 ≤ T) (hk : T = 1+2*Q-X)
    (hd : 1 ≤ d) (hu : d ≤ 2*T) (hm : X-10*T ≤ m)
    (hb : slope d * m - 11*d ≤ Q) :
    X ≤ 520*T^2 := by
  have hw := slope_bounds hd
  have h0 : 0 ≤ slope d := by linarith
  have ht0 : 0 ≤ T := by linarith
  have cost : (slope d - 1/2)*X ≤ 65/2*T := by
    linarith only [mul_le_mul_of_nonneg_left hm h0, mul_le_mul_of_nonneg_right hw.2 ht0,
      hb,hk,hu]
  have hid : (8*d-4)*(slope d - 1/2) = 1 := by
    unfold slope
    rw [add_sub_cancel_left]
    exact mul_one_div_cancel (by linarith)
  calc
    X = (8*d-4)*((slope d - 1/2)*X) := by rw [← mul_assoc,hid,one_mul]
    _ ≤ (8*d-4)*(65/2*T) := mul_le_mul_of_nonneg_left cost (by linarith)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hu ht0]

theorem explicit_from_log {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {T C : ℝ} (hc : 0 < C) (ht : 0 ≤ T) (hk : T = 1+2*lg q-lg n)
    (h : lg n ≤ C*T^2) :
    Real.sqrt ((n : ℝ)/2) * (2 : ℝ)^Real.sqrt (lg n/(4*C)) ≤ q := by
  have he : Real.sqrt (lg n/(4*C)) ≤ T/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← Real.log_le_log_iff (by positivity) hq']
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by norm_num),
      Real.log_sqrt (by positivity), Real.log_div hp.ne' (by norm_num)]
  have he' : (lg n - 1)/2 + Real.sqrt (lg n/(4*C)) ≤ lg q := by linarith
  have hlow := mul_le_mul_of_nonneg_right he' twoLog.le
  have hlg (k : ℕ) : lg k * Real.log 2 = Real.log k := div_mul_cancel₀ _ twoLog.ne'
  linarith only [hlow, hlg q, hlg n]

theorem support_cost {K : ℝ} (hK : 1 ≤ K) :
    (extractionSupport (K^2) : ℝ) ≤ 2*(1 + Real.log K / Real.log 2) := by
  have hk : 0 < K := by linarith
  have h : 0 ≤ Real.log (2 * K^2) / Real.log 2 := by
    exact div_nonneg (Real.log_nonneg (by nlinarith)) twoLog.le
  apply (Nat.ceil_lt_add_one h).le.trans
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, div_self twoLog.ne']
  push_cast
  rw [mul_div_assoc]
  linarith

theorem extraction_cost {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {K : ℝ} (hk : 0 < K)
    (hb : (n : ℝ) / (1024 * K ^ 10) ≤ m) :
    lg n - 10*(1 + Real.log K / Real.log 2) ≤ lg m := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hma : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.log_le_log (by positivity) hb
  rw [Real.log_div hp.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),
    show (1024:ℝ) = 2^10 by norm_num,Real.log_pow,Real.log_pow] at h
  push_cast at h
  unfold lg
  have ht := twoLog
  field_simp
  linarith

theorem integer_size {ι : Type*} {F : Finset (ι → ℤ)} (hf : F.Nonempty) :
    F.card ≤ (integerDifferences F).card := by
  obtain ⟨a,ha⟩ := hf
  let f := fun z : ι → ℤ => fun i => z i - a i
  have inj : Function.Injective f := by
    intro x y he
    funext i
    exact sub_left_inj.mp (congrFun he i)
  have incl : F.image f ⊆ integerDifferences F := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(z,a),mem_product.mpr ⟨hz,ha⟩,rfl⟩
  exact (card_image_of_injective F inj).symm.trans_le (card_le_card incl)

theorem positive_difference_pos {ι : Type*} {F : Finset (ι → ℝ)} (hf : F.Nonempty) :
    0 < (posDiff F).card := by
  obtain ⟨a,ha⟩ := hf
  exact card_pos.mpr ⟨_,mem_posDiff.mpr ⟨a,ha,a,ha,rfl⟩⟩

theorem fan_dimension {d : ℕ} {F : Finset (Fin d → ℝ)} (hF : F.Nonempty)
    {n q : ℕ} (ht : 1 ≤ 1 + 2*lg q-lg n)
    (hu : (d : ℝ) ≤ 2*(1+2*lg q-lg n))
    (hm : lg n - 10*(1+2*lg q-lg n) ≤ lg F.card)
    (hQ : (posDiff F).card ≤ q) :
    lg n ≤ 520*(1+2*lg q-lg n)^2 := by
  by_cases hd : d = 0
  · subst d
    have hs : F.card = 1 :=
      le_antisymm (Finset.card_le_one_iff.mpr fun _ _ => Subsingleton.elim _ _) (card_pos.mpr hF)
    rw [hs,lg_one] at hm
    nlinarith
  · exact dimension_cost (d := d) ht rfl (by exact_mod_cast (show 1 ≤ d by omega))
      hu hm ((geometric_lower (by omega) hF).trans (lg_mono (positive_difference_pos hF) hQ))

theorem integer_scale {ι : Type*} [Fintype ι] {F : Finset (ι → ℤ)} (hf : F.Nonempty)
    {q : ℕ} (hD : (integerDifferences F).card ≤ q^2)
    (hQ : (integerPositiveDifferences F).card ≤ q) :
    Real.sqrt ((F.card : ℝ)/2) * (2 : ℝ)^Real.sqrt (lg F.card / 2080) ≤ q := by
  have hn := card_pos.mpr hf
  have hN : F.card ≤ q^2 := (integer_size hf).trans hD
  have hq : 0 < q := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    rw [this,show (0:ℕ)^2 = 0 by decide] at hN
    exact hn.not_ge hN
  have hn' : 0 < (F.card : ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  let K := (q : ℝ)^2 / F.card
  have hk : 1 ≤ K := by
    unfold K
    rw [le_div_iff₀ hn', one_mul]
    exact_mod_cast hN
  have eq : 1+Real.log K / Real.log 2 = 1+2*lg q-lg F.card := by
    unfold K lg
    rw [Real.log_div (by positivity) hn'.ne',Real.log_pow]
    push_cast
    ring
  have ht : 1 ≤ 1+2*lg q-lg F.card := by
    rw [← eq]
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hk) twoLog.le)
  have hb : ((integerDifferences F).card : ℝ) ≤ K * F.card := by
    unfold K
    rw [div_mul_cancel₀ _ hn'.ne']
    exact_mod_cast hD
  obtain ⟨d,hd,B,hB,hsize,hpos,_⟩ := exists_elementary_integer_dimension_subset F hf hk hb
  have hu := (show (d : ℝ) ≤ extractionSupport (K^2) by exact_mod_cast hd).trans (support_cost hk)
  have hm := extraction_cost hn (card_pos.mpr hB) (by linarith : 0 < K) hsize
  rw [eq] at hu hm
  have hx := fan_dimension hB ht hu hm (hpos.trans hQ)
  have h := explicit_from_log hn hq (by norm_num : (0 : ℝ) < 520) (by linarith :
    0 ≤ 1+2*lg q-lg F.card) rfl hx
  norm_num only [show (4:ℝ)*520 = 2080 by norm_num] at h
  exact h

/-- The order of the logarithmic correction in the positive integer problem.
This standalone form unfolds the cardinality and the base-two logarithm. -/
theorem cofactor_scale {A : Finset ℕ} (hA : A.Nonempty) (hp : ∀ a ∈ A, 0 < a) :
    Real.sqrt ((A.card : ℝ)/2) *
      (2 : ℝ)^Real.sqrt ((Real.log A.card / Real.log 2) / 2080) ≤
    (((A ×ˢ A).image fun p => p.1 / Nat.gcd p.1 p.2).card : ℝ) := by
  have hc := integerExponentSet_card hp
  have hf : (integerExponentSet A).Nonempty := card_pos.mp (hc.symm ▸ card_pos.mpr hA)
  have he := integer_scale hf (integerDifferences_integerExponentSet_card_le hp)
    (integerPositiveDifferences_integerExponentSet_card hp).le
  rw [hc] at he
  exact he

/-- The catalogue definition allows zero. Removing at most one element
suffices for the same logarithmic scale. -/
theorem threshold_scale {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((n : ℝ)/2) * (2 : ℝ)^Real.sqrt ((Real.log n / Real.log 2) / 2080) ≤
      Erdos539.cofactorThreshold (n+1) := by
  obtain ⟨A,ha,hq⟩ := Erdos539.cofactorThreshold_attained (n+1)
  have hne := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨B,hba,hb,hp⟩ := Erdos539.positive_subset_pred hne
  have hc : B.card = n := by omega
  have h := cofactor_scale (card_pos.mp (show 0 < B.card by omega)) hp
  rw [hc] at h
  have hm := (card_le_card (Erdos539.cofactors_mono hba)).trans_eq hq
  exact h.trans (Nat.cast_le.mpr hm)

end
end GcdFans
