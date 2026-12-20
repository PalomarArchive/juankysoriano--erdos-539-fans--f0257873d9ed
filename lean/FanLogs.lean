/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Proof and code by OpenAI Codex (GPT-6).
-/
module

public import Rows
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact logarithmic inequalities for the finite fan argument. -/

namespace GcdFans

open Finset
open scoped Classical
noncomputable section

def lg (n : ℕ) : ℝ := Real.log n / Real.log 2

theorem twoLog : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem lg_pos {n : ℕ} (h : 1 < n) : 0 < lg n :=
  div_pos (Real.log_pos (by exact_mod_cast h)) twoLog

@[simp] theorem lg_one : lg 1 = 0 := by simp [lg]

theorem lg_nonneg {n : ℕ} (h : 0 < n) : 0 ≤ lg n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from h))) twoLog.le

theorem lg_mono {m n : ℕ} (hp : 0 < m) (h : m ≤ n) : lg m ≤ lg n :=
  div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast h)) twoLog.le

theorem lg_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    lg (m*n) = lg m + lg n := by
  simp only [lg, Nat.cast_mul, Real.log_mul
    (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0) (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0),
    add_div]

theorem lg_two_pow (n : ℕ) : lg (2 ^ n) = n := by
  simp only [lg, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_div_cancel_right₀ _ twoLog.ne'

theorem lg_of_mul_bound {m n l : ℕ} (hp : 0 < m) (h : m ≤ n * l) :
    lg m ≤ lg n + lg l := by
  have pn : 0 < n := Nat.pos_of_mul_pos_right (hp.trans_le h)
  have pl : 0 < l := Nat.pos_of_mul_pos_left (hp.trans_le h)
  exact (lg_mono hp h).trans_eq (lg_mul pn pl)

theorem lg_of_pow_bound {m n k : ℕ} (hp : 0 < m) (h : m ≤ 2 ^ k * n) :
    lg m ≤ (k : ℝ) + lg n := by
  rw [← lg_two_pow]
  exact lg_of_mul_bound hp h

def bin (k N n : ℕ) := ⌊(k : ℝ) * lg n / lg N⌋₊

theorem bin_range {k N n : ℕ} (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N) :
    bin k N n ≤ k := by
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (lg_pos hN)]
  exact mul_le_mul_of_nonneg_left (lg_mono hn hu) (by positivity)

theorem bin_gap {k N m n : ℕ} (hk : 0 < k) (hN : 1 < N) (hn : 0 < n)
    (he : bin k N m = bin k N n) :
    lg m ≤ lg n + lg N / k := by
  have hw := lg_pos hN
  have ht := Nat.lt_floor_add_one ((k : ℝ) * lg m / lg N)
  have hl := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg k) (lg_nonneg hn)) hw.le)
  unfold bin at he
  rw [he] at ht
  have diff : (k : ℝ) * lg m / lg N - k * lg n / lg N ≤ 1 := by linarith
  rw [← sub_div, div_le_iff₀ hw] at diff
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← sub_le_iff_le_add', le_div_iff₀ hk']
  linarith


theorem overhead {d : ℕ} (hd : 2 ≤ d) :
    2^(d+1) * ((16*d^2+1)*(16*d^2+1)) ≤ 2^(11*d) := by
  have hd2 : d < 2 ^ d := Nat.lt_two_pow_self
  have hed : 16*d^2+1 ≤ 2^(5+2*d) := by
    rw [pow_add, Nat.mul_comm 2 d, pow_mul]
    have hsq := Nat.pow_le_pow_left (show d + 1 ≤ 2^d from hd2) 2
    norm_num
    nlinarith
  calc
    _ ≤ 2^(d+1) * (2^(5+2*d) * 2^(5+2*d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hed hed)
    _ = 2^(d+1+(5+2*d+(5+2*d))) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable {ι κ Y : Type*}

theorem large_rectangle_class {E : Finset ((ι → ℝ) × Y)} (hE : E.Nonempty)
    {N d : ℕ} (hN : 1 < N) (hd : 2 ≤ d)
    (hu : E.card ≤ N) (hl : N ≤ 2^(d+1) * E.card) :
    ∃ T : Finset ((ι → ℝ) × Y), T.Nonempty ∧ T ⊆ E ∧
       N ≤ 2^(11*d) * T.card ∧
       ∀ z ∈ T, ∀ w ∈ T, ∀ t : Bool,
         lg (localSize E z t) ≤ lg (localSize E w t) + lg N / (16 * (d : ℝ)^2) := by
  let k := 16*d^2
  have hk : 0 < k := by
    unfold k
    have : 0 < d := by omega
    positivity
  let code := fun z => (bin k N (localSize E z true),bin k N (localSize E z false))
  obtain ⟨v,hv,hbig⟩ := big_fiber hE code
  let T := E.filter fun z => code z = v
  obtain ⟨a,ha,hea⟩ := mem_image.mp hv
  have sup : E.image code ⊆ range (k+1) ×ˢ range (k+1) := by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    have r (t : Bool) : bin k N (localSize E b t) ∈ range (k+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (bin_range hN (local_pos hb t) ((local_le _ _ _).trans hu)))
    exact mem_product.mpr ⟨r true,r false⟩
  have hcard := card_le_card sup
  rw [card_product,card_range] at hcard
  refine ⟨T,⟨a,mem_filter.mpr ⟨ha,hea⟩⟩,filter_subset _ _,?_,?_⟩
  · have hs : N ≤ 2^(d+1)*((E.image code).card*T.card) := hl.trans (Nat.mul_le_mul_left _ hbig)
    rw [← Nat.mul_assoc] at hs
    exact hs.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hcard).trans (overhead hd)))
  · intro z hz w hw t
    have hvw : code z = code w := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    have hbin : bin k N (localSize E z t) = bin k N (localSize E w t) := by
      cases t
      · exact congrArg Prod.snd hvw
      · exact congrArg Prod.fst hvw
    simpa only [k,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
      bin_gap hk hN (local_pos (mem_filter.mp hw).1 t) hbin

theorem combine_fans {T E : Finset ((ι → ℝ) × (κ → ℝ))}
    (hTE : T ⊆ E) {x y} (hR : (row T y).Nonempty) (hV : (col T x).Nonempty)
    {e : ℝ} (t : Bool)
    (close : ∀ z ∈ T, ∀ w ∈ T, lg (localSize E z t) ≤ lg (localSize E w t) + e) :
    lg (peak (row T y) (cut t)) + lg (peak (col T x) (cut t)) ≤
      lg (peak E (both (cut t) (cut t))) + e := by
  obtain ⟨z,hz,hrow⟩ := row_upper hTE hR t
  obtain ⟨w,hw,hcol⟩ := col_lower hTE hV t
  have a := (lg_mono (peak_pos hR _) hrow).trans (close z hz w hw)
  have f := local_pos (hTE hw) t
  have g := peak_pos hV (cut t)
  have b := lg_mono (Nat.mul_pos f g) hcol
  rw [lg_mul f g] at b
  linarith

end
end GcdFans
