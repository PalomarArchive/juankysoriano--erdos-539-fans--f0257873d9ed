/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Proof and code by OpenAI Codex (GPT-6).
-/
module

public import FanLogs

@[expose] public section

/-! A direct quantitative variant. Power intervals for the two fan sizes
let us afford a small extra exponent loss at each split. -/

namespace GcdFans

open Finset
open scoped Classical
noncomputable section

def slope (d : ℝ) : ℝ := 1/2 + 1/(8*d-4)

theorem slope_bounds {d : ℝ} (hd : 1 ≤ d) :
    1/2 ≤ slope d ∧ slope d ≤ 1 := by
  have hp : 0 < 8*d-4 := by linarith
  unfold slope
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have : 1/(8*d-4) ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
    linarith

theorem slope_antitone {p s : ℝ} (hp : 1 ≤ p) (hps : p ≤ s) :
    slope s ≤ slope p := by
  unfold slope
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem slope_split {d p s : ℝ} (hp : 1 ≤ p) (hs : 1 ≤ s) (hd : d = p + s) :
    (1 + (slope p + slope s))*slope d + 1/(16*d^2) ≤ slope p + slope s := by
  have hd' : 2 ≤ d := by linarith
  have hx : 0 < d := by linarith
  have h1 : 0 < 8*p-4 := by linarith
  have h2 : 0 < 8*s-4 := by linarith
  have h3 : 0 < 8*d-4 := by linarith
  have h4 : 0 < 2*d-2 := by linarith
  have h5 : 0 < d-1 := by linarith
  have h6 : 0 < d*8-4 := by linarith
  have h7 : 0 < 2*d-1 := by linarith
  have h8 : 0 < d*2-1 := by linarith
  have ht : 1 + 1/(2*d-2) ≤ slope p + slope s := by
    unfold slope
    suffices h : 1/(2*d-2) ≤ 1/(8*p-4) + 1/(8*s-4) by linarith
    field_simp
    rw [hd]
    nlinarith [sq_nonneg (p-s)]
  have hw : (1 + (1 + 1/(2*d-2)))*slope d + 1/(16*d^2) ≤ 1 + 1/(2*d-2) := by
    unfold slope
    field_simp
    nlinarith
  have h0 := (slope_bounds (show 1 ≤ d by linarith)).2
  linarith only [hw, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h0)]

theorem unweighted_step {d p s a b m x h v : ℝ}
    (hp : 1 ≤ p) (hps : p ≤ s) (hd : d = p+s)
    (hx : 0 ≤ x) (hba : b ≤ a) (hm : x-11*d ≤ m)
    (hr : slope p * (m-b) - 11*p ≤ h)
    (hv : slope s * (m-a) - 11*s ≤ v)
    (hc : h+v ≤ (a+b)/2 + x/(16*d^2)) :
    slope d*x - 11*d ≤ (a+b)/2 := by
  have hs := hp.trans hps
  have htotal : 0 ≤ slope p + slope s := by
    linarith [(slope_bounds hp).1, (slope_bounds hs).1]
  have hprod := mul_le_mul_of_nonneg_left hm htotal
  have hspl := mul_le_mul_of_nonneg_right (slope_split hp hs hd) hx
  have hor := mul_nonneg (sub_nonneg.mpr (slope_antitone hp hps)) (sub_nonneg.mpr hba)
  have he : x/(16*d^2) = 1/(16*d^2)*x := by ring
  apply le_of_mul_le_mul_left _ (show 0 < 1+(slope p + slope s) by linarith)
  linarith only [hc,he,hr,hv,hd,hprod,hspl,hor]

universe u

variable {ι κ : Type u}

def avg (F : Finset (ι → ℝ)) : ℝ :=
  (lg (peak F (cut true)) + lg (peak F (cut false))) / 2

theorem avg_oriented (F : Finset (ι → ℝ)) (t : Bool) :
    avg F = (lg (peak F (cut t)) + lg (peak F (cut (!t)))) / 2 := by
  cases t
  · exact congrArg (· / 2) (add_comm _ _)
  · rfl

def pairAvg (E : Finset ((ι → ℝ) × (κ → ℝ))) : ℝ :=
  (lg (peak E (both (cut true) (cut true))) +
   lg (peak E (both (cut false) (cut false)))) / 2

theorem avg_join {T E : Finset ((ι → ℝ) × (κ → ℝ))}
    (hsub : T ⊆ E) {x y} (hR : (row T y).Nonempty) (hV : (col T x).Nonempty)
    {e : ℝ} (close : ∀ z ∈ T, ∀ w ∈ T, ∀ t,
     lg (localSize E z t) ≤ lg (localSize E w t) + e) :
    avg (row T y) + avg (col T x) ≤ pairAvg E + e := by
  have one (t : Bool) := combine_fans hsub hR hV (e := e) t
    (fun z hz w hw => close z hz w hw t)
  unfold avg pairAvg
  linarith only [one true,one false]

def FanEstimate (d : ℕ) :=
  ∀ {ι : Type u} [Fintype ι], Fintype.card ι = d →
    ∀ F : Finset (ι → ℝ), F.Nonempty → slope d * lg F.card - 11 * d ≤ avg F

theorem product_step [Fintype ι] [Fintype κ] {d p s N A B : ℕ}
    (hp : 0 < p) (hps : p ≤ s) (hd : d = p + s) (hN : 1 < N)
    (hi : Fintype.card ι = p) (hj : Fintype.card κ = s)
    (ihp : FanEstimate.{u} p) (ihs : FanEstimate.{u} s)
    (E : Finset ((ι → ℝ) × (κ → ℝ))) (he : E.Nonempty)
    (hu : E.card ≤ N) (hl : N ≤ 2^(d+1)*E.card)
    (hx : (E.image Prod.fst).card ≤ A) (hy : (E.image Prod.snd).card ≤ B)
    (hba : B ≤ A)
    (hb : pairAvg E ≤ (lg A + lg B) / 2) :
    slope d * lg N - 11 * d ≤ (lg A + lg B) / 2 := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨T,ht,hsub,hnum,hclose⟩ := large_rectangle_class he hN hd2 hu hl
  obtain ⟨y,hR,hr⟩ := many_row ht
  obtain ⟨x,hC,hc⟩ := many_col ht
  have hr' : T.card ≤ (T.image Prod.snd).card * (row T y).card := by
    convert hr using 1
    congr
    apply Subsingleton.elim
  have hc' : T.card ≤ (T.image Prod.fst).card * (col T x).card := by
    convert hc using 1
    congr
    apply Subsingleton.elim
  have hpos := card_pos.mpr ht
  have hrlog : lg T.card ≤ lg B + lg (row T y).card :=
    lg_of_mul_bound hpos (hr'.trans (Nat.mul_le_mul_right _
      ((card_le_card (image_subset_image hsub)).trans hy)))
  have hclog : lg T.card ≤ lg A + lg (col T x).card :=
    lg_of_mul_bound hpos (hc'.trans (Nat.mul_le_mul_right _
      ((card_le_card (image_subset_image hsub)).trans hx)))
  have hbound := lg_of_pow_bound (by omega : 0 < N) hnum
  push_cast at hbound
  have hneB : 0 < B := (card_pos.mpr (he.image Prod.snd)).trans_le hy
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs' : (1 : ℝ) ≤ s := hp'.trans (by exact_mod_cast hps)
  apply unweighted_step (s := s) (h := avg (row T y)) (v := avg (col T x)) (m := lg T.card)
      hp' (by exact_mod_cast hps) (by exact_mod_cast hd) (lg_nonneg (by omega))
      (lg_mono hneB hba) (by linarith)
  · have ri := ihp hi _ hR
    have hu : 0 ≤ slope p := by linarith [(slope_bounds hp').1]
    linarith only [ri, mul_le_mul_of_nonneg_left hrlog hu]
  · have ci := ihs hj _ hC
    have hu : 0 ≤ slope s := by linarith [(slope_bounds hs').1]
    linarith only [ci, mul_le_mul_of_nonneg_left hclog hu]
  · exact (avg_join hsub hR hC hclose).trans (add_le_add_left hb _)

theorem compare_parts [Fintype ι] [DecidableEq ι] {F E : Finset (ι → ℝ)}
    (hE : E.Nonempty) (hEF : E ⊆ F) (I : Finset ι) :
    pairAvg (E.image (parts I)) ≤ avg F := by
  let R := E.image (parts I)
  have he : R.Nonempty := hE.image _
  let _ : DecidableEq (ι → ℝ) := Classical.decEq _
  have each (b : Bool) :
      lg (@peak _ _ (Classical.decEq _) R (both (cut b) (cut b))) ≤ lg (peak F (cut b)) := by
    refine lg_mono (peak_pos he _) ?_
    convert parts_max hEF I b using 1 <;> congr
  unfold pairAvg avg
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · convert each true using 1
    congr
  · convert each false using 1
    congr

set_option maxHeartbeats 600000 in
theorem fan_estimate (d : ℕ) (hd : 1 ≤ d) : FanEstimate.{u} d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ι ft hi F hF
    let _ : DecidableEq (ι → ℝ) := Classical.decEq _
    let _ : DecidableEq ι := Classical.decEq _
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have nonneg (t : Bool) := lg_nonneg (peak_pos hF (cut t))
    by_cases hN : 1 < F.card
    swap
    · have h1 : F.card = 1 := by
        have := card_pos.mpr hF
        omega
      rw [h1, lg_one]
      unfold avg
      linarith [nonneg true,nonneg false]
    obtain ⟨t,ht⟩ : ∃ t : Bool, peak F (cut (!t)) ≤ peak F (cut t) := by
      rcases le_total (peak F (cut false)) (peak F (cut true)) with h|h
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    obtain ⟨a,ha,I,hI,E,hE,hEF,hsize,hm⟩ := common_mask hF t
    rw [hi] at hI hsize
    obtain ⟨hx,hy⟩ := parts_bounds hEF ha hm
    have bd : (E.image (parts I)).card = E.card := parts_card I
    have hsum : d = I.card + (Iᶜ).card := by rw [card_add_card_compl,hi]
    rw [avg_oriented F t]
    by_cases hp : I.card = 0
    · have hsec : ((E.image (parts I)).image Prod.snd).card = E.card := by
        rw [← bd]
        apply card_image_of_injOn
        intro u _ v _ h
        refine Prod.ext ?_ h
        funext i
        have hh := i.property
        exact False.elim ((Nat.ne_of_gt (card_pos.mpr (show I.Nonempty from ⟨_,hh⟩))) hp)
      rw [hsec] at hy
      have hh := lg_of_pow_bound (card_pos.mpr hF) hsize
      push_cast at hh
      have hy' : E.card ≤ peak F (cut (!t)) := by
        convert hy using 1
        congr
      have hB := lg_mono (card_pos.mpr hE) hy'
      have hA := lg_mono (card_pos.mpr hE) (hy'.trans ht)
      have hu := mul_le_mul_of_nonneg_right (slope_bounds hd').2 (lg_nonneg (card_pos.mpr hF))
      linarith only [hh,hA,hB,hu,hd']
    have hs : I.card ≤ (Iᶜ).card := by omega
    apply product_step (p := I.card) (s := (Iᶜ).card) (by omega) hs hsum hN
        (Fintype.card_coe I) (Fintype.card_coe Iᶜ)
        (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
        (E.image (parts I)) (hE.image _)
    · rw [bd]
      exact card_le_card hEF
    · rw [bd]
      exact hsize
    · convert hx using 1
      congr
    · convert hy using 1
      congr
    · exact ht
    · rw [← avg_oriented]
      exact compare_parts hE hEF I

open Erdos539Geometry in
theorem avg_le_posDiff {F : Finset (ι → ℝ)} (hF : F.Nonempty) :
    avg F ≤ lg (posDiff F).card := by
  have cmp (b : Bool) : lg (peak F (cut b)) ≤ lg (posDiff F).card := by
    refine lg_mono (peak_pos hF _) (Finset.sup_le ?_)
    intro a ha
    apply card_le_card
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    apply mem_posDiff.mpr
    cases b
    · exact ⟨a,ha,z,hz,rfl⟩
    · exact ⟨z,hz,a,ha,rfl⟩
  unfold avg
  linarith [cmp true, cmp false]

open Erdos539Geometry in
theorem geometric_lower {d : ℕ} (hd : 1 ≤ d) {F : Finset (Fin d → ℝ)} (hF : F.Nonempty) :
    slope d * lg F.card - 11 * d ≤ lg (posDiff F).card :=
  (fan_estimate d hd (Fintype.card_fin d) F hF).trans (avg_le_posDiff hF)

end
end GcdFans
