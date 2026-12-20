/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Proof and code by OpenAI Codex (GPT-6).
-/
module

public import Assembly
public import Mathlib.Data.Fintype.Powerset
public import Erdos539.Fibers
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! Selection of a large sign mask with at most half the coordinates.
We use strict inequalities on one side and keep ties on the other side. -/

namespace GcdFans

open Finset
open scoped Classical
noncomputable section

variable {X Y ι κ : Type*}

theorem big_fiber [DecidableEq Y] {E : Finset X} (hE : E.Nonempty) (f : X → Y) :
    ∃ b ∈ E.image f, E.card ≤ (E.image f).card * (E.filter fun x => f x = b).card := by
  let count (b : Y) := (E.filter fun x => f x = b).card
  obtain ⟨b,hb,h⟩ := Finset.exists_mem_eq_sup (E.image f) (hE.image _) count
  refine ⟨b,hb,?_⟩
  calc
    _ = ∑ i ∈ E.image f, count i := Finset.card_eq_sum_card_image f E
    _ ≤ ∑ _i ∈ E.image f, count b := sum_le_sum fun i hi => by
        rw [← h]
        exact le_sup (f := count) hi
    _ = _ := by simp [count]

theorem peak_pos {F : Finset X} (hF : F.Nonempty) (f : X → X → Y) :
    0 < peak F f := by
  obtain ⟨x,hx⟩ := hF
  exact (Finset.card_pos.mpr ((show F.Nonempty from ⟨x,hx⟩).image (f x))).trans_le
    (peak_bound f hx)

theorem peak_le_size {F : Finset X} (f : X → X → Y) :
    peak F f ≤ F.card :=
  Finset.sup_le fun _ _ => card_image_le

theorem large_outdegree (F : Finset X) (hF : F.Nonempty) (P : X → X → Prop) [DecidableRel P]
    (ht : ∀ a z, P a z ∨ P z a) :
    ∃ a ∈ F, F.card ≤ 2 * (F.filter (P a)).card := by
  let choices (a : X) := (F.filter (P a)).card
  let R := (F ×ˢ F).filter fun z => P z.1 z.2
  have hcard : R.card = ∑ a ∈ F, choices a := by
    simp only [R, choices, Finset.card_filter, Finset.sum_product]
  have low : (F ×ˢ F).card ≤ 2 * R.card := by
    have sub : F ×ˢ F ⊆ R ∪ R.image Prod.swap := by
      rintro ⟨a,z⟩ hx
      rcases ht a z with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      · have hx' : (z,a) ∈ F ×ˢ F := by
          exact mem_product.mpr ⟨(mem_product.mp hx).2,(mem_product.mp hx).1⟩
        exact mem_union_right _ (mem_image.mpr ⟨(z,a),mem_filter.mpr ⟨hx',h⟩,rfl⟩)
    rw [two_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  obtain ⟨a,ha,hm⟩ := Finset.exists_mem_eq_sup F hF choices
  refine ⟨a,ha,?_⟩
  have up : ∑ i ∈ F, choices i ≤ F.card * choices a := by
    calc
      _ ≤ ∑ _i ∈ F, choices a := sum_le_sum fun i hi => by
        rw [← hm]
        exact le_sup (f := choices) hi
      _ = _ := by simp
  rw [card_product, hcard] at low
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hF)
  change F.card * F.card ≤ F.card * (2 * choices a)
  exact low.trans ((Nat.mul_le_mul_left _ up).trans_eq (by rw [Nat.mul_left_comm]))

variable [Fintype ι]

def mask (t : Bool) (a z : ι → ℝ) : Finset ι :=
  univ.filter fun i => if t then a i < z i else z i < a i

theorem mask_disjoint (t : Bool) (a z : ι → ℝ) :
    Disjoint (mask t a z) (mask t z a) := by
  apply disjoint_left.mpr
  intro i hi hj
  cases t <;> simp [mask] at hi hj <;> exact (lt_asymm hi hj)

theorem mask_small (t : Bool) (a z : ι → ℝ) :
    2 * (mask t a z).card ≤ Fintype.card ι ∨
    2 * (mask t z a).card ≤ Fintype.card ι := by
  have hc := Finset.card_le_univ (mask t a z ∪ mask t z a)
  rw [card_union_of_disjoint (mask_disjoint t a z)] at hc
  omega

theorem common_mask {F : Finset (ι → ℝ)} (hF : F.Nonempty) (t : Bool) :
    ∃ a ∈ F, ∃ I : Finset ι, 2 * I.card ≤ Fintype.card ι ∧
      ∃ E : Finset (ι → ℝ), E.Nonempty ∧ E ⊆ F ∧
        F.card ≤ 2 ^ (Fintype.card ι + 1) * E.card ∧
        ∀ x ∈ E, mask t a x = I := by
  obtain ⟨a,ha,hs⟩ := large_outdegree F hF
    (fun a z => 2 * (mask t a z).card ≤ Fintype.card ι) (mask_small t)
  let S := F.filter fun z => 2 * (mask t a z).card ≤ Fintype.card ι
  have hn : S.Nonempty := by
    apply card_pos.mp
    change F.card ≤ 2 * S.card at hs
    have := card_pos.mpr hF
    omega
  obtain ⟨I,hI,hc⟩ := big_fiber hn (mask t a)
  obtain ⟨z,hz,hzI⟩ := mem_image.mp hI
  have small := (mem_filter.mp hz).2
  rw [hzI] at small
  refine ⟨a,ha,I,small,S.filter (fun x => mask t a x = I),⟨z,mem_filter.mpr ⟨hz,hzI⟩⟩,
    (filter_subset _ S).trans (filter_subset _ F),?_,fun _ h => (mem_filter.mp h).2⟩
  have bound : (S.image (mask t a)).card ≤ 2 ^ Fintype.card ι := by
    have h := Finset.card_le_univ (S.image (mask t a))
    simpa only [Fintype.card_finset] using h
  rw [pow_succ',Nat.mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left 2 (hc.trans (Nat.mul_le_mul_right _ bound)))


/-- Given one sign of the truncated difference, recover the original coordinates
on which that sign is nonnegative, with ties allowed. -/
theorem recover_block {F E : Finset (ι → ℝ)} (hEF : E ⊆ F)
    {a : ι → ℝ} (ha : a ∈ F) (t : Bool) (I : Finset ι)
    (hI : ∀ z ∈ E, ∀ i ∈ I, if t then a i ≤ z i else z i ≤ a i) :
    (E.image (Erdos539Geometry.project I)).card ≤ peak F (cut t) := by
  let recov (u : ι → ℝ) (i : I) := if t then a i + u i else a i - u i
  have sub : E.image (Erdos539Geometry.project I) ⊆ (F.image (cut t a)).image recov := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨cut t a z,mem_image.mpr ⟨z,hEF hz,rfl⟩,?_⟩
    funext i
    have le := hI z hz i i.property
    cases t <;> simp [recov, cut, Erdos539Geometry.project] at le ⊢
    · rw [max_eq_left (sub_nonneg.mpr le)]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr le)]
      linarith
  exact (card_le_card sub).trans (card_image_le.trans (peak_bound (cut t) ha))

variable [DecidableEq ι]

def parts (I : Finset ι) (x : ι → ℝ) : (I → ℝ) × (↥(Iᶜ) → ℝ) :=
  (Erdos539Geometry.project I x, Erdos539Geometry.project Iᶜ x)

theorem parts_injective (I : Finset ι) : Function.Injective (parts I) := by
  intro x y he
  funext i
  by_cases hi : i ∈ I
  · exact congrFun (congrArg Prod.fst he) ⟨i,hi⟩
  · exact congrFun (congrArg Prod.snd he) ⟨i,mem_compl.mpr hi⟩

theorem parts_card {E : Finset (ι → ℝ)} (I : Finset ι) :
    (E.image (parts I)).card = E.card := card_image_of_injective _ (parts_injective I)

theorem parts_max {F E : Finset (ι → ℝ)} (hEF : E ⊆ F) (I : Finset ι) (b : Bool) :
    peak (E.image (parts I)) (both (cut b) (cut b)) ≤ peak F (cut b) := by
  apply Finset.sup_le
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have sub : (E.image (parts I)).image (both (cut b) (cut b) (parts I a)) ⊆
      (F.image (cut b a)).image (parts I) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨cut b a y,mem_image.mpr ⟨y,hEF hy,rfl⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (peak_bound (cut b) (hEF ha)))

theorem parts_bounds {F E : Finset (ι → ℝ)} (hEF : E ⊆ F)
    {a : ι → ℝ} (ha : a ∈ F) {t : Bool} {I : Finset ι}
    (hm : ∀ z ∈ E, mask t a z = I) :
    ((E.image (parts I)).image Prod.fst).card ≤ peak F (cut t) ∧
    ((E.image (parts I)).image Prod.snd).card ≤ peak F (cut (!t)) := by
  rw [image_image, image_image]
  constructor
  · apply recover_block hEF ha t I
    intro z hz i hi
    rw [← hm z hz] at hi
    cases t <;> simp [mask] at hi ⊢ <;> exact hi.le
  · apply recover_block hEF ha (!t) (Iᶜ)
    intro z hz i hi
    rw [mem_compl, ← hm z hz] at hi
    cases t <;> simpa [mask] using hi

end
end GcdFans
