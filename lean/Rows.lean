/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Proof and code by OpenAI Codex (GPT-6).
-/
module

public import Orthants

@[expose] public section

/-! A common class of points in a product gives one large row and one
large column. The columns may use targets anywhere in each full row. -/

namespace GcdFans

open Finset
open scoped Classical
noncomputable section

variable {X Y ι κ : Type*}

def col (E : Finset (X × Y)) (x : X) : Finset Y :=
  (E.filter fun z => z.1 = x).image Prod.snd

@[simp] theorem mem_col {E : Finset (X × Y)} {y : Y} {x : X} :
    y ∈ col E x ↔ (x,y) ∈ E := by
  simp [col]

theorem many_row {E : Finset (X × Y)} (he : E.Nonempty) :
    ∃ y, (row E y).Nonempty ∧ E.card ≤ (E.image Prod.snd).card * (row E y).card := by
  obtain ⟨y,hy,hc⟩ := big_fiber he Prod.snd
  obtain ⟨⟨x,y'⟩,hp,rfl⟩ := mem_image.mp hy
  refine ⟨y', ⟨x,mem_row.mpr hp⟩,?_⟩
  have eq : (row E y').card = (E.filter fun z => z.2 = y').card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [eq]
  exact hc

theorem many_col {E : Finset (X × Y)} (he : E.Nonempty) :
    ∃ x, (col E x).Nonempty ∧ E.card ≤ (E.image Prod.fst).card * (col E x).card := by
  obtain ⟨x,hx,hc⟩ := big_fiber he Prod.fst
  obtain ⟨⟨x',y⟩,hp,rfl⟩ := mem_image.mp hx
  refine ⟨x', ⟨y,mem_col.mpr hp⟩,?_⟩
  have eq : (col E x').card = (E.filter fun z => z.1 = x').card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  rw [eq]
  exact hc

def localSize (E : Finset ((ι → ℝ) × Y)) (z : (ι → ℝ) × Y) (t : Bool) : ℕ :=
  ((row E z.2).image (cut t z.1)).card

theorem local_pos {E : Finset ((ι → ℝ) × Y)} {z} (hz : z ∈ E) (t : Bool) :
    0 < localSize E z t :=
  card_pos.mpr ⟨_,mem_image.mpr ⟨_,mem_row.mpr hz,rfl⟩⟩

theorem local_le (E : Finset ((ι → ℝ) × Y)) (z) (t : Bool) :
    localSize E z t ≤ E.card :=
  card_image_le.trans (card_image_le.trans (card_filter_le _ _))

theorem row_upper {T E : Finset ((ι → ℝ) × Y)} (hTE : T ⊆ E) {y : Y}
    (hH : (row T y).Nonempty) (b : Bool) :
    ∃ z ∈ T, peak (row T y) (cut b) ≤ localSize E z b := by
  obtain ⟨x,hx,he⟩ := peak_attained hH (cut b)
  refine ⟨(x,y),mem_row.mp hx,he.trans_le (card_le_card (image_subset_image ?_))⟩
  intro u hu
  exact mem_row.mpr (hTE (mem_row.mp hu))

theorem col_lower {T E : Finset ((ι → ℝ) × (κ → ℝ))} (hTE : T ⊆ E) {x : ι → ℝ}
    (hC : (col T x).Nonempty) (b : Bool) :
    ∃ z ∈ T, localSize E z b * peak (col T x) (cut b) ≤
      peak E (both (cut b) (cut b)) := by
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image (col T x) (fun y => localSize E (x,y) b) hC
  refine ⟨(x,y),mem_col.mp hy,?_⟩
  exact peak_transfer E (col T x) hC x (fun _ hz => hTE (mem_col.mp hz))
    (cut b) (cut b) _ hmin

end
end GcdFans
