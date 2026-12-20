/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Proof and code by OpenAI Codex (GPT-6).
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The finite concatenation argument. The signs may use different anchors.
The horizontal targets can come from the full row. -/

namespace GcdFans

open Finset
open scoped Classical
noncomputable section

variable {X Y U V : Type*}

def row (E : Finset (X × Y)) (y : Y) : Finset X :=
  (E.filter fun z => z.2 = y).image Prod.fst

@[simp] theorem mem_row {E : Finset (X × Y)} {y : Y} {x : X} :
    x ∈ row E y ↔ (x,y) ∈ E := by
  simp [row]

/-- Every distinct vertical output supports a whole horizontal fan. -/
theorem concatenate (E : Finset (X × Y)) (C : Finset Y)
    (f : X → U) (g : Y → V) (b : ℕ)
    (h : ∀ y ∈ C, b ≤ ((row E y).image f).card) :
    b * (C.image g).card ≤ (E.image fun z => (f z.1, g z.2)).card := by
  let R := E.image fun z => (f z.1, g z.2)
  let W := C.image g
  have fiber_bound (w : V) (hw : w ∈ W) :
      b ≤ (R.filter fun z => z.2 = w).card := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    have incl : (row E y).image f ⊆ (R.filter fun z => z.2 = g y).image Prod.fst := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      refine mem_image.mpr ⟨(f x, g y), mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      exact mem_image.mpr ⟨(x,y), mem_row.mp hx, rfl⟩
    exact (h y hy).trans ((card_le_card incl).trans card_image_le)
  calc
    _ = ∑ _w ∈ W, b := by simp [Nat.mul_comm, W]
    _ ≤ ∑ w ∈ W, (R.filter fun z => z.2 = w).card := sum_le_sum fiber_bound
    _ = (R.filter fun z => z.2 ∈ W).card := sum_card_fiberwise_eq_card_filter R W Prod.snd
    _ ≤ R.card := card_filter_le _ _

/-- Maximum number of different outputs, with the anchor chosen in the set. -/
def peak [DecidableEq U] (F : Finset X) (op : X → X → U) : ℕ :=
  F.sup fun a => (F.image (op a)).card

theorem peak_bound [DecidableEq U] {S : Finset X} (f : X → X → U) {x : X} (hx : x ∈ S) :
    (S.image (f x)).card ≤ peak S f :=
  Finset.le_sup (f := fun a => (S.image (f a)).card) hx

theorem peak_attained [DecidableEq U] {S : Finset X} (h : S.Nonempty) (f : X → X → U) :
    ∃ x ∈ S, peak S f = (S.image (f x)).card :=
  exists_mem_eq_sup S h _

def both (f : X → X → U) (g : Y → Y → V) (a z : X × Y) : U × V :=
  (f a.1 z.1, g a.2 z.2)

/-- The horizontal and vertical sets are arbitrary, with just one common column.
The map can be different in the two applications. -/
theorem peak_transfer (E : Finset (X × Y)) (C : Finset Y) (hC : C.Nonempty)
    (x : X) (hx : ∀ y ∈ C, (x, y) ∈ E)
    (f : X → X → U) (g : Y → Y → V) (b : ℕ)
    (h : ∀ y ∈ C, b ≤ ((row E y).image (f x)).card) :
    b * peak C g ≤ peak E (both f g) := by
  obtain ⟨a, ha, e⟩ := peak_attained hC g
  rw [e]
  exact (concatenate E C (f x) (g a) b h).trans (peak_bound (both f g) (hx a ha))

/-- The order of arguments encodes the sign. -/
def cut {ι : Type*} (forward : Bool) (a z : ι → ℝ) : ι → ℝ :=
  fun i => if forward then max (z i - a i) 0 else max (a i - z i) 0

/-- Composition of the two fan bounds. Each vertical maximum may use its own anchor. -/
theorem signed_product {ι κ : Type*}
    (E : Finset ((ι → ℝ) × (κ → ℝ))) (C : Finset (κ → ℝ)) (hC : C.Nonempty)
    (x : ι → ℝ) (hx : ∀ y ∈ C, (x,y) ∈ E)
    (b : Bool → ℕ)
    (h : ∀ t y, y ∈ C → b t ≤ ((row E y).image (cut t x)).card) :
    (b true * peak C (cut true)) * (b false * peak C (cut false)) ≤
      peak E (both (cut true) (cut true)) * peak E (both (cut false) (cut false)) := by
  apply Nat.mul_le_mul
  · exact peak_transfer E C hC x hx (cut true) (cut true) _ (h true)
  · exact peak_transfer E C hC x hx (cut false) (cut false) _ (h false)

end
end GcdFans
