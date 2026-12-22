module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Algebra.IsPrimePow

import PaperLib.Combinatorics.DifferenceSet.Singer

/-!
# Shift-Intersection Characterizations of Difference Sets

This module develops the additive shift-intersection API for `Finset.IsDifferenceSet` in finite
additive groups (`Finset.card_inter_image_add_left`, `Finset.card_inter_image_add_right`, and the
corresponding difference-set characterizations) and derives the shift-intersection form of Singer's
planar difference-set theorem
(`PaperLib.Combinatorics.BlockDesign.exists_singer_shift_inter_eq_one`, also available as
`Finset.exists_singer_shift_inter_eq_one`) from `Finset.exists_isDifferenceSet_singer`
(`PaperLib.Combinatorics.DifferenceSet.Singer`).

## Main declarations

- **Shift intersections**: `Finset.card_inter_image_add_left`,
  `Finset.IsDifferenceSet.card_inter_image_add_left`,
  `Finset.isDifferenceSet_iff_card_inter_image_add_left`,
  `Finset.card_inter_image_add_right`,
  `Finset.IsDifferenceSet.card_inter_image_add_right`,
  `Finset.isDifferenceSet_iff_card_inter_image_add_right`.
- **Singer shift-intersection corollary**:
  `PaperLib.Combinatorics.BlockDesign.exists_singer_shift_inter_eq_one`
  (and `Finset.exists_singer_shift_inter_eq_one`).

## References

* Anirban Banerjee, Abisek Dewan, Rajiv Mishra, *Even-Intersecting Families of Permutations*,
  arXiv:2609.21645 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section AddGroupShift
variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- In any additive group, `#(D ∩ (d + D))` counts ordered pairs `(x, y) ∈ D ×ˢ D` satisfying
`x - y = d`. -/
theorem card_inter_image_add_left (D : Finset G) (d : G) :
    #(D ∩ D.image (d + ·)) = #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d) := by
  refine Finset.card_bij (fun x _ ↦ (x, -d + x)) ?_ (fun _ _ _ _ h ↦ congr_arg Prod.fst h) ?_
  · intro x hx; rw [mem_inter, mem_image] at hx; rcases hx with ⟨hxD, y, hyD, rfl⟩
    rw [mem_filter, mem_product, neg_add_cancel_left]
    exact ⟨⟨hxD, hyD⟩, add_sub_cancel_right d y⟩
  · rintro ⟨x, y⟩ hp; rw [mem_filter, mem_product] at hp
    have hdy : d + y = x := by rw [← hp.2, sub_add_cancel]
    exact ⟨x, mem_inter.mpr ⟨hp.1.1, mem_image.mpr ⟨y, hp.1.2, hdy⟩⟩,
      by rw [← hdy, neg_add_cancel_left]⟩

/-- Every nonzero `d ∈ G` satisfies `#(D ∩ D.image (d + ·)) = l` for a `(v, k, l)`-difference set
`D`. -/
theorem IsDifferenceSet.card_inter_image_add_left [Fintype G] {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) {d : G} (hd : d ≠ 0) : #(D ∩ D.image (d + ·)) = l := by
  rw [Finset.card_inter_image_add_left, hD.card_filter_sub_eq hd]

/-- Characterization of a `(v, k, l)`-difference set in a finite additive group via uniform left
shift-intersection cardinalities `#(D ∩ D.image (d + ·)) = l` for `d ≠ 0`. -/
theorem isDifferenceSet_iff_card_inter_image_add_left [Fintype G] {v k l : ℕ} {D : Finset G} :
    D.IsDifferenceSet v k l ↔
      Fintype.card G = v ∧ #D = k ∧ ∀ d : G, d ≠ 0 → #(D ∩ D.image (d + ·)) = l := by
  simp_rw [isDifferenceSet_iff, card_inter_image_add_left]

end AddGroupShift

section AddCommGroupShift
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- In an abelian group, `#(D ∩ (D + d))` equals the count of ordered pairs `(x, y) ∈ D ×ˢ D` with
`x - y = d`. -/
theorem card_inter_image_add_right (D : Finset G) (d : G) :
    #(D ∩ D.image (· + d)) = #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = d) := by
  have heq : D.image (· + d) = D.image (d + ·) := by ext x; simp [add_comm]
  rw [heq, card_inter_image_add_left]

/-- Every nonzero `d ∈ G` satisfies `#(D ∩ D.image (· + d)) = l` for an abelian
`(v, k, l)`-difference set `D`. -/
theorem IsDifferenceSet.card_inter_image_add_right [Fintype G] {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) {d : G} (hd : d ≠ 0) : #(D ∩ D.image (· + d)) = l := by
  rw [Finset.card_inter_image_add_right, hD.card_filter_sub_eq hd]

/-- Characterization of an abelian `(v, k, l)`-difference set via uniform right shift-intersection
cardinalities `#(D ∩ D.image (· + d)) = l` for `d ≠ 0`. -/
theorem isDifferenceSet_iff_card_inter_image_add_right [Fintype G] {v k l : ℕ} {D : Finset G} :
    D.IsDifferenceSet v k l ↔
      Fintype.card G = v ∧ #D = k ∧ ∀ d : G, d ≠ 0 → #(D ∩ D.image (· + d)) = l := by
  simp_rw [isDifferenceSet_iff, card_inter_image_add_right]

end AddCommGroupShift

section SingerShift

/-- Shift-intersection form of Singer's theorem: for every prime power `q`, there exists
`D : Finset (ZMod (q ^ 2 + q + 1))` of size `q + 1` meeting every nonzero translate `D + h` in
exactly one element (derived directly from `Finset.exists_isDifferenceSet_singer`). -/
theorem exists_singer_shift_inter_eq_one {q : ℕ} (hq : IsPrimePow q) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)),
      #D = q + 1 ∧ ∀ h : ZMod (q ^ 2 + q + 1), h ≠ 0 → #(D ∩ D.image (· + h)) = 1 := by
  obtain ⟨D, hD⟩ := exists_isDifferenceSet_singer hq
  exact ⟨D, hD.card, fun h hh ↦ hD.card_inter_image_add_right hh⟩

end SingerShift

end Finset

namespace PaperLib.Combinatorics.BlockDesign

/-- Shift-intersection form of Singer's theorem: for every prime power `q`, there exists
`D : Finset (ZMod (q ^ 2 + q + 1))` of size `q + 1` meeting every nonzero translate `D + h` in
exactly one element. -/
theorem exists_singer_shift_inter_eq_one {q : ℕ} (hq : IsPrimePow q) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)),
      D.card = q + 1 ∧ ∀ h : ZMod (q ^ 2 + q + 1), h ≠ 0 → (D ∩ D.image (· + h)).card = 1 :=
  Finset.exists_singer_shift_inter_eq_one hq

end PaperLib.Combinatorics.BlockDesign
