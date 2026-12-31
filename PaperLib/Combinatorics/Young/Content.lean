/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.Defs
public import TauCeti.Combinatorics.Young.Diagram
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Recovering a Young diagram from its contents

Group cells by content, as in the separation of parameter fibers in
Folkerts's two-fermion formalization. The Vandermonde criterion forces
each diagonal to have the same length in both diagrams. Along each
diagonal the cells form an initial segment, so the diagrams agree.

## References

* J. Katriel, *Minimal set of class-sums characterizing the ordinary irreducible
  representations of the symmetric group, and the Tarry-Escott problem*,
  Discrete Math. **173** (1997), 91–95.
* C. Folkerts, *Monomial bases for two-fermion coinvariants*,
  doi:10.5281/zenodo.24168002, §§2.2 and 7.2.
-/

public section

open Finset YoungDiagram

namespace PaperLib.YoungDiagram

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private lemma cells_subset_of_sum_cellContent_pow_eq {μ ν : YoungDiagram}
    (h : ∀ k : ℕ, ∑ c ∈ μ.cells, (cellContent c : R) ^ k =
      ∑ c ∈ ν.cells, (cellContent c : R) ^ k) : μ.cells ⊆ ν.cells := by
  intro c hc
  by_contra hn
  let S := μ.cells.image cellContent ∪ ν.cells.image cellContent
  let L (δ : YoungDiagram) (z : ℤ) := δ.cells.filter fun d ↦ cellContent d = z
  have hlt : (L ν (cellContent c)).card < (L μ (cellContent c)).card := by
    apply card_lt_card
    refine ⟨?_, fun hsub ↦ hn (mem_filter.mp (hsub (mem_filter.mpr ⟨hc, rfl⟩))).1⟩
    intro d hd
    obtain ⟨hd, e⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨μ.isLowerSet ?_ hc, e⟩
    have hcd : ¬c ≤ d := fun hle ↦ hn (ν.isLowerSet hle hd)
    simp only [Prod.le_def, cellContent_def] at hcd e ⊢
    omega
  let w (z : ℤ) : R := (L μ z).card - ((L ν z).card : R)
  obtain ⟨k, -, hk⟩ := TauCeti.exists_lt_card_sum_mul_pow_ne_zero
    (θ := (↑· : ℤ → R)) (w := w) (s := S) Int.cast_injective.injOn
    ⟨cellContent c, mem_union_left _ (mem_image_of_mem _ hc),
      sub_ne_zero.mpr (Nat.cast_injective.ne hlt.ne')⟩
  have he (δ : YoungDiagram) (hδ : δ.cells.image cellContent ⊆ S) :
      ∑ z ∈ S, ((L δ z).card : R) * (z : R) ^ k =
        ∑ d ∈ δ.cells, (cellContent d : R) ^ k := by
    simpa only [sum_const, nsmul_eq_mul, L] using
      sum_fiberwise_of_maps_to' (g := cellContent) (s := δ.cells)
        (fun _ hd ↦ hδ (mem_image_of_mem _ hd)) (fun z ↦ (z : R) ^ k)
  apply hk
  simp only [w, sub_mul, sum_sub_distrib, he μ subset_union_left, he ν subset_union_right, h,
    sub_self]

/-- All power sums of the cell contents together determine the Young diagram. -/
theorem eq_of_forall_sum_cellContent_pow_eq {μ ν : YoungDiagram}
    (h : ∀ k : ℕ, ∑ c ∈ μ.cells, (cellContent c : R) ^ k =
      ∑ c ∈ ν.cells, (cellContent c : R) ^ k) : μ = ν :=
  YoungDiagram.ext (Subset.antisymm (cells_subset_of_sum_cellContent_pow_eq h)
    (cells_subset_of_sum_cellContent_pow_eq fun k ↦ (h k).symm))

end PaperLib.YoungDiagram
