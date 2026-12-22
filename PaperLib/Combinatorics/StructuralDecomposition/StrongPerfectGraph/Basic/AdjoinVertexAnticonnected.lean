/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AdjoinVertex
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.RestrictTo
import Mathlib.Tactic.TypeStar

/-!
# Anticonnected sets after adjoining a vertex

Several proofs isolate the vertices outside a set `W` and then adjoin a new vertex `y` adjacent to a
set `S`. On old vertices the complement of the new graph agrees with the complement of `G` on `W`.
This file shows that an anticonnected set `X ⊆ W` stays anticonnected in the new graph, so results
about anticonnected sets can be applied there.

## Main results

* `anticonnectedSet_adjoinVertex_restrictTo`: anticonnected sets are kept

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- **Anticonnectedness survives adding the pendant vertex.**  On old vertices the complement of
`adjoinVertex G S` agrees with the complement of `G`, so `Sum.inl` restricts to a surjective
homomorphism between the two induced complements. -/
private theorem anticonnectedSet_image_inl {H : SimpleGraph V} {S A : Set V}
    (h : AnticonnectedSet H A) :
    AnticonnectedSet (adjoinVertex H S) (Sum.inl '' A) := by
  -- the homomorphism must be written inline: binding it with `have` makes it opaque, and the
  -- surjectivity goal then no longer reduces.
  refine SimpleGraph.Preconnected.map
    (⟨fun a => ⟨Sum.inl a.val, ⟨a.val, a.property, rfl⟩⟩,
      fun {a b} hab => (adjoinVertex_compl_adj_inl_inl H S a.val b.val).mpr hab⟩ :
      (Hᶜ.induce A) →g (((adjoinVertex H S)ᶜ).induce (Sum.inl '' A))) ?_ h
  rintro ⟨z, hz⟩
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨⟨x, hx⟩, rfl⟩

/-- If `X ⊆ W` is anticonnected in `G`, then the image of `X` is anticonnected in the graph obtained
from `restrictTo G W` by adjoining a vertex adjacent to `S`. -/
theorem anticonnectedSet_adjoinVertex_restrictTo {G : SimpleGraph V} {W X S : Set V}
    (hXW : X ⊆ W) (hX : AnticonnectedSet G X) :
    AnticonnectedSet (adjoinVertex (restrictTo G W) S) (Sum.inl '' X) :=
  anticonnectedSet_image_inl ((anticonnectedSet_restrictTo hXW).mpr hX)

/-- Membership in the image, in the form the section proofs meet it. -/
private theorem mem_image_inl {A : Set V} {a : V} (ha : a ∈ A) :
    (Sum.inl a : V ⊕ Unit) ∈ Sum.inl '' A :=
  ⟨a, ha, rfl⟩

/-- …and its converse: only old vertices lie in the image, and they lie in `A`. -/
private theorem mem_image_inl_iff {A : Set V} {z : V ⊕ Unit} :
    z ∈ Sum.inl '' A ↔ ∃ a ∈ A, z = Sum.inl a := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- The pendant vertex is never in the image of `Sum.inl`. -/
theorem inr_notMem_image_inl {A : Set V} : (Sum.inr () : V ⊕ Unit) ∉ Sum.inl '' A := by
  rintro ⟨a, -, h⟩
  simp at h

end PaperLib.PerfectGraph
