/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K4OrK33Reduction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33Subgraph.Spanning
import Mathlib.Tactic.TypeStar

/-!
# From a `K₃,₃` subgraph to the outcome

Let `H` be a bipartite, cyclically 3-connected graph with a subgraph `J` isomorphic to `K₃,₃`. If
`J` contains every vertex, then `H` is `K₃,₃`. Otherwise a component outside `J` gives a
nondegenerate subdivision of `K₄`. This file reduces the required outcome to the second case.

## Main definitions

* `ComponentYieldsNondegenerate`: a component outside a `K₃,₃` gives a nondegenerate `K₄`

## Main results

* `k33SubgraphGivesOutcome_of_componentYieldsNondegenerate`: the reduction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-! ### The bipartite ingredient of nondegeneracy -/

/-- **In a two-colourable graph the two "diagonals" of a four-cycle are monochromatic.**

For a four-cycle `a-b-c-d-a`, adjacency forces the colours to alternate, and with only two
colours available that means `a`, `c` share a colour and `b`, `d` share the other. Hence the
vertex set of a four-cycle always splits `2`-`2` across the bipartition, never `3`-`1`. -/
private theorem colour_split_of_four_cycle {D : SimpleGraph W} (col : D.Coloring (Fin 2))
    {a b c d : W}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (hda : D.Adj d a) :
    col a = col c ∧ col b = col d := by
  have v1 := (col a).isLt
  have v2 := (col b).isLt
  have v3 := (col c).isLt
  have v4 := (col d).isLt
  have n1 : ((col a : ℕ)) ≠ ((col b : ℕ)) := fun h => col.valid hab (Fin.val_injective h)
  have n2 : ((col b : ℕ)) ≠ ((col c : ℕ)) := fun h => col.valid hbc (Fin.val_injective h)
  have n3 : ((col c : ℕ)) ≠ ((col d : ℕ)) := fun h => col.valid hcd (Fin.val_injective h)
  have n4 : ((col d : ℕ)) ≠ ((col a : ℕ)) := fun h => col.valid hda (Fin.val_injective h)
  exact ⟨Fin.val_injective (by omega), Fin.val_injective (by omega)⟩

/-- The `3`–`1` corollary: the vertex set of a four-cycle of a two-colourable graph never
contains three distinct vertices of the same colour. -/
private theorem no_three_same_colour_on_four_cycle {D : SimpleGraph W} (col : D.Coloring (Fin 2))
    {a b c d : W} (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (hda : D.Adj d a)
    {x y z : W} (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d)
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : col x = col y) (h2 : col y = col z) : False := by
  obtain ⟨hac, hbd⟩ := colour_split_of_four_cycle col hab hbc hcd hda
  have hne : col a ≠ col b := col.valid hab
  -- only two colours are available, so every vertex has the colour of `a` or that of `b`
  have two : ∀ w : W, col w = col a ∨ col w = col b := by
    intro w
    have v0 := (col w).isLt
    have va := (col a).isLt
    have vb := (col b).isLt
    have hv : ((col a : ℕ)) ≠ ((col b : ℕ)) := fun h => hne (Fin.val_injective h)
    have hcase : ((col w : ℕ)) = ((col a : ℕ)) ∨ ((col w : ℕ)) = ((col b : ℕ)) := by omega
    rcases hcase with h' | h'
    · exact Or.inl (Fin.val_injective h')
    · exact Or.inr (Fin.val_injective h')
  -- each colour class of `{a,b,c,d}` is `{a,c}` or `{b,d}`, of size at most two
  have key : ∀ w : W, (w = a ∨ w = b ∨ w = c ∨ w = d) → col w = col a → w = a ∨ w = c := by
    intro w hw hcolw
    rcases hw with h | h | h | h
    · exact Or.inl h
    · rw [h] at hcolw; exact absurd hcolw.symm hne
    · exact Or.inr h
    · rw [h] at hcolw; exact absurd (hbd.trans hcolw).symm hne
  have key' : ∀ w : W, (w = a ∨ w = b ∨ w = c ∨ w = d) → col w = col b → w = b ∨ w = d := by
    intro w hw hcolw
    rcases hw with h | h | h | h
    · rw [h] at hcolw; exact absurd hcolw hne
    · exact Or.inl h
    · rw [h] at hcolw; exact absurd (hac.trans hcolw) hne
    · exact Or.inr h
  -- three distinct vertices cannot all lie in a two-element set
  have pigeon : ∀ u v w p q : W, (u = p ∨ u = q) → (v = p ∨ v = q) → (w = p ∨ w = q) →
      u ≠ v → u ≠ w → v ≠ w → False := by
    intro u v w p q hu hv hw huv huw hvw
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact huv (hu.trans hv.symm)
    · exact huv (hu.trans hv.symm)
    · exact huw (hu.trans hw.symm)
    · exact hvw (hv.trans hw.symm)
    · exact hvw (hv.trans hw.symm)
    · exact huw (hu.trans hw.symm)
    · exact huv (hu.trans hv.symm)
    · exact huv (hu.trans hv.symm)
  rcases two x with hx2 | hx2
  · have hy2 : col y = col a := h1.symm.trans hx2
    have hz2 : col z = col a := h2.symm.trans hy2
    exact pigeon x y z a c (key x hx hx2) (key y hy hy2) (key z hz hz2) hxy hxz hyz
  · have hy2 : col y = col b := h1.symm.trans hx2
    have hz2 : col z = col b := h2.symm.trans hy2
    exact pigeon x y z b d (key' x hx hx2) (key' y hy hy2) (key' z hz hz2) hxy hxz hyz

/-! ### Spanning or non-spanning `K₃,₃` subgraphs -/

/-- If `H` has a subgraph `J` isomorphic to `K₃,₃` that misses some vertex, then `H` has a subgraph
that is a nondegenerate subdivision of `K₄`. -/
@[expose] def ComponentYieldsNondegenerate (H : SimpleGraph W) : Prop :=
  H.IsBipartite → CyclicallyThreeConnected H →
  ∀ J : H.Subgraph, Nonempty (J.coe ≃g completeBipartiteGraph (Fin 3) (Fin 3)) →
    (∃ v : W, v ∉ J.verts) →
    ∃ S : H.Subgraph,
      IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe

/-- If `ComponentYieldsNondegenerate H` holds, then a `K₃,₃` subgraph of `H` gives the required
outcome: either it spans `H` and `H` is `K₃,₃`, or there is a nondegenerate subdivision of `K₄`. -/
theorem k33SubgraphGivesOutcome_of_componentYieldsNondegenerate (H : SimpleGraph W)
    (hcomp : ComponentYieldsNondegenerate H) : K33SubgraphGivesOutcome H := by
  intro hbip hc3 J hJ
  by_cases hspan : J.verts = Set.univ
  · exact Or.inl (iso_k33_of_spanning hbip J hJ hspan)
  · refine Or.inr (hcomp hbip hc3 J hJ ?_)
    by_contra hcon
    push Not at hcon
    exact hspan (Set.eq_univ_of_forall hcon)

end PaperLib.PerfectGraph
