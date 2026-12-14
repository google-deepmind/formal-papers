/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import Mathlib.Tactic.TypeStar

/-!
# The context of the case of two branch-vertices

This file restates the hypotheses of the case where the attachments of `F \ {p₂}` lie in the clique
at a vertex `c₁` and those of `F \ {p₁}` lie in the clique at a vertex `c₂`. It records where the
vertices of the path can have neighbours in the appearance, and it shows that a vertex in both
cliques comes from the edge `c₁c₂`.

## Main definitions

* `StarStarContext`: the hypotheses of the case of two cliques

## Main results

* `StarStarContext.mid_adj_mem`: an internal vertex of the path only sees vertices in both cliques
* `StarStarContext.first_outside`: `p₁` has a neighbour in the first clique outside the second
* `StarStarContext.stars_ne`: the two cliques are at different vertices
* `StarStarContext.adj_of_mem_star_inter`: if the two cliques meet, then `c₁c₂` is an edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}

/-- The hypotheses of the case of two cliques, stated in `G`: the path hypotheses hold, the
attachments of `F \ {p₂}` lie in the clique at `c₁`, and those of `F \ {p₁}` lie in the clique at
`c₂`. -/
structure StarStarContext (G : SimpleGraph V) (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (N : Fin n → Set V)
    (F : Set V) (P : List V) (p₁ p₂ : V) (c₁ c₂ : Fin n) : Prop where
  ready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂
  star₁ : c₁ ∈ branchVertices H
  star₂ : c₂ ∈ branchVertices H
  first : attachments G (F \ {p₂}) K ⊆ N c₁
  last : attachments G (F \ {p₁}) K ⊆ N c₂

variable {c₁ c₂ : Fin n} (h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂)

include h

/-- The graph `G` is Berge. -/
theorem StarStarContext.berge : IsBerge G := h.ready.1

/-- The path `P` is an induced path from `p₁` to `p₂`. -/
theorem StarStarContext.isPathFrom_ends : IsPathFrom G P p₁ p₂ := h.ready.isPathFrom

/-- The vertex set of `P` is `F`. -/
theorem StarStarContext.vertexSet_eq : {x : V | x ∈ P} = F := h.ready.vertexSet_eq

/-- The path `P` has at least two vertices. -/
theorem StarStarContext.two_le_length : 2 ≤ P.length := by
  classical
  have hcard := h.ready.two_le_ncard
  have hset : F = (↑P.toFinset : Set V) := by
    rw [← StarStarContext.vertexSet_eq h]
    ext x
    simp
  rw [hset, Set.ncard_coe_finset] at hcard
  exact hcard.trans P.toFinset_card_le

/-- The two ends of `P` differ. -/
theorem StarStarContext.ends_ne : p₁ ≠ p₂ :=
  isPathFrom_ends_ne (StarStarContext.isPathFrom_ends h) (by
    have := StarStarContext.two_le_length h
    simp only [pathLength]
    omega)

private theorem first_mem : p₁ ∈ F := by
  rw [← StarStarContext.vertexSet_eq h]
  exact mem_of_head?_eq_some (StarStarContext.isPathFrom_ends h).2.1

private theorem last_mem : p₂ ∈ F := by
  rw [← StarStarContext.vertexSet_eq h]
  exact mem_of_getLast?_eq_some (StarStarContext.isPathFrom_ends h).2.2

/-- Every vertex of `F` lies on `P`. -/
theorem StarStarContext.mem_path {z : V} (hz : z ∈ F) : z ∈ P := by
  have := StarStarContext.vertexSet_eq h
  rw [Set.ext_iff] at this
  exact (this z).mpr hz

/-- The set `N d` is the image of the edges of `H` at `d`. -/
theorem StarStarContext.star_eq (d : Fin n) : N d = edgeImage φ (incidentEdges H d) :=
    h.ready.star_eq d

/-- The set `N d` lies in the appearance. -/
theorem StarStarContext.star_subset (d : Fin n) : N d ⊆ K := by
  rw [StarStarContext.star_eq h d]
  exact image_subset

/-- A neighbour of `p₁` in the appearance lies in the clique at `c₁`. -/
theorem StarStarContext.first_adj_mem {x : V} (hx : x ∈ K) (ha : G.Adj p₁ x) : x ∈ N c₁ :=
  h.first ⟨hx, p₁, ⟨first_mem h, StarStarContext.ends_ne h⟩, ha.symm⟩

/-- A neighbour of `p₂` in the appearance lies in the clique at `c₂`. -/
theorem StarStarContext.last_adj_mem {x : V} (hx : x ∈ K) (ha : G.Adj p₂ x) : x ∈ N c₂ :=
  h.last ⟨hx, p₂, ⟨last_mem h, (StarStarContext.ends_ne h).symm⟩, ha.symm⟩

/-- An internal vertex of the path can only have neighbours in the appearance that lie in both
cliques. -/
theorem StarStarContext.mid_adj_mem {z x : V} (hz : z ∈ P) (hz₁ : z ≠ p₁) (hz₂ : z ≠ p₂)
    (hx : x ∈ K) (ha : G.Adj z x) : x ∈ N c₁ ∩ N c₂ := by
  have hzF : z ∈ F := by rw [← StarStarContext.vertexSet_eq h]; exact hz
  exact ⟨h.first ⟨hx, z, ⟨hzF, hz₂⟩, ha.symm⟩, h.last ⟨hx, z, ⟨hzF, hz₁⟩, ha.symm⟩⟩

/-- Since the attachments are not local, `p₁` has a neighbour in the clique at `c₁` outside the
clique at `c₂`. -/
theorem StarStarContext.first_outside : ∃ x ∈ N c₁ \ N c₂, G.Adj p₁ x := by
  classical
  by_contra hn
  apply h.ready.not_local
  refine Or.inl ⟨c₂, h.star₂, ?_⟩
  rintro e ⟨he, hxK, z, hzF, hxz⟩
  apply (image_mem_iff (φ := φ) he).mp
  rw [← StarStarContext.star_eq h c₂]
  by_cases hz : z = p₁
  · have ha : G.Adj p₁ (φ ⟨e, he⟩ : V) := hz ▸ hxz.symm
    by_contra hout
    exact hn ⟨_, ⟨StarStarContext.first_adj_mem h hxK ha, hout⟩, ha⟩
  · exact h.last ⟨hxK, z, ⟨hzF, hz⟩, hxz⟩

/-- Since the attachments are not local, `p₂` has a neighbour in the clique at `c₂` outside the
clique at `c₁`. -/
theorem StarStarContext.last_outside : ∃ x ∈ N c₂ \ N c₁, G.Adj p₂ x := by
  classical
  by_contra hn
  apply h.ready.not_local
  refine Or.inl ⟨c₁, h.star₁, ?_⟩
  rintro e ⟨he, hxK, z, hzF, hxz⟩
  apply (image_mem_iff (φ := φ) he).mp
  rw [← StarStarContext.star_eq h c₁]
  by_cases hz : z = p₂
  · have ha : G.Adj p₂ (φ ⟨e, he⟩ : V) := hz ▸ hxz.symm
    by_contra hout
    exact hn ⟨_, ⟨StarStarContext.last_adj_mem h hxK ha, hout⟩, ha⟩
  · exact h.first ⟨hxK, z, ⟨hzF, hz⟩, hxz⟩

/-- The vertices `c₁` and `c₂` are different, since each end of the path sees a vertex that the
other clique misses. -/
theorem StarStarContext.stars_ne : c₁ ≠ c₂ := by
  rintro rfl
  obtain ⟨x, hx, -⟩ := StarStarContext.first_outside h
  exact hx.2 hx.1

/-- A vertex in both cliques is the image of the edge `c₁c₂` of `H`. -/
theorem StarStarContext.eq_edge_of_mem_star_inter {x : V} (hx : x ∈ N c₁ ∩ N c₂) :
    ∃ he : s(c₁, c₂) ∈ H.edgeSet, x = (φ ⟨s(c₁, c₂), he⟩ : V) := by
  rw [StarStarContext.star_eq h c₁] at hx
  obtain ⟨⟨e, he, hec₁, rfl⟩, hx₂⟩ := hx
  rw [StarStarContext.star_eq h c₂] at hx₂
  obtain ⟨f, hf, hfc₂, hef⟩ := hx₂
  have : e = f := congrArg Subtype.val (φ.injective (Subtype.ext hef))
  subst this
  have hE : e = s(c₁, c₂) :=
    (Sym2.mem_and_mem_iff (StarStarContext.stars_ne h)).mp ⟨hec₁.2, hfc₂.2⟩
  subst hE
  exact ⟨he, rfl⟩

/-- If the two cliques meet, then `c₁c₂` is an edge of `H`. -/
theorem StarStarContext.adj_of_mem_star_inter {x : V} (hx : x ∈ N c₁ ∩ N c₂) : H.Adj c₁ c₂ := by
  obtain ⟨he, -⟩ := StarStarContext.eq_edge_of_mem_star_inter h hx
  exact (SimpleGraph.mem_edgeSet _).mp he

/-- If `c₁` and `c₂` are adjacent, then the one-edge track between them is a branch. -/
theorem StarStarContext.isBranch_pair (hadj : H.Adj c₁ c₂) : IsBranch H [c₁, c₂] := by
  have htrack : IsTrackFrom H [c₁, c₂] c₁ c₂ := by
    refine ⟨⟨by simp, by simp [StarStarContext.stars_ne h], ?_⟩, rfl, rfl⟩
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst i
    simpa using hadj
  refine isBranch_of_ends_branch htrack (StarStarContext.stars_ne h) ?_ h.star₁ h.star₂
  intro w hw
  simp [trackInterior] at hw

end PaperLib.PerfectGraph
