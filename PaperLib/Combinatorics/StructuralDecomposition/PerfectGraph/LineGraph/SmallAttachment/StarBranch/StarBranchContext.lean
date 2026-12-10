/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.AttachmentOutcomes
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import Mathlib.Tactic.TypeStar

/-!
# The context of the branch-vertex and branch case

This file restates the hypotheses of the case where the attachments of `F \ {p₂}` lie at a
branch-vertex `c` and those of `F \ {p₁}` lie in a branch `q`, in terms of vertices of `G`. It also
shows where the ends of the path can have neighbours.

## Main definitions

* `edgeImage`: a set of edges of `H`, read as vertices of the appearance
* `StarBranchContext`: the hypotheses of the branch-vertex and branch case

## Main results

* `first_outside_branch`: `p₁` has a neighbour in the clique outside the branch
* `last_outside_star`: `p₂` has a neighbour in the rung outside the clique
* `edges_except_overlap`: only the ends of the path attach, apart from an overlap vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}

/-- Edges of `H`, read as vertices of the given appearance. -/
@[expose] def edgeImage (φ : H.lineGraph ≃g G.induce K) (S : Set (Sym2 (Fin n))) : Set V :=
  {x | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
    e ∈ S ∧ x = (φ ⟨e, he⟩ : V)}

/-- The image of an edge `e` lies in `edgeImage φ S` exactly when `e` lies in `S`. -/
theorem image_mem_iff {S : Set (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ H.edgeSet) : (φ ⟨e, he⟩ : V) ∈ edgeImage φ S ↔ e ∈ S := by
  constructor
  · rintro ⟨f, hf, hfS, heq⟩
    have hef : e = f := congrArg Subtype.val (φ.injective (Subtype.ext heq))
    exact hef ▸ hfS
  · exact fun h => ⟨e, he, h, rfl⟩

/-- The image of a set of edges lies in the appearance. -/
theorem image_subset {S : Set (Sym2 (Fin n))} : edgeImage φ S ⊆ K := by
  rintro x ⟨e, he, _, rfl⟩
  exact (φ ⟨e, he⟩).2

/-- Every vertex of the appearance is the image of an edge of `H`. -/
theorem exists_edge {x : V} (hx : x ∈ K) :
    ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), x = (φ ⟨e, he⟩ : V) := by
  refine ⟨(φ.symm ⟨x, hx⟩).1, (φ.symm ⟨x, hx⟩).2, ?_⟩
  exact (congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)).symm

/-- If the attachments of `A`, read as edges, lie in `S`, then the attachments of `A` lie in the
image of `S`. -/
theorem attachments_subset_image [Finite V] {A : Set V} {S : Set (Sym2 (Fin n))}
    (h : {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (φ ⟨e, he⟩ : V) ∈ attachments G A K} ⊆ S) :
    attachments G A K ⊆ edgeImage φ S := by
  classical
  have := Fintype.ofFinite V
  intro x hx
  obtain ⟨e, he, rfl⟩ := exists_edge (φ := φ) hx.1
  exact ⟨e, he, h ⟨he, hx⟩, rfl⟩

/-- The hypotheses of the branch-vertex and branch case, stated in `G`: the path hypotheses hold,
`c` is a branch-vertex, `q` is a branch, the attachments of `F \ {p₂}` lie in the clique at `c`, and
those of `F \ {p₁}` lie in the rung of `q`. -/
structure StarBranchContext (G : SimpleGraph V) (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (N : Fin n → Set V)
    (F : Set V) (P : List V) (p₁ p₂ : V) (c : Fin n) (q : List (Fin n)) : Prop where
  ready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂
  star : c ∈ branchVertices H
  branch : IsBranch H q
  first : attachments G (F \ {p₂}) K ⊆ N c
  last : attachments G (F \ {p₁}) K ⊆ edgeImage φ (trackEdges q)

variable {c : Fin n} {q : List (Fin n)}
  (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)

include h

/-- The path `P` is an induced path from `p₁` to `p₂`. -/
theorem StarBranchContext.isPathFrom_ends : IsPathFrom G P p₁ p₂ := h.ready.isPathFrom

/-- The vertex set of `P` is `F`. -/
theorem StarBranchContext.vertexSet_eq : {x : V | x ∈ P} = F := h.ready.vertexSet_eq

/-- The path `P` has at least two vertices. -/
theorem StarBranchContext.two_le_length : 2 ≤ P.length := by
  classical
  have hcard := h.ready.two_le_ncard
  have hset : F = (↑P.toFinset : Set V) := by
    rw [← StarBranchContext.vertexSet_eq h]
    ext x
    simp
  rw [hset, Set.ncard_coe_finset] at hcard
  exact hcard.trans P.toFinset_card_le

/-- The two ends of `P` differ. -/
theorem StarBranchContext.ends_ne : p₁ ≠ p₂ :=
  isPathFrom_ends_ne (StarBranchContext.isPathFrom_ends h) (by
    have := StarBranchContext.two_le_length h
    simp only [pathLength]
    omega)

private theorem first_mem : p₁ ∈ F := by
  rw [← StarBranchContext.vertexSet_eq h]
  exact mem_of_head?_eq_some (StarBranchContext.isPathFrom_ends h).2.1

private theorem last_mem : p₂ ∈ F := by
  rw [← StarBranchContext.vertexSet_eq h]
  exact mem_of_getLast?_eq_some (StarBranchContext.isPathFrom_ends h).2.2

/-- The set `N d` is the image of the edges of `H` at `d`. -/
theorem StarBranchContext.star_eq (d : Fin n) : N d = edgeImage φ (incidentEdges H d) :=
  h.ready.star_eq d

/-- The set `N d` lies in the appearance. -/
theorem StarBranchContext.star_subset (d : Fin n) : N d ⊆ K := by
  rw [StarBranchContext.star_eq h d]
  exact image_subset

/-- A neighbour of `p₁` in the appearance lies in the clique at `c`. -/
theorem StarBranchContext.first_adj_mem {x : V} (hx : x ∈ K) (ha : G.Adj p₁ x) : x ∈ N c :=
  h.first ⟨hx, p₁, ⟨first_mem h, StarBranchContext.ends_ne h⟩, ha.symm⟩

/-- A neighbour of `p₂` in the appearance lies in the rung of `q`. -/
theorem StarBranchContext.last_adj_mem {x : V} (hx : x ∈ K) (ha : G.Adj p₂ x) :
    x ∈ edgeImage φ (trackEdges q) :=
  h.last ⟨hx, p₂, ⟨last_mem h, (StarBranchContext.ends_ne h).symm⟩, ha.symm⟩

/-- Nonlocality forces a neighbor of the first end outside the branch. -/
theorem first_outside_branch : ∃ x ∈ N c \ edgeImage φ (trackEdges q), G.Adj p₁ x := by
  classical
  by_contra hn
  apply h.ready.not_local
  refine Or.inr ⟨q, h.branch, ?_⟩
  rintro e ⟨he, hxK, z, hzF, hxz⟩
  apply (image_mem_iff (φ := φ) he).mp
  by_cases hz : z = p₁
  · have ha : G.Adj p₁ (φ ⟨e, he⟩ : V) := hz ▸ hxz.symm
    by_contra hout
    exact hn ⟨_, ⟨StarBranchContext.first_adj_mem h hxK ha, hout⟩, ha⟩
  · exact h.last ⟨hxK, z, ⟨hzF, hz⟩, hxz⟩

/-- Nonlocality also forces a neighbor of the last end outside the star. -/
theorem last_outside_star : ∃ x ∈ edgeImage φ (trackEdges q) \ N c, G.Adj p₂ x := by
  classical
  by_contra hn
  apply h.ready.not_local
  refine Or.inl ⟨c, h.star, ?_⟩
  rintro e ⟨he, hxK, z, hzF, hxz⟩
  apply (image_mem_iff (φ := φ) he).mp
  rw [← StarBranchContext.star_eq h c]
  by_cases hz : z = p₂
  · have ha : G.Adj p₂ (φ ⟨e, he⟩ : V) := hz ▸ hxz.symm
    by_contra hout
    exact hn ⟨_, ⟨StarBranchContext.last_adj_mem h hxK ha, hout⟩, ha⟩
  · exact h.first ⟨hxK, z, ⟨hzF, hz⟩, hxz⟩

/-- The branch `q` has at least two vertices. -/
theorem branch_two_le_length : 2 ≤ q.length := by
  obtain ⟨x, ⟨⟨e, he, ⟨i, hi, _⟩, _⟩, _⟩, _⟩ := last_outside_star h
  omega

/-- Away from an overlap vertex, only the two ends can attach to the appearance. -/
theorem edges_except_overlap {r : V}
    (hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r}) :
    ∀ x ∈ P, ∀ y ∈ K, y ≠ r → G.Adj x y →
      (x = p₁ ∧ y ∈ N c \ {r}) ∨
      (x = p₂ ∧ y ∈ edgeImage φ (trackEdges q) \ {r}) := by
  intro x hx y hy hyr ha
  have hxF : x ∈ F := by rw [← StarBranchContext.vertexSet_eq h]; exact hx
  by_cases hx1 : x = p₁
  · exact Or.inl ⟨hx1, StarBranchContext.first_adj_mem h hy (hx1 ▸ ha), hyr⟩
  by_cases hx2 : x = p₂
  · exact Or.inr ⟨hx2, StarBranchContext.last_adj_mem h hy (hx2 ▸ ha), hyr⟩
  exact (hyr (hoverlap ⟨h.first ⟨hy, x, ⟨hxF, hx2⟩, ha.symm⟩,
    h.last ⟨hy, x, ⟨hxF, hx1⟩, ha.symm⟩⟩)).elim

/-- If the clique at `c` and the rung of `q` are disjoint, then every edge from `P` to the
appearance joins `p₁` to the clique at `c` or `p₂` to the rung of `q`. -/
theorem edges_of_disjoint
    (hdisj : Disjoint (N c) (edgeImage φ (trackEdges q))) :
    ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ N c) ∨ (x = p₂ ∧ y ∈ edgeImage φ (trackEdges q)) := by
  intro x hx y hy ha
  have hxF : x ∈ F := by rw [← StarBranchContext.vertexSet_eq h]; exact hx
  by_cases hx1 : x = p₁
  · exact Or.inl ⟨hx1, StarBranchContext.first_adj_mem h hy (hx1 ▸ ha)⟩
  by_cases hx2 : x = p₂
  · exact Or.inr ⟨hx2, StarBranchContext.last_adj_mem h hy (hx2 ▸ ha)⟩
  exact (Set.disjoint_left.mp hdisj
    (h.first ⟨hy, x, ⟨hxF, hx2⟩, ha.symm⟩)
    (h.last ⟨hy, x, ⟨hxF, hx1⟩, ha.symm⟩)).elim

/-- A star outside a branch has no vertex in its rung. -/
theorem star_disjoint_branch (hcq : c ∉ q) :
    Disjoint (N c) (edgeImage φ (trackEdges q)) := by
  apply Set.disjoint_left.mpr
  intro x hxN hxR
  rw [StarBranchContext.star_eq h c] at hxN
  obtain ⟨e, he, hec, rfl⟩ := hxN
  have heq := (image_mem_iff he).mp hxR
  obtain ⟨d, hed⟩ := Sym2.mem_iff_exists.mp hec.2
  rw [hed] at heq
  exact hcq (mem_of_mem_trackEdges heq).1

end PaperLib.PerfectGraph
