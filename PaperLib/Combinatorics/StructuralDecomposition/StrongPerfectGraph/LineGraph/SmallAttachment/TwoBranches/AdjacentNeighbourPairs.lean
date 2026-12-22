/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoBranches.DistinctBranches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import Mathlib.Tactic.TypeStar

/-!
# Each end sees one adjacent pair

This file treats the case where each end of the path has exactly two neighbours in the appearance
and they are adjacent. The common end in `H` of each pair is internal to its branch and has degree
two, so the pair is its whole clique. The two internal vertices do not lie in a common branch, and
this gives the first alternative of `PathAttachmentOutcome`.

## Main definitions

* `TwoAdjacentNeighbors`: the neighbours of an end in the appearance are one adjacent pair

## Main results

* `outcome_of_two_pairs`: two adjacent pairs give the first alternative

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
variable {H : SimpleGraph (Fin n)} {K : Set V}
variable {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
variable {F : Set V} {P : List V} {p₁ p₂ : V}

/-- The endpoint's neighbors in the appearance are exactly one adjacent pair. -/
@[expose] def TwoAdjacentNeighbors (G : SimpleGraph V) (K : Set V) (p : V) : Prop :=
  ∃ a b : V, a ∈ K ∧ b ∈ K ∧ G.Adj a b ∧
    ∀ y ∈ K, G.Adj p y ↔ y = a ∨ y = b

/-- A common endpoint of two distinct edges of a track is internal to it. -/
theorem internal_of_two_edges {q : List (Fin n)} (hnd : q.Nodup)
    {e f : Sym2 (Fin n)} (he : e ∈ trackEdges q) (hf : f ∈ trackEdges q)
    (hef : e ≠ f) {c : Fin n} (hce : c ∈ e) (hcf : c ∈ f) :
    c ∈ interior q := by
  obtain ⟨i, hi, rfl⟩ := he
  obtain ⟨j, hj, rfl⟩ := hf
  rw [mem_interior_iff_exists_getElem_succ]
  rcases Sym2.mem_iff.mp hce with h₁ | h₁ <;>
    rcases Sym2.mem_iff.mp hcf with h₂ | h₂
  · have hij : i = j := hnd.getElem_inj_iff.mp (h₁.symm.trans h₂)
    subst j
    exact (hef rfl).elim
  · have hij : i = j + 1 := hnd.getElem_inj_iff.mp (h₁.symm.trans h₂)
    exact ⟨j, by omega, h₂.symm⟩
  · have hij : i + 1 = j := hnd.getElem_inj_iff.mp (h₁.symm.trans h₂)
    exact ⟨i, by omega, h₁.symm⟩
  · have hij : i + 1 = j + 1 := hnd.getElem_inj_iff.mp (h₁.symm.trans h₂)
    have hij' : i = j := by omega
    subst j
    exact (hef rfl).elim

/-- The adjacent pair of neighbors is exactly the star of an internal vertex. -/
private theorem pair_is_internal_star
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q : List (Fin n)} (hq : IsBranch H q)
    (hX : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q)
    (hpair : TwoAdjacentNeighbors G K p₁) :
    ∃ c ∈ interior q, ∀ y ∈ K, G.Adj p₁ y ↔ y ∈ N c := by
  obtain ⟨a, b, haK, hbK, hab, hp⟩ := hpair
  let e := φ.symm ⟨a, haK⟩
  let f := φ.symm ⟨b, hbK⟩
  have hea : (↑(φ e) : V) = a := congrArg Subtype.val (φ.apply_symm_apply ⟨a, haK⟩)
  have hfb : (↑(φ f) : V) = b := congrArg Subtype.val (φ.apply_symm_apply ⟨b, hbK⟩)
  have hpF : p₁ ∈ F := by
    rw [← h.vertexSet_eq]
    exact List.mem_of_mem_head? h.isPathFrom.head?_eq
  have hpa : G.Adj p₁ a := (hp a haK).mpr (Or.inl rfl)
  have hpb : G.Adj p₁ b := (hp b hbK).mpr (Or.inr rfl)
  have heq : e.val ∈ trackEdges q := hX
    ⟨e.property, hea.symm ▸ haK, p₁, ⟨hpF, IsNonlocalAttachmentPath.ends_ne h⟩, hea.symm ▸ hpa.symm⟩
  have hfq : f.val ∈ trackEdges q := hX
    ⟨f.property, hfb.symm ▸ hbK, p₁, ⟨hpF, IsNonlocalAttachmentPath.ends_ne h⟩, hfb.symm ▸ hpb.symm⟩
  have hefadj : H.lineGraph.Adj e f := by
    apply φ.map_rel_iff.mp
    -- unfold the goal: the steps below need this form
    change G.Adj (↑(φ e) : V) (↑(φ f) : V)
    rwa [hea, hfb]
  obtain ⟨hef, c, hce, hcf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hefadj
  have hef' : e.val ≠ f.val := fun hval => hef (Subtype.ext hval)
  have hcint := internal_of_two_edges hq.1.2.1 heq hfq hef' hce hcf
  have hpairsub : ({e.val, f.val} : Set (Sym2 (Fin n))) ⊆ H.incidenceSet c := by
    rintro d (rfl | rfl)
    · exact ⟨e.property, hce⟩
    · exact ⟨f.property, hcf⟩
  have hstar : H.incidenceSet c = {e.val, f.val} := by
    apply (Set.eq_of_subset_of_ncard_le hpairsub ?_ (Set.toFinite _)).symm
    rw [incidenceSet_ncard, Set.ncard_pair hef']
    have hnot := hq.2.1 c hcint
    rw [mem_branchVertices_iff] at hnot
    omega
  have hN : N c = {a, b} := by
    rw [h.star_eq c]
    ext y
    constructor
    · rintro ⟨g, hg, hgc, rfl⟩
      rw [hstar] at hgc
      rcases hgc with hge | hgf
      · left
        exact (congrArg (fun d : H.edgeSet => (↑(φ d) : V)) (Subtype.ext hge)).trans hea
      · right
        exact (congrArg (fun d : H.edgeSet => (↑(φ d) : V))
          (Subtype.ext (show g = f.val from hgf))).trans hfb
    · rintro (rfl | rfl)
      · exact ⟨e.val, e.property, ⟨e.property, hce⟩, hea.symm⟩
      · exact ⟨f.val, f.property, ⟨f.property, hcf⟩, hfb.symm⟩
  refine ⟨c, hcint, ?_⟩
  intro y hyK
  rw [hN]
  exact hp y hyK

/-- The first alternative follows from the two adjacent neighbor pairs. -/
theorem outcome_of_two_pairs
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    (hpair₁ : TwoAdjacentNeighbors G K p₁) (hpair₂ : TwoAdjacentNeighbors G K p₂) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ := by
  obtain ⟨c₁, hc₁, hstar₁⟩ := pair_is_internal_star h hq₁ hX₁ hpair₁
  obtain ⟨c₂, hc₂, hstar₂⟩ := pair_is_internal_star (IsNonlocalAttachmentPath.reverse h) hq₂ hX₂
      hpair₂
  have hNK : ∀ c, N c ⊆ K := by
    intro c y hy
    rw [h.star_eq c] at hy
    obtain ⟨e, he, _, rfl⟩ := hy
    exact (φ ⟨e, he⟩).property
  refine Or.inl ⟨c₁, c₂, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, hr, hc₁r, hc₂r⟩
    have he₁ := branch_edges_eq_of_internal h.isKConnected h.isSubdivision hq₁ hr hc₁ hc₁r
    have he₂ := branch_edges_eq_of_internal h.isKConnected h.isSubdivision hq₂ hr hc₂ hc₂r
    exact branches_ne h hq₁ hX₁ hX₂ (he₁.trans he₂.symm)
  · intro y hy
    exact (hstar₁ y (hNK c₁ hy)).mpr hy
  · intro y hy
    exact (hstar₂ y (hNK c₂ hy)).mpr hy
  · intro x hx y hy hxy
    have hxF : x ∈ F := h.vertexSet_eq ▸ hx
    rcases adjacent_vertex_is_end h hq₁ hq₂ hX₁ hX₂ hxF hy hxy with rfl | rfl
    · exact Or.inl ⟨rfl, (hstar₁ y hy).mp hxy⟩
    · exact Or.inr ⟨rfl, (hstar₂ y hy).mp hxy⟩

end PaperLib.PerfectGraph
