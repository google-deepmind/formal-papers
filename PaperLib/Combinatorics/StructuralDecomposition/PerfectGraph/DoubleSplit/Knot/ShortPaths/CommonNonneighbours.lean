/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.SetCorrespondence
import Mathlib.Tactic.TypeStar

/-!
# Vertices of a knot with no neighbour in `F`

When the paths of the knot have length one, the proof works with the set `nonAttachments G K F` of
vertices of `K` that are complete to `F` in the complement. For `F` outside `K`, these are the
vertices of `K` with no neighbour in `F`. This file defines this set and proves two facts about it.
If it saturates the line graph carried by `K` in the complement, then each clique at a branch-vertex
has at most one vertex outside it. If moreover the attachments of `F` are not local for the knot,
the set misses all of `Q₁` or all of `Q₂`. Indeed, the attachments are the rest of `K`, so the set
does not resolve the knot in the complement. A saturating set that meets both antipaths would
resolve it, by the dictionary between the knot and its line graph.

## Main definitions

* `nonAttachments`: the vertices of `K` with no neighbour in `F`

## Main results

* `subsingleton_clique_diff_nonAttachments`: each clique has at most one other vertex
* `disjoint_nonAttachments_antipath`: the set misses one antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The set of vertices of `K` that are complete to `F` in the complement of `G`. For `F` outside
`K`, these are the vertices of `K` with no neighbour in `F`. -/
@[expose] def nonAttachments (G : SimpleGraph V) (K F : Set V) : Set V :=
  {v ∈ K | VertexComplete Gᶜ v F}

/-- Outside `F`, being complete to `F` in the complement means having no neighbour in `F`. -/
private theorem mem_common_iff {G : SimpleGraph V} {K F : Set V} (hF : F ⊆ Kᶜ) {v : V} :
    v ∈ nonAttachments G K F ↔ v ∈ K ∧ ∀ f ∈ F, ¬ G.Adj v f := by
  constructor
  · rintro ⟨hv, hc⟩
    exact ⟨hv, fun f hf => (hc f hf).2⟩
  · rintro ⟨hv, hc⟩
    refine ⟨hv, fun f hf => ⟨?_, hc f hf⟩⟩
    rintro rfl
    exact hF hf hv

/-- The vertices of `K` outside `nonAttachments G K F` are precisely the attachments of `F`. -/
private theorem diff_common_eq_attachments {G : SimpleGraph V} {K F : Set V} (hF : F ⊆ Kᶜ) :
    K \ nonAttachments G K F = attachments G F K := by
  ext v
  rw [Set.mem_sdiff, mem_common_iff hF]
  unfold attachments IsAttachment
  simp only [Set.mem_ofPred_eq, not_and, not_forall, not_not]
  tauto

/-- Nonlocal attachments of `F` imply that `nonAttachments G K F` does not resolve the
complement knot. -/
private theorem common_not_resolves {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂) {K F : Set V}
    (hK : KnotInduces P₁ P₂ Q₁ Q₂ K) (hF : F ⊆ Kᶜ)
    (hlocal : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K)) :
    ¬ ResolvesKnot Gᶜ Q₁ Q₂ P₁.reverse P₂.reverse (nonAttachments G K F) := by
  intro hres
  have h := (resolvesKnot_iff_localForKnot_compl
    (isKnot_compl hknot) (knotInduces_compl hK)).mp hres
  apply hlocal
  simpa only [compl_compl, LocalForKnot, List.mem_reverse,
    diff_common_eq_attachments hF] using h

/-- The edges of `H` whose images lie in `nonAttachments G K F` are those complete to `F` in the
complement. -/
private theorem edge_common_eq {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin n)} {K F : Set V}
    (phi : H.lineGraph ≃g Gᶜ.induce K) :
    {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (↑(phi ⟨e, he⟩) : V) ∈ nonAttachments G K F} =
    {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F} := by
  ext e
  constructor
  · rintro ⟨he, _, hc⟩
    exact ⟨he, hc⟩
  · rintro ⟨he, hc⟩
    exact ⟨he, (phi ⟨e, he⟩).property, hc⟩

/-- Let `L(H)` be carried by `K` in the complement through `φ`, with cliques `N c`. If the vertices
of `K` complete to `F` in the complement saturate `L(H)`, then for every branch-vertex `c` at most
one vertex of `N c` lies outside `nonAttachments G K F`. -/
theorem subsingleton_clique_diff_nonAttachments {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin
    n)} {K F : Set V}
    (phi : H.lineGraph ≃g Gᶜ.induce K) (N : Fin n → Set V)
    (hN : ∀ c, N c = {v : V | ∃ e, ∃ he : e ∈ H.edgeSet,
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (hsat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F})
    {c : Fin n} (hc : c ∈ branchVertices H) :
    (N c \ nonAttachments G K F).Subsingleton := by
  rintro u ⟨hu, huX⟩ v ⟨hv, hvX⟩
  rw [hN c] at hu hv
  obtain ⟨e, he, hec, rfl⟩ := hu
  obtain ⟨e', he', hec', rfl⟩ := hv
  have heX : e ∉ {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F} := by
    rintro ⟨_, h⟩
    exact huX ⟨(phi ⟨e, he⟩).property, h⟩
  have heX' : e' ∉ {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F} := by
    rintro ⟨_, h⟩
    exact hvX ⟨(phi ⟨e', he'⟩).property, h⟩
  have heq := hsat c hc ⟨hec, heX⟩ ⟨hec', heX'⟩
  subst e'
  rfl

/-- An edge of a path of length at least two has an internal end. Thus it cannot be
complete to `F` when every internal vertex fails to be complete to `F`. -/
theorem no_complete_edge {G : SimpleGraph V} {p : List V} {a b : V} {F : Set V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ pathLength p)
    (hinterior : ∀ w ∈ interior p, ¬ VertexComplete G w F) :
    ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G F u v := by
  rintro ⟨u, hu, v, hv, hadj, huc, hvc⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hc := (path_adj_iff hp.1 hi hj).mp hadj
  have hl := length_eq_pathLength_add_one hp.1
  have hmid : (1 ≤ i ∧ i + 2 ≤ p.length) ∨ (1 ≤ j ∧ j + 2 ≤ p.length) := by omega
  rcases hmid with h | h
  · exact hinterior _ (getElem_mem_interior hp.1 hi h.1 h.2) huc
  · exact hinterior _ (getElem_mem_interior hp.1 hj h.1 h.2) hvc

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let a knot have paths of length one, and let `F` lie outside its vertex set `K`, with
attachments that are not local for the knot. Let `L(H)` be an appearance of `K₄` in the complement
carried by `K`. If `nonAttachments G K F` saturates `L(H)`, then it is disjoint from `Q₁` or from
`Q₂`. -/
theorem disjoint_nonAttachments_antipath [Finite V] {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂) {K F : Set V}
    (hK : KnotInduces P₁ P₂ Q₁ Q₂ K) (hF : F ⊆ Kᶜ)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hlocal : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    {n : ℕ} {H : SimpleGraph (Fin n)} (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (hsat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F}) :
    Disjoint (nonAttachments G K F) {v | v ∈ Q₁} ∨ Disjoint (nonAttachments G K F) {v | v ∈
        Q₂} := by
  classical
  have := Fintype.ofFinite V
  have hnres := common_not_resolves hknot hK hF hlocal
  have h92 := (knot_local_iff_and_resolves_iff Gᶜ Q₁ Q₂ P₁.reverse P₂.reverse
    (isKnot_compl hknot) K (knotInduces_compl hK)
    (by simpa [pathLength_reverse] using hP₁len)
    (by simpa [pathLength_reverse] using hP₂len)
    n H phi happ (nonAttachments G K F) (fun _ hv => hv.1)).2
  rw [edge_common_eq phi] at h92
  by_contra h
  have hn : ¬ Disjoint (nonAttachments G K F) {v | v ∈ Q₁} ∧
      ¬ Disjoint (nonAttachments G K F) {v | v ∈ Q₂} := not_or.mp h
  exact hnres (h92.mpr ⟨hsat, Set.not_disjoint_iff.mp hn.1, Set.not_disjoint_iff.mp hn.2⟩)

end PaperLib.PerfectGraph
