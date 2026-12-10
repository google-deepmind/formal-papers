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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.SetCorrespondence
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.NonlocalAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A path with nonlocal attachments to a knot appearance

When the antipaths of a knot have length one, its vertex set `K` is the line graph of a bipartite
subdivision `H` of `K₄`. Its four branch-vertices carry the triangles `{x₁, x₂, a₁}`, `{x₁, y₂,
a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂, b₂}`. This file checks the hypotheses of the result on paths with
nonlocal attachments to a line graph, for a connected set `F` outside `K`. The graph `K₄` is
3-connected. Attachments that are not local for the knot are not local for the line graph, by the
dictionary between the two. A vertex of `F` that is major for the line graph would have neighbours
in all but at most one vertex of each triangle, and this is excluded by assumption.

## Main results

* `exists_attachment_path_of_short_antipaths`: a path with one of the attachment patterns

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Every attachment of `F` in `K` lies in `K`. -/
theorem attachments_subset (G : SimpleGraph V) (F K : Set V) : attachments G F K ⊆ K :=
  fun _ hv => hv.1

omit [Fintype V] [DecidableEq V] in
/-- **The triangle form of `SaturatesLineGraph` at a branch-vertex.** -/
private theorem subsingleton_triangle_of_subsingleton_incident
    {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Fin n)} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ v = (↑(φ ⟨e, he⟩) : V)})
    (x : V) (c : Fin n)
    (h : (incidentEdges H c \
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj x (↑(φ ⟨e, he⟩) : V)}).Subsingleton) :
    (N c \ G.neighborSet x).Subsingleton := by
  intro u hu v hv
  obtain ⟨hu₁, hu₂⟩ := hu
  obtain ⟨hv₁, hv₂⟩ := hv
  rw [hN c] at hu₁ hv₁
  obtain ⟨e, he, hec, rfl⟩ := hu₁
  obtain ⟨e', he', hec', rfl⟩ := hv₁
  have hmem : e ∈ incidentEdges H c \
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj x (↑(φ ⟨e, he⟩) : V)} := by
    refine ⟨hec, ?_⟩
    rintro ⟨he₂, hadj⟩
    exact hu₂ hadj
  have hmem' : e' ∈ incidentEdges H c \
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj x (↑(φ ⟨e, he⟩) : V)} := by
    refine ⟨hec', ?_⟩
    rintro ⟨he₂, hadj⟩
    exact hv₂ hadj
  have : e = e' := h hmem hmem'
  subst this
  rfl

omit [DecidableEq V] [Fintype V] in
/-- Let the knot have antipaths `Q₁, Q₂` of length one, so that its vertex set `K` is an appearance
of `K₄` given by `H` and `φ`. Suppose its branch-vertices `c₁, c₂, c₃, c₄` carry the triangles `{x₁,
x₂, a₁}`, `{x₁, y₂, a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂, b₂}`. Let `F` be a connected set outside `K`
whose attachments are not local for the knot, and suppose no vertex of `F` has neighbours in all but
at most one vertex of each of these triangles. Then `F` contains a path with one of the attachment
patterns of the result on paths with nonlocal attachments to a line graph. -/
theorem exists_attachment_path_of_short_antipaths [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hQ1len : pathLength Q₁ = 1) (hQ2len : pathLength Q₂ = 1)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (n : ℕ) (H : SimpleGraph (Fin n)) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ v = (↑(φ ⟨e, he⟩) : V)})
    (c₁ c₂ c₃ c₄ : Fin n)
    (hbv : branchVertices H = ({c₁, c₂, c₃, c₄} : Set (Fin n)))
    (hNc₁ : N c₁ = ({x₁, x₂, a₁} : Set V)) (hNc₂ : N c₂ = ({x₁, y₂, a₂} : Set V))
    (hNc₃ : N c₃ = ({y₁, y₂, b₁} : Set V)) (hNc₄ : N c₄ = ({y₁, x₂, b₂} : Set V))
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    (hnomaj : ∀ f ∈ F, ¬ ((({x₁, x₂, a₁} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({x₁, y₂, a₂} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({y₁, y₂, b₁} : Set V) \ G.neighborSet f).Subsingleton ∧
      (({y₁, x₂, b₂} : Set V) \ G.neighborSet f).Subsingleton)) :
    ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧ (∀ x ∈ P, x ∈ F) ∧
      ((∃ c₁' c₂' : Fin n,
          (¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁' ∈ q ∧ c₂' ∈ q) ∧
          (∀ x ∈ N c₁', G.Adj p₁ x) ∧ (∀ x ∈ N c₂', G.Adj p₂ x) ∧
          (∀ x ∈ P, ∀ y ∈ K, G.Adj x y → (x = p₁ ∧ y ∈ N c₁') ∨ (x = p₂ ∧ y ∈ N c₂'))) ∨
       (∃ (d₁ d₂ : Fin n) (q : List (Fin n)) (R : List V) (r₁ r₂ : V),
          d₁ ∈ branchVertices H ∧ d₂ ∈ branchVertices H ∧
          IsBranch H q ∧ IsTrackFrom H q d₁ d₂ ∧
          IsPathList G R ∧
          {x : V | x ∈ R} =
            {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
              e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)} ∧
          N d₁ ∩ {x : V | x ∈ R} = {r₁} ∧ N d₂ ∩ {x : V | x ∈ R} = {r₂} ∧
          (((∀ x ∈ N d₁ \ {r₁}, G.Adj p₁ x) ∧
            (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
           ((∀ x ∈ N d₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N d₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
              (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N d₂ \ {r₂}) ∨
              (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
            (Even (pathLength P) ↔ Even (pathLength R))) ∨
           (p₁ = p₂ ∧ (∀ x ∈ (N d₁ ∪ N d₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
            (∀ y ∈ K, G.Adj p₁ y → y ∈ N d₁ ∪ N d₂ ∪ {z : V | z ∈ R}) ∧
            Even (pathLength R)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ N d₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N d₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N d₂ \ {r₂})) ∧
            Even (pathLength P))))) := by
  classical
  have := Fintype.ofFinite V
  refine exists_path_of_nonlocal_attachments G hG 4 (⊤ : SimpleGraph (Fin 4))
    k4_three_connected n H K happ.isBipartiteSubdivision φ N hN F hFsub hFconn ?_ ?_
  · intro hloc
    refine hFattach ?_
    exact ((knot_local_iff_and_resolves_iff G P₁ P₂ Q₁ Q₂ hknot K hK
      hQ1len hQ2len n H φ happ (attachments G F K)
      (attachments_subset G F K)).1).mpr hloc
  · -- No member of `F` is major, since none saturates all four corner triangles.
    intro f hf hmaj
    refine hnomaj f hf ⟨?_, ?_, ?_, ?_⟩
    · rw [← hNc₁]
      exact subsingleton_triangle_of_subsingleton_incident φ N hN f c₁
        (hmaj.2 c₁ (by rw [hbv]; simp))
    · rw [← hNc₂]
      exact subsingleton_triangle_of_subsingleton_incident φ N hN f c₂
        (hmaj.2 c₂ (by rw [hbv]; simp))
    · rw [← hNc₃]
      exact subsingleton_triangle_of_subsingleton_incident φ N hN f c₃
        (hmaj.2 c₃ (by rw [hbv]; simp))
    · rw [← hNc₄]
      exact subsingleton_triangle_of_subsingleton_incident φ N hN f c₄
        (hmaj.2 c₄ (by rw [hbv]; simp))

end PaperLib.PerfectGraph
