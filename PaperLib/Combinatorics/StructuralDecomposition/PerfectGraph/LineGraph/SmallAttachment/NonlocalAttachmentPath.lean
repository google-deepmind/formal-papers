/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.MinimalSetIsPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.NonlocalEdgePair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.PathCaseAnalysis
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.SingleVertexCase
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Small attachments to a line graph

Let `L(H)` be an appearance of a 3-connected graph `J` in a Berge graph `G`, and let `F` be a
connected set outside it with nonlocal attachments and no major vertex. Then `F` contains an induced
path whose ends attach to the appearance in one of a few controlled ways.

## Main results

* `exists_path_of_nonlocal_attachments`: a path in `F` with controlled attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.8)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `J` be 3-connected, and let `L(H)` be an appearance of `J` in `G` with
cliques `N c` at the vertices of `H`. Let `F` be a connected set outside the appearance whose
attachments are not local and which has no major vertex. Then there is an induced path `P` in `F`
with ends `p₁, p₂` such that either `p₁` and `p₂` are complete to the cliques at two vertices not on
a common branch and `P` has no other edges to the appearance, or there is a branch with rung `R`
such that the edges from `P` to the appearance take one of four forms near the cliques at the branch
ends. This is statement 5.8 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_path_of_nonlocal_attachments [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (F : Set V) (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hnotlocal : ¬ LocalForLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G F K})
    (hnomajor : ∀ x ∈ F, ¬ MajorForLineGraph G H K φ x) :
    ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧ (∀ x ∈ P, x ∈ F) ∧
      ((∃ c₁ c₂ : Fin n,
          (¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
          (∀ x ∈ N c₁, G.Adj p₁ x) ∧ (∀ x ∈ N c₂, G.Adj p₂ x) ∧
          (∀ x ∈ P, ∀ y ∈ K, G.Adj x y → (x = p₁ ∧ y ∈ N c₁) ∨ (x = p₂ ∧ y ∈ N c₂))) ∨
       (∃ (b₁ b₂ : Fin n) (q : List (Fin n)) (R : List V) (r₁ r₂ : V),
          b₁ ∈ branchVertices H ∧ b₂ ∈ branchVertices H ∧
          IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
          IsPathList G R ∧
          {x : V | x ∈ R} =
            {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
              e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)} ∧
          N b₁ ∩ {x : V | x ∈ R} = {r₁} ∧ N b₂ ∩ {x : V | x ∈ R} = {r₂} ∧
          (((∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧
            (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
           ((∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N b₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N b₂ \ {r₂}) ∨
              (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
            (Even (pathLength P) ↔ Even (pathLength R))) ∨
           (p₁ = p₂ ∧ (∀ x ∈ (N b₁ ∪ N b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
            (∀ y ∈ K, G.Adj p₁ y → y ∈ N b₁ ∪ N b₂ ∪ {z : V | z ∈ R}) ∧
            Even (pathLength R)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N b₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N b₂ \ {r₂})) ∧
            Even (pathLength P))))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨F₀, hF₀F, hF₀ne, hF₀conn, hF₀notlocal, hF₀min⟩ :=
    exists_minimal_nonlocal_connected_subset
      G m J hJ n H K hsub.1 φ F hFconn hnotlocal
  have hF₀K : F₀ ⊆ Kᶜ := hF₀F.trans hFK
  have hF₀major : ∀ x ∈ F₀, ¬ MajorForLineGraph G H K φ x :=
    fun x hx => hnomajor x (hF₀F hx)
  by_cases hsingleton : ∃ y : V, F₀ = {y}
  · obtain ⟨y, rfl⟩ := hsingleton
    have hyK : y ∉ K := hF₀K (by simp)
    obtain ⟨P, p₁, p₂, hP, hPy, hout⟩ :=
      connectedSetAttachmentOutcome_of_singleton
        G hG m J hJ n H K hsub φ N hN y hyK hF₀notlocal
          (hF₀major y (by simp))
    exact ⟨P, p₁, p₂, hP, fun x hx => hF₀F (hPy x hx), hout⟩
  · have hF₀card : 2 ≤ F₀.ncard := by
      have hpos : 0 < F₀.ncard := (Set.ncard_pos (Set.toFinite F₀)).mpr hF₀ne
      by_contra hnot
      have hone : F₀.ncard = 1 := by omega
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hone
      exact hsingleton ⟨y, hy⟩
    set X : Set (Sym2 (Fin n)) :=
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G F₀ K} with hX
    have hXE : X ⊆ H.edgeSet := by
      rw [hX]
      rintro e ⟨he, -⟩
      exact he
    obtain ⟨x₁, hx₁X, x₂, hx₂X, hpair⟩ :=
      exists_pair_not_local_of_not_local
        H ⟨m, J, hJ, hsub.1⟩ hsub.2 X hXE hF₀notlocal
    rw [hX] at hx₁X hx₂X
    obtain ⟨hx₁, hx₁att⟩ := hx₁X
    obtain ⟨hx₂, hx₂att⟩ := hx₂X
    obtain ⟨P, p₁, p₂, hP, hPF₀, -, hlocal₁, hlocal₂⟩ :=
      exists_path_of_minimal_nonlocal
        G m J hJ n H K hsub φ F₀ hF₀conn hF₀min
          x₁ x₂ hx₁ hx₂ hx₁att hx₂att hpair
    have hout :=
      pathAttachmentOutcome_of_local_ends
        G hG m J hJ n H K hsub φ N hN F₀ hF₀K hF₀notlocal
          P p₁ p₂ hP hPF₀ hlocal₁ hlocal₂ hF₀card
    rcases hout with hout | hout
    · exact ⟨P, p₁, p₂, hP, fun x hx => hF₀F (by rw [← hPF₀]; exact hx), hout⟩
    · refine ⟨P.reverse, p₂, p₁, isPathFrom_reverse hP,
        fun x hx => hF₀F (by rw [← hPF₀]; exact List.mem_reverse.mp hx), hout⟩

end PaperLib.PerfectGraph
