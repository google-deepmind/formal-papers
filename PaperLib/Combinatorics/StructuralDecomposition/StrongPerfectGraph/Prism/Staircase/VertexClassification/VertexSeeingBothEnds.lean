/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.DiagonalVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.MinorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import Mathlib.Tactic.TypeStar

/-!
# Vertices seeing both banister ends

A vertex outside the staircase adjacent to both ends of the banister satisfies the theorem on
vertices outside a staircase. It has a neighbour in the interior of the banister, and if it sees
both `A` and `B` it is major and then diagonal or central.

## Main results

* `staircase_vertex_cases_of_adj_both_ends`: the outcome for such a vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

section Helpers

variable {V : Type*}

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx (q : List V) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

/-- A one-element set is connected. -/
private theorem connectedSet_singleton (G : SimpleGraph V) (v : V) :
    ConnectedSet G ({v} : Set V) := by
  intro a b
  exact (Subtype.ext (a.property.trans b.property.symm) ▸ SimpleGraph.Reachable.refl a)

end Helpers

/-- A vertex outside a staircase adjacent to `b₀` and to `A ∪ C`, with no neighbour in `B`, is a
left star. -/
private theorem isLeftStar_of_adj_right_end_no_B {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hv : v ∉ staircaseVertices A C B R₀) (hb : G.Adj v b₀)
    (hvAC : ∃ x ∈ A ∪ C, G.Adj v x) (hBn : ∀ y ∈ B, ¬ G.Adj v y) :
    IsLeftStar G A C B v := by
  have hban := hK.isBanister
  have ha₀b₀ : a₀ ≠ b₀ :=
    isPathFrom_ends_ne hban.isPathFrom (le_trans (by decide : 1 ≤ 3) hK.three_le_length)
  refine isLeftStar_of_path_to_right_end G hG hK4' A C B hK.stepConnected a₀ b₀ R₀ hban
    v (fun h => hv (Or.inr h)) hvAC hBn [v, b₀] ⟨isPathList_pair hb, rfl, rfl⟩ ?_ ?_
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rintro (hc | hc)
      · exact hv (Or.inr hc)
      · exact hv (Or.inl ((hc : w = a₀) ▸ (isPathFrom_ends_mem hban.isPathFrom).1))
    · rcases List.mem_cons.mp hw with rfl | hw
      · rintro (hc | hc)
        · exact hban.isRightStar.notMem hc
        · exact ha₀b₀ (hc : w = a₀).symm
      · exact absurd hw List.not_mem_nil
  · intro w hw
    simp only [Set.mem_ofPred_eq, interior] at hw
    simp at hw

/-- If `v` outside a staircase sees both banister ends, an interior vertex of `R₀`, and vertices of
`A ∪ B ∪ C` and `B`, while missing some vertex of `A` and some vertex of `B`, then the interior of
`R₀` and `{v}` form a 1-breaker. -/
private theorem isOneBreaker_of_adj_both_ends {V : Type*}
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}
    (hK : IsStaircase G A C B a₀ R₀ b₀) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : G.Adj v a₀) (hRstar : ∃ x ∈ interior R₀, G.Adj v x)
    (hVS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x) (hBn : ∃ y ∈ B, G.Adj v y)
    (hAnn : ∃ a ∈ A, ¬ G.Adj v a) (hBnn : ∃ b ∈ B, ¬ G.Adj v b) :
    IsOneBreaker G A C B {w : V | w ∈ interior R₀} {v} := by
  have hban := hK.isBanister
  have hR₀ := hban.isPathFrom
  have hlen4 : 4 ≤ R₀.length := by
    have := hK.three_le_length
    have := length_eq_pathLength_add_one hR₀.isPathList
    omega
  have ha₀f : ∃ f ∈ ({w : V | w ∈ interior R₀} : Set V), G.Adj a₀ f := by
    refine ⟨R₀[1]'(by omega), getElem_mem_interior hR₀.isPathList (by omega) le_rfl (by omega), ?_⟩
    have h0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hR₀.head?_eq (by omega)
    have h := path_adj_succ hR₀.isPathList (i := 0) (by omega)
    rwa [h0] at h
  have hb₀f : ∃ f ∈ ({w : V | w ∈ interior R₀} : Set V), G.Adj b₀ f := by
    refine ⟨R₀[R₀.length - 2]'(by omega),
      getElem_mem_interior hR₀.isPathList (by omega) (by omega) (by omega), ?_⟩
    have hl : R₀[R₀.length - 1]'(by omega) = b₀ :=
      getElem_last_of_getLast? hR₀.getLast?_eq (by omega)
    have h := (path_adj_succ hR₀.isPathList (i := R₀.length - 2) (by omega)).symm
    have he : R₀[(R₀.length - 2) + 1]'(by omega) = b₀ :=
      (gidx R₀ (by omega) (by omega) (by omega)).trans hl
    rwa [he] at h
  obtain ⟨a, haA, hna⟩ := hAnn
  obtain ⟨b, hbB, hnb⟩ := hBnn
  refine ⟨hK.stepConnected,
    ⟨fun w hw => hban.notMem w (interior_subset hw), connectedSet_interior hR₀,
      hban.interior_anticomplete, ⟨a₀, hban.isLeftStar, ha₀f⟩, ⟨b₀, hban.isRightStar, hb₀f⟩⟩,
    ⟨fun q hq hc => hc.elim (fun h => hv (Or.inr (hq ▸ h)))
        (fun h => hv (Or.inl (interior_subset (hq ▸ h)))),
      connectedSet_singleton Gᶜ v⟩,
    ⟨⟨a, haA, v, rfl, fun hc => hna hc.symm⟩, ⟨b, hbB, v, rfl, fun hc => hnb hc.symm⟩⟩,
    by rintro q rfl; exact ⟨hRstar, hVS⟩,
    ⟨a₀, hban.isLeftStar, ha₀f, by rintro y rfl; exact ha.symm⟩,
    by rintro q rfl hcls; obtain ⟨y, hyB, hvy⟩ := hBn; exact hcls.anticomplete y (Or.inl hyB) hvy⟩

/-- For a maximal staircase, a vertex outside it adjacent to both `a₀` and `b₀` is minor, or major
and diagonal or central, or a star with a neighbour on the banister. -/
theorem staircase_vertex_cases_of_adj_both_ends {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : G.Adj v a₀) (hb : G.Adj v b₀) :
    (MinorForStaircase G A C B a₀ R₀ b₀ v ∧
        (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
        (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∨
      (MajorForStaircase G A C B R₀ v ∧
        (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
          CentralForStaircase G A C B a₀ R₀ b₀ v)) ∨
      ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
        (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)) := by
  classical
  have hS := hK.1.stepConnected
  have hban := hK.1.isBanister
  have hR₀ := hban.isPathFrom
  have hlen4 : 4 ≤ R₀.length := by
    have := hK.1.three_le_length
    have := length_eq_pathLength_add_one hR₀.isPathList
    omega
  have ha₀b₀ : a₀ ≠ b₀ := isPathFrom_ends_ne hR₀ (le_trans (by decide : 1 ≤ 3) hK.1.three_le_length)
  have hodd := (odd_rungs_and_odd_banister G hG hprism A C B hS a₀ b₀ R₀ hban).2
  have hRstar : ∃ x ∈ interior R₀, G.Adj v x := by
    by_contra hc
    push Not at hc
    have heven := even_of_path_closed_by_vertex hG hR₀ hlen4 (fun h => hv (Or.inl h)) ha hb hc
    rw [Nat.even_iff] at heven
    have hodd' := Nat.odd_iff.mp hodd
    have := length_eq_pathLength_add_one hR₀.isPathList
    omega
  by_cases hVS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x
  swap
  · exact Or.inl (minor_case_of_no_strip_neighbour G A C B a₀ b₀ R₀ hS v hv
      (by push Not at hVS; exact hVS))
  have hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H :=
    fun ⟨n, H, K, happ, _⟩ => hK4 ⟨n, H, K, happ⟩
  by_cases hBn : ∃ y ∈ B, G.Adj v y
  swap
  · push Not at hBn
    have hvAC : ∃ x ∈ A ∪ C, G.Adj v x := by
      obtain ⟨x, ((hx | hx) | hx), hvx⟩ := hVS
      · exact ⟨x, Or.inl hx, hvx⟩
      · exact absurd hvx (hBn x hx)
      · exact ⟨x, Or.inr hx, hvx⟩
    exact Or.inr (Or.inr (Or.inl ⟨isLeftStar_of_adj_right_end_no_B hG hK4' hK.1 hv hb hvAC hBn,
      b₀, (isPathFrom_ends_mem hR₀).2, ha₀b₀.symm, hb⟩))
  by_cases hAn : ∃ y ∈ A, G.Adj v y
  swap
  · push Not at hAn
    have hvBC : ∃ x ∈ B ∪ C, G.Adj v x := by
      obtain ⟨x, ((hx | hx) | hx), hvx⟩ := hVS
      · exact absurd hvx (hAn x hx)
      · exact ⟨x, Or.inl hx, hvx⟩
      · exact ⟨x, Or.inr hx, hvx⟩
    have hv' : v ∉ staircaseVertices B C A R₀.reverse := by
      rw [staircaseVertices_swap_ends A C B R₀]; exact hv
    have hls' := isLeftStar_of_adj_right_end_no_B hG hK4' (maximalStaircase_swap.mp hK).1
      hv' ha hvBC hAn
    exact Or.inr (Or.inr (Or.inr ⟨⟨fun h => hv (Or.inr h), hls'.complete, hls'.anticomplete⟩,
      a₀, (isPathFrom_ends_mem hR₀).1, ha₀b₀, ha⟩))
  by_cases hAc : VertexComplete G v A
  · exact staircase_vertex_cases_of_diagonal G hG A C B a₀ b₀ R₀ hK v hv
      (Or.inl ⟨hv, fun y hy => hy.elim (hAc y) (fun h => h ▸ hb)⟩)
  by_cases hBc : VertexComplete G v B
  · exact staircase_vertex_cases_of_diagonal G hG A C B a₀ b₀ R₀ hK v hv
      (Or.inr ⟨hv, fun y hy => hy.elim (hBc y) (fun h => h ▸ ha)⟩)
  exact (hbreaker ⟨A, C, B, {w : V | w ∈ interior R₀}, {v},
    isOneBreaker_of_adj_both_ends hK.1 hv ha hRstar hVS hBn
      (by by_contra hc; push Not at hc; exact hAc hc)
      (by by_contra hc; push Not at hc; exact hBc hc)⟩).elim

end PaperLib.PerfectGraph
