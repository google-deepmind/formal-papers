/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.VertexCasesSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# Diagonal vertices

A vertex outside a maximal staircase that is left-diagonal or right-diagonal satisfies the theorem
on vertices outside a staircase. If it has a neighbour on a rung, it can be linked onto a triangle,
so it has a neighbour in `A` and is major.

## Main results

* `staircase_vertex_cases_of_diagonal`: the outcome for a diagonal vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

section Helpers

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V}

/-- Every vertex of a rung of the strip `(A, C, B)` lies in `V(S) = A ∪ B ∪ C`. -/
private theorem rung_mem_union {a b : V} {p : List V}
    (h : IsRungOfStrip G A C B a p b) : ∀ y ∈ p, y ∈ A ∪ B ∪ C := by
  intro y hy
  by_cases hya : y = a
  · exact Or.inl (Or.inl (by rw [hya]; exact h.left_mem))
  by_cases hyb : y = b
  · exact Or.inl (Or.inr (by rw [hyb]; exact h.right_mem))
  · exact Or.inr (h.interior_mem y
      ((mem_interior_iff_of_pathFrom h.isPathFrom).mpr
          ⟨hy, hya, hyb⟩))

/-- A vertex of a rung which is neither of its two ends lies in `C`. -/
private theorem rung_mem_C {a b : V} {p : List V}
    (h : IsRungOfStrip G A C B a p b) {y : V} (hy : y ∈ p) (hya : y ≠ a) (hyb : y ≠ b) :
    y ∈ C :=
  h.interior_mem y ((mem_interior_iff_of_pathFrom h.isPathFrom).mpr
    ⟨hy, hya, hyb⟩)

/-- Dropping the last vertex of a path with distinct ends gives an induced path with the same head
whose vertices are all path vertices except the last end. -/
private theorem init_path {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) (huw : u ≠ w) :
    IsPathList G p.dropLast ∧ p.dropLast.head? = some u ∧
      ∀ y : V, (y ∈ p.dropLast ↔ (y ∈ p ∧ y ≠ w)) := by
  have hne : p ≠ [] := hp.ne_nil
  have hnd : p.Nodup := hp.nodup
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hne
  have hlast : p.getLast hne = w :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hp.getLast?_eq)
  have h2 : 2 ≤ p.length := by
    by_contra hc
    push Not at hc
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : p.length = 1)
    have e1 : a = u := by simpa using hp.head?_eq
    have e2 : a = w := by simpa using hp.getLast?_eq
    exact huw (e1.symm.trans e2)
  have hdl : p.dropLast = p.take (p.length - 1) := List.dropLast_eq_take
  refine ⟨?_, ?_, ?_⟩
  · rw [hdl]
    exact isPathList_take hp.isPathList (by omega)
  · have h0 : 0 < (p.take (p.length - 1)).length := by rw [List.length_take]; omega
    rw [hdl, List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
    congr 1
    rw [List.getElem_take]
    exact getElem_zero_of_head? hp.head?_eq hpos
  · intro y
    rw [mem_dropLast_iff hnd hne, hlast]

end Helpers

/-- A right-diagonal vertex that has a neighbour in `A ∪ C` also has a neighbour in `A`, by
linking it onto the triangle `{a₀, a₁, a₂}` of a step containing that neighbour. -/
private theorem exists_adj_A_of_rightDiagonal_adj_AC {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}
    (hS : StepConnected G A C B) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hvB : VertexComplete G v B) (hva₀ : G.Adj v a₀)
    (hAC : ∃ x ∈ A ∪ C, G.Adj v x) : ∃ y ∈ A, G.Adj v y := by
  classical
  have := Fintype.ofFinite V
  have hls : IsLeftStar G A C B a₀ := hban.isLeftStar
  obtain ⟨x, hxAC, hvx⟩ := hAC
  have hxS : x ∈ A ∪ B ∪ C := hxAC.elim (fun hx => Or.inl (Or.inl hx)) Or.inr
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hxmem⟩ := hS.exists_step x hxS
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, ⟨hr₁, hr₂, hdisj, hcross⟩, hxR₁⟩ :
      ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
        IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ x ∈ R₁ :=
    hxmem.elim (fun h => ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, h⟩)
      (fun h => ⟨a₂, R₂, b₂, a₁, R₁, b₁, isStep_symm hstep, h⟩)
  have ha₁A : a₁ ∈ A := hr₁.left_mem
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have ha₂A : a₂ ∈ A := hr₂.left_mem
  have hb₂B : b₂ ∈ B := hr₂.right_mem
  have ha₁b₁ : a₁ ≠ b₁ := fun h => Set.disjoint_left.mp hS.disjoint.1 ha₁A (h ▸ hb₁B)
  have hxb₁ : x ≠ b₁ := fun h => hxAC.elim
    (fun hx => Set.disjoint_left.mp hS.disjoint.1 hx (h ▸ hb₁B))
    (fun hx => Set.disjoint_left.mp hS.disjoint.2.2 (h ▸ hb₁B) hx)
  obtain ⟨hP₂path, hP₂head, hP₂mem⟩ := init_path hr₁.isPathFrom ha₁b₁
  have hlink : (G.Adj v a₀ ∧ G.Adj v a₁) ∨ (G.Adj v a₀ ∧ G.Adj v a₂) ∨
      (G.Adj v a₁ ∧ G.Adj v a₂) := by
    refine adj_two_of_linked_onto_triangle G hG v a₀ a₁ a₂
      ⟨[a₀], R₁.dropLast, R₂, ⟨isPathList_singleton G a₀, hP₂path, hr₂.isPathFrom.isPathList⟩,
        ⟨?_, ?_, ?_⟩, ⟨Or.inl rfl, Or.inl hP₂head, Or.inl hr₂.isPathFrom.head?_eq⟩,
        ⟨?_, ?_, ?_⟩, ⟨⟨a₀, List.mem_singleton_self a₀, hva₀⟩,
          ⟨x, (hP₂mem x).mpr ⟨hxR₁, hxb₁⟩, hvx⟩,
          ⟨b₂, (isPathFrom_ends_mem hr₂.isPathFrom).2, hvB b₂ hb₂B⟩⟩⟩
    · intro y hy hc
      rw [List.mem_singleton] at hy; subst hy
      exact hls.notMem (rung_mem_union hr₁ y ((hP₂mem y).mp hc).1)
    · intro y hy hc
      rw [List.mem_singleton] at hy; subst hy
      exact hls.notMem (rung_mem_union hr₂ y hc)
    · intro y hy
      exact hdisj y ((hP₂mem y).mp hy).1
    · intro y hy z hz
      rw [List.mem_singleton] at hy; subst hy
      obtain ⟨hzR₁, hzb₁⟩ := (hP₂mem z).mp hz
      refine ⟨fun hadj => ⟨rfl, by_contra fun hza₁ =>
        hls.anticomplete z (Or.inr (rung_mem_C hr₁ hzR₁ hza₁ hzb₁)) hadj⟩,
        fun ⟨_, h⟩ => h ▸ hls.complete a₁ ha₁A⟩
    · intro y hy z hz
      rw [List.mem_singleton] at hy; subst hy
      refine ⟨fun hadj => ⟨rfl, by_contra fun hza₂ => ?_⟩, fun ⟨_, h⟩ => h ▸ hls.complete a₂ ha₂A⟩
      by_cases hzb₂ : z = b₂
      · exact hls.anticomplete z (Or.inl (hzb₂ ▸ hb₂B)) hadj
      · exact hls.anticomplete z (Or.inr (rung_mem_C hr₂ hz hza₂ hzb₂)) hadj
    · intro y hy z hz
      obtain ⟨hyR₁, hyb₁⟩ := (hP₂mem y).mp hy
      rw [hcross y hyR₁ z hz]
      exact ⟨fun h => h.elim id (fun h => absurd h.1 hyb₁), Or.inl⟩
  rcases hlink with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact ⟨a₁, ha₁A, h⟩
  · exact ⟨a₂, ha₂A, h⟩
  · exact ⟨a₁, ha₁A, h⟩

/-- A right-diagonal vertex outside a maximal staircase satisfies the vertex-classification
dichotomy. -/
private theorem rightDiagonalCase {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (hrd : RightDiagonal G A C B a₀ R₀ v) :
    (MinorForStaircase G A C B a₀ R₀ b₀ v ∧
        (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
        (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∨
      (MajorForStaircase G A C B R₀ v ∧
        (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
          CentralForStaircase G A C B a₀ R₀ b₀ v)) ∨
      ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
        (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)) := by
  classical
  have := Fintype.ofFinite V
  have hS := hK.1.stepConnected
  have hban := hK.1.isBanister
  have hvB : VertexComplete G v B := fun x hx => hrd.2 x (Or.inl hx)
  have hva₀ : G.Adj v a₀ := hrd.2 a₀ (Or.inr rfl)
  have ha₀R₀ : a₀ ∈ R₀ := (isPathFrom_ends_mem hban.isPathFrom).1
  have ha₀b₀ : a₀ ≠ b₀ :=
    isPathFrom_ends_ne hban.isPathFrom (le_trans (by decide : 1 ≤ 3) hK.1.three_le_length)
  by_cases hAC : ∃ x ∈ A ∪ C, G.Adj v x
  · have hvA := exists_adj_A_of_rightDiagonal_adj_AC G hG hS hban hvB hva₀ hAC
    obtain ⟨b, hbB⟩ := hS.nonempty.2
    exact Or.inr (Or.inl ⟨⟨hv, hvA, ⟨b, hbB, hvB b hbB⟩, ⟨a₀, ha₀R₀, hva₀⟩⟩, Or.inr (Or.inl hrd)⟩)
  · push Not at hAC
    exact Or.inr (Or.inr (Or.inr ⟨⟨fun h => hv (Or.inr h), hvB, hAC⟩, a₀, ha₀R₀, ha₀b₀, hva₀⟩))

/-- For a maximal staircase, a vertex outside it that is left-diagonal or right-diagonal is minor,
or major and diagonal or central, or a star with a neighbour on the banister. -/
theorem staircase_vertex_cases_of_diagonal {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (hdiag : LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v) :
    (MinorForStaircase G A C B a₀ R₀ b₀ v ∧
        (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
        (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∨
      (MajorForStaircase G A C B R₀ v ∧
        (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
          CentralForStaircase G A C B a₀ R₀ b₀ v)) ∨
      ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
        (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x)) := by
  classical
  have := Fintype.ofFinite V
  rcases hdiag with hld | hrd
  · -- Exchange the two ends of the strip to reduce to the right-diagonal case.
    refine staircase_vertex_cases_of_swap G A C B a₀ b₀ R₀ v ?_
    have hv' : v ∉ staircaseVertices B C A R₀.reverse := by
      rw [staircaseVertices_swap_ends A C B R₀]; exact hv
    exact rightDiagonalCase G hG B C A b₀ a₀ R₀.reverse (maximalStaircase_swap.mp hK) v hv'
      ⟨hv', hld.2⟩
  · exact rightDiagonalCase G hG A C B a₀ b₀ R₀ hK v hv hrd

end PaperLib.PerfectGraph
