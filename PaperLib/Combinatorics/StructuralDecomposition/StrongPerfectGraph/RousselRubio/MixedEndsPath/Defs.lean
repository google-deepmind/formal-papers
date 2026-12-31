/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Paths whose ends are complete to different sets

Let `P` be a path of length more than one from `p₁` to `pₙ`, and let `X` and `Y` be sets such that
`p₁` is `X`-complete, `Y` is anticonnected, and `pₙ` is the only `Y`-complete vertex of `P`. Suppose
some vertex `z` is complete to `X ∪ Y` and has no neighbour on `P`. In the class `F₇`, if `P` is odd
and `X` and `X ∪ Y` are anticonnected, then `P` has an odd number of `X`-complete edges. This file
defines the setting, the counterexamples to this result, and the optimal counterexamples.

## Main definitions

* `IsMixedEndsPath`: the setting
* `IsEvenEdgePath`: the counterexamples
* `OptimalEvenEdgePath`: the optimal counterexamples

## Main results

* `IsMixedEndsPath.eq_add_one_or_even_sub`: the distance between two consecutive complete vertices
* `IsEvenEdgePath.exists_optimal`: an optimal counterexample exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

/-- The list `P` is a path of length more than one from `p₁` to `pₙ`, the set `Y` is anticonnected,
`p₁` is `X`-complete, and `pₙ` is the only `Y`-complete vertex of `P`. The vertex `z` is complete to
`X ∪ Y` and has no neighbour on `P`. So `P` has no vertex in `X ∪ Y`, and `z` is not on `P`. -/
structure IsMixedEndsPath (G : SimpleGraph V) (z : V) (X Y : Set V) (P : List V) (p₁ pₙ : V) :
    Prop where
  /-- The list `P` is a path from `p₁` to `pₙ`. -/
  isPathFrom : IsPathFrom G P p₁ pₙ
  /-- The path has length more than one. -/
  one_lt_pathLength : 1 < pathLength P
  /-- The set `Y` is anticonnected. -/
  right_anticonnected : AnticonnectedSet G Y
  /-- The first vertex is `X`-complete. -/
  vertexComplete_first : VertexComplete G p₁ X
  /-- The last vertex is the only `Y`-complete vertex of `P`. -/
  vertexComplete_right_iff : ∀ v ∈ P, VertexComplete G v Y ↔ v = pₙ
  /-- The vertex `z` is complete to `X ∪ Y`. -/
  hub_vertexComplete : VertexComplete G z (X ∪ Y)
  /-- The vertex `z` has no neighbour on `P`. -/
  hub_not_adj : ∀ v ∈ P, ¬ G.Adj z v

namespace IsMixedEndsPath

variable (h : IsMixedEndsPath G z X Y P p₁ pₙ)
include h

/-- The path has at least three vertices. -/
theorem two_lt_length : 2 < P.length := by
  have := h.one_lt_pathLength
  rw [pathLength] at this
  omega

/-- The vertex `p₁` is on the path. -/
theorem first_mem : p₁ ∈ P := h.isPathFrom.ends_mem.1

/-- The vertex `pₙ` is on the path. -/
theorem last_mem : pₙ ∈ P := h.isPathFrom.ends_mem.2

/-- The two ends of the path are different. -/
theorem first_ne_last : p₁ ≠ pₙ := h.isPathFrom.ends_ne h.one_lt_pathLength.le

/-- The vertex `z` is `X`-complete. -/
theorem hub_vertexComplete_left : VertexComplete G z X :=
  h.hub_vertexComplete.mono Set.subset_union_left

/-- The vertex `z` is `Y`-complete. -/
theorem hub_vertexComplete_right : VertexComplete G z Y :=
  h.hub_vertexComplete.mono Set.subset_union_right

/-- The vertex `pₙ` is `Y`-complete. -/
theorem vertexComplete_last : VertexComplete G pₙ Y :=
  (h.vertexComplete_right_iff _ h.last_mem).mpr rfl

/-- The vertex at position `i` is `Y`-complete exactly when `i` is the last position. -/
theorem vertexComplete_right_getElem_iff {i : ℕ} (hi : i < P.length) :
    VertexComplete G P[i] Y ↔ i = P.length - 1 :=
  (h.vertexComplete_right_iff _ (List.getElem_mem hi)).trans (h.isPathFrom.getElem_eq_last_iff hi)

/-- No vertex of the path is in `X ∪ Y`, since `z` is adjacent to all of `X ∪ Y`. -/
theorem notMem {v : V} (hv : v ∈ P) : v ∉ X ∪ Y :=
  fun hv' => h.hub_not_adj v hv (h.hub_vertexComplete v hv')

/-- A vertex of the path is different from every vertex of `X ∪ Y`. -/
theorem ne_of_mem {v x : V} (hv : v ∈ P) (hx : x ∈ X ∪ Y) : v ≠ x :=
  fun he => h.notMem hv (he ▸ hx)

/-- The vertex `z` is not on the path, since every vertex of the path has a neighbour there. -/
theorem hub_notMem : z ∉ P := by
  intro hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have h3 := h.two_lt_length
  obtain hi' | rfl : i + 1 < P.length ∨ i = P.length - 1 := by omega
  · exact h.hub_not_adj _ (List.getElem_mem hi') (h.isPathFrom.isPathList.adj_succ hi')
  · refine h.hub_not_adj _ (List.getElem_mem (show P.length - 2 < P.length by omega)) ?_
    rw [h.isPathFrom.getElem_last]
    exact h.isPathFrom.adj_penultimate (by omega)

/-- The set `Y` is nonempty, since `p₁` is not `Y`-complete. -/
theorem right_nonempty : Y.Nonempty := by
  by_contra hY
  exact h.first_ne_last ((h.vertexComplete_right_iff _ h.first_mem).mp
    fun y hy => (hY ⟨y, hy⟩).elim)

/-- In a graph in `F₇`, let `A ⊆ X ∪ Y` be anticonnected. If the vertices at positions `i < j` are
`A`-complete and no vertex between them is, then `j = i + 1` or `j - i` is even. -/
theorem eq_add_one_or_even_sub [Finite V] (hG : InF7 G) {A : Set V} (hA : AnticonnectedSet G A)
    (hAXY : A ⊆ X ∪ Y) {i j : ℕ} (hij : i < j) (hj : j < P.length)
    (hi : VertexComplete G P[i] A) (hjA : VertexComplete G P[j] A)
    (hno : ∀ (k : ℕ) (hk : k < P.length), i < k → k < j → ¬ VertexComplete G P[k] A) :
    j = i + 1 ∨ Even (j - i) := by
  refine or_iff_not_imp_left.mpr fun hne => ?_
  have hlen : pathLength ((P.drop i).take (j - i + 1)) = j - i := by
    rw [pathLength, length_slice P hij.le hj, Nat.add_sub_cancel]
  rw [← hlen]
  refine even_pathLength_of_no_interior_adj hG.isBerge
    (h.isPathFrom.isPathList.isPathFrom_slice hij.le hj) (by omega) hA (fun v hv => ?_) hi hjA
    (h.hub_vertexComplete.mono hAXY)
    fun v hv => h.hub_not_adj v (List.mem_of_mem_drop (List.mem_of_mem_take (interior_subset hv)))
  obtain ⟨k, hk, hik, hkj, rfl⟩ := (mem_interior_slice_iff P hij.le hj).mp hv
  exact hno k hk hik hkj

/-- The part of the path from position `i` to position `j` is again in this setting, with sets `X'`
and `Y'` inside `X ∪ Y`, if `i + 1 < j`, the vertex at position `i` is `X'`-complete, and the vertex
at position `j` is the only `Y'`-complete vertex of this part. -/
theorem slice {X' Y' : Set V} (hY' : AnticonnectedSet G Y') (hsub : X' ∪ Y' ⊆ X ∪ Y) {i j : ℕ}
    (hij : i + 1 < j) (hj : j < P.length) (hi : VertexComplete G P[i] X')
    (hjY : VertexComplete G P[j] Y')
    (hno : ∀ (k : ℕ) (hk : k < P.length), i ≤ k → k < j → ¬ VertexComplete G P[k] Y') :
    IsMixedEndsPath G z X' Y' ((P.drop i).take (j - i + 1)) P[i] P[j] where
  isPathFrom := h.isPathFrom.isPathList.isPathFrom_slice (by omega) hj
  one_lt_pathLength := by rw [pathLength, length_slice P (by omega) hj]; omega
  right_anticonnected := hY'
  vertexComplete_first := hi
  vertexComplete_right_iff v hv := by
    obtain ⟨k, hk, hik, hkj, rfl⟩ := (mem_slice_iff P (by omega) hj).mp hv
    refine ⟨fun hc => ?_, fun he => he ▸ hjY⟩
    obtain rfl : k = j := by
      by_contra hne
      exact hno k hk hik (by omega) hc
    rfl
  hub_vertexComplete := h.hub_vertexComplete.mono hsub
  hub_not_adj v hv := h.hub_not_adj v (List.mem_of_mem_drop (List.mem_of_mem_take hv))

end IsMixedEndsPath

/-- A counterexample to statement 17.5: in the setting of `IsMixedEndsPath`, the path is odd, `X`
and `X ∪ Y` are anticonnected, and the number of `X`-complete edges is even. -/
structure IsEvenEdgePath (G : SimpleGraph V) (z : V) (X Y : Set V) (P : List V) (p₁ pₙ : V) : Prop
    extends IsMixedEndsPath G z X Y P p₁ pₙ where
  /-- The path is odd. -/
  odd_pathLength : Odd (pathLength P)
  /-- The set `X` is anticonnected. -/
  left_anticonnected : AnticonnectedSet G X
  /-- The set `X ∪ Y` is anticonnected. -/
  union_anticonnected : AnticonnectedSet G (X ∪ Y)
  /-- The number of `X`-complete edges is even. -/
  even_ncard : Even (listCompleteEdges G X P).ncard

/-- An optimal counterexample to statement 17.5 for a graph in `F₇` and a vertex `z`. The path is as
short as possible. Subject to this, `X ∪ Y` is as small as possible, and subject to both,
`|X| + |Y|` is as small as possible. This is meant for finite graphs, since `Set.ncard` of an
infinite set is `0`. -/
structure OptimalEvenEdgePath (G : SimpleGraph V) (z : V) (X Y : Set V) (P : List V) (p₁ pₙ : V) :
    Prop extends IsEvenEdgePath G z X Y P p₁ pₙ where
  /-- The graph is in `F₇`. -/
  inF7 : InF7 G
  /-- No counterexample has a shorter path. -/
  length_le : ∀ {X' Y' : Set V} {P' : List V} {q₁ qₙ : V}, IsEvenEdgePath G z X' Y' P' q₁ qₙ →
    P.length ≤ P'.length
  /-- No counterexample with a path of the same length has a smaller union. -/
  ncard_union_le : ∀ {X' Y' : Set V} {P' : List V} {q₁ qₙ : V}, IsEvenEdgePath G z X' Y' P' q₁ qₙ →
    P'.length = P.length → (X ∪ Y).ncard ≤ (X' ∪ Y').ncard
  /-- No counterexample with a path of the same length and a union of the same size has a smaller
  total size. -/
  ncard_add_le : ∀ {X' Y' : Set V} {P' : List V} {q₁ qₙ : V}, IsEvenEdgePath G z X' Y' P' q₁ qₙ →
    P'.length = P.length → (X' ∪ Y').ncard = (X ∪ Y).ncard →
    X.ncard + Y.ncard ≤ X'.ncard + Y'.ncard

/-- If there is a counterexample, then there is an optimal one. -/
theorem IsEvenEdgePath.exists_optimal (h : IsEvenEdgePath G z X Y P p₁ pₙ) (hG : InF7 G) :
    ∃ (X' Y' : Set V) (P' : List V) (q₁ qₙ : V), OptimalEvenEdgePath G z X' Y' P' q₁ qₙ := by
  let C : Set V × Set V × List V × V × V → Prop := fun (A, B, Q, r₁, rₙ) =>
    IsEvenEdgePath G z A B Q r₁ rₙ
  obtain ⟨⟨X₁, Y₁, P₁, a₁, b₁⟩, h₁, hmin₁⟩ :=
    exists_min_nat C (fun (_, _, Q, _, _) => Q.length) ⟨(X, Y, P, p₁, pₙ), h⟩
  obtain ⟨⟨X₂, Y₂, P₂, a₂, b₂⟩, ⟨h₂, hl₂⟩, hmin₂⟩ :=
    exists_min_nat (fun t@(_, _, Q, _, _) => C t ∧ Q.length = P₁.length)
      (fun (A, B, _, _, _) => (A ∪ B).ncard) ⟨(X₁, Y₁, P₁, a₁, b₁), h₁, rfl⟩
  obtain ⟨⟨X', Y', P', q₁, qₙ⟩, ⟨h₃, hl₃, hu₃⟩, hmin₃⟩ :=
    exists_min_nat (fun t@(A, B, Q, _, _) => C t ∧ Q.length = P₁.length ∧
      (A ∪ B).ncard = (X₂ ∪ Y₂).ncard) (fun (A, B, _, _, _) => A.ncard + B.ncard)
      ⟨(X₂, Y₂, P₂, a₂, b₂), h₂, hl₂, rfl⟩
  exact ⟨X', Y', P', q₁, qₙ,
    { IsEvenEdgePath.toIsMixedEndsPath h₃, h₃ with
      inF7 := hG
      length_le := fun {A B Q r₁ rₙ} h' => hl₃.trans_le (hmin₁ (A, B, Q, r₁, rₙ) h')
      ncard_union_le := fun {A B Q r₁ rₙ} h' hl =>
        hu₃.trans_le (hmin₂ (A, B, Q, r₁, rₙ) ⟨h', hl.trans hl₃⟩)
      ncard_add_le := fun {A B Q r₁ rₙ} h' hl hu =>
        hmin₃ (A, B, Q, r₁, rₙ) ⟨h', hl.trans hl₃, hu.trans hu₃⟩ }⟩

/-! ### Examples -/

/-- The graph used in the witness below: the cycle `0 1 2 4 5 3`. -/
private def mixedEndsWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y =>
    (x, y) ∈ [((0 : Fin 6), (1 : Fin 6)), (1, 2), (2, 4), (4, 5), (5, 3), (3, 0)]

private instance : DecidableRel mixedEndsWitness.Adj := fun x y => by
  unfold mixedEndsWitness; infer_instance

/-- The ends of the path `0 1 2` are complete to `{3}` and to `{4}`, and `5` is adjacent to `3` and
`4`. -/
example : IsMixedEndsPath mixedEndsWitness 5 {3} {4} [0, 1, 2] 0 2 where
  isPathFrom := IsPathFrom.cons (isPathFrom_pair (by decide)) (by decide) (by decide) (by decide)
  one_lt_pathLength := by decide
  right_anticonnected := anticonnectedSet_singleton 4
  vertexComplete_first := vertexComplete_singleton.mpr (by decide)
  vertexComplete_right_iff := by
    simp only [vertexComplete_singleton]
    decide
  hub_vertexComplete := vertexComplete_union.mpr
    ⟨vertexComplete_singleton.mpr (by decide), vertexComplete_singleton.mpr (by decide)⟩
  hub_not_adj := by decide

end PaperLib.PerfectGraph
