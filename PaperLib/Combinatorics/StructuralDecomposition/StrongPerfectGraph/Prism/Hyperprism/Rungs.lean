/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# Rungs of a hyperprism

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file studies how rungs of one strip interact. Two rungs that meet or are joined by an edge give
a rung from the `A`-end of one to the `B`-end of the other. So each `Cᵢ` is exactly the union of the
interiors of the `i`-rungs. These facts are used each time a bigger hyperprism is built.

## Main results

* `exists_rung_join`: joining two linked rungs
* `mem_C_iff_exists_rung`: `Cᵢ` is the union of rung interiors

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}

/-! ### `dropLast` and `tail` of a path -/

/-- A vertex lies in the tail of a path from `u` exactly when it lies on the path and differs from
`u`. -/
theorem mem_tail_iff_of_pathFrom {p : List V} {u v : V} (h : IsPathFrom G p u v) {x : V} :
    x ∈ p.tail ↔ (x ∈ p ∧ x ≠ u) := by
  cases p with
  | nil => exact absurd rfl h.1.1
  | cons a t =>
    have ha : a = u := Option.some.inj h.2.1
    have hnd : (a :: t).Nodup := h.1.nodup
    simp only [List.tail_cons]
    constructor
    · intro hx
      refine ⟨List.mem_cons_of_mem _ hx, ?_⟩
      intro hxu
      have hxa : x = a := hxu.trans ha.symm
      rw [hxa] at hx
      exact (List.nodup_cons.mp hnd).1 hx
    · rintro ⟨hx, hxu⟩
      rcases List.mem_cons.mp hx with hxa | hx'
      · exact absurd (hxa.trans ha) hxu
      · exact hx'

/-- A vertex lies in a path to `v` without its last vertex exactly when it lies on the path and
differs from `v`. -/
theorem mem_dropLast_iff_of_pathFrom {p : List V} {u v : V} (h : IsPathFrom G p u v) {x : V} :
    x ∈ p.dropLast ↔ (x ∈ p ∧ x ≠ v) := by
  have hne : p ≠ [] := h.1.1
  rw [mem_dropLast_iff h.1.nodup hne]
  have hv : p.getLast hne = v := by
    have hg := h.2.2
    rw [List.getLast?_eq_some_getLast hne] at hg
    exact Option.some_injective _ hg
  rw [hv]

/-- Removing the last vertex of a path with at least two vertices gives a path. -/
theorem isPathList_dropLast {p : List V} (h : IsPathList G p) (hlen : 2 ≤ p.length) :
    IsPathList G p.dropLast := by
  rw [List.dropLast_eq_take]
  exact isPathList_take h (by omega)

/-- Removing the first vertex of a path with at least two vertices gives a path. -/
theorem isPathList_tail {p : List V} (h : IsPathList G p) (hlen : 2 ≤ p.length) :
    IsPathList G p.tail := by
  rw [← List.drop_one]
  exact isPathList_drop h (by omega)

/-! ### Extracting a rung from a connected set -/

/-- A connected subset of `Sᵢ` that meets `Aᵢ` only in `x` and `Bᵢ` only in `w` contains an
`i`-rung from `x` to `w`. -/
private theorem exists_rung_of_connected (i : Fin 3) {W : Set V}
    (hWconn : ConnectedSet G W) (hWS : ∀ z ∈ W, z ∈ A i ∪ B i ∪ C i)
    {x w : V} (hx : x ∈ W) (hxA : x ∈ A i) (hw : w ∈ W) (hwB : w ∈ B i)
    (hWA : ∀ z ∈ W, z ∈ A i → z = x) (hWB : ∀ z ∈ W, z ∈ B i → z = w) :
    ∃ p : List V, IsRungFrom G A B C i p x w := by
  obtain ⟨p, hp, hpW⟩ := exists_isPathFrom_of_connected hWconn hx hw
  refine ⟨p, hxA, hwB, hp, ?_⟩
  intro z hz
  rw [mem_interior_iff_of_pathFrom hp] at hz
  obtain ⟨hzp, hzx, hzw⟩ := hz
  rcases hWS z (hpW z hzp) with (hzA | hzB) | hzC
  · exact absurd (hWA z (hpW z hzp) hzA) hzx
  · exact absurd (hWB z (hpW z hzp) hzB) hzw
  · exact hzC

/-! ### The two halves of a rung -/

section Halves

variable {i : Fin 3} {P : List V} {x y : V}

private theorem rung_dropLast_connected (hH : IsHyperprism G A B C)
    (hP : IsRungFrom G A B C i P x y) : ConnectedSet G {z : V | z ∈ P.dropLast} := by
  have ⟨_, _, hpath, _⟩ := hP
  exact connectedSet_setOf_mem_of_isPathList
    (isPathList_dropLast hpath.1 (rung_two_le_length hH hP))

private theorem rung_tail_connected (hH : IsHyperprism G A B C)
    (hP : IsRungFrom G A B C i P x y) : ConnectedSet G {z : V | z ∈ P.tail} := by
  have ⟨_, _, hpath, _⟩ := hP
  exact connectedSet_setOf_mem_of_isPathList
    (isPathList_tail hpath.1 (rung_two_le_length hH hP))

/-- A vertex of a rung without its last vertex lies on the rung. -/
private theorem rung_mem_of_mem_dropLast (hP : IsRungFrom G A B C i P x y) {z : V}
    (hz : z ∈ P.dropLast) : z ∈ P := by
  obtain ⟨_, _, hpath, _⟩ := hP
  exact ((mem_dropLast_iff_of_pathFrom hpath).mp hz).1

/-- A vertex of a rung without its first vertex lies on the rung. -/
private theorem rung_mem_of_mem_tail (hP : IsRungFrom G A B C i P x y) {z : V}
    (hz : z ∈ P.tail) : z ∈ P := by
  obtain ⟨_, _, hpath, _⟩ := hP
  exact ((mem_tail_iff_of_pathFrom hpath).mp hz).1

/-- The `A`-half of a rung misses `Bᵢ` altogether. -/
private theorem rung_dropLast_notMem_B (hH : IsHyperprism G A B C)
    (hP : IsRungFrom G A B C i P x y) {z : V} (hz : z ∈ P.dropLast) : z ∉ B i := by
  have ⟨_, _, hpath, _⟩ := hP
  intro hzB
  exact ((mem_dropLast_iff_of_pathFrom hpath).mp hz).2
    (rung_eq_B hH hP (rung_mem_of_mem_dropLast hP hz) hzB)

/-- The `B`-half of a rung misses `Aᵢ` altogether. -/
private theorem rung_tail_notMem_A (hH : IsHyperprism G A B C)
    (hP : IsRungFrom G A B C i P x y) {z : V} (hz : z ∈ P.tail) : z ∉ A i := by
  have ⟨_, _, hpath, _⟩ := hP
  intro hzA
  exact ((mem_tail_iff_of_pathFrom hpath).mp hz).2
    (rung_eq_A hH hP (rung_mem_of_mem_tail hP hz) hzA)

/-- The `A`-end of a rung is not its last vertex. -/
theorem mem_dropLast_A_end (hH : IsHyperprism G A B C)
    (hP : IsRungFrom G A B C i P x y) : x ∈ P.dropLast := by
  have ⟨_, _, hpath, _⟩ := hP
  exact (mem_dropLast_iff_of_pathFrom hpath).mpr
    ⟨(isPathFrom_ends_mem hpath).1, rung_ends_ne hH hP⟩

/-- The `B`-end of a rung is not its first vertex. -/
theorem mem_tail_B_end (hH : IsHyperprism G A B C)
    (hP : IsRungFrom G A B C i P x y) : y ∈ P.tail := by
  have ⟨_, _, hpath, _⟩ := hP
  exact (mem_tail_iff_of_pathFrom hpath).mpr
    ⟨(isPathFrom_ends_mem hpath).2, fun h => rung_ends_ne hH hP h.symm⟩

/-- An interior vertex of a rung is not its last vertex. -/
theorem mem_dropLast_of_mem_interior (hP : IsRungFrom G A B C i P x y) {z : V}
    (hz : z ∈ interior P) : z ∈ P.dropLast := by
  obtain ⟨_, _, hpath, _⟩ := hP
  rw [mem_interior_iff_of_pathFrom hpath] at hz
  exact (mem_dropLast_iff_of_pathFrom hpath).mpr ⟨hz.1, hz.2.2⟩

/-- An interior vertex of a rung is not its first vertex. -/
theorem mem_tail_of_mem_interior (hP : IsRungFrom G A B C i P x y) {z : V}
    (hz : z ∈ interior P) : z ∈ P.tail := by
  obtain ⟨_, _, hpath, _⟩ := hP
  rw [mem_interior_iff_of_pathFrom hpath] at hz
  exact (mem_tail_iff_of_pathFrom hpath).mpr ⟨hz.1, hz.2.1⟩

end Halves

/-! ### Joining the `A`-half of one rung to the `B`-half of another -/

/-- If two `i`-rungs share a vertex, or have an edge, between the part of the first without its
`B`-end and the part of the second without its `A`-end, then there is an `i`-rung from the `A`-end
of the first to the `B`-end of the second. -/
theorem exists_rung_join (hH : IsHyperprism G A B C) {i : Fin 3} {P Q : List V}
    {x y z w : V} (hP : IsRungFrom G A B C i P x y) (hQ : IsRungFrom G A B C i Q z w)
    (hlink : (∃ v, v ∈ P.dropLast ∧ v ∈ Q.tail) ∨
      (∃ s ∈ P.dropLast, ∃ t ∈ Q.tail, G.Adj s t)) :
    ∃ p : List V, IsRungFrom G A B C i p x w := by
  refine exists_rung_of_connected i
    (W := {u : V | u ∈ P.dropLast} ∪ {u : V | u ∈ Q.tail}) ?_ ?_ ?_ hP.1 ?_ hQ.2.1 ?_ ?_
  · refine connectedSet_union (rung_dropLast_connected hH hP)
      (rung_tail_connected hH hQ) ?_
    rcases hlink with ⟨v, hv1, hv2⟩ | ⟨s, hs, t, ht, hadj⟩
    · exact Or.inl ⟨v, hv1, hv2⟩
    · exact Or.inr ⟨s, hs, t, ht, hadj⟩
  · rintro u (hu | hu)
    · exact rung_mem_S hP u (rung_mem_of_mem_dropLast hP hu)
    · exact rung_mem_S hQ u (rung_mem_of_mem_tail hQ hu)
  · exact Or.inl (mem_dropLast_A_end hH hP)
  · exact Or.inr (mem_tail_B_end hH hQ)
  · rintro u (hu | hu) huA
    · exact rung_eq_A hH hP (rung_mem_of_mem_dropLast hP hu) huA
    · exact absurd huA (rung_tail_notMem_A hH hQ hu)
  · rintro u (hu | hu) huB
    · exact absurd huB (rung_dropLast_notMem_B hH hP hu)
    · exact rung_eq_B hH hQ (rung_mem_of_mem_tail hQ hu) huB

/-- If two `i`-rungs share an interior vertex, then there is an `i`-rung from the `A`-end of the
first to the `B`-end of the second. -/
theorem exists_rung_splice (hH : IsHyperprism G A B C) {i : Fin 3} {P Q : List V}
    {x y z w : V} (hP : IsRungFrom G A B C i P x y) (hQ : IsRungFrom G A B C i Q z w)
    {v : V} (hvP : v ∈ interior P) (hvQ : v ∈ interior Q) :
    ∃ p : List V, IsRungFrom G A B C i p x w :=
  exists_rung_join hH hP hQ
    (Or.inl ⟨v, mem_dropLast_of_mem_interior hP hvP, mem_tail_of_mem_interior hQ hvQ⟩)

/-! ### Rungs through prescribed vertices, and `Cᵢ` as a union of interiors -/

/-- Every vertex of `Aᵢ` is the `A`-end of some `i`-rung. -/
theorem exists_rung_from_A (hH : IsHyperprism G A B C) (i : Fin 3) {x : V} (hx : x ∈ A i) :
    ∃ (p : List V) (y : V), IsRungFrom G A B C i p x y := by
  obtain ⟨p, x', y, hp, hxp⟩ := exists_isRungFrom_mem hH i (Or.inl (Or.inl hx))
  refine ⟨p, y, ?_⟩
  rw [rung_eq_A hH hp hxp hx]
  exact hp

/-- Every vertex of `Bᵢ` is the `B`-end of some `i`-rung. -/
theorem exists_rung_from_B (hH : IsHyperprism G A B C) (i : Fin 3) {w : V} (hw : w ∈ B i) :
    ∃ (p : List V) (z : V), IsRungFrom G A B C i p z w := by
  obtain ⟨p, z, w', hp, hwp⟩ := exists_isRungFrom_mem hH i (Or.inl (Or.inr hw))
  refine ⟨p, z, ?_⟩
  rw [rung_eq_B hH hp hwp hw]
  exact hp

/-- A vertex of an `i`-rung that lies in `Cᵢ` is an interior vertex of that rung. -/
theorem mem_interior_of_mem_C (hH : IsHyperprism G A B C) {i : Fin 3} {p : List V}
    {x y v : V} (hp : IsRungFrom G A B C i p x y) (hv : v ∈ p) (hvC : v ∈ C i) :
    v ∈ interior p := by
  obtain ⟨_, _, hDisjAC, hDisjBC, _⟩ := hH
  obtain ⟨hxA, hyB, hpath, _⟩ := hp
  rw [mem_interior_iff_of_pathFrom hpath]
  refine ⟨hv, ?_, ?_⟩
  · rintro rfl
    exact Set.disjoint_left.mp (hDisjAC i i) hxA hvC
  · rintro rfl
    exact Set.disjoint_left.mp (hDisjBC i i) hyB hvC

/-- `Cᵢ` is exactly the union of the interiors of the `i`-rungs. -/
theorem mem_C_iff_exists_rung (hH : IsHyperprism G A B C) (i : Fin 3) {v : V} :
    v ∈ C i ↔ ∃ (p : List V) (x y : V), IsRungFrom G A B C i p x y ∧ v ∈ interior p := by
  constructor
  · intro hv
    obtain ⟨p, x, y, hp, hvp⟩ := exists_isRungFrom_mem hH i (Or.inr hv)
    exact ⟨p, x, y, hp, mem_interior_of_mem_C hH hp hvp hv⟩
  · rintro ⟨_, _, _, ⟨_, _, _, hC⟩, hvp⟩
    exact hC v hvp

end PaperLib.PerfectGraph
