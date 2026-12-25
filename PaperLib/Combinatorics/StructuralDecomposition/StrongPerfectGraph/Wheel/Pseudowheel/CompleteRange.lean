/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleCompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.TypeStar

/-!
# The range of the complete vertices of a pseudowheel

Let `(X, Y, P)` be a pseudowheel, where `P` runs from `p₁` to `pₙ`. Positions on `P` are counted
from zero. Besides `p₁`, let the first `Y`-complete vertex of `P` be at position `i` and the last
one at position `j`. In the class `F₇`, the number `i` is even and `j` is odd. All `Y`-complete
edges are between these two positions and there are at least three of them, so `i + 3 ≤ j`. One of
these edges does not contain the vertex at position `j`, so there is also a `Y`-complete vertex at
an odd position between `i` and `j`.

The number of `Y`-complete edges is odd, and a hole of a Berge graph cannot have an odd number, at
least three, of `Y`-complete edges. So there is no hole that has the same `Y`-complete edges as `P`.
In particular, no path outside `P` without `Y`-complete vertices closes a hole with a subpath of `P`
that contains the positions from `i` to `j`.

## Main definitions

* `IsCompleteRange`: the positions `i` and `j`, with these properties

## Main results

* `IsPseudowheel.exists_isCompleteRange`: the positions exist
* `IsPseudowheel.false_of_isHoleList`: no hole has the complete edges of `P`
* `IsPseudowheel.false_of_path_around`: no path closes a hole around the range

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

/-- Besides the first vertex of `P`, the first `Y`-complete vertex of `P` is at position `i` and the
last one is at position `j`. The position `i` is even and at least two, `j` is odd and not the last
position, `i + 3 ≤ j`, and some vertex at an odd position between them is `Y`-complete. -/
structure IsCompleteRange (G : SimpleGraph V) (Y : Set V) (P : List V) (i j : ℕ) : Prop where
  /-- The first position is at least two. -/
  two_le : 2 ≤ i
  /-- The two positions differ by at least three. -/
  add_three_le : i + 3 ≤ j
  /-- The vertex at position `j` is not the last vertex. -/
  succ_lt_length : j + 1 < P.length
  /-- The position `i` is even. -/
  even_left : Even i
  /-- The position `j` is odd. -/
  odd_right : Odd j
  /-- The vertex at position `i` is `Y`-complete. -/
  vertexComplete_left : VertexComplete G P[i] Y
  /-- The vertex at position `j` is `Y`-complete. -/
  vertexComplete_right : VertexComplete G P[j] Y
  /-- Every `Y`-complete vertex is the first vertex or between the two positions. -/
  eq_zero_or_mem : ∀ t ∈ positions P (VertexComplete G · Y), t = 0 ∨ i ≤ t ∧ t ≤ j
  /-- Some vertex at an odd position strictly between the two positions is `Y`-complete. -/
  exists_odd_between : ∃ (t : ℕ) (ht : t < P.length),
    i < t ∧ t < j ∧ Odd t ∧ VertexComplete G P[t] Y

/-- Let `G` be in `F₇` and let `(X, Y, P)` be a pseudowheel. Then the positions of the first and the
last `Y`-complete vertex of `P`, besides its first vertex, have the properties of a range. -/
theorem IsPseudowheel.exists_isCompleteRange [Finite V] (h : IsPseudowheel G X Y P p₁ pₙ)
    (hG : InF7 G) : ∃ i j : ℕ, IsCompleteRange G Y P i j := by
  have hP := h.isPathList
  obtain ⟨i, ⟨hi, hine, hiY⟩, hfirst⟩ := exists_isLeast_positions h.exists_vertexComplete_ne_first
  obtain ⟨j, hj⟩ := exists_isGreatest_positions (p := (VertexComplete G · Y))
    ⟨_, List.getElem_mem hi, hiY⟩
  have h0Y : 0 ∈ positions P (VertexComplete G · Y) :=
    h.isPathFrom.zero_mem_positions_iff.mpr h.vertexComplete_first
  have hi2 := (h.eq_zero_or_of_vertexComplete hi hiY).resolve_left
    (h.isPathFrom.pos_of_getElem_ne hi hine).ne'
  have hj2 := h.eq_zero_or_of_vertexComplete hj.1.fst hj.1.snd
  have hij' := hj.2 ⟨hi, hiY⟩
  have hrange : ∀ t ∈ positions P (VertexComplete G · Y), t = 0 ∨ i ≤ t ∧ t ≤ j :=
    fun t ⟨ht, hY⟩ => or_iff_not_imp_left.mpr fun ht0 =>
      ⟨hfirst ⟨ht, (h.isPathFrom.getElem_eq_first_iff ht).not.mpr ht0, hY⟩, hj.2 ⟨ht, hY⟩⟩
  -- The `Y`-complete edges are between positions `i` and `j`.
  have hsub : edgeCompleteIndices G Y P ⊆ Set.Ico i j := fun t ht => by
    have ht1 := edgeCompleteIndices_lt ht
    obtain ⟨htY, ht1Y⟩ := (hP.mem_edgeCompleteIndices_iff ht1).mp ht
    have h1 := hrange t ⟨_, htY⟩
    have h2 := hrange (t + 1) ⟨_, ht1Y⟩
    have h3 := h.eq_zero_or_of_vertexComplete _ ht1Y
    exact ⟨by omega, by omega⟩
  have h3 := h.three_le_ncard_completeEdges hG
  rw [← hP.ncard_edgeCompleteIndices] at h3
  have hij := Set.ncard_le_ncard hsub (Set.finite_Ico _ _)
  rw [Set.ncard_Ico_nat] at hij
  have hieven : Even i := h.even_sub hG.toInF5 hi2.1 h0Y ⟨hi, hiY⟩ fun t ht => by
    have := hrange t ht
    omega
  refine ⟨i, j, hi2.1, by omega, by omega, hieven, ?_, hiY, hj.1.snd, hrange, ?_⟩
  · have hodd := h.odd_sub_last hG.toInF5 h.not_vertexComplete_last hj h0Y (by omega)
    have heven := h.even_pathLength hG.toInF5
    rw [pathLength, Nat.even_iff] at heven
    rw [Nat.odd_iff] at hodd ⊢
    omega
  · obtain ⟨t, ht, htj⟩ := Set.exists_ne_of_one_lt_ncard
      (s := edgeCompleteIndices G Y P) (by omega) (j - 1)
    have ht1 := edgeCompleteIndices_lt ht
    obtain ⟨htY, ht1Y⟩ := (hP.mem_edgeCompleteIndices_iff ht1).mp ht
    obtain ⟨h1, h2⟩ := hsub ht
    rcases Nat.even_or_odd t with hev | hodd
    · exact ⟨t + 1, ht1, by omega, by omega, hev.add_one, ht1Y⟩
    · exact ⟨t, _, lt_of_le_of_ne h1 fun he => Nat.not_even_iff_odd.mpr hodd (he ▸ hieven), h2,
        hodd, htY⟩

/-- Both ends of a `Y`-complete edge of `P` are between the positions `i` and `j`. -/
theorem IsPseudowheel.mem_range_of_edgeComplete (h : IsPseudowheel G X Y P p₁ pₙ) {i j : ℕ}
    (hr : IsCompleteRange G Y P i j) {t r : ℕ} (ht : t < P.length) (hrl : r < P.length)
    (hE : EdgeComplete G Y P[t] P[r]) : i ≤ t ∧ t ≤ j := by
  have hadj := (h.isPathList.adj_iff ht hrl).mp hE.1
  have h1 := h.eq_zero_or_of_vertexComplete hrl hE.2.2
  exact (hr.eq_zero_or_mem t ⟨ht, hE.2.1⟩).resolve_left (by omega)

/-- Let `G` be in `F₇` and let `(X, Y, P)` be a pseudowheel whose range of complete positions is
from `i` to `j`. Then no hole contains all `Y`-complete vertices of `P` between these positions and
has no `Y`-complete vertex outside `P`. -/
theorem IsPseudowheel.false_of_isHoleList [Finite V] (h : IsPseudowheel G X Y P p₁ pₙ)
    (hG : InF7 G) {i j : ℕ} (hr : IsCompleteRange G Y P i j) {C : List V} (hC : IsHoleList G C)
    (hCP : ∀ u ∈ C, VertexComplete G u Y → u ∈ P)
    (hPC : ∀ (t : ℕ) (ht : t < P.length), i ≤ t → t ≤ j → VertexComplete G P[t] Y → P[t] ∈ C) :
    False := by
  have hedges : listCompleteEdges G Y C = listCompleteEdges G Y P := by
    refine (listCompleteEdges_subset fun u hu _ _ hE => hCP u hu hE.2.1).antisymm
      (listCompleteEdges_subset fun u hu w hw hE => ?_)
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨r, hrl, rfl⟩ := List.getElem_of_mem hw
    have := h.mem_range_of_edgeComplete hr ht hrl hE
    exact hPC t ht this.1 this.2 hE.2.1
  exact false_of_odd_three_le_yEdges_ncard hG.isBerge h.right_anticonnected hC
    (hedges ▸ h.odd_ncard_completeEdges hG) (hedges ▸ h.three_le_ncard_completeEdges hG)

/-- Let `(X, Y, P)` be a pseudowheel in a graph of the class `F₇`. Let the `Y`-complete vertices of
`P` besides the first be between the positions `i` and `j`, and let `b ≤ i` and `j ≤ a`. Let `R` be
a path from `f` to `g` outside `P` without `Y`-complete vertices. Then it is impossible that the
only edges between `R` and the vertices of `P` from position `b` to position `a` join `f` to the
first and `g` to the last of these vertices. Otherwise they form a hole that contains all
`Y`-complete edges of `P`. -/
theorem IsPseudowheel.false_of_path_around [Finite V] (h : IsPseudowheel G X Y P p₁ pₙ)
    (hG : InF7 G) {i j a b : ℕ} (hr : IsCompleteRange G Y P i j) (hbi : b ≤ i) (hja : j ≤ a)
    (ha : a < P.length) {R : List V} {f g : V} (hR : IsPathFrom G R f g) (hRP : ∀ u ∈ R, u ∉ P)
    (hRY : ∀ u ∈ R, ¬ VertexComplete G u Y)
    (hadj : ∀ u ∈ R, ∀ (t : ℕ) (ht : t < P.length), b ≤ t → t ≤ a →
      (G.Adj u P[t] ↔ u = f ∧ t = b ∨ u = g ∧ t = a)) : False := by
  have hP := h.isPathList
  have hij := hr.add_three_le
  have hba : b ≤ a := by omega
  refine h.false_of_isHoleList hG hr (hR.isHoleList_append_reverse (hP.isPathFrom_slice hba ha)
    (fun u hu hm => hRP u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm))) (fun u hu w hw => ?_)
    ?_) (fun u hu huY => ?_)
    fun t ht h1 h2 _ => List.mem_append_right _
      (List.mem_reverse.mpr ((mem_slice_iff P hba ha).mpr ⟨t, ht, by omega, by omega, rfl⟩))
  · obtain ⟨t, ht, hbt, hta, rfl⟩ := (mem_slice_iff P hba ha).mp hw
    rw [hP.nodup.getElem_inj_iff, hP.nodup.getElem_inj_iff]
    exact hadj u hu t ht hbt hta
  · rw [length_slice P hba ha]
    omega
  · exact (List.mem_append.mp hu).elim (fun hu => absurd huY (hRY u hu))
      fun hu => List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hu))

/-! ### Examples -/

section Examples

/-- The graph on eight vertices whose only edges join `7` to `0`, `2`, `3` and `5`. -/
private def rangeWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(7, 0), (7, 2), (7, 3), (7, 5)]

private instance : DecidableRel rangeWitness.Adj := fun x y => by
  unfold rangeWitness; infer_instance

/-- The vertices of the list `0, 1, …, 6` that are complete to `{7}` are at the positions `0`, `2`,
`3` and `5`. -/
example : IsCompleteRange rangeWitness {7} [0, 1, 2, 3, 4, 5, 6] 2 5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
    simp only [positions, Set.mem_ofPred_eq, forall_exists_index, VertexComplete,
      Set.mem_singleton_iff, forall_eq] <;> decide

end Examples

end PaperLib.PerfectGraph
