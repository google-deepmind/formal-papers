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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A hole has no odd number of complete edges

Let `Y` be an anticonnected set in a Berge graph and let `C` be a hole disjoint from `Y`. An edge of
`C` is `Y`-complete if both its ends are complete to `Y`. This file shows that the number of
`Y`-complete edges of `C` cannot be odd and at least three. It follows from the result on complete
edges of a hole, since two complete vertices give at most one complete edge. Many arguments about
wheels end with this step.

## Main definitions

* `yEdges`: the set of `Y`-complete edges of a list of vertices

## Main results

* `false_of_odd_three_le_yEdges_ncard`: no odd number, at least three, of complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The set of `Y`-complete edges of a list `C` of vertices: unordered pairs of consecutive entries,
cyclically, whose ends are both complete to `Y`. -/
@[expose] def yEdges (G : SimpleGraph V) (Y : Set V) (C : List V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ C, e = s(u, v) ∧ EdgeComplete G Y u v}

/-- If a hole has exactly two `Y`-complete vertices then it has at most one `Y`-complete
edge. -/
theorem yEdges_ncard_le_one_of_pair [Finite V] {G : SimpleGraph V} {Y : Set V} {C : List V}
    {c d : V} (hset : {w : V | w ∈ C ∧ VertexComplete G w Y} = {c, d}) :
    (yEdges G Y C).ncard ≤ 1 := by
  have := Fintype.ofFinite V
  have hsub : yEdges G Y C ⊆ {s(c, d)} := by
    rintro e ⟨u, hu, v, hv, rfl, hadj, huY, hvY⟩
    have hum : u ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hu, huY⟩
    have hvm : v ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hv, hvY⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hum hvm
    have huv : u ≠ v := hadj.ne
    rcases hum with rfl | rfl <;> rcases hvm with rfl | rfl
    · exact absurd rfl huv
    · exact rfl
    · exact Set.mem_singleton_iff.mpr (Sym2.eq_swap)
    · exact absurd rfl huv
  calc (yEdges G Y C).ncard ≤ ({s(c, d)} : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = 1 := Set.ncard_singleton _

/-- An anticonnected set does not yield an odd number, at least three, of complete edges on a hole.
-/
private theorem not_odd_ge_three_yEdges [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {Y : Set V}
    (hY : AnticonnectedSet G Y) {C : List V} (hC : IsHoleList G C)
    (hCY : ∀ w ∈ C, w ∉ Y)
    (hodd : (yEdges G Y C).ncard % 2 = 1) (h3 : 3 ≤ (yEdges G Y C).ncard) : False := by
  classical
  have := Fintype.ofFinite V
  have h23 := (completeEdge_parity G hBerge Y hY C
    hCY).2 hC
  rcases h23 with heven | ⟨c, d, hset, -, -⟩
  · obtain ⟨m, hm⟩ := heven
    simp only [yEdges] at hodd hm
    omega
  · have := yEdges_ncard_le_one_of_pair (G := G) (Y := Y) (C := C) hset
    omega

/-- Let `G` be Berge, `Y` anticonnected, and `C` a hole disjoint from `Y`. Then the number of
`Y`-complete edges of `C` is not an odd number at least three. -/
theorem false_of_odd_three_le_yEdges_ncard [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G) {Y :
    Set V}
    (hY : AnticonnectedSet G Y) {C : List V} (hC : IsHoleList G C)
    (hCY : ∀ w ∈ C, w ∉ Y)
    (hodd : Odd (yEdges G Y C).ncard) (h3 : 3 ≤ (yEdges G Y C).ncard) : False :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  not_odd_ge_three_yEdges hBerge hY hC hCY (Nat.odd_iff.mp hodd) h3

end PaperLib.PerfectGraph
