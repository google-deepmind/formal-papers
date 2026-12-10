/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HoleCompleteEdgeCount
import Mathlib.Tactic.TypeStar

/-!
# An isolated complete edge gives a wheel

Let `C` be a hole of length at least six with a `Y`-complete edge `uv` whose ends have no other
`Y`-complete neighbours on `C`. If some third vertex of `C` is `Y`-complete, the parity of complete
edges gives a second `Y`-complete edge, disjoint from `uv`. So `(C, Y)` is a wheel.

## Main results

* `wheel_of_isolated_complete_edge`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `Y` be nonempty and anticonnected, and let `C` be a hole off `Y` of length
at least six. Let `uv` be a `Y`-complete edge of `C` such that no other `Y`-complete vertex of `C`
is adjacent to `u` or `v`. If some vertex `z ≠ u, v` of `C` is `Y`-complete, then `(C, Y)` is a
wheel. -/
theorem wheel_of_isolated_complete_edge [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {C : List V} (hC : IsHoleList G C) (hlen : 6 ≤ holeLength C)
    {Y : Set V} (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hCY : ∀ w ∈ C, w ∉ Y) {u v z : V}
    (hu : u ∈ C) (hv : v ∈ C) (hz : z ∈ C)
    (huv : EdgeComplete G Y u v) (hzY : VertexComplete G z Y)
    (hzu : z ≠ u) (hzv : z ≠ v)
    (hsole : ∀ w ∈ C, VertexComplete G w Y →
      (G.Adj u w → w = v) ∧ (G.Adj v w → w = u)) :
    IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have heven : Even (yEdges G Y C).ncard := by
    rcases (completeEdge_parity G hG Y hYanti C
      hCY).2 hC with he | ⟨a, b, hset, _, _⟩
    · exact he
    · have hm : ∀ w ∈ C, VertexComplete G w Y → w = a ∨ w = b := by
        intro w hw hwY
        have hwab : w ∈ ({a, b} : Set V) := by rw [← hset]; exact ⟨hw, hwY⟩
        exact hwab
      have hmu := hm u hu huv.2.1
      have hmv := hm v hv huv.2.2
      have hmz := hm z hz hzY
      have hune := huv.1.ne
      rcases hmu with hmu | hmu <;> rcases hmv with hmv | hmv <;>
        rcases hmz with hmz | hmz
      all_goals first
        | exact (hune (hmu.trans hmv.symm)).elim
        | exact (hzu (hmz.trans hmu.symm)).elim
        | exact (hzv (hmz.trans hmv.symm)).elim
  have he : s(u, v) ∈ yEdges G Y C := ⟨u, hu, v, hv, rfl, huv⟩
  have hpos : 0 < (yEdges G Y C).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), he⟩
  have htwo : 1 < (yEdges G Y C).ncard := by
    rw [Nat.even_iff] at heven
    omega
  obtain ⟨e, heC, hene⟩ := Set.exists_ne_of_one_lt_ncard htwo s(u, v)
  obtain ⟨a, ha, b, hb, rfl, hab⟩ := heC
  have hcross : ∀ c ∈ C, ∀ d ∈ C, EdgeComplete G Y c d →
      s(c, d) ≠ s(u, v) → c ≠ u ∧ c ≠ v := by
    intro c hc d hd hcd hne
    constructor
    · intro hcu
      subst c
      have hdv := (hsole d hd hcd.2.2).1 hcd.1
      exact hne (by rw [hdv])
    · intro hcv
      subst c
      have hdu := (hsole d hd hcd.2.2).2 hcd.1
      exact hne (by rw [hdu]; exact Sym2.eq_swap)
  have haends := hcross a ha b hb hab hene
  have hbends := hcross b hb a ha ⟨hab.1.symm, hab.2.2, hab.2.1⟩ (by
    intro heq
    apply hene
    exact Sym2.eq_swap.trans heq)
  exact ⟨hC, hlen, hYne, hYanti, hCY, u, v, a, b,
    hu, hv, ha, hb, huv, hab, haends.1.symm, hbends.1.symm,
    haends.2.symm, hbends.2.symm⟩

end PaperLib.PerfectGraph
