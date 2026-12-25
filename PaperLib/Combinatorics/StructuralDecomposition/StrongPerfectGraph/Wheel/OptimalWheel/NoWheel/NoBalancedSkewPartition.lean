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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.MissedRimNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.PathToRim
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SidePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.TwoTriples
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TriplePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Tactic.TypeStar

/-!
# No wheels

This file proves that a graph of the class `F₈` with no balanced skew partition has no wheel. It is
one of the main steps of the proof of the strong perfect graph theorem.

Suppose there is a wheel. Then there is an optimal wheel `(C, Y)` whose `Y`-complete rim edges are
the edges at two rim vertices `z` and `c`. A path `F` off the wheel runs from a neighbour of `z` to
the far part of the rim. Some common rim neighbour `x₀` of `z` and `c` has no neighbour on `F`, and
the other rim neighbour `x₁` of `z` has one. This gives a path from `z` to `c` with interior in `F`
such that only `x₀`, `z` and `c` can have neighbours in the interior. This path and the side of the
rim from `z` through `x₁` to `c` form a hole, and this hole is the rim of an odd wheel.

## Main results

* `not_exists_wheel_of_no_balancedSkewPartition`: there is no wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V]

/-- The vertices `z` and `c` have a common rim neighbour `q`, and there is a path over the three rim
vertices `z, q, c` with interior in `F`. -/
private theorem IsPathToRim.exists_isTriplePath {G : SimpleGraph V} {C : List V} {Y : Set V}
    {z c y v : V} {F : List V} (hF : IsPathToRim G C Y z F y v) (h : IsTwoTriples G C Y z c)
    (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G) (hopt : OptimalWheel G C Y) :
    ∃ q P, IsTriplePath G C Y {u | u ∈ F} z q c P := by
  have hw := hopt.toIsWheel
  obtain ⟨hyF, hvF⟩ := hF.isPathFrom.ends_mem
  obtain ⟨x₀, hx₀, hzx₀, hx₀F⟩ := hF.exists_forall_not_adj h hG hbsp hopt
  have hcx₀ := hF.adj_of_forall_not_adj h hG hbsp hopt hx₀ hzx₀ hx₀F
  -- The other rim neighbour `x₁` of `z` is not adjacent to `c`, so it has a neighbour on `F`.
  obtain ⟨x₁, hx₁, hzx₁, hcx₁⟩ := h.exists_adj_not_adj hw
  obtain ⟨u₁, hu₁F, hx₁u₁⟩ : ∃ u ∈ F, G.Adj x₁ u := by
    by_contra! hno
    exact hcx₁ (hF.adj_of_forall_not_adj h hG hbsp hopt hx₁ hzx₁ hno)
  have hzatt : z ∈ attachments G {u | u ∈ F} {u | u ∈ C} :=
    ⟨h.left_mem, y, hyF, (hF.adj_iff y hyF).mpr rfl⟩
  have hx₁att : x₁ ∈ attachments G {u | u ∈ F} {u | u ∈ C} := ⟨hx₁, u₁, hu₁F, hx₁u₁⟩
  obtain ⟨a, ha, hva⟩ := (hF.exists_adj_iff v hvF).mpr rfl
  have haatt : a ∈ attachments G {u | u ∈ F} {u | u ∈ C} := ⟨ha.1, v, hvF, hva.symm⟩
  obtain ⟨p, q, r, P, hq⟩ := exists_path_of_opposite_attachments hG.toInF6 hopt
    (not_exists_kite_of_optimalWheel G hG hbsp C Y hopt)
    hF.isPathFrom.isPathList.connectedSet_setOf_mem hF.notMem
    (by
      by_cases hac : a = c
      · exact ⟨a, haatt, x₁, hx₁att, hac ▸ h.symm.oppositeWheelParity hw hG.isBerge hx₁
          (fun he => h.not_adj (he ▸ hzx₁)) hzx₁.ne'⟩
      · exact ⟨z, hzatt, a, haatt, h.oppositeWheelParity hw hG.isBerge ha.1 ha.2.1 hac⟩)
    ⟨z, hzatt, a, haatt, ha.2.1.symm, ha.2.2⟩
  -- The vertices `p` and `r` have neighbours on `F`, so neither of them is `x₀`. Hence `q` is
  -- neither `z` nor `c`, and `{p, r} = {z, c}`.
  have h3 := hq.isPathFrom.three_le_length_of_not_adj hq.ne (hq.not_adj hw.isHoleList)
  have hpr : ¬ (x₀ = p ∨ x₀ = r) := fun hx => by
    obtain ⟨u, hu, hadj⟩ : ∃ u ∈ interior P, G.Adj x₀ u := hx.elim
      (· ▸ hq.isPathFrom.exists_interior_adj_head h3)
      (· ▸ hq.isPathFrom.exists_interior_adj_last h3)
    exact hx₀F u (hq.interior_mem u hu) hadj
  have hqz : q ≠ z := fun he => hpr (hq.eq_or_eq x₀ hx₀ (he ▸ hzx₀))
  have hqc : q ≠ c := fun he => hpr (hq.eq_or_eq x₀ hx₀ (he ▸ hcx₀))
  have key : ∀ w ∈ C, G.Adj q w → VertexComplete G w Y → w = z ∨ w = c := fun w hw hqw hwY =>
    by_contra fun hne => h.not_edgeComplete ⟨hq.mem, hqz, hqc⟩ ⟨hw, not_or.mp hne⟩
      ⟨hqw, hq.vertexComplete_middle, hwY⟩
  rcases key p hq.left_mem hq.adj_left hq.vertexComplete_left with rfl | rfl <;>
    rcases key r hq.right_mem hq.adj_right hq.vertexComplete_right with rfl | rfl
  exacts [(hq.ne rfl).elim, ⟨q, P, hq⟩, ⟨q, P.reverse, hq.symm⟩, (hq.ne rfl).elim]

/-- Let `G` be in `F₈` with no balanced skew partition. Then `G` has no wheel. This is statement
23.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem not_exists_wheel_of_no_balancedSkewPartition (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    ¬ ∃ (C : List V) (Y : Set V), IsWheel G C Y := by
  intro hex
  obtain ⟨C, Y, hopt, z, c, h⟩ := exists_optimalWheel_isTwoTriples hG hbsp hex
  have hw := hopt.toIsWheel
  obtain ⟨F, y, v, hF⟩ := h.exists_isPathToRim hw hG.toInF6 hbsp
  obtain ⟨q, P, hq⟩ := hF.exists_isTriplePath h hG hbsp hopt
  have hP := hq.isPathFrom
  have hPint : ∀ u ∈ interior P, u ∉ C ∧ u ∉ Y ∧ ¬ VertexComplete G u Y := fun u hu =>
    hF.notMem u (hq.interior_mem u hu)
  obtain ⟨x, hx, hzx, hcx⟩ := h.exists_adj_not_adj hw
  obtain ⟨D, hD, -, h4, hDC, hDz⟩ := h.exists_path hw hG.isBerge hx hzx hcx
  have hzD : IsPathFrom G (z :: D) z c :=
    hD.cons_of_seesOnly ⟨fun hz => (hDC z hz).2 rfl, hDz⟩
  have hDint : ∀ u ∈ interior (z :: D), u ∈ D ∧ u ≠ c := fun u hu => by
    obtain ⟨hu, huz, huc⟩ := hzD.mem_interior_iff.mp hu
    exact ⟨(List.mem_cons.mp hu).resolve_left huz, huc⟩
  have h3 := hP.three_le_length_of_not_adj h.ne h.not_adj
  obtain ⟨hH, hHlen⟩ := hP.isHoleList_append_interior_reverse hzD h3
    (fun u hu huD => (hPint u hu).1 (hDC u (hDint u huD).1).1)
    fun u hu w hwD huw => by
      obtain ⟨hwD, hwc⟩ := hDint w hwD
      rcases hq.eq_of_adj u hu w (hDC w hwD).1 huw with hwz | rfl | hwc'
      exacts [(hDC w hwD).2 hwz, hcx ((hDz w hwD).mp hq.adj_left.symm ▸ hq.adj_right.symm),
        hwc hwc']
  have hmem : ∀ u ∈ P ++ (interior (z :: D)).reverse, u ∈ interior P ∨ u = z ∨ u ∈ D := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · rcases hP.eq_or_eq_or_mem_interior hu with rfl | rfl | hu
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr hD.ends_mem.2), Or.inl hu]
    · exact Or.inr (Or.inr (hDint u (List.mem_reverse.mp hu)).1)
  have hxint : x ∈ interior (z :: D) := hzD.mem_interior_iff.mpr
    ⟨by simp [hD.ends_mem.1], hzx.ne', fun hxc => h.not_adj (hxc ▸ hzx)⟩
  refine (h.eq_of_vertexComplete_of_hole hw hG.isBerge hG.not_isOddWheel hx hzx hcx hH
    (by simp only [hHlen, pathLength, List.length_cons]; omega)
    (by simp [hP.ends_mem.1]) (by simp [hxint]) (fun u hu huC hzu => ?_)
    (fun u hu huC => ?_) c (by simp [hP.ends_mem.2])
    h.vertexComplete_right).elim (fun hcz => h.ne hcz.symm)
    fun hcx' => h.not_adj (hcx' ▸ hzx)
  · rcases hmem u hu with hu | rfl | hu
    exacts [((hPint u hu).1 huC).elim, (G.irrefl hzu).elim, (hDz u hu).mp hzu]
  · rcases hmem u hu with hu | rfl | hu
    exacts [(hPint u hu).2, (huC h.left_mem).elim, (huC (hDC u hu).1).elim]

end PaperLib.PerfectGraph
