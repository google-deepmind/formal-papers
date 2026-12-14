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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.CatchingRegion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.HatCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.IsolatedCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.LeapCase
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The other neighbour of an inactive end

In the closing step of the no-wheel argument, let `p` be a rim neighbour of `z` with no neighbour in
the interior of `T`. Then the other rim neighbour `s` of `p` is `Y`-complete. Otherwise a new hole
has only two `Y`-complete vertices, and both a hat and a leap for it lead to contradictions.

## Main results

* `vertexComplete_other_neighbour_of_inactive`: `s` is `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A leap on the catching hole contradicts `false_of_leap_on_closing_hole` with `X = {p, u}`. -/
private theorem false_of_leap_catching_hole [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {C D : List V} {Y : Set V} (hw : IsWheel G C Y) {z p u y : V} (hzC : z ∈ C)
    (hnb : IsRimNeighbours G C z p u) (hpY : VertexComplete G p Y) (huY : VertexComplete G u Y)
    {s : V} {B : Set V} (hr : IsCatchingRegion G C Y z p u y s B) (hD : IsHoleList G D)
    (hD6 : 6 ≤ D.length) (hDY : ∀ a ∈ D, a ∉ Y) (hDB : ∀ a ∈ D, a ≠ z → a ≠ p → a ∈ B)
    {a b : V} (ha : a ∈ Y) (hb : b ∈ Y)
    (hleap : IsLeapForHole G D z p a b ∨ IsLeapForHole G D p z a b) : False := by
  have ⟨hpu_ne, hpC, huC, _, _, _⟩ := hnb
  have hsingle : AnticonnectedSet G ({p} : Set V) := fun x₁ x₂ =>
    Subtype.ext (x₁.2.trans x₂.2.symm) ▸ SimpleGraph.Reachable.refl x₁
  have hpair : AnticonnectedSet G ({p, u} : Set V) := by
    have hunion : ({p, u} : Set V) = {p} ∪ {u} := by ext v; simp [or_comm]
    rw [hunion]
    exact connectedSet_union_singleton hsingle
      ⟨p, rfl, (SimpleGraph.compl_adj _ _ _).mpr
        ⟨hpu_ne.symm, fun h => rimNeighbours_not_adj hw.isHoleList hzC hnb h.symm⟩⟩
  have hYX : ∀ v ∈ Y, VertexComplete G v ({p, u} : Set V) := fun v hv t ht => by
    rcases ht with rfl | rfl
    · exact (hpY v hv).symm
    · exact (huY v hv).symm
  have hYout : ∀ v ∈ Y, v ∉ ({p, u} : Set V) := fun v hv ht =>
    ht.elim (fun he => hw.notMem p hpC (he ▸ hv)) (fun he => hw.notMem u huC (he ▸ hv))
  have hBout : ∀ v ∈ B, v ∉ ({p, u} : Set V) := fun v hv ht => by
    obtain ⟨_, hvp, hvu, _⟩ := hr.ne_of_mem v hv
    exact ht.elim hvp hvu
  rcases hleap with h | h
  · exact false_of_leap_on_closing_hole hF5 hD hD6 hpair hDY hDB
      hYX hYout hBout hr.not_vertexComplete_pair ha hb h
  · exact false_of_leap_on_closing_hole hF5 hD hD6 hpair hDY
      (fun v hv hvp hvz => hDB v hv hvz hvp) hYX hYout hBout hr.not_vertexComplete_pair ha hb h

/-- Let `G` be in `F₈` and let `(C, Y)` be a wheel. Let `z` be a rim vertex with rim neighbours `p`
and `u`, all three `Y`-complete. If `s` and `B` form a catching region for `z`, `p`, `u` and `y`,
then the other rim neighbour `s` of `p` is `Y`-complete. -/
theorem vertexComplete_other_neighbour_of_inactive [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C
    : List V} {Y : Set V}
    (hw : IsWheel G C Y) {z p u y : V} (hzC : z ∈ C)
    (hnb : IsRimNeighbours G C z p u)
    (hpY : VertexComplete G p Y) (hzY : VertexComplete G z Y)
    (huY : VertexComplete G u Y)
    {s : V} {B : Set V} (hr : IsCatchingRegion G C Y z p u y s B) : VertexComplete G s Y := by
  by_contra hsY
  have ⟨hF7, _⟩ := hG
  have ⟨hF6, hnoOW, _⟩ := hF7
  have ⟨hF5, _⟩ := hF6
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have ⟨_, hpC, _, hzp, _, _⟩ := hnb
  have ⟨_, _, _, _, hps, _⟩ := hr.isRimNeighbours
  obtain ⟨S, hS, hSB⟩ := exists_isPathFrom_of_connected hr.connectedSet hr.y_mem hr.s_mem
  have hSpos := path_length_pos hS.1
  have hS2 : 2 ≤ S.length := by
    by_contra hh
    have hfirst := getElem_zero_of_head? hS.2.1 hSpos
    have hlast := getElem_last_of_getLast? hS.2.2 hSpos
    exact hr.y_ne_s (hfirst.symm.trans ((hS.1.2.1.getElem_inj_iff.mpr (by omega)).trans hlast))
  have hS3 : 3 ≤ S.length := by
    by_contra hh
    exact hr.not_adj_y_s
      (isPathFrom_ends_adj_of_length_one hS (by rw [pathLength.eq_1]; omega))
  have hD : IsHoleList G (p :: z :: S) :=
    isHoleList_of_path_add_two_vertices hS (by rw [pathLength.eq_1]; omega)
      hr.adj_z_y hps hzp
      (fun h => (hr.ne_of_mem z (hSB z h)).1 rfl)
      (fun h => (hr.ne_of_mem p (hSB p h)).2.1 rfl)
      (fun h => hr.y_ne_s (hr.eq_y_of_adj_z s hr.s_mem h).symm)
      (fun h => hr.y_ne_s (hr.eq_s_of_adj_p y hr.y_mem h))
      (fun a ha hza => ((mem_interior_iff_of_pathFrom hS).mp ha).2.1
        (hr.eq_y_of_adj_z a (hSB a (interior_subset ha)) hza))
      (fun a ha hpa => ((mem_interior_iff_of_pathFrom hS).mp ha).2.2
        (hr.eq_s_of_adj_p a (hSB a (interior_subset ha)) hpa))
  have hD6 : 6 ≤ (p :: z :: S).length := by
    have he := hBerge.even_of_isHoleList hD
    rw [holeLength, Nat.even_iff] at he
    simp only [List.length_cons] at he ⊢
    omega
  have hDY : ∀ a ∈ p :: z :: S, a ∉ Y := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hw.notMem a hpC
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hw.notMem a hzC
    · obtain ⟨_, _, _, haY⟩ := hr.ne_of_mem a (hSB a ha)
      exact haY
  have hpD : p ∈ p :: z :: S := by simp
  have hzD : z ∈ p :: z :: S := by simp
  have hyD : y ∈ p :: z :: S := by simp [mem_of_head?_eq_some hS.2.1]
  have hsD : s ∈ p :: z :: S := by simp [mem_of_getLast?_eq_some hS.2.2]
  have hDB : ∀ a ∈ p :: z :: S, a ≠ z → a ≠ p → a ∈ B := fun a ha haz hap =>
    hSB a (by simpa only [List.mem_cons, hap, haz, false_or] using ha)
  have hseg := isSegment_of_isolated_complete_edge hD hD6 hS hpY hzY hr.not_vertexComplete_y hsY
  have honly := only_complete_of_isolated_edge hBerge hD hD6
    hw.nonempty hw.anticonnected hDY (fun h => hnoOW ⟨_, Y, h⟩) hpD hzD
    ⟨hzp.symm, hpY, hzY⟩ hseg
    (fun a ha hpa haY => by
      by_cases haz : a = z
      · exact haz
      exact (hsY (hr.eq_s_of_adj_p a (hDB a ha haz hpa.ne') hpa ▸ haY)).elim)
    (fun a ha hza haY => by
      by_cases hap : a = p
      · exact hap
      exact (hr.not_vertexComplete_y (hr.eq_y_of_adj_z a (hDB a ha hza.ne' hap) hza ▸ haY)).elim)
  rcases hat_or_leap_of_complete_edge G hBerge Y hw.anticonnected
      _ hD hDY (by rw [holeLength]; omega)
      z p hzD hpD hzp hzY hpY (fun a ha hc => (honly a ha hc).symm) with
      ⟨h, hh, hhat⟩ | ⟨a, ha, b, hb, hleap⟩
  · exact false_of_hat_catching_triangle hF7 hw.isHoleList hw.six_le_holeLength hzC hpC
      hr.s_mem_C hr.connectedSet (fun v hv => by
        obtain ⟨hvz, hvp, _, hvY⟩ := hr.ne_of_mem v hv
        exact ⟨hvz, hvp, hvY⟩)
      hr.y_mem hr.s_mem hyD hsD hr.adj_z_y hps hr.y_ne_s hr.eq_y_of_adj_z hr.eq_s_of_adj_p
      hr.exists_adj_of_mem_Y hh hhat
  · exact false_of_leap_catching_hole hF5 hw hzC hnb hpY huY hr hD hD6 hDY hDB ha hb hleap

end PaperLib.PerfectGraph
