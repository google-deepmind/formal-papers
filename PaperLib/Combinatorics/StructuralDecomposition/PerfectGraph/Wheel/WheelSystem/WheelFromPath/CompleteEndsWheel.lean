/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.WheelFromPath.CommonNonneighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.WheelFromPath.GapHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.WheelFromPath.IsolatedCompleteEdge
import Mathlib.Tactic.TypeStar

/-!
# A wheel from a path with complete ends

Let `X` and `Y` be disjoint nonempty anticonnected sets complete to each other, and let `P` be a
path off `X ∪ Y` of length at least four whose only `X`-complete vertices are its ends. This file
shows that `P` gives a wheel with hub `Y` when its `Y`-complete vertices follow one of three
patterns. The last-term theorem uses this result.

## Main results

* `exists_wheel_of_path_with_complete_ends`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 21.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- When a central `Y`-complete edge `p[i] - p[i + 1]` on the hole `C ⊆ {x} ∪ p` has non-complete
flanking vertices on `p` and `x` is non-adjacent to both endpoints, `C` is the rim of a wheel with
hub `Y`. -/
private theorem isWheel_of_isolated_gap_edge [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {Y : Set V}
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y) {p C : List V} {x : V} {i : ℕ}
    (hp : IsPathList G p) (hi : 1 ≤ i) (hin : i + 2 < p.length) (hxp : x ∉ p)
    (hC : IsHoleList G C) (hC6 : 6 ≤ C.length) (hCY : ∀ v ∈ C, v ∉ Y)
    (hCsub : ∀ v ∈ C, v = x ∨ v ∈ p) (hxC : x ∈ C) (hxY : VertexComplete G x Y)
    (hxi : ¬ G.Adj x (p[i]'(by omega))) (hxi1 : ¬ G.Adj x (p[i + 1]'(by omega)))
    (hiC : p[i]'(by omega) ∈ C) (hi1C : p[i + 1]'(by omega) ∈ C)
    (hiY : VertexComplete G (p[i]'(by omega)) Y) (hi1Y : VertexComplete G (p[i + 1]'(by omega)) Y)
    (hleftY : ¬ VertexComplete G (p[i - 1]'(by omega)) Y)
    (hrightY : ¬ VertexComplete G (p[i + 2]'(by omega)) Y) :
    IsWheel G C Y := by
  apply wheel_of_isolated_complete_edge hBerge hC hC6 hYne hYanti hCY hiC hi1C hxC
    ⟨path_adj_succ hp (by omega), hiY, hi1Y⟩ hxY
    (fun he => hxp (he ▸ List.getElem_mem (show i < p.length by omega)))
    (fun he => hxp (he ▸ List.getElem_mem (show i + 1 < p.length by omega)))
  intro w hw hwY
  rcases hCsub w hw with rfl | hwp
  · exact ⟨fun hadj => (hxi hadj.symm).elim, fun hadj => (hxi1 hadj.symm).elim⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwp
  constructor
  · intro hadj
    rcases (path_adj_iff hp (by omega) hk).mp hadj with he | he
    · exact hp.2.1.getElem_inj_iff.mpr he.symm
    · have hkleft : p[k] = p[i - 1] := hp.2.1.getElem_inj_iff.mpr (by omega)
      exact (hleftY (hkleft ▸ hwY)).elim
  · intro hadj
    rcases (path_adj_iff hp (by omega) hk).mp hadj with he | he
    · have hkright : p[k] = p[i + 2] := hp.2.1.getElem_inj_iff.mpr (by omega)
      exact (hrightY (hkright ▸ hwY)).elim
    · exact hp.2.1.getElem_inj_iff.mpr (by omega)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other. Let `p₁-⋯-pₙ` be a path off `X ∪ Y` of length at least four whose only `X`-complete vertices
are `p₁` and `pₙ`. Suppose that `p₁`, `p₂` and `p₃` are `Y`-complete, or some four consecutive
vertices are `Y`-complete, or some `pᵢ` and `pᵢ₊₁` are `Y`-complete while `pᵢ₋₁` and `pᵢ₊₂` are not.
Then there is a wheel with hub `Y`. This is statement 21.1 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem exists_wheel_of_path_with_complete_ends [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y :
    Set V)
    (hXY : Disjoint X Y) (hYne : Y.Nonempty)
    (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hXYcomplete : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ v ∈ p, v ∉ X ∧ v ∉ Y)
    (hlen : 4 ≤ pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXcomplete : ∀ v ∈ p, (VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ)))
    (halt :
      (∀ v ∈ p.take 3, VertexComplete G v Y) ∨
      (∃ (i : ℕ) (_h1 : 1 ≤ i) (_h2 : i ≤ p.length - 3),
        VertexComplete G (p[i - 1]'(by omega)) Y ∧ VertexComplete G (p[i]'(by omega)) Y ∧
          VertexComplete G (p[i + 1]'(by omega)) Y ∧ VertexComplete G (p[i + 2]'(by omega)) Y) ∨
      (∃ (i : ℕ) (_h1 : 1 ≤ i) (_h2 : i ≤ p.length - 3),
        VertexComplete G (p[i]'(by omega)) Y ∧ VertexComplete G (p[i + 1]'(by omega)) Y ∧
          ¬ VertexComplete G (p[i - 1]'(by omega)) Y ∧ ¬ VertexComplete G (p[i + 2]'(by omega)) Y))
              :
    ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have hn : 5 ≤ p.length := by unfold pathLength at hlen; omega
  have h0 : p[0]'(by omega) = p₁ :=
    getElem_zero_of_head? hhead (by omega)
  have hnlast : p[p.length - 1]'(by omega) = pₙ :=
    getElem_last_of_getLast? hlast (by omega)
  have hfirstX : VertexComplete G p[0] X :=
    (hXcomplete _ (List.getElem_mem _)).mpr (Or.inl h0)
  have hlastX : VertexComplete G p[p.length - 1] X :=
    (hXcomplete _ (List.getElem_mem _)).mpr (Or.inr hnlast)
  have hinnerX : ∀ k (hk : k < p.length), 1 ≤ k → k + 1 < p.length →
      ¬ VertexComplete G p[k] X := by
    intro k hk hk1 hkn hc
    rcases (hXcomplete _ (List.getElem_mem hk)).mp hc with he | he
    · have := hp.2.1.getElem_inj_iff.mp (he.trans h0.symm)
      omega
    · have := hp.2.1.getElem_inj_iff.mp (he.trans hnlast.symm)
      omega
  obtain ⟨i, hi, hin, hiY, hi1Y, hcase⟩ :
      ∃ (i : ℕ) (_hi : 1 ≤ i) (_hin : i + 2 < p.length),
        VertexComplete G p[i] Y ∧ VertexComplete G p[i + 1] Y ∧
        ((i = 1 ∧ VertexComplete G p[0] Y) ∨
          (VertexComplete G p[i - 1] Y ∧ VertexComplete G p[i + 2] Y) ∨
          (¬ VertexComplete G p[i - 1] Y ∧ ¬ VertexComplete G p[i + 2] Y)) := by
    rcases halt with h | h | h
    · have htake : ∀ k (hk : k < p.length), k < 3 → VertexComplete G p[k] Y := by
        intro k hk hk3
        apply h
        have hkt : k < (p.take 3).length := by simp only [List.length_take]; omega
        simpa only [List.getElem_take] using (List.getElem_mem hkt)
      exact ⟨1, by omega, by omega, htake 1 (by omega) (by omega),
        htake 2 (by omega) (by omega), Or.inl ⟨rfl, htake 0 (by omega) (by omega)⟩⟩
    · obtain ⟨i, hi, hin, hleft, hiY, hi1Y, hright⟩ := h
      exact ⟨i, hi, by omega, hiY, hi1Y, Or.inr (Or.inl ⟨hleft, hright⟩)⟩
    · obtain ⟨i, hi, hin, hiY, hi1Y, hleft, hright⟩ := h
      exact ⟨i, hi, by omega, hiY, hi1Y, Or.inr (Or.inr ⟨hleft, hright⟩)⟩
  have ⟨hF6, _⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  obtain ⟨x, hxX, hxi, hxi1⟩ :=
    exists_common_nonneighbour hF6 hXanti hp hn
      (fun v hv => (hpXY v hv).1) hfirstX hlastX hi hin
      (hinnerX i (by omega) hi (by omega)) (hinnerX (i + 1) (by omega) (by omega) hin)
  have hxp : x ∉ p := fun hx => (hpXY x hx).1 hxX
  have hxY : VertexComplete G x Y := hXYcomplete hxX
  have hx0 := (hfirstX x hxX).symm
  have hxlast := (hlastX x hxX).symm
  obtain ⟨C, hC, hC6, hxC, hCsub, hblock⟩ :=
    exists_long_hole_through_gap hBerge hp hi hin hxp hx0 hxlast
        hxi hxi1
  have hCY : ∀ v ∈ C, v ∉ Y := by
    intro v hv
    rcases hCsub v hv with rfl | hvp
    · exact Set.disjoint_left.mp hXY hxX
    · exact (hpXY v hvp).2
  have hiC : p[i] ∈ C := hblock i (by omega) (by omega) (by omega)
  have hi1C : p[i + 1] ∈ C := hblock (i + 1) (by omega) (by omega) (by omega)
  have hleftC : p[i - 1] ∈ C := hblock (i - 1) (by omega) le_rfl (by omega)
  have hrightC : p[i + 2] ∈ C := hblock (i + 2) hin (by omega) le_rfl
  have hne : ∀ j k (hj : j < p.length) (hk : k < p.length), j ≠ k → p[j] ≠ p[k] :=
    fun j k hj hk hjk => path_ne_of_ne_index hp hj hk
        hjk
  refine ⟨C, ?_⟩
  rcases hcase with ⟨rfl, h0Y⟩ | ⟨hleftY, hrightY⟩ | ⟨hleftY, hrightY⟩
  · -- The first and third edges of `x-p₁-p₂-p₃` are disjoint.
    exact ⟨hC, hC6, hYne, hYanti, hCY, x, p[0], p[1], p[2],
      hxC, hleftC, hiC, hi1C, ⟨hx0, hxY, h0Y⟩,
      ⟨path_adj_succ hp (by omega), hiY, hi1Y⟩,
      (fun he => hxp (he ▸ List.getElem_mem (show 1 < p.length by omega))),
      (fun he => hxp (he ▸ List.getElem_mem (show 2 < p.length by omega))),
      hne 0 1 (by omega) (by omega) (by omega),
      hne 0 2 (by omega) (by omega) (by omega)⟩
  · -- The first and third edges of `pᵢ-pᵢ₊₁-pᵢ₊₂-pᵢ₊₃` are disjoint.
    have hleftadj : G.Adj p[i - 1] p[i] :=
      (path_adj_iff hp (by omega) (by omega)).mpr
        (Or.inl (by omega))
    exact ⟨hC, hC6, hYne, hYanti, hCY, p[i - 1], p[i], p[i + 1], p[i + 2],
      hleftC, hiC, hi1C, hrightC, ⟨hleftadj, hleftY, hiY⟩,
      ⟨path_adj_succ hp hin, hi1Y, hrightY⟩,
      hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega),
      hne _ _ (by omega) (by omega) (by omega)⟩
  · -- The central complete edge is isolated among the complete edges of the rim.
    exact isWheel_of_isolated_gap_edge hBerge hYne hYanti hp hi hin hxp hC hC6 hCY hCsub hxC hxY
      hxi hxi1 hiC hi1C hiY hi1Y hleftY hrightY

end PaperLib.PerfectGraph
