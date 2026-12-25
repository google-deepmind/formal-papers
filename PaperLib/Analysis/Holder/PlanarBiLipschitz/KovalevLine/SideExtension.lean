/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.SideParametrization
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.JordanPair
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.ConformalRay

/-!
# Quantitative extension to a Jordan side

Carathéodory coordinates and the averaging derivative estimates construct the extension for
either boundary orientation.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory TauCeti
open scoped OnePoint

namespace PaperLib.EuclideanSpace.KovalevLine

/-- The half-plane extension for either boundary orientation. -/
theorem exists_kovalev_side
    {L : ℝ} {ξ : ℝ → ℂ} {Ω : Set ℂ}
    (hL : 1 ≤ L) (hξ : Metric.SymmBiLipschitzWith L ξ)
    (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hfront : frontier Ω = range ξ)
    (hJ : IsJordanCurve (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' frontier Ω))) :
    Nonempty (KovalevSide L ξ Ω) := by
  obtain ⟨f, g, hfC, hgC, hfD, hgD, hfB, hfcl, hfr, hgU, hgR, hgl, hgr⟩ :=
    caratheodory_pair hΩ hc hJ
  exact exists_kovalev_side_of_data hL hξ hΩ hfront hfC hgC hfD hgD hfB hfcl hfr hgU hgR hgl hgr
    (fun x y hy ↦ conformal_ray_quarter_bounds (x := x) hy hΩ hfD hfC hfB)

end PaperLib.EuclideanSpace.KovalevLine
