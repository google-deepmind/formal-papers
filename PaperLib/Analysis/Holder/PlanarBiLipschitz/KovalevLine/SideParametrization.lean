/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.SideFromIncrements
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.ConformalIncrement

/-!
# Boundary parametrization and orientation

The boundary correspondence defines a monotone parameter; the two orientations are handled
by a reflection.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory

namespace PaperLib.EuclideanSpace.KovalevLine

/-- The quantitative ray-and-quarter estimates at every half-plane point. -/
abbrev ConformalRayBounds (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ (x y : ℝ), 0 < y →
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    let D := ‖deriv f z‖
    0 < D ∧ (∀ a ∈ frontier Ω, y * D / 2 ≤ ‖a - f z‖) ∧
    (∃ s < x - y, ‖f (s : ℂ) - f z‖ ≤ 200 * y * D) ∧
    (∃ t > x + y, ‖f (t : ℂ) - f z‖ ≤ 200 * y * D)

private theorem side_of_increasing_parameter_from_ray
    {Ω : Set ℂ} {f g : ℂ → ℂ} {ξ : ℝ → ℂ} {ψ : ℝ → ℝ} {L : ℝ}
    (hL : 1 ≤ L) (hξ : Metric.SymmBiLipschitzWith L ξ)
    (hψ : Continuous ψ) (hm : StrictMono ψ) (hs : Function.Surjective ψ)
    (hparam : ∀ t : ℝ, f (t : ℂ) = ξ (ψ t))
    (hΩ : IsOpen Ω)
    (hfC : ContinuousOn f Complex.closedUpperHalfPlane) (hgC : ContinuousOn g (closure Ω))
    (hfD : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hgD : DifferentiableOn ℂ g Ω)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hfcl : BijOn f Complex.closedUpperHalfPlane (closure Ω))
    (hfr : BijOn f realAxis (frontier Ω))
    (hgU : MapsTo g Ω UpperHalfPlane.upperHalfPlaneSet)
    (hgR : MapsTo g (frontier Ω) realAxis)
    (hgl : LeftInvOn g f Complex.closedUpperHalfPlane)
    (hgr : RightInvOn g f (closure Ω)) (hRay : ConformalRayBounds f Ω) :
    HasKovalevSide L ξ Ω := by
  refine side_of_increasing_parameter_of_bounds hL hψ hm hs hparam hΩ hfC hgC hfD hgD hfB
    hfcl hfr hgU hgR hgl hgr ?_
  intro z hz
  have hzEq : (z.re : ℂ) + (z.im : ℂ) * I = z := by
    apply Complex.ext <;> simp
  have h := conformal_increment_bounds_of_ray_quarter (x := z.re) (y := z.im) hz hξ hm hparam hΩ
    hfC hgC hgD hfB hfr hgU hgR hgl hgr (hRay z.re z.im hz)
  rw [hzEq] at h
  exact h

/-- Given the exact conformal coordinate data and geometric estimates,
construct the specified side for either orientation of the original line. -/
theorem exists_kovalev_side_of_data
    {L : ℝ} {ξ : ℝ → ℂ} {Ω : Set ℂ} {f g : ℂ → ℂ}
    (hL : 1 ≤ L) (hξ : Metric.SymmBiLipschitzWith L ξ)
    (hΩ : IsOpen Ω) (hfront : frontier Ω = range ξ)
    (hfC : ContinuousOn f Complex.closedUpperHalfPlane) (hgC : ContinuousOn g (closure Ω))
    (hfD : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hgD : DifferentiableOn ℂ g Ω)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω)
    (hfcl : BijOn f Complex.closedUpperHalfPlane (closure Ω))
    (hfr : BijOn f realAxis (frontier Ω))
    (hgU : MapsTo g Ω UpperHalfPlane.upperHalfPlaneSet)
    (hgR : MapsTo g (frontier Ω) realAxis)
    (hgl : LeftInvOn g f Complex.closedUpperHalfPlane)
    (hgr : RightInvOn g f (closure Ω))
    (hRay : ConformalRayBounds f Ω) :
    HasKovalevSide L ξ Ω := by
  let ψ : ℝ → ℝ := fun t ↦ Function.invFunOn ξ univ (f (t : ℂ))
  have hξE : IsClosedEmbedding ξ :=
    hξ.antilipschitzWith.isClosedEmbedding hξ.lipschitzWith.uniformContinuous
  have hξs : SurjOn ξ univ (range ξ) := by simp [SurjOn]
  have hparam (t : ℝ) : f (t : ℂ) = ξ (ψ t) := by
    have h := hfr.mapsTo (show (t : ℂ) ∈ realAxis by simp)
    rw [hfront] at h
    exact (hξs.rightInvOn_invFunOn h).symm
  have hψC : Continuous ψ := hξE.isEmbedding.continuous_iff.mpr (by
    have he : ξ ∘ ψ = fun t : ℝ ↦ f (t : ℂ) := funext fun t ↦ (hparam t).symm
    rw [he]
    exact hfC.comp_continuous Complex.continuous_ofReal
      (by intro t; simp))
  have hψi : Function.Injective ψ := by
    intro s t h
    have hh : f (s : ℂ) = f (t : ℂ) := by rw [hparam, hparam, h]
    exact Complex.ofReal_injective (hfr.injOn (by simp) (by simp) hh)
  have hψs : Function.Surjective ψ := by
    intro t
    have ht : ξ t ∈ frontier Ω := by rw [hfront]; exact mem_range_self t
    obtain ⟨w, hw, h⟩ := hfr.surjOn ht
    have hwr : (w.re : ℂ) = w := by
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, show w.im = 0 from hw]
    refine ⟨w.re, hξ.injective ?_⟩
    rw [← hparam, hwr, h]
  rcases hψC.strictMono_of_inj hψi with hm|hm
  · exact side_of_increasing_parameter_from_ray hL hξ hψC hm hψs hparam hΩ
      hfC hgC hfD hgD hfB hfcl hfr hgU hgR hgl hgr hRay
  · have hξ' : Metric.SymmBiLipschitzWith L (fun t : ℝ ↦ ξ (-t)) := by
      rw [Metric.symmBiLipschitzWith_iff] at hξ ⊢
      refine ⟨hξ.1, ?_⟩
      intro s t
      simpa only [dist_neg_neg] using hξ.2 (-s) (-t)
    let ψ' := fun t ↦ -ψ t
    have hm' : StrictMono ψ' := fun s t h ↦ neg_lt_neg (hm h)
    have hs' : Function.Surjective ψ' := by
      intro t
      obtain ⟨w, hw⟩ := hψs (-t)
      exact ⟨w, by simp [ψ', hw]⟩
    have hp' (t : ℝ) : f (t : ℂ) = ξ (-ψ' t) := by simp [ψ', hparam]
    have S := side_of_increasing_parameter_from_ray hL hξ' hψC.neg hm' hs' hp' hΩ
      hfC hgC hfD hgD hfB hfcl hfr hgU hgR hgl hgr hRay
    exact S.reverse

end PaperLib.EuclideanSpace.KovalevLine
