/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.MeromorphicNormal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Spherical Derivative and Marty's Normality Criterion for Meromorphic Families

This module defines the spherical derivative `Complex.meromorphicSphericalDeriv` (`f^♯`) of a map
`f : ℂ → OnePoint ℂ` across finite values and poles, establishes its reciprocal invariance,
continuity, affine rescaling law, vanishing characterization, real Fréchet-derivative identity for
`(OnePoint.homeomorphSphere · : EuclideanSpace ℝ (Fin 3)) ∘ f`, chordal integral and Lipschitz
bounds, locally uniform convergence under `Complex.TendstoChordallyOn`, and proves Marty's normality
criterion (family, sequential, entire-exhaustion, and non-normality blow-up forms) together with
sharpness on the unit disc.

## Main declarations

* `Complex.meromorphicSphericalDeriv`, `Complex.meromorphicSphericalDeriv_def`,
  `Complex.meromorphicSphericalDeriv_of_eq_infty`, `Complex.meromorphicSphericalDeriv_of_ne_infty`,
  `Complex.meromorphicSphericalDeriv_coe_comp`,
  `Complex.meromorphicSphericalDeriv_recipSphere_comp`,
  `Complex.continuousAt_meromorphicSphericalDeriv`,
  `Complex.continuousOn_meromorphicSphericalDeriv`,
  `Complex.meromorphicSphericalDeriv_comp_affine`,
  `Complex.eqOn_const_of_meromorphicSphericalDeriv_eq_zero`: spherical derivative and properties.
* `Complex.differentiableAt_homeomorphSphere_comp`,
  `Complex.norm_fderiv_homeomorphSphere_comp_apply`,
  `Complex.norm_fderiv_homeomorphSphere_comp_eq`, `Complex.norm_fderiv_homeomorphSphere_comp_le`,
  `Complex.sphericalChordalDist_le_two_mul_intervalIntegral_meromorphicSphericalDeriv`,
  `Complex.sphericalChordalDist_le_two_mul_sSup_segment`,
  `Complex.sphericalChordalDist_le_two_mul_of_convex`: real Fréchet derivative of
  `OnePoint.homeomorphSphere ∘ f` and chordal integral / Lipschitz estimates.
* `Complex.TendstoChordallyOn.tendstoLocallyUniformlyOn_meromorphicSphericalDeriv`,
  `Complex.TendstoChordallyOn.tendsto_meromorphicSphericalDeriv`,
  `Complex.TendstoChordallyOn.tendsto_meromorphicSphericalDeriv_comp`: locally uniform, pointwise,
  and diagonal convergence of spherical derivatives under chordal convergence.
* `Complex.isNormalMeromorphicOn_iff_locallyBounded_sphericalDeriv`,
  `Complex.isNormalMeromorphicSeqOn_iff_locallyBounded_sphericalDeriv`,
  `Complex.exists_subseq_tendstoChordallyOn_univ_of_eventually_bounded_sphericalDeriv`,
  `Complex.exists_tendsto_meromorphicSphericalDeriv_atTop_of_not_isNormalMeromorphicAt`,
  `Complex.exists_tendsto_meromorphicSphericalDeriv_atTop_of_not_isNormalMeromorphicSeqAt`: Marty's
  normality criterion and blow-up characterizations of non-normality.
* `Complex.meromorphicSphericalDeriv_natCast_mul_zero`,
  `Complex.tendsto_meromorphicSphericalDeriv_natCast_mul_zero_atTop`,
  `Complex.not_isNormalMeromorphicOn_range_natCast_mul_unitDisc`,
  `Complex.not_isNormalMeromorphicSeqOn_natCast_mul_unitDisc`: sharpness on the unit disc.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill, 1979.
* F. Marty, *Recherches sur la répartition des valeurs d'une fonction méromorphe*, Ann. Fac. Sci.
  Univ. Toulouse (3) **23** (1931), 183–261.
* J. L. Schiff, *Normal Families*, Universitext, Springer, 1993.
* Shahar Nevo, Xuecheng Pang, *A Non explicit counterexample to a problem of quasi-normality*,
  arXiv:1111.0841 (2011) (source licensed under CC BY 3.0).
-/

public section

open Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Manifold

namespace Complex

/-! ### Section 1: Spherical derivative for maps `ℂ → OnePoint ℂ` and basic properties -/

section SphericalDerivative

/-- The **spherical derivative** `f^♯(z)` of a map `f : ℂ → OnePoint ℂ` at `z : ℂ`: equal to
`‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ / (1 + ‖u‖ ^ 2)` when `f z = (u : OnePoint ℂ)` is
finite, and `‖deriv (fun w ↦ OnePoint.invChart (f w)) z‖` when `f z = ∞`. -/
noncomputable def meromorphicSphericalDeriv (f : ℂ → OnePoint ℂ) (z : ℂ) : ℝ :=
  (f z).elim ‖deriv (fun w ↦ OnePoint.invChart (f w)) z‖
    (fun u ↦ ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ / (1 + ‖u‖ ^ 2))

theorem meromorphicSphericalDeriv_def (f : ℂ → OnePoint ℂ) (z : ℂ) :
    meromorphicSphericalDeriv f z = (f z).elim ‖deriv (fun w ↦ OnePoint.invChart (f w)) z‖
      (fun u ↦ ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ / (1 + ‖u‖ ^ 2)) := by
  rfl

@[simp, grind =]
theorem meromorphicSphericalDeriv_of_eq_infty {f : ℂ → OnePoint ℂ} {z : ℂ} (h : f z = ∞) :
    meromorphicSphericalDeriv f z = ‖deriv (fun w ↦ OnePoint.invChart (f w)) z‖ := by
  rw [meromorphicSphericalDeriv_def, h]; rfl

/-- Evaluation of `Complex.meromorphicSphericalDeriv` when `f z = (u : OnePoint ℂ)`. -/
theorem meromorphicSphericalDeriv_of_eq_coe {f : ℂ → OnePoint ℂ} {z u : ℂ}
    (h : f z = (u : OnePoint ℂ)) :
    meromorphicSphericalDeriv f z =
      ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ / (1 + ‖u‖ ^ 2) := by
  rw [meromorphicSphericalDeriv_def, h]; rfl

/-- Evaluation of `Complex.meromorphicSphericalDeriv` at any finite-valued point `f z ≠ ∞`. -/
theorem meromorphicSphericalDeriv_of_ne_infty {f : ℂ → OnePoint ℂ} {z : ℂ} (h : f z ≠ ∞) :
    meromorphicSphericalDeriv f z =
      ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ /
        (1 + ‖OnePoint.affineChart (f z)‖ ^ 2) := by
  induction hfz : f z using OnePoint.rec with
  | infty => exact absurd hfz h
  | coe _ => simp [meromorphicSphericalDeriv_def, hfz]

@[simp]
theorem meromorphicSphericalDeriv_coe_comp (g : ℂ → ℂ) (z : ℂ) :
    meromorphicSphericalDeriv (fun w ↦ (g w : OnePoint ℂ)) z = ‖deriv g z‖ / (1 + ‖g z‖ ^ 2) := by
  simp [meromorphicSphericalDeriv_def]

@[simp]
theorem meromorphicSphericalDeriv_nonneg (f : ℂ → OnePoint ℂ) (z : ℂ) :
    0 ≤ meromorphicSphericalDeriv f z := by
  rw [meromorphicSphericalDeriv_def]
  induction f z using OnePoint.rec with
  | infty => exact norm_nonneg _
  | coe u => change 0 ≤ _ / (1 + ‖u‖ ^ 2); positivity

@[simp]
theorem meromorphicSphericalDeriv_const (v : OnePoint ℂ) (z : ℂ) :
    meromorphicSphericalDeriv (fun _ ↦ v) z = 0 := by
  rw [meromorphicSphericalDeriv_def]; induction v using OnePoint.rec <;> simp

/-- Congruence of `Complex.meromorphicSphericalDeriv` under local equality in `𝓝 z`. -/
theorem meromorphicSphericalDeriv_congr {f₁ f₂ : ℂ → OnePoint ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    meromorphicSphericalDeriv f₁ z = meromorphicSphericalDeriv f₂ z := by
  have hinv : (fun w ↦ OnePoint.invChart (f₁ w)) =ᶠ[𝓝 z] fun w ↦ OnePoint.invChart (f₂ w) :=
    h.mono fun _ hw ↦ congrArg OnePoint.invChart hw
  have haff : (fun w ↦ OnePoint.affineChart (f₁ w)) =ᶠ[𝓝 z] fun w ↦ OnePoint.affineChart (f₂ w) :=
    h.mono fun _ hw ↦ congrArg OnePoint.affineChart hw
  rw [meromorphicSphericalDeriv_def, meromorphicSphericalDeriv_def, h.self_of_nhds,
    hinv.deriv_eq, haff.deriv_eq]

private lemma coe_affineChart_of_ne_infty {x : OnePoint ℂ} (hx : x ≠ ∞) :
    ((OnePoint.affineChart x : ℂ) : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe _ => simp

private lemma deriv_fun_inv_of_ne_zero {g : ℂ → ℂ} {z : ℂ} (hz : g z ≠ 0) :
    deriv (fun w ↦ (g w)⁻¹) z = -deriv g z / g z ^ 2 := by
  by_cases hg : DifferentiableAt ℂ g z
  · exact deriv_fun_inv'' hg hz
  · have hng : ¬ DifferentiableAt ℂ (fun w ↦ (g w)⁻¹) z := fun hinv ↦ hg <| by
      simpa [Function.comp_def] using (hasDerivAt_inv (inv_ne_zero hz)).differentiableAt.comp z hinv
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng]; simp

/-- **Reciprocal invariance of the spherical derivative**: `(ι ∘ f)^♯(z) = f^♯(z)` for every map
`f : ℂ → OnePoint ℂ` and every `z : ℂ`. -/
@[simp]
theorem meromorphicSphericalDeriv_recipSphere_comp (f : ℂ → OnePoint ℂ) (z : ℂ) :
    meromorphicSphericalDeriv (fun w ↦ recipSphere (f w)) z = meromorphicSphericalDeriv f z := by
  induction hfz : f z using OnePoint.rec with
  | infty =>
    rw [meromorphicSphericalDeriv_of_eq_coe (u := 0) (by simp [hfz]),
      meromorphicSphericalDeriv_of_eq_infty hfz]; simp
  | coe u =>
    rcases eq_or_ne u 0 with rfl | hu
    · rw [meromorphicSphericalDeriv_of_eq_infty (by simp [hfz]),
        meromorphicSphericalDeriv_of_eq_coe hfz]; simp
    · rw [meromorphicSphericalDeriv_of_eq_coe (u := u⁻¹) (by simp [hfz, hu]),
        meromorphicSphericalDeriv_of_eq_coe hfz]
      simp only [affineChart_recipSphere_eq_inv]
      have hgz : OnePoint.affineChart (f z) = u := by simp [hfz]
      rw [deriv_fun_inv_of_ne_zero (g := fun w ↦ OnePoint.affineChart (f w)) (hgz ▸ hu), hgz,
        norm_div, norm_neg, norm_pow, norm_inv]
      have hunorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      field_simp [hunorm, show 1 + ‖u‖ ^ 2 ≠ 0 by positivity]; ring

private lemma deriv_comp_const_add_const_mul (g : ℂ → ℂ) (z₀ ρ ζ : ℂ) :
    deriv (fun w ↦ g (z₀ + ρ * w)) ζ = ρ * deriv g (z₀ + ρ * ζ) := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · have haff : HasDerivAt (fun w : ℂ ↦ z₀ + ρ * w) ρ ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul ρ).const_add z₀
    by_cases hg : DifferentiableAt ℂ g (z₀ + ρ * ζ)
    · simpa only [Function.comp_def, mul_comm] using (hg.hasDerivAt.comp ζ haff).deriv
    · have hng : ¬ DifferentiableAt ℂ (fun w ↦ g (z₀ + ρ * w)) ζ := fun hcomp ↦ hg <| by
        have hinv : DifferentiableAt ℂ (fun y : ℂ ↦ ρ⁻¹ * (y - z₀)) (z₀ + ρ * ζ) :=
          (differentiableAt_id.sub_const z₀).const_mul ρ⁻¹
        have hpt : ρ⁻¹ * (z₀ + ρ * ζ - z₀) = ζ := by
          rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
        have hsub : ((fun w ↦ g (z₀ + ρ * w)) ∘ fun y ↦ ρ⁻¹ * (y - z₀)) = g := by
          ext y; dsimp; rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul, add_sub_cancel]
        exact hsub ▸ (hpt ▸ hcomp).comp (z₀ + ρ * ζ) hinv
      rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, mul_zero]

/-- **Complex-affine rescaling law**: for any `f : ℂ → OnePoint ℂ` and `z₀ ρ ζ : ℂ`,
`meromorphicSphericalDeriv (fun w ↦ f (z₀ + ρ * w)) ζ =
  ‖ρ‖ * meromorphicSphericalDeriv f (z₀ + ρ * ζ)`. -/
theorem meromorphicSphericalDeriv_comp_affine (f : ℂ → OnePoint ℂ) (z₀ ρ ζ : ℂ) :
    meromorphicSphericalDeriv (fun w ↦ f (z₀ + ρ * w)) ζ =
      ‖ρ‖ * meromorphicSphericalDeriv f (z₀ + ρ * ζ) := by
  induction h : f (z₀ + ρ * ζ) using OnePoint.rec with
  | infty =>
    rw [meromorphicSphericalDeriv_of_eq_infty (f := fun w ↦ f (z₀ + ρ * w)) h,
      meromorphicSphericalDeriv_of_eq_infty h,
      deriv_comp_const_add_const_mul (fun w ↦ OnePoint.invChart (f w)) z₀ ρ ζ, norm_mul]
  | coe u =>
    rw [meromorphicSphericalDeriv_of_eq_coe (f := fun w ↦ f (z₀ + ρ * w)) h,
      meromorphicSphericalDeriv_of_eq_coe h,
      deriv_comp_const_add_const_mul (fun w ↦ OnePoint.affineChart (f w)) z₀ ρ ζ, norm_mul,
      mul_div_assoc]

private lemma mdifferentiableOn_recipSphere_comp_open {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ recipSphere (f z)) D := fun z hz ↦
  ((mdifferentiable_recipSphere (f z)).comp z
    ((hf z hz).mdifferentiableAt (hD.mem_nhds hz))).mdifferentiableWithinAt

private lemma exists_ball_ne_infty_differentiableOn {f : ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hz₀ : z₀ ∈ D) (hfz₀ : f z₀ ≠ ∞) :
    ∃ r > 0, ball z₀ r ⊆ D ∧ (∀ z ∈ ball z₀ r, f z ≠ ∞) ∧
      DifferentiableOn ℂ (fun w ↦ OnePoint.affineChart (f w)) (ball z₀ r) := by
  have hf_cont : ContinuousAt f z₀ := ((hf z₀ hz₀).mdifferentiableAt (hD.mem_nhds hz₀)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hD.mem_nhds hz₀) (hf_cont.eventually (isOpen_ne.mem_nhds hfz₀)))
  exact ⟨r, hr, fun z hz ↦ (hball hz).1, fun z hz ↦ (hball hz).2,
    differentiableOn_affineChart_comp isOpen_ball (hf.mono fun z hz ↦ (hball hz).1)
      fun z hz ↦ (hball hz).2⟩

private lemma continuousAt_meromorphicSphericalDeriv_of_ne_infty {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    {z₀ : ℂ} (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hz₀ : z₀ ∈ D)
    (hfz₀ : f z₀ ≠ ∞) : ContinuousAt (meromorphicSphericalDeriv f) z₀ := by
  obtain ⟨r, hr, -, hball_fin, hg⟩ := exists_ball_ne_infty_differentiableOn hD hf hz₀ hfz₀
  have hmem : ball z₀ r ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_self hr)
  have hq : ContinuousAt (fun z ↦ ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ /
      (1 + ‖OnePoint.affineChart (f z)‖ ^ 2)) z₀ :=
    ((hg.deriv isOpen_ball).continuousOn.continuousAt hmem).norm.div
      (continuousAt_const.add ((hg.continuousOn.continuousAt hmem).norm.pow 2)) (by positivity)
  exact hq.congr (Eventually.mono hmem fun z hz ↦
    (meromorphicSphericalDeriv_of_ne_infty (hball_fin z hz)).symm)

/-- **Continuity of the spherical derivative at a point**: if `f : ℂ → OnePoint ℂ` is holomorphic
on an open set `D` containing `z₀`, then `meromorphicSphericalDeriv f` is continuous at `z₀`
(including across poles of `f`). -/
theorem continuousAt_meromorphicSphericalDeriv {f : ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hz₀ : z₀ ∈ D) :
    ContinuousAt (meromorphicSphericalDeriv f) z₀ := by
  by_cases hfz₀ : f z₀ = ∞
  · have hcont' := continuousAt_meromorphicSphericalDeriv_of_ne_infty hD
      (mdifferentiableOn_recipSphere_comp_open hD hf) hz₀ (by simp [hfz₀])
    rwa [funext (meromorphicSphericalDeriv_recipSphere_comp f)] at hcont'
  · exact continuousAt_meromorphicSphericalDeriv_of_ne_infty hD hf hz₀ hfz₀

/-- **Continuity of the spherical derivative on open sets**: if `f : ℂ → OnePoint ℂ` is holomorphic
on an open set `D`, then `meromorphicSphericalDeriv f` is continuous on `D`. -/
theorem continuousOn_meromorphicSphericalDeriv {f : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) : ContinuousOn (meromorphicSphericalDeriv f) D :=
  fun _ hz ↦ (continuousAt_meromorphicSphericalDeriv hD hf hz).continuousWithinAt

private lemma eventuallyEq_const_of_meromorphicSphericalDeriv_eq_zero_ne_infty
    {f : ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ} (hD : IsOpen D)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hz₀ : z₀ ∈ D) (hfz₀ : f z₀ ≠ ∞)
    (hzero : ∀ z ∈ D, meromorphicSphericalDeriv f z = 0) : ∀ᶠ z in 𝓝 z₀, f z = f z₀ := by
  obtain ⟨r, hr, hball_D, hball_fin, hg⟩ := exists_ball_ne_infty_differentiableOn hD hf hz₀ hfz₀
  have hdg : ∀ z ∈ ball z₀ r, deriv (fun w ↦ OnePoint.affineChart (f w)) z = 0 := fun z hz ↦ by
    have h0 := hzero z (hball_D hz)
    rwa [meromorphicSphericalDeriv_of_ne_infty (hball_fin z hz), div_eq_zero_iff,
      or_iff_left (by positivity), norm_eq_zero] at h0
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
  have hgc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected hg hdg hz
    (mem_ball_self hr)
  rw [← coe_affineChart_of_ne_infty (hball_fin z hz), ← coe_affineChart_of_ne_infty hfz₀, hgc]

/-- **Vanishing characterization of the spherical derivative**: a holomorphic map
`f : ℂ → OnePoint ℂ` on an open preconnected set `D` with identically zero spherical derivative on
`D` takes the same value at all points of `D`. -/
theorem eqOn_const_of_meromorphicSphericalDeriv_eq_zero {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hconn : IsPreconnected D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hzero : ∀ z ∈ D, meromorphicSphericalDeriv f z = 0) : ∀ z ∈ D, ∀ w ∈ D, f z = f w := by
  intro z₀ hz₀ w₀ hw₀
  by_cases hfz₀ : f z₀ = ∞
  · have hf' := mdifferentiableOn_recipSphere_comp_open hD hf
    have hev' := eventuallyEq_const_of_meromorphicSphericalDeriv_eq_zero_ne_infty hD hf' hz₀
      (by simp [hfz₀]) (by simpa using hzero)
    exact (recipSphere_bijective.injective
      (eqOn_const_of_mdifferentiableOn_of_eventuallyEq hD hconn hf' hz₀ hev' w₀ hw₀)).symm
  · exact (eqOn_const_of_mdifferentiableOn_of_eventuallyEq hD hconn hf hz₀
      (eventuallyEq_const_of_meromorphicSphericalDeriv_eq_zero_ne_infty hD hf hz₀ hfz₀ hzero)
      w₀ hw₀).symm

/-- Existential constant form of `Complex.eqOn_const_of_meromorphicSphericalDeriv_eq_zero` on a
nonempty open preconnected set `D`. -/
theorem exists_const_of_meromorphicSphericalDeriv_eq_zero {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hconn : IsPreconnected D) (hne : D.Nonempty)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hzero : ∀ z ∈ D, meromorphicSphericalDeriv f z = 0) :
    ∃ v : OnePoint ℂ, ∀ z ∈ D, f z = v :=
  let ⟨z₀, hz₀⟩ := hne
  ⟨f z₀, fun z hz ↦ eqOn_const_of_meromorphicSphericalDeriv_eq_zero hD hconn hf hzero z hz z₀ hz₀⟩

end SphericalDerivative

/-! ### Section 2: Real Fréchet derivative of `OnePoint.homeomorphSphere ∘ f` and chordal bounds -/

section ChordalDerivativeAndLipschitz

private lemma euclidean3_norm_sq_coords (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]

private lemma complex_norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; ring

private lemma coe_homeomorphSphere_coe (z : ℂ) :
    (OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) =
      !₂[2 * z.re / (1 + ‖z‖ ^ 2), -(2 * z.im) / (1 + ‖z‖ ^ 2),
        (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)] := by
  ext i
  simp only [OnePoint.coe_homeomorphSphere, PiLp.toLp_apply, OnePoint.sphereCoords_coe,
    normSq_eq_norm_sq]
  fin_cases i <;> simp [div_eq_inv_mul]

private lemma coe_homeomorphSphere_infty :
    (OnePoint.homeomorphSphere (∞ : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1] := by
  ext i
  simp only [OnePoint.coe_homeomorphSphere, PiLp.toLp_apply, OnePoint.sphereCoords_infty]

private noncomputable def reflectCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![EuclideanSpace.proj 0, -EuclideanSpace.proj 1, -EuclideanSpace.proj 2])

private lemma reflectCLM_zero (v : EuclideanSpace ℝ (Fin 3)) : reflectCLM v 0 = v 0 := rfl

private lemma reflectCLM_one (v : EuclideanSpace ℝ (Fin 3)) : reflectCLM v 1 = -v 1 := rfl

private lemma reflectCLM_two (v : EuclideanSpace ℝ (Fin 3)) : reflectCLM v 2 = -v 2 := rfl

private lemma norm_reflectCLM (v : EuclideanSpace ℝ (Fin 3)) : ‖reflectCLM v‖ = ‖v‖ := by
  have hsq : ‖reflectCLM v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euclidean3_norm_sq_coords, euclidean3_norm_sq_coords, reflectCLM_zero, reflectCLM_one,
      reflectCLM_two]; ring
  nlinarith [norm_nonneg (reflectCLM v), norm_nonneg v]

private lemma reflectCLM_coe_homeomorphSphere_recipSphere (x : OnePoint ℂ) :
    reflectCLM (OnePoint.homeomorphSphere (recipSphere x) : EuclideanSpace ℝ (Fin 3)) =
      (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)) := by
  induction x using OnePoint.rec with
  | infty =>
    ext i; fin_cases i <;> simp [reflectCLM]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · ext i; fin_cases i <;> simp [reflectCLM]
    · have hzn : normSq z ≠ 0 := (normSq_pos.mpr hz).ne'
      have hzn' : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
      ext i; fin_cases i
      · rw [Fin.zero_eta, reflectCLM_zero, recipSphere_coe_of_ne_zero hz,
          coe_homeomorphSphere_coe, coe_homeomorphSphere_coe]
        simp only [Matrix.cons_val_zero, inv_re, norm_inv, normSq_eq_norm_sq]; field_simp; ring
      · rw [Fin.mk_one, reflectCLM_one, recipSphere_coe_of_ne_zero hz,
          coe_homeomorphSphere_coe, coe_homeomorphSphere_coe]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inv_im, norm_inv, normSq_eq_norm_sq]
        field_simp; ring
      · change reflectCLM
            (OnePoint.homeomorphSphere (recipSphere (z : OnePoint ℂ)) : EuclideanSpace ℝ (Fin 3))
            2 =
          (OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) 2
        rw [reflectCLM_two, recipSphere_coe_of_ne_zero hz, coe_homeomorphSphere_coe,
          coe_homeomorphSphere_coe]
        simp only [Matrix.cons_val, norm_inv]; field_simp; ring

private lemma hasFDerivAt_coe_homeomorphSphere_coe (w : ℂ) :
    ∃ L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt
          (fun z : ℂ ↦ (OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)))
          L w ∧
        ∀ u : ℂ, ‖L u‖ = 2 * ‖u‖ / (1 + ‖w‖ ^ 2) := by
  let denom : ℂ → ℝ := fun z ↦ 1 + ‖z‖ ^ 2
  have hdenom_pos : ∀ z : ℂ, 0 < denom z := fun z ↦ by positivity
  let dnormSq : ℂ →L[ℝ] ℝ := (2 * w.re) • reCLM + (2 * w.im) • imCLM
  have hnormsq_der : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) dnormSq w := by
    rw [show (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re * z.re + z.im * z.im by
      ext z; rw [complex_norm_sq_eq]; ring]
    exact ((reCLM.hasFDerivAt.mul reCLM.hasFDerivAt).add
      (imCLM.hasFDerivAt.mul imCLM.hasFDerivAt)).congr_fderiv (by ext z; simp [dnormSq]; ring)
  let dinv : ℂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (-(denom w ^ 2)⁻¹)).comp dnormSq
  have hden_inv : HasFDerivAt (fun z ↦ (denom z)⁻¹) dinv w :=
    (hasFDerivAt_inv (hdenom_pos w).ne').comp w (hnormsq_der.const_add (1 : ℝ))
  have hq0 := (by simpa using reCLM.hasFDerivAt.const_mul (2 : ℝ) :
    HasFDerivAt (fun z : ℂ ↦ 2 * z.re) ((2 : ℝ) • reCLM) w).mul hden_inv
  have hq1 := (by simpa using imCLM.hasFDerivAt.const_mul (2 : ℝ) :
    HasFDerivAt (fun z : ℂ ↦ 2 * z.im) ((2 : ℝ) • imCLM) w).neg.mul hden_inv
  have hq2 := (hnormsq_der.sub_const (1 : ℝ)).mul hden_inv
  let L₀ : ℂ →L[ℝ] ℝ := (2 * w.re) • dinv + (denom w)⁻¹ • ((2 : ℝ) • reCLM)
  let L₁ : ℂ →L[ℝ] ℝ := (-(2 * w.im)) • dinv + (denom w)⁻¹ • (-((2 : ℝ) • imCLM))
  let L₂ : ℂ →L[ℝ] ℝ := (‖w‖ ^ 2 - 1) • dinv + (denom w)⁻¹ • dnormSq
  let Lpi : ℂ →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi ![L₀, L₁, L₂]
  have hpi : HasFDerivAt (fun z : ℂ ↦ ![(2 * z.re) * (denom z)⁻¹, (-(2 * z.im)) * (denom z)⁻¹,
      (‖z‖ ^ 2 - 1) * (denom z)⁻¹]) Lpi w := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hq0
    · exact hq1
    · exact hq2
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  refine ⟨e.comp Lpi, ?_, fun u ↦ ?_⟩
  · have hfun :
        (fun z : ℂ ↦ (OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3))) =
        fun z ↦ e ![(2 * z.re) * (denom z)⁻¹, (-(2 * z.im)) * (denom z)⁻¹,
          (‖z‖ ^ 2 - 1) * (denom z)⁻¹] := by
      ext z i; rw [coe_homeomorphSphere_coe]; fin_cases i <;> simp [e, denom, div_eq_mul_inv]
    exact hfun ▸ e.hasFDerivAt.comp w hpi
  · have hden_sq : 0 < 1 + ‖w‖ ^ 2 := by positivity
    have hsq : ‖(e.comp Lpi) u‖ ^ 2 = (2 * ‖u‖ / (1 + ‖w‖ ^ 2)) ^ 2 := by
      rw [ContinuousLinearMap.comp_apply]
      have h0 : e (Lpi u) 0 = L₀ u := rfl
      have h1 : e (Lpi u) 1 = L₁ u := rfl
      have h2 : e (Lpi u) 2 = L₂ u := rfl
      rw [euclidean3_norm_sq_coords, h0, h1, h2, div_pow, mul_pow, complex_norm_sq_eq u]
      have hwr := complex_norm_sq_eq w
      simp only [L₀, L₁, L₂, dinv, dnormSq, denom, add_apply, neg_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, reCLM_apply,
        imCLM_apply, smul_eq_mul]
      field_simp [hden_sq.ne']; rw [hwr]; ring
    nlinarith [norm_nonneg ((e.comp Lpi) u), show 0 ≤ 2 * ‖u‖ / (1 + ‖w‖ ^ 2) by positivity]

private lemma exists_hasFDerivAt_coe_homeomorphSphere_comp_of_ne_infty {f : ℂ → OnePoint ℂ}
    {z : ℂ} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) (hfz : f z ≠ ∞) :
    ∃ L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt
          (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) L z ∧
        ∀ u : ℂ, ‖L u‖ = 2 * meromorphicSphericalDeriv f z * ‖u‖ := by
  obtain ⟨hf_cont, haff_md⟩ := (OnePoint.mdifferentiableAt_iff_of_ne_infty hfz).mp hf
  let g : ℂ → ℂ := fun w ↦ OnePoint.affineChart (f w)
  have hg : DifferentiableAt ℂ g z := mdifferentiableAt_iff_differentiableAt.mp haff_md
  obtain ⟨Ls, hLs, hLs_norm⟩ := hasFDerivAt_coe_homeomorphSphere_coe (g z)
  let Lg : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have hev :
      (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 z]
        fun w ↦ (OnePoint.homeomorphSphere (g w : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [hf_cont.eventually (isOpen_ne.mem_nhds hfz)] with w hw
    exact congrArg (fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)))
      (coe_affineChart_of_ne_infty hw).symm
  refine ⟨Ls.comp Lg,
    (hLs.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq hev,
    fun u ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, hLs_norm (Lg u), meromorphicSphericalDeriv_of_ne_infty hfz]
  have hLg : Lg u = u * deriv g z := by simp [Lg]
  rw [hLg, norm_mul]; ring

private lemma exists_hasFDerivAt_coe_homeomorphSphere_comp {f : ℂ → OnePoint ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    ∃ L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt
          (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) L z ∧
        ∀ u : ℂ, ‖L u‖ = 2 * meromorphicSphericalDeriv f z * ‖u‖ := by
  by_cases hfz : f z = ∞
  · obtain ⟨L', hL', hL'_norm⟩ := exists_hasFDerivAt_coe_homeomorphSphere_comp_of_ne_infty
      ((mdifferentiable_recipSphere (f z)).comp z hf) (by simp [hfz])
    have heq :
        (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) =
          fun w ↦ reflectCLM
            (OnePoint.homeomorphSphere (recipSphere (f w)) : EuclideanSpace ℝ (Fin 3)) :=
      funext fun w ↦ (reflectCLM_coe_homeomorphSphere_recipSphere (f w)).symm
    refine ⟨reflectCLM.comp L', heq ▸ reflectCLM.hasFDerivAt.comp z hL', fun u ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply, norm_reflectCLM, hL'_norm u]; simp [Function.comp_def]
  · exact exists_hasFDerivAt_coe_homeomorphSphere_comp_of_ne_infty hf hfz

/-- If `f : ℂ → OnePoint ℂ` is holomorphic at `z`, then `w ↦ ↑(OnePoint.homeomorphSphere (f w))`
is real Fréchet-differentiable at `z`. -/
theorem differentiableAt_homeomorphSphere_comp {f : ℂ → OnePoint ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    DifferentiableAt ℝ
      (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) z :=
  (exists_hasFDerivAt_coe_homeomorphSphere_comp hf).choose_spec.1.differentiableAt

/-- **Exact tangent-norm identity for `OnePoint.homeomorphSphere ∘ f`**: at any point `z` where
`f` is holomorphic,
`‖fderiv ℝ (fun w ↦ ↑(OnePoint.homeomorphSphere (f w))) z u‖ =
  2 * meromorphicSphericalDeriv f z * ‖u‖`. -/
theorem norm_fderiv_homeomorphSphere_comp_apply {f : ℂ → OnePoint ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) (u : ℂ) :
    ‖fderiv ℝ (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) z u‖ =
      2 * meromorphicSphericalDeriv f z * ‖u‖ := by
  obtain ⟨L, hL, hnorm⟩ := exists_hasFDerivAt_coe_homeomorphSphere_comp hf
  rw [hL.fderiv]; exact hnorm u

/-- **Exact operator-norm identity for `OnePoint.homeomorphSphere ∘ f`**: at any point `z` where
`f` is holomorphic,
`‖fderiv ℝ (fun w ↦ ↑(OnePoint.homeomorphSphere (f w))) z‖ = 2 * meromorphicSphericalDeriv f z`. -/
theorem norm_fderiv_homeomorphSphere_comp_eq {f : ℂ → OnePoint ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    ‖fderiv ℝ (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) z‖ =
      2 * meromorphicSphericalDeriv f z := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_two (meromorphicSphericalDeriv_nonneg f z)) fun u ↦
    (norm_fderiv_homeomorphSphere_comp_apply hf u).le) ?_
  simpa only [norm_fderiv_homeomorphSphere_comp_apply hf 1, norm_one, mul_one] using
    (fderiv ℝ (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) z).le_opNorm
      (1 : ℂ)

/-- Operator-norm bound
`‖fderiv ℝ (fun w ↦ ↑(OnePoint.homeomorphSphere (f w))) z‖ ≤ 2 * meromorphicSphericalDeriv f z`
for holomorphic `f : ℂ → OnePoint ℂ`. -/
theorem norm_fderiv_homeomorphSphere_comp_le {f : ℂ → OnePoint ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    ‖fderiv ℝ (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3))) z‖ ≤
      2 * meromorphicSphericalDeriv f z :=
  (norm_fderiv_homeomorphSphere_comp_eq hf).le

/-- **Chordal line-integral estimate**: on any convex open set `U ⊆ ℂ` and for any holomorphic map
`f : ℂ → OnePoint ℂ` on `U`,
`sphericalChordalDist (f z₁) (f z₂) ≤
  2 * ∫ t in (0 : ℝ)..1, meromorphicSphericalDeriv f ((1 - t) • z₁ + t • z₂) * ‖z₂ - z₁‖`. -/
theorem sphericalChordalDist_le_two_mul_intervalIntegral_meromorphicSphericalDeriv
    {f : ℂ → OnePoint ℂ} {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    sphericalChordalDist (f z₁) (f z₂) ≤
      2 * ∫ t in (0 : ℝ)..1,
        meromorphicSphericalDeriv f ((1 - t) • z₁ + t • z₂) * ‖z₂ - z₁‖ := by
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • z₁ + t • z₂
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    hconv hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_der : ∀ t : ℝ, HasDerivAt γ (z₂ - z₁) t := fun t ↦
    (by simpa using ((hasDerivAt_id t).smul_const (z₂ - z₁)).const_add z₁ :
      HasDerivAt (fun s : ℝ ↦ z₁ + s • (z₂ - z₁)) _ t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [γ]; push_cast; ring)
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ (OnePoint.homeomorphSphere (f (γ t)) : EuclideanSpace ℝ (Fin 3))
  let φ : ℝ → ℝ := fun t ↦ meromorphicSphericalDeriv f (γ t) * ‖z₂ - z₁‖
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hφ_int : IntegrableOn φ (Icc (0 : ℝ) 1) :=
    (((continuousOn_meromorphicSphericalDeriv hU hf).comp hγ_cont.continuousOn hγ_mem).mul
      continuousOn_const).integrableOn_Icc
  let v : EuclideanSpace ℝ (Fin 3) := Φ 1 - Φ 0
  have hmd : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (γ t) := fun t ht ↦
    (hf _ (hγ_mem t ht)).mdifferentiableAt (hU.mem_nhds (hγ_mem t ht))
  rw [show sphericalChordalDist (f z₁) (f z₂) = ‖v‖ by
    rw [sphericalChordalDist_comm, sphericalChordalDist_apply, Subtype.dist_eq, dist_eq_norm]
    simp [v, Φ, γ]]
  rcases eq_or_ne v 0 with hv0 | hv_ne
  · rw [hv0, norm_zero]
    exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (meromorphicSphericalDeriv_nonneg _ _) (norm_nonneg _))
  · let g : ℝ → ℝ := fun t ↦ @inner ℝ _ _ v (Φ t)
    let g' : ℝ → ℝ := fun t ↦
      @inner ℝ _ _ v
        (fderiv ℝ (fun w ↦ (OnePoint.homeomorphSphere (f w) : EuclideanSpace ℝ (Fin 3)))
          (γ t) (z₂ - z₁))
    have hsph_cont :
        Continuous (fun x : OnePoint ℂ ↦
          (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))) :=
      continuous_subtypeVal.comp OnePoint.homeomorphSphere.continuous
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := fun t ht ↦
      ((innerSL ℝ v).continuous.continuousAt.comp (hsph_cont.continuousAt.comp
        ((hmd t ht).continuousAt.comp hγ_cont.continuousAt))).continuousWithinAt
    have hg_der : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Ioi t) t := fun t ht ↦
      ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
        ((differentiableAt_homeomorphSphere_comp (hmd t (Ioo_subset_Icc_self ht))).hasFDerivAt
          |>.comp_hasDerivAt t (hγ_der t))).hasDerivWithinAt
    have hg_le : ∀ t ∈ Ioo (0 : ℝ) 1, g' t ≤ (2 * ‖v‖) * φ t := fun t ht ↦
      (real_inner_le_norm v _).trans_eq (by
        rw [norm_fderiv_homeomorphSphere_comp_apply (hmd t (Ioo_subset_Icc_self ht)) (z₂ - z₁)]
        ring)
    have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hg_cont
      hg_der (hφ_int.const_mul (2 * ‖v‖)) hg_le
    have hg_sub : g 1 - g 0 = ‖v‖ ^ 2 := by
      dsimp [g, v]; rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hg_sub, intervalIntegral.integral_const_mul] at hftc
    exact le_of_mul_le_mul_left (by linarith : ‖v‖ * ‖v‖ ≤ ‖v‖ * (2 * ∫ t in (0 : ℝ)..1, φ t))
      (norm_pos_iff.mpr hv_ne)

/-- **Chordal segment-supremum estimate**: on any convex open set `U ⊆ ℂ` and for any holomorphic
map `f : ℂ → OnePoint ℂ` on `U`,
`sphericalChordalDist (f z₁) (f z₂) ≤
  2 * dist z₁ z₂ * sSup (meromorphicSphericalDeriv f '' segment ℝ z₁ z₂)`. -/
theorem sphericalChordalDist_le_two_mul_sSup_segment {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    sphericalChordalDist (f z₁) (f z₂) ≤
      2 * dist z₁ z₂ * sSup (meromorphicSphericalDeriv f '' segment ℝ z₁ z₂) := by
  let S : Set ℝ := meromorphicSphericalDeriv f '' segment ℝ z₁ z₂
  have hseg_sub : segment ℝ z₁ z₂ ⊆ U := hconv.segment_subset hz₁ hz₂
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • z₁ + t • z₂
  have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hS_bdd : BddAbove S := ((segment_eq_image ℝ z₁ z₂ ▸ isCompact_Icc.image hγ_cont)
    |>.image_of_continuousOn ((continuousOn_meromorphicSphericalDeriv hU hf).mono hseg_sub))
    |>.bddAbove
  have hγ_seg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ z₁ z₂ := fun t ht ↦
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hint : IntervalIntegrable (fun t ↦ meromorphicSphericalDeriv f (γ t) * ‖z₂ - z₁‖)
      volume 0 1 := (((continuousOn_meromorphicSphericalDeriv hU hf).comp hγ_cont.continuousOn
    fun t ht ↦ hseg_sub (hγ_seg t ht)).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hmono : (∫ t in (0 : ℝ)..1, meromorphicSphericalDeriv f (γ t) * ‖z₂ - z₁‖) ≤
      ∫ _ in (0 : ℝ)..1, sSup S * ‖z₂ - z₁‖ :=
    intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun t ht ↦
      mul_le_mul_of_nonneg_right (le_csSup hS_bdd (mem_image_of_mem _ (hγ_seg t ht)))
        (norm_nonneg _)
  exact (sphericalChordalDist_le_two_mul_intervalIntegral_meromorphicSphericalDeriv
      hU hconv hf hz₁ hz₂)
    |>.trans ((mul_le_mul_of_nonneg_left hmono zero_le_two).trans_eq (by
      rw [intervalIntegral.integral_const, sub_zero, one_smul, dist_comm, dist_eq_norm]; ring))

/-- **Chordal Lipschitz bound on convex open sets**: if `f : ℂ → OnePoint ℂ` is holomorphic on a
convex open set `U` and `meromorphicSphericalDeriv f z ≤ M` on `U`, then
`sphericalChordalDist (f z₁) (f z₂) ≤ 2 * M * dist z₁ z₂` for all `z₁, z₂ ∈ U`. -/
theorem sphericalChordalDist_le_two_mul_of_convex {f : ℂ → OnePoint ℂ} {U : Set ℂ} {M : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hM : ∀ z ∈ U, meromorphicSphericalDeriv f z ≤ M) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) : sphericalChordalDist (f z₁) (f z₂) ≤ 2 * M * dist z₁ z₂ := by
  have hsSup_le : sSup (meromorphicSphericalDeriv f '' segment ℝ z₁ z₂) ≤ M := by
    refine csSup_le ⟨_, mem_image_of_mem _ (left_mem_segment ℝ z₁ z₂)⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; exact hM z (hconv.segment_subset hz₁ hz₂ hz)
  exact (sphericalChordalDist_le_two_mul_sSup_segment hU hconv hf hz₁ hz₂).trans
    ((mul_le_mul_of_nonneg_left hsSup_le (mul_nonneg zero_le_two dist_nonneg)).trans_eq (by ring))

end ChordalDerivativeAndLipschitz

/-! ### Section 3: Locally uniform convergence of spherical derivatives under chordal limits -/

section SphericalDerivConvergence

private lemma abs_sphericalQuot_sub_le (a b u v : ℂ) :
    |‖a‖ / (1 + ‖u‖ ^ 2) - ‖b‖ / (1 + ‖v‖ ^ 2)| ≤ ‖a - b‖ + 2 * ‖b‖ * ‖u - v‖ := by
  have hu1 : (1 : ℝ) ≤ 1 + ‖u‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have h1 : |‖a‖ / (1 + ‖u‖ ^ 2) - ‖b‖ / (1 + ‖u‖ ^ 2)| ≤ ‖a - b‖ := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖u‖ ^ 2)]
    exact (div_le_self (abs_nonneg _) hu1).trans (abs_norm_sub_norm_le a b)
  have hsum_le : ‖u‖ + ‖v‖ ≤ 2 * ((1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2)) := by
    nlinarith [sq_nonneg (‖u‖ - 1), sq_nonneg (‖v‖ - 1), norm_nonneg u, norm_nonneg v,
      mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖)]
  have hinv_sub : |(1 + ‖u‖ ^ 2)⁻¹ - (1 + ‖v‖ ^ 2)⁻¹| ≤ 2 * ‖u - v‖ := by
    have hprod_pos : 0 < (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by positivity
    have hdiff : (1 + ‖u‖ ^ 2)⁻¹ - (1 + ‖v‖ ^ 2)⁻¹ =
        (‖v‖ + ‖u‖) * (‖v‖ - ‖u‖) / ((1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2)) := by
      have hu_ne : 1 + ‖u‖ ^ 2 ≠ 0 := by positivity
      have hv_ne : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
      field_simp [hu_ne, hv_ne]; ring
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + ‖u‖),
      abs_of_pos hprod_pos, mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hprod_pos).mpr (by linarith))
      (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v)
        zero_le_two)
  have h2 : |‖b‖ / (1 + ‖u‖ ^ 2) - ‖b‖ / (1 + ‖v‖ ^ 2)| ≤ 2 * ‖b‖ * ‖u - v‖ := by
    rw [show ‖b‖ / (1 + ‖u‖ ^ 2) - ‖b‖ / (1 + ‖v‖ ^ 2) =
      ‖b‖ * ((1 + ‖u‖ ^ 2)⁻¹ - (1 + ‖v‖ ^ 2)⁻¹) by ring, abs_mul, abs_of_nonneg (norm_nonneg b)]
    exact (mul_le_mul_of_nonneg_left hinv_sub (norm_nonneg b)).trans_eq (by ring)
  exact (show |‖a‖ / (1 + ‖u‖ ^ 2) - ‖b‖ / (1 + ‖v‖ ^ 2)| =
      |(‖a‖ / (1 + ‖u‖ ^ 2) - ‖b‖ / (1 + ‖u‖ ^ 2)) +
        (‖b‖ / (1 + ‖u‖ ^ 2) - ‖b‖ / (1 + ‖v‖ ^ 2))| by ring_nf) ▸
    (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma exists_nhds_meromorphicSphericalDeriv_lt_of_ne_infty {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hGz₀ : G z₀ ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ 𝓝[D] z₀, ∀ᶠ i in l, ∀ y ∈ t,
      dist (meromorphicSphericalDeriv G y) (meromorphicSphericalDeriv (F i) y) < ε := by
  have hG_at : ContinuousAt G z₀ := ((hG z₀ hz₀).mdifferentiableAt (hD.mem_nhds hz₀)).continuousAt
  obtain ⟨δ, hδ, hcb⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hD.eventually_mem hz₀).and (hG_at.eventually (isOpen_ne.mem_nhds hGz₀)))
  have hcb_D : closedBall z₀ δ ⊆ D := fun z hz ↦ (hcb hz).1
  have hcb_fin : ∀ z ∈ closedBall z₀ δ, G z ≠ ∞ := fun z hz ↦ (hcb hz).2
  have hball_D : ball z₀ δ ⊆ D := ball_subset_closedBall.trans hcb_D
  have hev_fin : ∀ᶠ i in l, ∀ z ∈ closedBall z₀ δ, F i z ≠ ∞ :=
    (hconv.mono hcb_D).eventually_ne_infty_of_isCompact (hG.continuousOn.mono hcb_D) hcb_fin
      Subset.rfl (isCompact_closedBall z₀ δ)
  let g : ℂ → ℂ := fun z ↦ OnePoint.affineChart (G z)
  let fi : ι → ℂ → ℂ := fun i z ↦ OnePoint.affineChart (F i z)
  have hg_diff : DifferentiableOn ℂ g (ball z₀ δ) :=
    differentiableOn_affineChart_comp isOpen_ball (hG.mono hball_D)
      fun z hz ↦ hcb_fin z (ball_subset_closedBall hz)
  have hconv_aff : TendstoLocallyUniformlyOn fi g l (ball z₀ δ) :=
    (hconv.mono hball_D).tendstoLocallyUniformlyOn_affineChart (hG.continuousOn.mono hball_D)
      fun z hz ↦ hcb_fin z (ball_subset_closedBall hz)
  have hconv_der : TendstoLocallyUniformlyOn (deriv ∘ fi) (deriv g) l (ball z₀ δ) :=
    hconv_aff.deriv ((hF.and hev_fin).mono fun _ ⟨hFi, hfin⟩ ↦
      differentiableOn_affineChart_comp isOpen_ball (hFi.mono hball_D)
        fun z hz ↦ hfin z (ball_subset_closedBall hz)) isOpen_ball
  let B : ℝ := ‖deriv g z₀‖ + 1
  have hB_pos : 0 < B := by positivity
  have ht_bd : {y : ℂ | ‖deriv g y‖ < B} ∈ 𝓝 z₀ :=
    ((hg_diff.deriv isOpen_ball).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ))).norm (gt_mem_nhds (by dsimp [B]; linarith))
  obtain ⟨t₁, ht₁, hev₁⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hconv_aff)
    (ε / (4 * B)) (by positivity) z₀ (mem_ball_self hδ)
  obtain ⟨t₂, ht₂, hev₂⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hconv_der)
    (ε / 2) (half_pos hε) z₀ (mem_ball_self hδ)
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp ht₁
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhdsWithin_iff.mp ht₂
  refine ⟨ball z₀ (min δ (min r₁ r₂)) ∩ {y : ℂ | ‖deriv g y‖ < B},
    nhdsWithin_le_nhds (inter_mem (ball_mem_nhds z₀ (lt_min hδ (lt_min hr₁ hr₂))) ht_bd), ?_⟩
  filter_upwards [hev_fin, hev₁, hev₂] with i hfin hi₁ hi₂ y hy
  have hy_δ : y ∈ ball z₀ δ := ball_subset_ball (min_le_left δ _) hy.1
  have hy_t₁ : y ∈ t₁ :=
    hsub₁ ⟨ball_subset_ball ((min_le_right δ _).trans (min_le_left r₁ r₂)) hy.1, hy_δ⟩
  have hy_t₂ : y ∈ t₂ :=
    hsub₂ ⟨ball_subset_ball ((min_le_right δ _).trans (min_le_right r₁ r₂)) hy.1, hy_δ⟩
  rw [meromorphicSphericalDeriv_of_ne_infty (hcb_fin y (ball_subset_closedBall hy_δ)),
    meromorphicSphericalDeriv_of_ne_infty (hfin y (ball_subset_closedBall hy_δ)),
    Real.dist_eq, abs_sub_comm]
  have hle := abs_sphericalQuot_sub_le (deriv (fi i) y) (deriv g y) (fi i y) (g y)
  have hd_der : ‖deriv (fi i) y - deriv g y‖ < ε / 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hi₂ y hy_t₂
  have hd_val : ‖fi i y - g y‖ < ε / (4 * B) := by
    simpa [dist_eq_norm, norm_sub_rev] using hi₁ y hy_t₁
  have hprod : 2 * ‖deriv g y‖ * ‖fi i y - g y‖ < ε / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2.le zero_le_two) (norm_nonneg _))
      |>.trans_lt ((mul_lt_mul_of_pos_left hd_val (by positivity)).trans_eq
        (by field_simp [hB_pos.ne']; ring))
  linarith

/-- **Locally uniform convergence of spherical derivatives under chordal convergence**: if `D ⊆ ℂ`
is open, `F i` is eventually holomorphic into `OnePoint ℂ` on `D`, and `F i` converges chordally to
`G` on `D`, then `meromorphicSphericalDeriv (F i)` converges locally uniformly on `D` to
`meromorphicSphericalDeriv G` (including across poles of `G` and where `G ≡ ∞`). -/
theorem TendstoChordallyOn.tendstoLocallyUniformlyOn_meromorphicSphericalDeriv {ι : Type*}
    {l : Filter ι} {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D) (hconv : TendstoChordallyOn F G l D) :
    TendstoLocallyUniformlyOn (fun i z ↦ meromorphicSphericalDeriv (F i) z)
      (meromorphicSphericalDeriv G) l D := by
  rcases eq_or_neBot l with rfl | _
  · exact fun _ _ _ _ ↦ ⟨D, self_mem_nhdsWithin, eventually_bot⟩
  have hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D := hconv.mdifferentiableOn hD hF
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ hz₀
  by_cases hGz₀ : G z₀ = ∞
  · obtain ⟨t, ht, hev⟩ := exists_nhds_meromorphicSphericalDeriv_lt_of_ne_infty hD
      (hF.mono fun _ hi ↦ mdifferentiableOn_recipSphere_comp_open hD hi)
      (tendstoChordallyOn_recipSphere_iff.mpr hconv)
      (mdifferentiableOn_recipSphere_comp_open hD hG) hz₀ (by simp [hGz₀]) hε
    exact ⟨t, ht, by simpa only [meromorphicSphericalDeriv_recipSphere_comp] using hev⟩
  · exact exists_nhds_meromorphicSphericalDeriv_lt_of_ne_infty hD hF hconv hG hz₀ hGz₀ hε

/-- Pointwise convergence of `Complex.meromorphicSphericalDeriv` under `Complex.TendstoChordallyOn`
on an open set `D`. -/
theorem TendstoChordallyOn.tendsto_meromorphicSphericalDeriv {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    Tendsto (fun i ↦ meromorphicSphericalDeriv (F i) z₀) l (𝓝 (meromorphicSphericalDeriv G z₀)) :=
  (hconv.tendstoLocallyUniformlyOn_meromorphicSphericalDeriv hD hF).tendsto_at hz₀

/-- Diagonal convergence `meromorphicSphericalDeriv (F i) (w i) → meromorphicSphericalDeriv G z₀`
along any convergent family of points `w i → z₀ ∈ D` under `Complex.TendstoChordallyOn`. -/
theorem TendstoChordallyOn.tendsto_meromorphicSphericalDeriv_comp {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → OnePoint ℂ} {G : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) D)
    (hconv : TendstoChordallyOn F G l D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) {w : ι → ℂ}
    (hw : Tendsto w l (𝓝 z₀)) :
    Tendsto (fun i ↦ meromorphicSphericalDeriv (F i) (w i)) l
      (𝓝 (meromorphicSphericalDeriv G z₀)) := by
  rcases eq_or_neBot l with rfl | _
  · exact tendsto_bot
  have hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D := hconv.mdifferentiableOn hD hF
  exact (hconv.tendstoLocallyUniformlyOn_meromorphicSphericalDeriv hD hF).tendsto_comp
    (continuousAt_meromorphicSphericalDeriv hD hG hz₀).continuousWithinAt hz₀
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hw (hw.eventually (hD.mem_nhds hz₀)))

end SphericalDerivConvergence

/-! ### Section 4: Marty's normality criterion and blow-up at non-normal points -/

section MartyCriterion

private lemma isNormalMeromorphicOn_ball_of_bounded_sphericalDeriv {ℱ : Set (ℂ → OnePoint ℂ)}
    {z₀ : ℂ} {r M : ℝ} (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball z₀ r))
    (hM : ∀ f ∈ ℱ, ∀ z ∈ ball z₀ r, meromorphicSphericalDeriv f z ≤ M) :
    IsNormalMeromorphicOn ℱ (ball z₀ r) := by
  classical
  refine isNormalMeromorphicOn_of_tendstoChordallyOn isOpen_ball hℱ fun f hf ↦ ?_
  let U : Set ℂ := ball z₀ r
  have : LocallyCompactSpace U := isOpen_ball.locallyCompactSpace
  let M' : ℝ := max M 0
  have hlip : ∀ n : ℕ, ∀ z₁ ∈ U, ∀ z₂ ∈ U,
      dist (OnePoint.homeomorphSphere (f n z₁) : EuclideanSpace ℝ (Fin 3))
        (OnePoint.homeomorphSphere (f n z₂) : EuclideanSpace ℝ (Fin 3)) ≤ 2 * M' * dist z₁ z₂ :=
    fun n z₁ hz₁ z₂ hz₂ ↦ by
      rw [← Subtype.dist_eq, ← sphericalChordalDist_apply]
      exact sphericalChordalDist_le_two_mul_of_convex isOpen_ball (convex_ball z₀ r) (hℱ _ (hf n))
        (fun z hz ↦ (hM _ (hf n) z hz).trans (le_max_left M 0)) hz₁ hz₂
  have heq_on : EquicontinuousOn
      (fun n z ↦ (OnePoint.homeomorphSphere (f n z) : EuclideanSpace ℝ (Fin 3))) U := fun w hw ↦ by
    have hcont : Continuous fun z : ℂ ↦ 2 * M' * dist w z :=
      continuous_const.mul (continuous_const.dist continuous_id)
    exact (Metric.equicontinuousAt_of_continuity_modulus (fun z ↦ 2 * M' * dist w z)
      (by simpa using hcont.tendsto w)
      (fun n z ↦ (OnePoint.homeomorphSphere (f n z) : EuclideanSpace ℝ (Fin 3)))
      (Eventually.mono (isOpen_ball.mem_nhds hw) fun z hz n ↦
        hlip n w hw z hz)).equicontinuousWithinAt U
  let Fsph : ℕ → C(U, EuclideanSpace ℝ (Fin 3)) := fun n ↦
    ⟨U.domRestrict (fun z ↦ (OnePoint.homeomorphSphere (f n z) : EuclideanSpace ℝ (Fin 3))),
      (heq_on.continuousOn n).domRestrict⟩
  have hcpt : IsCompact (closure (range Fsph)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      ((equicontinuous_restrict_iff
        (fun n z ↦ (OnePoint.homeomorphSphere (f n z) : EuclideanSpace ℝ (Fin 3)))).mpr
        heq_on) fun x ↦
      ⟨Metric.sphere 0 1, isCompact_sphere 0 1, fun n ↦ (OnePoint.homeomorphSphere
          (f n x)).property⟩
  obtain ⟨H₀, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := Fsph) fun n ↦ subset_closure ⟨n, rfl⟩
  let H : ℂ → EuclideanSpace ℝ (Fin 3) := fun z ↦ if hz : z ∈ U then H₀ ⟨z, hz⟩ else 0
  have hH_res : (H ∘ (Subtype.val : U → ℂ)) = fun x : U ↦ H₀ x := by funext x; simp [H, x.property]
  have hconv : TendstoLocallyUniformlyOn
      (fun k z ↦ (OnePoint.homeomorphSphere (f (φ k) z) : EuclideanSpace ℝ (Fin 3))) H atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hH_res]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hsphere : ∀ z ∈ U, H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z hz ↦
    isClosed_sphere.mem_of_tendsto (hconv.tendsto_at hz)
      (Eventually.of_forall fun k ↦ (OnePoint.homeomorphSphere (f (φ k) z)).property)
  let g : ℂ → OnePoint ℂ := fun z ↦
    if hz : z ∈ U then OnePoint.homeomorphSphere.symm ⟨H z, hsphere z hz⟩ else ∞
  refine ⟨φ, g, hφ, tendstoChordallyOn_iff.mpr (hconv.congr_right fun z hz ↦ ?_)⟩
  dsimp [g]; rw [dite_eq_left hz]; simp

/-- **Marty's Normality Criterion (family form)**: on an open set `D ⊆ ℂ`, a family `ℱ` of
holomorphic maps `ℂ → OnePoint ℂ` on `D` is normal on `D` if and only if for every compact subset
`K ⊆ D` there exists `M : ℝ` such that `meromorphicSphericalDeriv f z ≤ M` for all `f ∈ ℱ` and
`z ∈ K`. -/
theorem isNormalMeromorphicOn_iff_locallyBounded_sphericalDeriv {ℱ : Set (ℂ → OnePoint ℂ)}
    {D : Set ℂ} (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    IsNormalMeromorphicOn ℱ D ↔
      ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, meromorphicSphericalDeriv f z ≤ M := by
  refine ⟨fun hnorm K hKD hK ↦ ?_, fun hbd ↦ ?_⟩
  · by_contra hunb
    have hstep : ∀ n : ℕ, ∃ f ∈ ℱ, ∃ z ∈ K, (n : ℝ) < meromorphicSphericalDeriv f z := fun n ↦ by
      by_contra hle; push Not at hle; exact hunb ⟨n, hle⟩
    choose f_seq hf_mem z_seq hz_mem hgt using hstep
    obtain ⟨φ, g, hφ, -, hconv⟩ := isNormalMeromorphicOn_iff.mp hnorm f_seq hf_mem
    obtain ⟨z₀, hz₀K, τ, hτ, hz_lim⟩ := hK.tendsto_subseq fun k ↦ hz_mem (φ k)
    have hconv_τ := hconv.comp_tendsto_index hτ.tendsto_atTop
    have hlim_sph := hconv_τ.tendsto_meromorphicSphericalDeriv_comp hD
      (Eventually.of_forall fun j ↦ hℱ _ (hf_mem (φ (τ j)))) (hKD hz₀K) hz_lim
    have hatTop : Tendsto
        (fun j ↦ meromorphicSphericalDeriv (f_seq (φ (τ j))) (z_seq (φ (τ j)))) atTop atTop :=
      tendsto_atTop_mono (fun j ↦
        (Nat.cast_le.mpr ((hφ.comp hτ).id_le j)).trans (hgt (φ (τ j))).le)
        tendsto_natCast_atTop_atTop
    exact not_tendsto_nhds_of_tendsto_atTop hatTop (meromorphicSphericalDeriv g z₀) hlim_sph
  · rw [isNormalMeromorphicOn_iff_forall_isNormalMeromorphicAt hD]
    intro z₀ hz₀
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
    have hcb_D : closedBall z₀ (r₀ / 2) ⊆ D :=
      (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
    obtain ⟨M, hM⟩ := hbd (closedBall z₀ (r₀ / 2)) hcb_D (isCompact_closedBall z₀ (r₀ / 2))
    exact isNormalMeromorphicAt_iff.mpr ⟨r₀ / 2, half_pos hr₀, ball_subset_closedBall.trans hcb_D,
      isNormalMeromorphicOn_ball_of_bounded_sphericalDeriv
        (fun f hf ↦ (hℱ f hf).mono (ball_subset_closedBall.trans hcb_D))
        fun f hf z hz ↦ hM f hf z (ball_subset_closedBall hz)⟩

/-- **Marty's Normality Criterion (sequence form)**: on an open set `D ⊆ ℂ`, a sequence `F` of
holomorphic maps `ℂ → OnePoint ℂ` on `D` is normal on `D` if and only if for every compact subset
`K ⊆ D` there exists `M : ℝ` such that `meromorphicSphericalDeriv (F n) z ≤ M` for all `n : ℕ` and
`z ∈ K`. -/
theorem isNormalMeromorphicSeqOn_iff_locallyBounded_sphericalDeriv {F : ℕ → ℂ → OnePoint ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    IsNormalMeromorphicSeqOn F D ↔
      ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, meromorphicSphericalDeriv (F n) z ≤ M := by
  rw [isNormalMeromorphicSeqOn_iff_setOn hF,
    isNormalMeromorphicOn_iff_locallyBounded_sphericalDeriv hD
      (by rintro _ ⟨n, rfl⟩; exact hF n)]
  simp only [forall_mem_range]

/-- **Eventual-exhaustion entire Marty theorem**: if `G : ℕ → ℂ → OnePoint ℂ` is eventually
holomorphic and eventually spherical-derivative bounded on every open disc `ball 0 R` (`R > 0`),
then some strictly monotone subsequence `G ∘ τ` converges chordally locally uniformly on `ℂ` to a
global holomorphic map `g : ℂ → OnePoint ℂ`. -/
theorem exists_subseq_tendstoChordallyOn_univ_of_eventually_bounded_sphericalDeriv
    {G : ℕ → ℂ → OnePoint ℂ}
    (hG : ∀ R > 0, ∃ M : ℝ, ∀ᶠ k in atTop,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G k) (ball 0 R) ∧
        ∀ z ∈ ball 0 R, meromorphicSphericalDeriv (G k) z ≤ M) :
    ∃ τ : ℕ → ℕ, ∃ g : ℂ → OnePoint ℂ,
      StrictMono τ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
        TendstoChordallyOn (fun k ↦ G (τ k)) g atTop univ := by
  classical
  let U : ℕ → Set ℂ := fun m ↦ ball (0 : ℂ) (m + 1)
  let P (m : ℕ) (s : ℕ → ℕ) (g : ℂ → OnePoint ℂ) : Prop :=
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (U m) ∧ TendstoChordallyOn (fun k ↦ G (s k)) g atTop (U m)
  have hstep : ∀ m : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ η : ℕ → ℕ, StrictMono η ∧ ∃ g : ℂ → OnePoint ℂ, P m (σ ∘ η) g := fun m σ hσ ↦ by
    obtain ⟨M, hev⟩ := hG (m + 1) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ.tendsto_atTop.eventually hev)
    have hnorm : IsNormalMeromorphicSeqOn (fun k ↦ G (σ (k + N))) (U m) :=
      (isNormalMeromorphicSeqOn_iff_locallyBounded_sphericalDeriv isOpen_ball
        (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1)).mpr fun K hKU _ ↦
        ⟨M, fun k z hz ↦ (hN (k + N) (Nat.le_add_left N k)).2 z (hKU hz)⟩
    obtain ⟨φ, g, hφ, hg, hconv⟩ := hnorm.exists_subseq
    exact ⟨fun k ↦ φ k + N, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N, g, hg, hconv⟩
  let stepEta (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) : ℕ → ℕ := (hstep m σ hσ).choose
  let stepEta_mono (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      StrictMono (stepEta m σ hσ) := (hstep m σ hσ).choose_spec.1
  let stepSpec (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      P m (σ ∘ stepEta m σ hσ) (hstep m σ hσ).choose_spec.2.choose :=
    (hstep m σ hσ).choose_spec.2.choose_spec
  let S : ℕ → {s : ℕ → ℕ // StrictMono s} := Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦
    ⟨cur.val ∘ stepEta m cur.val cur.property, cur.property.comp
        (stepEta_mono m cur.val cur.property)⟩
  let g_fn : ℕ → ℂ → OnePoint ℂ := fun m ↦ (hstep m (S m).val (S m).property).choose_spec.2.choose
  have hS_sub : ∀ d m : ℕ, ∃ ψ : ℕ →
      ℕ, StrictMono ψ ∧ (S (m + 1 + d)).val = (S (m + 1)).val ∘ ψ := by
    intro d m; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ, hψ, heq⟩ := ih
      exact ⟨ψ ∘ stepEta (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property,
        hψ.comp (stepEta_mono (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property),
        congrArg (· ∘ stepEta (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property) heq⟩
  let τ : ℕ → ℕ := fun k ↦ (S (k + 1)).val k
  have hτ : StrictMono τ := strictMono_nat_of_lt_succ fun k ↦
    (S (k + 1)).property (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      ((stepEta_mono (k + 1) (S (k + 1)).val (S (k + 1)).property).id_le (k + 1)))
  have hdiag_mem : ∀ m k : ℕ, m ≤ k → ∃ p : ℕ, k ≤ p ∧ τ k = (S (m + 1)).val p := fun m k hmk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    obtain ⟨ψ, hψ, heq⟩ := hS_sub d m
    have heq' : (S (m + d + 1)).val = (S (m + 1)).val ∘ ψ := by
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using heq
    exact ⟨ψ (m + d), hψ.id_le _, congrFun heq' (m + d)⟩
  have hdiag_conv : ∀ m : ℕ, TendstoChordallyOn (fun k ↦ G (τ k)) (g_fn m) atTop (U m) := fun m ↦ by
    rw [tendstoChordallyOn_iff_forall_isCompact isOpen_ball]
    intro K hKU hK ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((stepSpec m (S m).val
          (S m).property).2.eventually_sphericalChordalDist_lt_of_isCompact hKU hK hε)
    refine eventually_atTop.mpr ⟨max m N, fun k hk z hz ↦ ?_⟩
    obtain ⟨p, hpk, hp⟩ := hdiag_mem m k ((le_max_left m N).trans hk)
    exact hp ▸ hN p (((le_max_right m N).trans hk).trans hpk) z hz
  let g : ℂ → OnePoint ℂ := fun z ↦ g_fn (Nat.ceil ‖z‖) z
  have hg_agree : ∀ m : ℕ, EqOn g (g_fn m) (U m) := fun m z hz ↦
    tendsto_nhds_unique
      ((hdiag_conv (Nat.ceil ‖z‖)).tendsto_at
        (mem_ball_zero_iff.mpr (lt_of_le_of_lt (Nat.le_ceil ‖z‖) (by linarith))))
      ((hdiag_conv m).tendsto_at hz)
  have huniv : (⋃ m, U m) = univ := eq_univ_iff_forall.mpr fun z ↦
    mem_iUnion.mpr ⟨Nat.ceil ‖z‖,
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (Nat.le_ceil ‖z‖) (by linarith))⟩
  refine ⟨τ, g, hτ, fun z ↦ ?_, huniv ▸ tendstoChordallyOn_iUnion (fun _ ↦ isOpen_ball)
    fun m ↦ (hdiag_conv m).congr_right (hg_agree m).symm⟩
  have hzm : z ∈ U (Nat.ceil ‖z‖) :=
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (Nat.le_ceil ‖z‖) (by linarith))
  exact (((stepSpec (Nat.ceil ‖z‖) (S _).val (S _).property).1 z hzm).mdifferentiableAt
    (isOpen_ball.mem_nhds hzm)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_ball.mem_nhds hzm) (hg_agree _))

/-- **Spherical-derivative blow-up at a non-normal point (family form)**: if a family `ℱ` of maps
holomorphic on an open set `D ⊆ ℂ` fails to be normal at `z₀ ∈ D`, then there exist maps `f k ∈ ℱ`
and points `w k ∈ D` converging to `z₀` such that `meromorphicSphericalDeriv (f k) (w k) → ∞`. -/
theorem exists_tendsto_meromorphicSphericalDeriv_atTop_of_not_isNormalMeromorphicAt
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {z₀ : ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D)
    (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hnot : ¬ IsNormalMeromorphicAt ℱ D z₀) :
    ∃ (f : ℕ → ℂ → OnePoint ℂ) (w : ℕ → ℂ),
      (∀ k, f k ∈ ℱ) ∧ (∀ k, w k ∈ D) ∧ Tendsto w atTop (𝓝 z₀) ∧
        Tendsto (fun k ↦ meromorphicSphericalDeriv (f k) (w k)) atTop atTop := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  have hstep : ∀ k : ℕ, ∃ fn ∈ ℱ, ∃ w ∈ ball z₀ (r₀ / ((k : ℝ) + 1)),
      (k : ℝ) + 1 < meromorphicSphericalDeriv fn w := fun k ↦ by
    let rk : ℝ := r₀ / ((k : ℝ) + 1)
    have hsub : ball z₀ rk ⊆ D :=
      (ball_subset_ball (div_le_self hr₀.le (by linarith))).trans hball₀
    have hunb : ¬ ∀ K ⊆ ball z₀ rk, IsCompact K →
        ∃ M : ℝ, ∀ fn ∈ ℱ, ∀ z ∈ K, meromorphicSphericalDeriv fn z ≤ M := fun hbd ↦
      hnot (isNormalMeromorphicAt_iff.mpr ⟨rk, div_pos hr₀ (by positivity), hsub,
        (isNormalMeromorphicOn_iff_locallyBounded_sphericalDeriv isOpen_ball
          fun fn hfn ↦ (hℱ fn hfn).mono hsub).mpr hbd⟩)
    push Not at hunb
    obtain ⟨K, hKU, _, hK_unb⟩ := hunb
    obtain ⟨fn, hfn, w, hwK, hgt⟩ := hK_unb ((k : ℝ) + 1)
    exact ⟨fn, hfn, w, hKU hwK, hgt⟩
  choose f hf w hw hgt using hstep
  have hw_lim : Tendsto w atTop (𝓝 z₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hr₀)
    refine ⟨N, fun k hk ↦ (mem_ball.mp (hw k)).trans ?_⟩
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    exact (by ring : r₀ / ((k : ℝ) + 1) = r₀ * (1 / ((k : ℝ) + 1))) ▸
      (mul_le_mul_of_nonneg_left h1 hr₀.le).trans_lt
        ((mul_lt_mul_of_pos_left hN hr₀).trans_eq (mul_div_cancel₀ ε hr₀.ne'))
  exact ⟨f, w, hf, fun k ↦ hball₀ (ball_subset_ball
      (div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])) (hw k)),
    hw_lim, tendsto_atTop_mono (fun k ↦ (hgt k).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩

/-- **Spherical-derivative blow-up at a non-normal point (sequence form)**: if a sequence `F` of
maps holomorphic on an open set `D ⊆ ℂ` fails to be normal at `z₀ ∈ D`, then there exist a strictly
monotone subsequence `φ` and points `w k ∈ D` converging to `z₀` such that
`meromorphicSphericalDeriv (F (φ k)) (w k) → ∞`. -/
theorem exists_tendsto_meromorphicSphericalDeriv_atTop_of_not_isNormalMeromorphicSeqAt
    {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D)
    (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) (hnot : ¬ IsNormalMeromorphicSeqAt F D z₀) :
    ∃ (φ : ℕ → ℕ) (w : ℕ → ℂ), StrictMono φ ∧ (∀ k, w k ∈ D) ∧ Tendsto w atTop (𝓝 z₀) ∧
      Tendsto (fun k ↦ meromorphicSphericalDeriv (F (φ k)) (w k)) atTop atTop := by
  obtain ⟨f, w, hf, hwD, hw_lim, hsph⟩ :=
    exists_tendsto_meromorphicSphericalDeriv_atTop_of_not_isNormalMeromorphicAt hD hz₀
      (by rintro _ ⟨n, rfl⟩; exact hF n)
      (fun h ↦ hnot ((isNormalMeromorphicSeqAt_iff_setAt hF).mpr h))
  choose idx hidx using hf
  have hne : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N, idx k ≠ m := fun m ↦ eventually_atTop.mp <| by
    filter_upwards [((continuousAt_meromorphicSphericalDeriv hD (hF m) hz₀).tendsto.comp hw_lim)
      |>.eventually (gt_mem_nhds (lt_add_one _)),
      hsph.eventually (eventually_ge_atTop (meromorphicSphericalDeriv (F m) z₀ + 1))]
      with k hlt hge hm
    rw [← hidx k, hm] at hge; exact not_le_of_gt hlt hge
  have hgt : ∀ M : ℕ, ∃ N : ℕ, ∀ k ≥ N, M < idx k := fun M ↦ by
    induction M with
    | zero => exact ⟨(hne 0).choose, fun k hk ↦ Nat.pos_of_ne_zero ((hne 0).choose_spec k hk)⟩
    | succ M ih =>
      obtain ⟨N₁, hN₁⟩ := ih; obtain ⟨N₂, hN₂⟩ := hne (M + 1)
      exact ⟨max N₁ N₂, fun k hk ↦ Nat.lt_of_le_of_ne
        (Nat.succ_le_of_lt (hN₁ k ((le_max_left _ _).trans hk)))
        (Ne.symm (hN₂ k ((le_max_right _ _).trans hk)))⟩
  let α : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) (hgt (idx prev)).choose
  have hα : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (α k)) (le_max_left _ _)
  have hφ : StrictMono (idx ∘ α) := strictMono_nat_of_lt_succ fun k ↦
    (hgt (idx (α k))).choose_spec (α (k + 1)) (le_max_right _ _)
  refine ⟨idx ∘ α, w ∘ α, hφ, fun k ↦ hwD (α k), hw_lim.comp hα.tendsto_atTop, ?_⟩
  simpa only [Function.comp_def, hidx] using hsph.comp hα.tendsto_atTop

end MartyCriterion

/-! ### Section 5: Sharpness of Marty's criterion on the unit disc -/

section Sharpness

/-- For `f_n(z) = n * z` coerced into `OnePoint ℂ`, the spherical derivative at `0` equals `n`. -/
theorem meromorphicSphericalDeriv_natCast_mul_zero (n : ℕ) :
    meromorphicSphericalDeriv (fun z : ℂ ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ)) 0 = n := by
  rw [meromorphicSphericalDeriv_coe_comp]
  have hd : deriv (fun z : ℂ ↦ (n : ℂ) * z) 0 = (n : ℂ) := by simp
  simp [hd]

/-- The spherical derivatives at `0` of `f_n(z) = n * z` diverge to `+∞` as `n → ∞`. -/
theorem tendsto_meromorphicSphericalDeriv_natCast_mul_zero_atTop :
    Tendsto (fun n : ℕ ↦ meromorphicSphericalDeriv (fun z : ℂ ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ)) 0)
      atTop atTop := by
  simp only [meromorphicSphericalDeriv_natCast_mul_zero]; exact tendsto_natCast_atTop_atTop

/-- **Sharpness of Marty's Criterion**: the holomorphic family `{z ↦ n * z : n ∈ ℕ}` fails to be
normal on the open unit disc `ball (0 : ℂ) 1`. -/
theorem not_isNormalMeromorphicOn_range_natCast_mul_unitDisc :
    ¬ IsNormalMeromorphicOn (Set.range fun (n : ℕ) (z : ℂ) ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ))
      (ball (0 : ℂ) 1) := fun hnorm ↦
  not_isNormalMeromorphicAt_range_natCast_mul
    (isNormalMeromorphicAt_iff.mpr ⟨1, one_pos, Subset.rfl, hnorm⟩)

/-- Sequential sharpness of Marty's criterion: the holomorphic sequence `f_n(z) = n * z` fails to be
sequentially normal on the open unit disc `ball (0 : ℂ) 1`. -/
theorem not_isNormalMeromorphicSeqOn_natCast_mul_unitDisc :
    ¬ IsNormalMeromorphicSeqOn (fun (n : ℕ) (z : ℂ) ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ))
      (ball (0 : ℂ) 1) := fun hnorm ↦
  not_isNormalMeromorphicSeqAt_natCast_mul
    (isNormalMeromorphicSeqAt_iff.mpr ⟨1, one_pos, Subset.rfl, hnorm⟩)

end Sharpness

end Complex
