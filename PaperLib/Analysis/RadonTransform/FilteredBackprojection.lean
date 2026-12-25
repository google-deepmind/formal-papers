module

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.RadonTransform.AbelBetaKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Planar Filtered Backprojection and Radon Inversion

Real principal-value Hilbert transform, planar Hilbert and filtered backprojection operators,
translation, slice regularity, and Deans–Helgason directional-derivative intertwining laws for the
real planar Radon transform, and Radon's 2D filtered backprojection inversion and injectivity
theorems on $C^2_c(\mathbb{R}^2, \mathbb{R})$ and $C^3_c(\mathbb{R}^2, \mathbb{R})$.

## Main declarations

- `MeasureTheory.realHilbertTransformPV`,
  `MeasureTheory.realHilbertTransformPV_eq_folded_integral`,
  `MeasureTheory.realHilbertTransformPV_translate`,
  `MeasureTheory.realHilbertTransformPV_even_neg`,
  `MeasureTheory.realHilbertTransformPV_odd_neg`,
  `MeasureTheory.realHilbertTransformPV_comp_neg`,
  `MeasureTheory.tendsto_realHilbertTransformPV_trunc`,
  `MeasureTheory.realHilbertTransformPV_eq_limUnder_trunc`.
- `MeasureTheory.planarHilbertBackprojection`, `MeasureTheory.planarFilteredBackprojection`,
  `MeasureTheory.planarFilteredBackprojection_eq_dualRadon`.
- `MeasureTheory.realRadonTransform_translate`, `MeasureTheory.hasDerivAt_realRadonTransform`,
  `MeasureTheory.deriv_realRadonTransform`, `MeasureTheory.realRadonTransform_inner_gradient`,
  `MeasureTheory.hasCompactSupport_realRadonTransform`,
  `MeasureTheory.contDiff_realRadonTransform`.
- `MeasureTheory.planarFilteredBackprojection_realRadonTransform`,
  `MeasureTheory.eq_of_realRadonTransform_eq`,
  `MeasureTheory.planarFilteredBackprojection_realRadonTransform_eq_half_circle`,
  `MeasureTheory.realRadonTransform_filtered_backprojection`,
  `MeasureTheory.realRadonTransform_filtered_backprojection_lim`,
  `MeasureTheory.exists_contDiff_hasCompactSupport_filteredBackprojection_pos`.

## References

* Alexandra Koulouri, Mike Brookes, Ville Rimpilainen, *Vector tomography for reconstructing
  electric fields with non-zero divergence in bounded domains*, arXiv:2407.17918 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter InnerProductSpace Real Set Topology
open scoped ENNReal NNReal

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

local instance instIsFiniteMeasureToSphereTwo :
    IsFiniteMeasure (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by rw [toSphere_volume_two_univ]; exact ENNReal.ofReal_lt_top⟩

section RealHilbertTransformPV

private lemma ofReal_supp {u : ℝ → ℝ} (hsu : HasCompactSupport u) :
    HasCompactSupport fun t ↦ (u t : ℂ) := hsu.comp_left Complex.ofReal_zero

private lemma ofReal_c1 {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 fun t ↦ (u t : ℂ) := Complex.ofRealCLM.contDiff.comp hu

/-- Real principal-value Hilbert transform of $u : \mathbb{R} \to \mathbb{R}$ at
$s \in \mathbb{R}$, defined as the real part of `Complex.hilbertTransformPV` on the
complexification of $u$. -/
noncomputable def realHilbertTransformPV (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Complex.hilbertTransformPV (fun t ↦ (u t : ℂ)) s).re

lemma realHilbertTransformPV_def (u : ℝ → ℝ) :
    realHilbertTransformPV u = fun s ↦ (Complex.hilbertTransformPV (fun t ↦ (u t : ℂ)) s).re := by
  rfl

@[simp, grind =]
theorem realHilbertTransformPV_apply (u : ℝ → ℝ) (s : ℝ) :
    realHilbertTransformPV u s = (Complex.hilbertTransformPV (fun t ↦ (u t : ℂ)) s).re := by rfl

/-- Folded integral formula for `MeasureTheory.realHilbertTransformPV` on $C^1_c(\mathbb{R})$. -/
theorem realHilbertTransformPV_eq_folded_integral {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) : realHilbertTransformPV u s =
      Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (u (s - t) - u (s + t)) / t := by
  rw [realHilbertTransformPV_apply,
    Complex.hilbertTransformPV_eq_folded_integral (ofReal_supp hsu) (ofReal_c1 hu) s,
    show (∫ t in Set.Ioi (0 : ℝ), ((u (s - t) : ℂ) - (u (s + t) : ℂ)) / (t : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), (u (s - t) - u (s + t)) / t : ℝ) : ℂ) by
      rw [show (fun t : ℝ ↦ ((u (s - t) : ℂ) - (u (s + t) : ℂ)) / (t : ℂ)) =
        fun t ↦ (((u (s - t) - u (s + t)) / t : ℝ) : ℂ) by ext; push_cast; rfl]
      exact integral_ofReal (𝕜 := ℂ), ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- The real principal-value Hilbert transform of $0$ vanishes identically. -/
@[simp, grind =]
theorem realHilbertTransformPV_zero : realHilbertTransformPV 0 = 0 := by
  ext s; rw [realHilbertTransformPV_apply, show (fun t : ℝ ↦ (((0 : ℝ → ℝ) t : ℝ) : ℂ)) = 0 by
    ext; simp, Complex.hilbertTransformPV_zero, Complex.zero_re, Pi.zero_apply]

/-- Additivity of `MeasureTheory.realHilbertTransformPV` on $C^1_c(\mathbb{R})$. -/
theorem realHilbertTransformPV_add {u v : ℝ → ℝ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (hsv : HasCompactSupport v) (hv : ContDiff ℝ 1 v) (s : ℝ) :
    realHilbertTransformPV (fun x ↦ u x + v x) s =
      realHilbertTransformPV u s + realHilbertTransformPV v s := by
  simp only [realHilbertTransformPV_apply, Complex.ofReal_add]
  rw [Complex.hilbertTransformPV_add (ofReal_supp hsu) (ofReal_c1 hu) (ofReal_supp hsv)
    (ofReal_c1 hv) s, Complex.add_re]

/-- Negation compatibility of `MeasureTheory.realHilbertTransformPV` on $C^1_c(\mathbb{R})$. -/
theorem realHilbertTransformPV_neg {u : ℝ → ℝ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (s : ℝ) : realHilbertTransformPV (fun x ↦ -u x) s = -realHilbertTransformPV u s := by
  simp only [realHilbertTransformPV_apply, Complex.ofReal_neg]
  rw [Complex.hilbertTransformPV_neg (ofReal_supp hsu) (ofReal_c1 hu) s, Complex.neg_re]

/-- Subtraction compatibility of `MeasureTheory.realHilbertTransformPV` on $C^1_c(\mathbb{R})$. -/
theorem realHilbertTransformPV_sub {u v : ℝ → ℝ} (hsu : HasCompactSupport u) (hu : ContDiff ℝ 1 u)
    (hsv : HasCompactSupport v) (hv : ContDiff ℝ 1 v) (s : ℝ) :
    realHilbertTransformPV (fun x ↦ u x - v x) s =
      realHilbertTransformPV u s - realHilbertTransformPV v s := by
  simp only [realHilbertTransformPV_apply, Complex.ofReal_sub]
  rw [Complex.hilbertTransformPV_sub (ofReal_supp hsu) (ofReal_c1 hu) (ofReal_supp hsv)
    (ofReal_c1 hv) s, Complex.sub_re]

/-- Real scalar homogeneity of `MeasureTheory.realHilbertTransformPV` on $C^1_c(\mathbb{R})$. -/
theorem realHilbertTransformPV_const_mul {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (c s : ℝ) :
    realHilbertTransformPV (fun x ↦ c * u x) s = c * realHilbertTransformPV u s := by
  simp only [realHilbertTransformPV_apply, Complex.ofReal_mul]
  rw [Complex.hilbertTransformPV_const_mul (ofReal_supp hsu) (ofReal_c1 hu) (c : ℂ) s,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Unconditional translation equivariance of `MeasureTheory.realHilbertTransformPV`. -/
theorem realHilbertTransformPV_translate (u : ℝ → ℝ) (a s : ℝ) :
    realHilbertTransformPV (fun x ↦ u (x + a)) s = realHilbertTransformPV u (s + a) := by
  simp only [realHilbertTransformPV_apply]
  rw [Complex.hilbertTransformPV_translate (fun t ↦ (u t : ℂ)) a s]

/-- The real principal-value Hilbert transform of an even $C^1_c(\mathbb{R})$ function is odd. -/
theorem realHilbertTransformPV_even_neg {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (heven : Function.Even u) (s : ℝ) :
    realHilbertTransformPV u (-s) = -realHilbertTransformPV u s := by
  simp only [realHilbertTransformPV_apply]
  rw [Complex.hilbertTransformPV_even_neg (ofReal_supp hsu) (ofReal_c1 hu)
    (fun t ↦ congrArg Complex.ofReal (heven t)) s, Complex.neg_re]

/-- The real principal-value Hilbert transform of an odd $C^1_c(\mathbb{R})$ function is even. -/
theorem realHilbertTransformPV_odd_neg {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (hodd : Function.Odd u) (s : ℝ) :
    realHilbertTransformPV u (-s) = realHilbertTransformPV u s := by
  rw [realHilbertTransformPV_eq_folded_integral hsu hu (-s),
    realHilbertTransformPV_eq_folded_integral hsu hu s]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show -s - t = -(s + t) by ring, show -s + t = -(s - t) by ring, hodd (s + t), hodd (s - t)]
  ring

/-- Antisymmetric reflection equivariance of `MeasureTheory.realHilbertTransformPV` on
$C^1_c(\mathbb{R})$: $H_{\mathbb{R}}(t \mapsto -u(-t))(-s) = H_{\mathbb{R}} u(s)$. -/
theorem realHilbertTransformPV_comp_neg {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    realHilbertTransformPV (fun t ↦ -u (-t)) (-s) = realHilbertTransformPV u s := by
  have hsu' : HasCompactSupport fun t ↦ -u (-t) :=
    (hsu.comp_homeomorph (Homeomorph.neg ℝ)).comp_left neg_zero
  have hu' : ContDiff ℝ 1 fun t ↦ -u (-t) := (hu.comp contDiff_neg).neg
  rw [realHilbertTransformPV_eq_folded_integral hsu' hu' (-s),
    realHilbertTransformPV_eq_folded_integral hsu hu s]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show -((-s) - t) = s + t by ring, show -((-s) + t) = s - t by ring]
  ring

/-- Truncated Cauchy principal-value convergence for `MeasureTheory.realHilbertTransformPV` on
$C^1_c(\mathbb{R})$. -/
theorem tendsto_realHilbertTransformPV_trunc {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ Real.pi⁻¹ * ∫ ρ in {ρ : ℝ | δ ≤ |s - ρ|}, u ρ / (s - ρ))
      (𝓝[>] 0) (𝓝 (realHilbertTransformPV u s)) := by
  have htend := (Complex.continuous_re.tendsto _).comp
    (Complex.tendsto_hilbertTransformPV_trunc (ofReal_supp hsu) (ofReal_c1 hu) s)
  rw [← Complex.hilbertTransformPV_eq_folded_integral (ofReal_supp hsu) (ofReal_c1 hu) s,
    ← realHilbertTransformPV_apply] at htend
  refine htend.congr' (Eventually.of_forall fun δ ↦ ?_)
  simp only [Function.comp_apply,
    show (Real.pi : ℂ)⁻¹ = ((Real.pi⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_div, integral_complex_ofReal, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- Principal-value limit formula for `MeasureTheory.realHilbertTransformPV` on
$C^1_c(\mathbb{R})$. -/
theorem realHilbertTransformPV_eq_limUnder_trunc {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    realHilbertTransformPV u s =
      Filter.limUnder (𝓝[>] (0 : ℝ)) fun δ ↦
        Real.pi⁻¹ * ∫ ρ in {ρ : ℝ | δ ≤ |s - ρ|}, u ρ / (s - ρ) :=
  (tendsto_realHilbertTransformPV_trunc hsu hu s).limUnder_eq.symm

end RealHilbertTransformPV

section BackprojectionOperators

/-- Planar Hilbert backprojection $(B_H h)(x) = (4\pi)^{-1} R^*(H_{\mathbb{R}} h)(x)$. -/
noncomputable def planarHilbertBackprojection
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * Real.pi)⁻¹ * realDualRadonTransform (fun ω s ↦ realHilbertTransformPV (h ω) s) x

lemma planarHilbertBackprojection_def
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ) :
    planarHilbertBackprojection h = fun x ↦
      (4 * Real.pi)⁻¹ * realDualRadonTransform (fun ω s ↦ realHilbertTransformPV (h ω) s) x := by
  rfl

@[simp, grind =]
theorem planarHilbertBackprojection_apply
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarHilbertBackprojection h x =
      (4 * Real.pi)⁻¹ * realDualRadonTransform (fun ω s ↦ realHilbertTransformPV (h ω) s) x := by
  rfl

/-- `MeasureTheory.planarHilbertBackprojection` maps $0$ to $0$. -/
@[simp, grind =]
theorem planarHilbertBackprojection_zero : planarHilbertBackprojection 0 = 0 := by
  ext x; rw [planarHilbertBackprojection_apply,
    show (fun ω : Sphere2 ↦ fun s ↦ realHilbertTransformPV ((0 : Sphere2 → ℝ → ℝ) ω) s) = 0 from
      funext₂ fun _ s ↦ congrFun realHilbertTransformPV_zero s,
    realDualRadonTransform_zero, mul_zero, Pi.zero_apply]

/-- Scalar homogeneity of `MeasureTheory.planarHilbertBackprojection` on $C^1_c$ slices. -/
theorem planarHilbertBackprojection_const_smul (c : ℝ)
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ} (hh : ∀ ω, ContDiff ℝ 1 (h ω))
    (hsupp : ∀ ω, HasCompactSupport (h ω)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarHilbertBackprojection (c • h) x = c * planarHilbertBackprojection h x := by
  rw [planarHilbertBackprojection_apply, planarHilbertBackprojection_apply,
    show (fun ω s ↦ realHilbertTransformPV ((c • h) ω) s) =
      c • fun ω s ↦ realHilbertTransformPV (h ω) s from
      funext₂ fun ω s ↦ realHilbertTransformPV_const_mul (hsupp ω) (hh ω) c s,
    realDualRadonTransform_smul]; ring

/-- Negation compatibility of `MeasureTheory.planarHilbertBackprojection` on $C^1_c$ slices. -/
theorem planarHilbertBackprojection_neg
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hh : ∀ ω, ContDiff ℝ 1 (h ω)) (hsupp : ∀ ω, HasCompactSupport (h ω))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarHilbertBackprojection (-h) x = -planarHilbertBackprojection h x := by
  simpa using planarHilbertBackprojection_const_smul (-1) hh hsupp x

/-- Planar filtered backprojection $(B_{\mathrm{FBP}} g)(x) = B_H(\partial_s g)(x)$. -/
noncomputable def planarFilteredBackprojection
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarHilbertBackprojection (fun ω ↦ deriv (g ω)) x

lemma planarFilteredBackprojection_def
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ) :
    planarFilteredBackprojection g = planarHilbertBackprojection (fun ω ↦ deriv (g ω)) := by rfl

@[simp, grind =]
theorem planarFilteredBackprojection_apply
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarFilteredBackprojection g x =
      planarHilbertBackprojection (fun ω ↦ deriv (g ω)) x := by rfl

/-- Representation of `planarFilteredBackprojection` via `realDualRadonTransform`. -/
theorem planarFilteredBackprojection_eq_dualRadon
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarFilteredBackprojection g x = (4 * Real.pi)⁻¹ *
      realDualRadonTransform (fun ω s ↦ realHilbertTransformPV (deriv (g ω)) s) x := by rfl

/-- `MeasureTheory.planarFilteredBackprojection` maps $0$ to $0$. -/
@[simp, grind =]
theorem planarFilteredBackprojection_zero : planarFilteredBackprojection 0 = 0 := by
  ext x; rw [planarFilteredBackprojection_apply,
    show (fun ω : Sphere2 ↦ deriv ((0 : Sphere2 → ℝ → ℝ) ω)) = 0 from
      funext₂ fun _ s ↦ deriv_const s (0 : ℝ), planarHilbertBackprojection_zero]

/-- Scalar homogeneity of `MeasureTheory.planarFilteredBackprojection` on $C^2_c$ slices. -/
theorem planarFilteredBackprojection_smul (c : ℝ)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ} (hg : ∀ ω, ContDiff ℝ 2 (g ω))
    (hsupp : ∀ ω, HasCompactSupport (g ω)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarFilteredBackprojection (c • g) x = c * planarFilteredBackprojection g x := by
  rw [planarFilteredBackprojection_apply, planarFilteredBackprojection_apply,
    show (fun ω ↦ deriv ((c • g) ω)) = c • fun ω ↦ deriv (g ω) from
      funext₂ fun ω s ↦ deriv_const_mul c ((hg ω).differentiable (by norm_num) s)]
  exact planarHilbertBackprojection_const_smul c
    (fun ω ↦ (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (g ω) from hg ω)).2.2)
    (fun ω ↦ (hsupp ω).deriv) x

/-- Negation compatibility of `MeasureTheory.planarFilteredBackprojection` on $C^2_c$ slices. -/
theorem planarFilteredBackprojection_neg
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ} (hg : ∀ ω, ContDiff ℝ 2 (g ω))
    (hsupp : ∀ ω, HasCompactSupport (g ω)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarFilteredBackprojection (-g) x = -planarFilteredBackprojection g x := by
  simpa using planarFilteredBackprojection_smul (-1) hg hsupp x

end BackprojectionOperators

section DirectionalDerivative

private lemma norm_coe_sphere (ω : Sphere2) : ‖ω.val‖ = 1 := norm_eq_of_mem_sphere ω

private lemma eq_inner_smul_add_inner_perpUnit2 (v : Plane2) (ω : Sphere2) :
    v = ⟪v, ω.val⟫_ℝ • ω.val + ⟪v, perpUnit2 ω.val⟫_ℝ • perpUnit2 ω.val := by
  have hsq : ω.val.ofLp 0 ^ 2 + ω.val.ofLp 1 ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) (norm_coe_sphere ω)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Fin.isValue, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  · linear_combination -v.ofLp 0 * hsq
  · linear_combination -v.ofLp 1 * hsq

private lemma abs_le_norm_smul_add_smul_perpUnit2 (ω : Sphere2) (s t : ℝ) :
    |s| ≤ ‖s • ω.val + t • perpUnit2 ω.val‖ ∧ |t| ≤ ‖s • ω.val + t • perpUnit2 ω.val‖ := by
  have hsq : ‖s • ω.val + t • perpUnit2 ω.val‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_perpUnit2, norm_coe_sphere ω,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
      inner_smul_right, inner_perpUnit2_right, mul_zero, mul_zero, mul_zero, add_zero]
  exact ⟨by rw [← Real.sqrt_sq_eq_abs s, ← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t]),
         by rw [← Real.sqrt_sq_eq_abs t, ← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s])⟩

private lemma exists_pos_tsupport_subset_ball {α : Type*} [Zero α] {f : Plane2 → α}
    (hsupp : HasCompactSupport f) : ∃ R₀ > (0 : ℝ), tsupport f ⊆ Metric.ball 0 R₀ := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Plane2)
  exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left R 1))⟩

private lemma apply_eq_zero_of_norm_ge {f : Plane2 → ℝ} {R₀ : ℝ}
    (hball : tsupport f ⊆ Metric.ball 0 R₀) (y : Plane2) (hy : R₀ ≤ ‖y‖) : f y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ (mem_ball_zero_iff.mp (hball hm)).not_ge hy

private lemma inner_gradient_eq_zero_of_norm_ge {f : Plane2 → ℝ} {R₀ : ℝ}
    (hball : tsupport f ⊆ Metric.ball 0 R₀) (u y : Plane2) (hy : R₀ ≤ ‖y‖) :
    (⟪u, gradient f y⟫_ℝ : ℝ) = 0 := by
  rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ (mem_ball_zero_iff.mp (hball hm)).not_ge hy,
    inner_zero_right]

private lemma integral_line_eq_intervalIntegral (f : Plane2 → ℝ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hf_zero : ∀ y, R₀ ≤ ‖y‖ → f y = 0) (ω : Sphere2) (s : ℝ) :
    (∫ t : ℝ, f (s • ω.val + t • perpUnit2 ω.val)) =
      ∫ t in (-R₀)..R₀, f (s • ω.val + t • perpUnit2 ω.val) :=
  integral_eq_intervalIntegral_of_supp hR₀ fun t ht ↦
    hf_zero _ (ht.trans (abs_le_norm_smul_add_smul_perpUnit2 ω s t).2)

/-- Spatial shift equivariance $R(f(\,\cdot\, + x_0))(\omega, s) = R f(\omega, s + \langle x_0,
\omega \rangle)$. -/
theorem realRadonTransform_translate (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (fun x ↦ f (x + x₀)) ω s = realRadonTransform f ω (s + ⟪x₀, ω.val⟫_ℝ) := by
  rw [realRadonTransform_apply, realRadonTransform_apply]
  have hshift : ∀ t : ℝ, s • ω.val + t • perpUnit2 ω.val + x₀ =
      (s + ⟪x₀, ω.val⟫_ℝ) • ω.val + (t + ⟪x₀, perpUnit2 ω.val⟫_ℝ) • perpUnit2 ω.val := fun t ↦ by
    conv_lhs => rw [eq_inner_smul_add_inner_perpUnit2 x₀ ω]
    simp only [add_smul]
    abel
  simp_rw [hshift]
  exact MeasureTheory.integral_add_right_eq_self
    (fun t : ℝ ↦ f ((s + ⟪x₀, ω.val⟫_ℝ) • ω.val + t • perpUnit2 ω.val)) ⟪x₀, perpUnit2 ω.val⟫_ℝ

private noncomputable def frameCLM (u v : Plane2) : ℝ × ℝ →L[ℝ] Plane2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

private lemma fderiv_comp_frameCLM_fst {f : Plane2 → ℝ} (hf : ContDiff ℝ 1 f)
    (u v : Plane2) (s t : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ f (q.1 • u + q.2 • v)) (s, t) (1, 0) =
      ⟪u, gradient f (s • u + t • v)⟫_ℝ := by
  have hd := ((hf.differentiable one_ne_zero _).hasGradientAt.hasFDerivAt).comp (s, t)
    (frameCLM u v).hasFDerivAt
  rw [(show HasFDerivAt (fun q : ℝ × ℝ ↦ f (q.1 • u + q.2 • v)) _ (s, t) from hd).fderiv]
  simp [frameCLM]

/-- Differentiation of `realRadonTransform` in the radial offset $s$ on $C^1_c(\mathbb{R}^2)$. -/
theorem hasDerivAt_realRadonTransform {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    HasDerivAt (realRadonTransform f ω)
      (realRadonTransform (fun x ↦ ⟪ω.val, gradient f x⟫_ℝ) ω s) s := by
  obtain ⟨R₀, hR₀, hball⟩ := exists_pos_tsupport_subset_ball hsupp
  have hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ f (q.1 • ω.val + q.2 • perpUnit2 ω.val)) :=
    hf.comp (frameCLM ω.val (perpUnit2 ω.val)).contDiff
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG.contDiffOn
    (x₀ := s) (a := -R₀) (b := R₀) (subset_univ _)).2
  rw [show realRadonTransform f ω =
        fun s' ↦ ∫ t in (-R₀)..R₀, f (s' • ω.val + t • perpUnit2 ω.val) from
      funext fun s' ↦ (realRadonTransform_apply f ω s').trans
        (integral_line_eq_intervalIntegral f hR₀.le (apply_eq_zero_of_norm_ge hball) ω s'),
    realRadonTransform_apply,
    integral_line_eq_intervalIntegral _ hR₀.le (inner_gradient_eq_zero_of_norm_ge hball ω.val) ω s]
  exact hd.congr_deriv (intervalIntegral.integral_congr fun t _ ↦
    fderiv_comp_frameCLM_fst hf ω.val (perpUnit2 ω.val) s t)

/-- Radial offset derivative $\partial_s (R f)(\omega, s) = R(\langle \omega, \nabla f \rangle)
(\omega, s)$ on $C^1_c(\mathbb{R}^2)$. -/
theorem deriv_realRadonTransform {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    deriv (realRadonTransform f ω) s = realRadonTransform (fun x ↦ ⟪ω.val, gradient f x⟫_ℝ) ω s :=
  (hasDerivAt_realRadonTransform hf hsupp ω s).deriv

/-- Deans–Helgason directional-derivative Radon formula on $C^1_c(\mathbb{R}^2)$. -/
theorem realRadonTransform_inner_gradient {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (v : EuclideanSpace ℝ (Fin 2))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (fun x ↦ ⟪v, gradient f x⟫_ℝ) ω s =
      ⟪v, ω.val⟫_ℝ * deriv (realRadonTransform f ω) s := by
  obtain ⟨R₀, hR₀, hball⟩ := exists_pos_tsupport_subset_ball hsupp
  rw [deriv_realRadonTransform hf hsupp ω s, realRadonTransform_apply, realRadonTransform_apply,
    integral_line_eq_intervalIntegral _ hR₀.le (inner_gradient_eq_zero_of_norm_ge hball v) ω s,
    integral_line_eq_intervalIntegral _ hR₀.le (inner_gradient_eq_zero_of_norm_ge hball ω.val) ω s]
  have hdecomp : ∀ t : ℝ, ⟪v, gradient f (s • ω.val + t • perpUnit2 ω.val)⟫_ℝ =
      ⟪v, ω.val⟫_ℝ * ⟪ω.val, gradient f (s • ω.val + t • perpUnit2 ω.val)⟫_ℝ +
        ⟪v, perpUnit2 ω.val⟫_ℝ * ⟪perpUnit2 ω.val, gradient f (s • ω.val +
            t • perpUnit2 ω.val)⟫_ℝ :=
    fun t ↦ by
      conv_lhs => rw [eq_inner_smul_add_inner_perpUnit2 v ω]
      rw [inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real]
  simp_rw [hdecomp]
  have hcg := hf.continuous_gradient one_ne_zero
  have hcu : ∀ u : Plane2,
      Continuous fun t : ℝ ↦ ⟪u, gradient f (s • ω.val + t • perpUnit2 ω.val)⟫_ℝ :=
    fun _ ↦ by fun_prop
  rw [intervalIntegral.integral_add (((hcu ω.val).intervalIntegrable _ _).const_mul _)
      (((hcu (perpUnit2 ω.val)).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R₀) (b := R₀)
    (f := fun t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val))
    (f' := fun t : ℝ ↦ ⟪perpUnit2 ω.val, gradient f (s • ω.val + t • perpUnit2 ω.val)⟫_ℝ)
    (fun t _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ s • ω.val + t • perpUnit2 ω.val) (perpUnit2 ω.val) t := by
        simpa using ((hasDerivAt_id t).smul_const (perpUnit2 ω.val)).const_add (s • ω.val)
      have hc := HasFDerivAt.comp_hasDerivAt t
        (hf.differentiable one_ne_zero _).hasGradientAt.hasFDerivAt hlin
      exact HasDerivAt.congr_deriv
        (show HasDerivAt (fun t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val)) _ t from hc)
        (by rw [toDual_apply_apply, real_inner_comm]))
    ((hcu (perpUnit2 ω.val)).intervalIntegrable (-R₀) R₀)
  have hR_pos : R₀ ≤ ‖s • ω.val + R₀ • perpUnit2 ω.val‖ := by
    simpa [abs_of_pos hR₀] using (abs_le_norm_smul_add_smul_perpUnit2 ω s R₀).2
  have hR_neg : R₀ ≤ ‖s • ω.val + (-R₀) • perpUnit2 ω.val‖ := by
    simpa [abs_of_pos hR₀] using (abs_le_norm_smul_add_smul_perpUnit2 ω s (-R₀)).2
  rw [hftc, apply_eq_zero_of_norm_ge hball _ hR_pos, apply_eq_zero_of_norm_ge hball _ hR_neg,
    sub_self, mul_zero, add_zero]

/-- If $f \colon \mathbb{R}^2 \to \mathbb{R}$ has compact support, then for every direction
$\omega \in \mathbb{S}^1$, the slice $s \mapsto R f(\omega, s)$ also has compact support. -/
theorem hasCompactSupport_realRadonTransform {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : HasCompactSupport f) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasCompactSupport (realRadonTransform f ω) := by
  obtain ⟨R₀, _, hball⟩ := exists_pos_tsupport_subset_ball hsupp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R₀) (b := R₀))
    fun s hs ↦ abs_le.mp <| by
      by_contra hgt; push Not at hgt
      refine Function.mem_support.mp hs ?_
      rw [realRadonTransform_apply,
        show (fun t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val)) = 0 from
          funext fun t ↦ apply_eq_zero_of_norm_ge hball _
            (hgt.le.trans (abs_le_norm_smul_add_smul_perpUnit2 ω s t).1),
        Pi.zero_def, integral_zero]

/-- If $f \colon \mathbb{R}^2 \to \mathbb{R}$ has compact support and is $C^n$, then for every
direction $\omega \in \mathbb{S}^1$, the Radon slice $s \mapsto R f(\omega, s)$ is $C^n$. -/
theorem contDiff_realRadonTransform {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : HasCompactSupport f) {n : ℕ∞} (hf : ContDiff ℝ n f)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContDiff ℝ n (realRadonTransform f ω) := by
  obtain ⟨R₀, hR₀, hball⟩ := exists_pos_tsupport_subset_ball hsupp
  have h_eq : realRadonTransform f ω =
      fun s : ℝ ↦ ∫ t in Set.Ioc (-R₀) R₀, f (s • ω.val + t • perpUnit2 ω.val) := by
    ext s
    rw [realRadonTransform_apply,
      integral_line_eq_intervalIntegral f hR₀.le (apply_eq_zero_of_norm_ge hball) ω s,
      intervalIntegral.integral_of_le (by linarith)]
  rw [h_eq]
  have h_param : ContDiff ℝ n
      (Function.uncurry fun s t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val)) :=
    hf.comp ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const))
  exact h_param.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self measure_Ioc_lt_top.ne

end DirectionalDerivative

section FilteredBackprojectionInversion

private lemma integrable_toSphere_of_continuous {f : Sphere2 → ℝ} (hf : Continuous f) :
    Integrable f (Measure.toSphere volume) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private noncomputable def mapSphere (O : Plane2 ≃ₗᵢ[ℝ] Plane2) (ω : Sphere2) : Sphere2 :=
  ⟨O ω.val, by rw [mem_sphere_zero_iff_norm, O.norm_map, norm_coe_sphere]⟩

private lemma integral_toSphere_comp_linearIsometryEquiv (O : Plane2 ≃ₗᵢ[ℝ] Plane2)
    (f : Sphere2 → ℝ) : (∫ ω : Sphere2, f (mapSphere O ω) ∂Measure.toSphere volume) =
      ∫ ω : Sphere2, f ω ∂Measure.toSphere volume := by
  simpa [realDualRadonTransform_apply, mapSphere] using
    realDualRadonTransform_comp_linearIsometryEquiv O (fun ω _ ↦ f ω) 0

private noncomputable def perpCLM : Plane2 →L[ℝ] Plane2 :=
  LinearMap.toContinuousLinearMap
    { toFun := perpUnit2
      map_add' := fun x y ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨by
        simp only [PiLp.add_apply, perpUnit2_ofLp_zero]; ring, by
        simp only [PiLp.add_apply, perpUnit2_ofLp_one]⟩)
      map_smul' := fun c x ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨by
        simp only [PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_zero, RingHom.id_apply]; ring, by
        simp only [PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_one, RingHom.id_apply]⟩) }

private lemma rotFormula_inv (l t : ℝ) (hl : 0 < l) (v : Plane2) :
    (Real.sqrt (l ^ 2 + t ^ 2))⁻¹ •
      (l • ((Real.sqrt (l ^ 2 + t ^ 2))⁻¹ • (l • v + t • perpUnit2 v)) -
        t • perpUnit2 ((Real.sqrt (l ^ 2 + t ^ 2))⁻¹ • (l • v + t • perpUnit2 v))) = v := by
  have hr2 : 0 < l ^ 2 + t ^ 2 := by positivity
  have hsq : Real.sqrt (l ^ 2 + t ^ 2) ^ 2 = l ^ 2 + t ^ 2 := Real.sq_sqrt hr2.le
  have hne : Real.sqrt (l ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      perpUnit2_ofLp_zero, perpUnit2_ofLp_one] <;> field_simp [hne]
  · linear_combination v.ofLp 0 * hsq.symm
  · linear_combination v.ofLp 1 * hsq.symm

private noncomputable def planarRotEquiv (l t : ℝ) (hl : 0 < l) : Plane2 ≃ₗᵢ[ℝ] Plane2 where
  toFun v := (Real.sqrt (l ^ 2 + t ^ 2))⁻¹ • (l • v + t • perpUnit2 v)
  map_add' x y := PiLp.ext (Fin.forall_fin_two.mpr ⟨by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_zero]; ring, by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_one]; ring⟩)
  map_smul' c x := PiLp.ext (Fin.forall_fin_two.mpr ⟨by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_zero,
      RingHom.id_apply]; ring, by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_one,
      RingHom.id_apply]; ring⟩)
  invFun w := (Real.sqrt (l ^ 2 + t ^ 2))⁻¹ • (l • w - t • perpUnit2 w)
  left_inv v := rotFormula_inv l t hl v
  right_inv w := by simpa [sub_eq_add_neg, neg_smul] using rotFormula_inv l (-t) hl w
  norm_map' v := by
    have hr2 : 0 < l ^ 2 + t ^ 2 := by positivity
    have hr : 0 < Real.sqrt (l ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hr2
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(Real.sqrt (l ^ 2 + t ^ 2))⁻¹ • (l • v + t • perpUnit2 v)‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow,
      Real.sq_sqrt hr2.le, norm_add_sq_real, norm_smul, norm_smul, norm_perpUnit2,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left,
      inner_smul_right, inner_perpUnit2_right, mul_zero, mul_zero, mul_zero, add_zero,
      ← add_mul, inv_mul_cancel_left₀ hr2.ne']

private lemma contDiff_unitCircleMap_val :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ ↦ (unitCircleMap θ).val) := by
  rw [show (fun θ : ℝ ↦ (unitCircleMap θ).val) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
        fun θ (i : Fin 2) ↦ if i = 0 then Real.cos θ else Real.sin θ from
    funext fun θ ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨Real.contDiff_cos, Real.contDiff_sin⟩))

private noncomputable def sphereShellSum (g : Plane2 → ℝ) (r : ℝ) : ℝ :=
  ∫ η : Sphere2, g (r • η.val) ∂Measure.toSphere volume

private lemma hasDerivAt_sphereShellSum {g : Plane2 → ℝ} (hg : ContDiff ℝ 1 g) (r : ℝ) :
    HasDerivAt (sphereShellSum g)
      (∫ η : Sphere2, ⟪η.val, gradient g (r • η.val)⟫_ℝ ∂Measure.toSphere volume) r := by
  let G : ℝ × ℝ → ℝ := fun q ↦ g (q.1 • (unitCircleMap q.2).val)
  have hG : ContDiff ℝ 1 G := hg.comp (contDiff_fst.smul
    ((contDiff_unitCircleMap_val.of_le (by simp)).comp contDiff_snd))
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG.contDiffOn
    (x₀ := r) (a := 0) (b := 2 * Real.pi) (subset_univ _)).2
  rw [show sphereShellSum g = fun r' ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), G (r', θ) from
      funext fun _ ↦ integral_toSphere_two_eq_intervalIntegral _,
    integral_toSphere_two_eq_intervalIntegral]
  refine hd.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  have hd1_raw := HasFDerivAt.comp_hasDerivAt r (hG.differentiable one_ne_zero (r, θ)).hasFDerivAt
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))
  have hd1 : HasDerivAt (fun r' : ℝ ↦ G (r', θ)) (fderiv ℝ G (r, θ) (1, 0)) r :=
    (show HasDerivAt (fun r' : ℝ ↦ G (r', θ)) _ r from hd1_raw).congr_deriv (by simp)
  have hlin : HasDerivAt (fun r' : ℝ ↦ r' • (unitCircleMap θ).val) (unitCircleMap θ).val r := by
    simpa using (hasDerivAt_id r).smul_const (unitCircleMap θ).val
  have hd2_raw := HasFDerivAt.comp_hasDerivAt r
    (hg.differentiable one_ne_zero _).hasGradientAt.hasFDerivAt hlin
  exact hd1.unique <| (show HasDerivAt (fun r' : ℝ ↦ G (r', θ)) _ r from hd2_raw).congr_deriv
    (by rw [toDual_apply_apply, real_inner_comm])

private lemma sphere_integral_radon_deriv_eq {g : Plane2 → ℝ} (hg : ContDiff ℝ 2 g)
    (hgsupp : HasCompactSupport g) {R₀ : ℝ} (hR₀ : 0 < R₀) (hball : tsupport g ⊆ Metric.ball 0 R₀)
    {l : ℝ} (hl : 0 < l) :
    (∫ ω : Sphere2, deriv (realRadonTransform g ω) l ∂Measure.toSphere volume) =
      ∫ t in (-R₀)..R₀, (l / Real.sqrt (l ^ 2 + t ^ 2)) *
        deriv (sphereShellSum g) (Real.sqrt (l ^ 2 + t ^ 2)) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hcg := hg1.continuous_gradient one_ne_zero
  have hperp := continuous_perpUnit2; have huc := continuous_unitCircleMap
  simp_rw [fun ω : Sphere2 ↦ (deriv_realRadonTransform hg1 hgsupp ω l).trans <|
    (realRadonTransform_apply _ ω l).trans <| (integral_line_eq_intervalIntegral _ hR₀.le
      (inner_gradient_eq_zero_of_norm_ge hball ω.val) ω l).trans
      (intervalIntegral.integral_of_le (by linarith))]
  let F : Sphere2 × ℝ → ℝ := fun p ↦ ⟪p.1.val, gradient g (l • p.1.val + p.2 • perpUnit2 p.1.val)⟫_ℝ
  have hF_cont : Continuous F := by fun_prop
  have : IsFiniteMeasure (volume.restrict (Ioc (-R₀) R₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨B, hB⟩ := (isCompact_univ.prod (isCompact_Icc (a := -R₀) (b := R₀)))
    |>.exists_bound_of_continuousOn hF_cont.continuousOn
  have hF_int : Integrable F
      ((Measure.toSphere (volume : Measure Plane2)).prod (volume.restrict (Ioc (-R₀) R₀))) :=
    Integrable.of_bound hF_cont.aestronglyMeasurable B
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun p hp ↦ hB p ⟨mem_univ _, Ioc_subset_Icc_self hp⟩)
  rw [← MeasureTheory.integral_prod F hF_int, MeasureTheory.integral_prod_symm F hF_int]
  let L : ℝ → ℝ := fun t ↦ ∫ ω : Sphere2, F (ω, t) ∂Measure.toSphere volume
  have hrot : ∀ t : ℝ, L t =
      (l / Real.sqrt (l ^ 2 + t ^ 2)) * deriv (sphereShellSum g) (Real.sqrt (l ^ 2 + t ^ 2)) -
      (t / Real.sqrt (l ^ 2 + t ^ 2)) * ∫ η : Sphere2,
        ⟪perpUnit2 η.val, gradient g (Real.sqrt (l ^ 2 + t ^ 2) • η.val)⟫_ℝ
          ∂Measure.toSphere volume :=
    fun t ↦ by
      let r := Real.sqrt (l ^ 2 + t ^ 2); let O := planarRotEquiv l t hl
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      let φf : Sphere2 → ℝ := fun η ↦ (l / r) * ⟪η.val, gradient g (r • η.val)⟫_ℝ -
        (t / r) * ⟪perpUnit2 η.val, gradient g (r • η.val)⟫_ℝ
      have hcongr : (fun ω : Sphere2 ↦ F (ω, t)) = fun ω ↦ φf (mapSphere O ω) := by
        ext ω; dsimp only [F]
        have hvec : l • ω.val + t • perpUnit2 ω.val = r • O ω.val := by
          change l • ω.val + t • perpUnit2 ω.val = r • (r⁻¹ • (l • ω.val + t • perpUnit2 ω.val))
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        have hω_inv : ω.val = (l / r) • O ω.val - (t / r) • perpUnit2 (O ω.val) := by
          conv_lhs => rw [(O.symm_apply_apply ω.val).symm]
          change r⁻¹ • (l • O ω.val - t • perpUnit2 (O ω.val)) = _
          rw [smul_sub, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
        rw [hvec, congrArg (⟪·, gradient g (r • O ω.val)⟫_ℝ) hω_inv]; dsimp only [φf, mapSphere]
        rw [inner_sub_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real]
      dsimp only [L]; rw [hcongr, integral_toSphere_comp_linearIsometryEquiv O φf]
      dsimp only [φf]
      rw [integral_sub (integrable_toSphere_of_continuous (by fun_prop))
          (integrable_toSphere_of_continuous (by fun_prop)),
        integral_const_mul, integral_const_mul, ← (hasDerivAt_sphereShellSum hg1 r).deriv]
  have hL : Continuous L := by
    rw [show L = fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F (unitCircleMap θ, t) from
      funext fun _ ↦ integral_toSphere_two_eq_intervalIntegral _]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ ↦ F (unitCircleMap θ, t)) (by fun_prop) 0 (2 * Real.pi)
  have hsum : ∀ t : ℝ, L t + L (-t) = 2 * ((l / Real.sqrt (l ^ 2 + t ^ 2)) *
      deriv (sphereShellSum g) (Real.sqrt (l ^ 2 + t ^ 2))) := fun t ↦ by
    have h1 := hrot t; have h2 := hrot (-t); simp only [neg_sq, neg_div, neg_mul] at h2; linarith
  have hrefl := intervalIntegral.integral_comp_neg L (a := -R₀) (b := R₀); rw [neg_neg] at hrefl
  have hadj := intervalIntegral.integral_add (μ := volume) (hL.intervalIntegrable (-R₀) R₀)
    ((show Continuous fun t ↦ L (-t) from hL.comp continuous_neg).intervalIntegrable (-R₀) R₀)
  simp_rw [hsum, intervalIntegral.integral_const_mul] at hadj
  change (∫ t in Ioc (-R₀) R₀, L t) = _; rw [← intervalIntegral.integral_of_le (by linarith)]
  linarith

private lemma radial_polar_eval {g : Plane2 → ℝ} (hg : ContDiff ℝ 2 g) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hball : tsupport g ⊆ Metric.ball 0 R₀) :
    (∫ l in Set.Ioc (0 : ℝ) R₀, ∫ t in (-R₀)..R₀,
      deriv (sphereShellSum g) (Real.sqrt (l ^ 2 + t ^ 2)) / Real.sqrt (l ^ 2 + t ^ 2)) =
      -2 * Real.pi ^ 2 * g 0 := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hcd_ss : ContDiff ℝ (2 : ℕ) (sphereShellSum g) := by
    rw [show sphereShellSum g = fun r ↦ ∫ θ in Ioc 0 (2 * Real.pi), g (r • (unitCircleMap θ).val) by
      ext r; rw [sphereShellSum, integral_toSphere_two_eq_intervalIntegral,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]]
    exact (hg.comp (contDiff_fst.smul
      ((contDiff_unitCircleMap_val.of_le (by simp)).comp contDiff_snd))).parametric_integral
      isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  have hcd_ds : ContDiff ℝ 1 (deriv (sphereShellSum g)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (sphereShellSum g) from hcd_ss)).2.2
  have hds_c := hcd_ds.continuous
  have hd0 : deriv (sphereShellSum g) 0 = 0 := by
    rw [(hasDerivAt_sphereShellSum hg1 0).deriv]
    have hsym := integral_toSphere_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
      (fun η ↦ ⟪η.val, gradient g 0⟫_ℝ)
    have hneg : (∫ η : Sphere2,
        ⟪(mapSphere (LinearIsometryEquiv.neg ℝ) η).val, gradient g 0⟫_ℝ ∂Measure.toSphere volume) =
        -∫ η : Sphere2, ⟪η.val, gradient g 0⟫_ℝ ∂Measure.toSphere volume := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun η ↦ by simp [mapSphere])
    simp only [zero_smul] at *; linarith
  have hzero_abs : ∀ r : ℝ, R₀ ≤ |r| → deriv (sphereShellSum g) r = 0 := fun r hr ↦ by
    rw [(hasDerivAt_sphereShellSum hg1 r).deriv]
    refine integral_eq_zero_of_ae (.of_forall fun η ↦ inner_gradient_eq_zero_of_norm_ge hball η.val
      (r • η.val) (by rwa [norm_smul, norm_coe_sphere, mul_one, Real.norm_eq_abs]))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R₀) R₀) (hcd_ds.continuous_deriv le_rfl).continuousOn
  have hK : ∀ r : ℝ, |deriv (sphereShellSum g) r / r| ≤ max M 0 := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr0; · simp
    by_cases hmem : |r| ≤ R₀
    · have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-R₀) R₀) (x := 0) (y := r)
        (fun z _ ↦ (hcd_ds.differentiable one_ne_zero) z)
        (fun z hz ↦ (hM z hz).trans (le_max_left M 0))
        (convex_Icc (-R₀) R₀) ⟨by linarith, hR₀.le⟩ (abs_le.mp hmem)
      rw [hd0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      rw [abs_div]; exact (div_le_iff₀ (abs_pos.mpr hr0)).mpr hmvt
    · push Not at hmem; rw [hzero_abs r hmem.le, zero_div, abs_zero]; exact le_max_right M 0
  let G : ℝ → ℝ := fun u ↦ deriv (sphereShellSum g) (Real.sqrt u) / Real.sqrt u
  let Krad : ℝ × ℝ → ℝ := fun p ↦ G (p.1 ^ 2 + p.2 ^ 2)
  have hKrad_zero_out : ∀ p : ℝ × ℝ, R₀ ≤ |p.1| ∨ R₀ ≤ |p.2| → Krad p = 0 := by
    rintro ⟨l, t⟩ (hl | ht) <;>
    · have hr : R₀ ≤ Real.sqrt (l ^ 2 + t ^ 2) := by
        rw [← Real.sqrt_sq hR₀.le]
        first | exact Real.sqrt_le_sqrt (by nlinarith [sq_abs l, sq_nonneg t])
              | exact Real.sqrt_le_sqrt (by nlinarith [sq_abs t, sq_nonneg l])
      simp [Krad, G, hzero_abs _ (hr.trans (le_abs_self _))]
  have hKrad_meas : Measurable Krad :=
    (Continuous.measurable (by fun_prop)).div (Continuous.measurable (by fun_prop))
  let box : Set (ℝ × ℝ) := Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀
  have hKrad_int : Integrable Krad volume :=
    ((integrableOn_const (C := max M 0) (hs := (IsCompact.measure_lt_top
      (isCompact_Icc.prod isCompact_Icc)).ne)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)).mono' hKrad_meas.aestronglyMeasurable
      (.of_forall fun p ↦ by
        by_cases hp : p ∈ box
        · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact hK _
        · have hout : R₀ ≤ |p.1| ∨ R₀ ≤ |p.2| := by
            by_contra hb; push Not at hb; exact hp ⟨abs_le.mp hb.1.le, abs_le.mp hb.2.le⟩
          rw [indicator_of_notMem hp, hKrad_zero_out p hout, norm_zero])
  let hslice : ℝ → ℝ := fun l ↦ ∫ t : ℝ, Krad (l, t)
  have hslice_eq : ∀ l : ℝ, hslice l = ∫ t in (-R₀)..R₀, Krad (l, t) := fun l ↦
    integral_eq_intervalIntegral_of_supp hR₀.le fun t ht ↦ hKrad_zero_out (l, t) (Or.inr ht)
  have hslice_int : Integrable hslice volume := by
    rw [Measure.volume_eq_prod] at hKrad_int; exact hKrad_int.integral_prod_left
  have h2d_eq : (∫ p : ℝ × ℝ, Krad p) = 2 * ∫ l in Ioc (0 : ℝ) R₀, hslice l := by
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod Krad (by rwa [← Measure.volume_eq_prod])]
    change (∫ l : ℝ, hslice l) = 2 * ∫ l in Ioc (0 : ℝ) R₀, hslice l
    have hall : (∫ l : ℝ, hslice l) = ∫ l in (-R₀)..R₀, hslice l :=
      integral_eq_intervalIntegral_of_supp hR₀.le fun l hl ↦
        integral_eq_zero_of_ae (.of_forall fun t ↦ hKrad_zero_out (l, t) (Or.inl hl))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := -R₀) (b := 0) (c := R₀) hslice_int.intervalIntegrable hslice_int.intervalIntegrable
    have hc := intervalIntegral.integral_comp_neg hslice (a := 0) (b := R₀)
    simp only [neg_zero, show ∀ l, hslice (-l) = hslice l from fun _ ↦ by
      simp only [hslice, Krad, neg_sq]] at hc
    rw [hall, ← hsplit, ← hc, intervalIntegral.integral_of_le hR₀.le, two_mul]
  have hds_zero : ∀ r : ℝ, R₀ ≤ r → deriv (sphereShellSum g) r = 0 :=
    fun r hr ↦ hzero_abs r (hr.trans (le_abs_self r))
  have hpolar : (∫ p : ℝ × ℝ, Krad p) = -4 * Real.pi ^ 2 * g 0 := by
    rw [show (∫ p : ℝ × ℝ, Krad p) = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * G (r ^ 2) from
        integral_prod_radial_eq_two_pi_mul_integral_Ioi G,
      setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        simp only [G, Real.sqrt_sq hr.le]; exact mul_div_cancel₀ _ hr.ne',
      ← Ioc_union_Ioi_eq_Ioi hR₀.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hds_c.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (integrableOn_zero.congr_fun (fun r (hr : R₀ < r) ↦ (hds_zero r hr.le).symm)
          measurableSet_Ioi),
      setIntegral_eq_zero_of_forall_eq_zero (t := Ioi R₀) fun r (hr : R₀ < r) ↦ hds_zero r hr.le,
      add_zero, ← intervalIntegral.integral_of_le hR₀.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (hcd_ss.differentiable (by norm_num) r).hasDerivAt)
        (hds_c.intervalIntegrable 0 R₀),
      show sphereShellSum g R₀ = 0 from integral_eq_zero_of_ae (.of_forall fun η ↦
        apply_eq_zero_of_norm_ge hball _
          (by rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg hR₀.le])),
      show sphereShellSum g 0 = 2 * Real.pi * g 0 by
        simp only [sphereShellSum, zero_smul]
        rw [integral_const, toSphere_volume_two_real_univ, smul_eq_mul]]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc fun l _ ↦ (hslice_eq l).symm]; linarith

private lemma deriv_realRadonTransform_neg {f : Plane2 → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (ω : Sphere2) (s : ℝ) :
    deriv (realRadonTransform f (mapSphere (LinearIsometryEquiv.neg ℝ) ω)) s =
      -deriv (realRadonTransform f ω) (-s) := by
  have hrad : realRadonTransform f (mapSphere (LinearIsometryEquiv.neg ℝ) ω) =
      fun s' ↦ realRadonTransform f ω (-s') := funext fun s' ↦ by
    have h := realRadonTransform_neg f ω (-s'); rw [neg_neg] at h; exact h
  have hd_raw := (hasDerivAt_realRadonTransform hf1 hsupp ω (-s)).comp s (hasDerivAt_neg s)
  have hd : HasDerivAt (fun s' ↦ realRadonTransform f ω (-s'))
      (-deriv (realRadonTransform f ω) (-s)) s :=
    (show HasDerivAt (fun s' ↦ realRadonTransform f ω (-s')) _ s from hd_raw).congr_deriv
      (by simp [deriv_realRadonTransform hf1 hsupp ω (-s)])
  rw [hrad, hd.deriv]

private lemma exists_bound_deriv_realRadonTransform_zero
    {g : Plane2 → ℝ} (hg : ContDiff ℝ 2 g) (hgsupp : HasCompactSupport g) :
    ∃ R₀ > (0 : ℝ), ∃ B ≥ (0 : ℝ), tsupport g ⊆ Metric.ball 0 R₀ ∧
      Continuous (fun p : Sphere2 × ℝ ↦ deriv (realRadonTransform g p.1) p.2) ∧
      (∀ (ω : Sphere2) (l : ℝ), R₀ ≤ |l| → deriv (realRadonTransform g ω) l = 0) ∧
      (∀ (ω : Sphere2) {l : ℝ}, l ∈ Ioc (0 : ℝ) R₀ →
        ‖(deriv (realRadonTransform g ω) (-l) -
          deriv (realRadonTransform g ω) l) / l‖ ≤ B) ∧
      (∀ ω : Sphere2, realHilbertTransformPV (deriv (realRadonTransform g ω)) 0 =
        Real.pi⁻¹ * ∫ l in Ioc (0 : ℝ) R₀,
          (deriv (realRadonTransform g ω) (-l) - deriv (realRadonTransform g ω) l) / l) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  obtain ⟨R₀, hR₀, hball⟩ := exists_pos_tsupport_subset_ball hgsupp
  have hgrad : ContDiff ℝ (1 : ℕ) (gradient g) := hg.gradient_right (m := 1) (by norm_num)
  let uExt : Plane2 × ℝ → ℝ := fun q ↦
    ∫ t in Ioc (-R₀) R₀, ⟪q.1, gradient g (q.2 • q.1 + t • perpCLM q.1)⟫_ℝ
  have hkern : ContDiff ℝ (1 : ℕ) (fun z : (Plane2 × ℝ) × ℝ ↦
      ⟪z.1.1, gradient g (z.1.2 • z.1.1 + z.2 • perpCLM z.1.1)⟫_ℝ) :=
    (contDiff_fst.comp contDiff_fst).inner ℝ
      (hgrad.comp (((contDiff_snd.comp contDiff_fst).smul (contDiff_fst.comp contDiff_fst)).add
        (contDiff_snd.smul (perpCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)))))
  have huExt_c1 : ContDiff ℝ (1 : ℕ) uExt :=
    hkern.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  let u : Sphere2 → ℝ → ℝ := fun ω l ↦ deriv (realRadonTransform g ω) l
  have hu_eq : ∀ (ω : Sphere2) l, u ω l = uExt (ω.val, l) := fun ω l ↦ by
    rw [show u ω l = deriv (realRadonTransform g ω) l from rfl,
      deriv_realRadonTransform hg1 hgsupp ω l, realRadonTransform_apply,
      integral_line_eq_intervalIntegral _ hR₀.le
        (inner_gradient_eq_zero_of_norm_ge hball ω.val) ω l,
      intervalIntegral.integral_of_le (by linarith)]; rfl
  have hu_zero : ∀ (ω : Sphere2) l, R₀ ≤ |l| → u ω l = 0 := fun ω l hl ↦ by
    rw [hu_eq ω l]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ inner_gradient_eq_zero_of_norm_ge
      hball ω.val _ (hl.trans (abs_le_norm_smul_add_smul_perpUnit2 ω l t).1)
  have hu_supp : ∀ ω : Sphere2, HasCompactSupport (u ω) := fun ω ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R₀) (b := R₀))
      fun l hl ↦ abs_le.mp <| by
        by_contra hgt; push Not at hgt; exact Function.mem_support.mp hl (hu_zero ω l hgt.le)
  have hu_c1 : ∀ ω : Sphere2, ContDiff ℝ 1 (u ω) := fun ω ↦ by
    rw [funext (hu_eq ω)]; exact huExt_c1.comp (contDiff_const.prodMk contDiff_id)
  have hu_joint : Continuous (fun p : Sphere2 × ℝ ↦ u p.1 p.2) := by
    rw [show (fun p : Sphere2 × ℝ ↦ u p.1 p.2) = fun p ↦ uExt (p.1.val, p.2) from
      funext fun ⟨ω, l⟩ ↦ hu_eq ω l]
    exact huExt_c1.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd)
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : Plane2) 1).prod isCompact_Icc)
    |>.exists_bound_of_continuousOn (huExt_c1.continuous_fderiv one_ne_zero).continuousOn
  have hquot_le : ∀ (ω : Sphere2) {l : ℝ}, l ∈ Ioc (0 : ℝ) R₀ →
      ‖(u ω (-l) - u ω l) / l‖ ≤ 2 * max M 0 := fun ω {l} ⟨hl0, hlR⟩ ↦ by
    have hder_le : ∀ z ∈ Icc (-R₀) R₀, ‖deriv (u ω) z‖ ≤ max M 0 := fun z hz ↦ by
      have hd : HasDerivAt (u ω) (fderiv ℝ uExt (ω.val, z) (0, 1)) z := by
        rw [funext (hu_eq ω)]; exact HasFDerivAt.comp_hasDerivAt z
          (huExt_c1.differentiable one_ne_zero (ω.val, z)).hasFDerivAt
          ((hasDerivAt_const z ω.val).prodMk (hasDerivAt_id z))
      rw [hd.deriv]; exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
        rw [show ‖((0 : Plane2), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
        exact (hM (ω.val, z) ⟨ω.property, hz⟩).trans (le_max_left M 0)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-R₀) R₀) (x := l) (y := -l)
      (fun z _ ↦ ((hu_c1 ω).differentiable one_ne_zero) z) hder_le
      (convex_Icc (-R₀) R₀) ⟨by linarith, hlR⟩ ⟨by linarith, by linarith⟩
    rw [show -l - l = -(2 * l) by ring, Real.norm_eq_abs (-(2 * l)), abs_neg,
      abs_of_pos (by positivity)] at hmvt
    rw [norm_div, Real.norm_of_nonneg hl0.le]; exact (div_le_iff₀ hl0).mpr (by linarith)
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) R₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hpv0 : ∀ ω : Sphere2, realHilbertTransformPV (u ω) 0 =
      Real.pi⁻¹ * ∫ l in Ioc (0 : ℝ) R₀, (u ω (-l) - u ω l) / l := fun ω ↦ by
    rw [realHilbertTransformPV_eq_folded_integral (hu_supp ω) (hu_c1 ω) 0]; congr 1
    rw [show (fun l : ℝ ↦ (u ω (0 - l) - u ω (0 + l)) / l) = fun l ↦ (u ω (-l) - u ω l) / l by
      ext; ring_nf]
    have htail : ∀ l ∈ Ioi R₀, (u ω (-l) - u ω l) / l = 0 := fun l (hl : R₀ < l) ↦ by
      rw [hu_zero ω (-l) (by rw [abs_neg, abs_of_pos (hR₀.trans hl)]; exact hl.le),
        hu_zero ω l (by rw [abs_of_pos (hR₀.trans hl)]; exact hl.le), sub_self, zero_div]
    have hm1 : Measurable fun l : ℝ ↦ (u ω (-l) - u ω l) / l :=
      ((((hu_c1 ω).continuous.comp continuous_neg).sub (hu_c1 ω).continuous).measurable).div
        measurable_id
    rw [← Ioc_union_Ioi_eq_Ioi hR₀.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (Integrable.of_bound hm1.aestronglyMeasurable (2 * max M 0)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun l hl ↦ hquot_le ω hl))
        (integrableOn_zero.congr_fun (fun l hl ↦ (htail l hl).symm) measurableSet_Ioi),
      setIntegral_eq_zero_of_forall_eq_zero (t := Ioi R₀) htail, add_zero]
  exact ⟨R₀, hR₀, 2 * max M 0, by positivity, hball, hu_joint, hu_zero, hquot_le, hpv0⟩

private lemma planarFilteredBackprojection_realRadonTransform_zero
    {g : Plane2 → ℝ} (hg : ContDiff ℝ 2 g) (hgsupp : HasCompactSupport g) :
    planarFilteredBackprojection (realRadonTransform g) 0 = g 0 := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  obtain ⟨R₀, hR₀, B, _, hball, hu_joint, _, hquot_le, hpv0⟩ :=
    exists_bound_deriv_realRadonTransform_zero hg hgsupp
  let u : Sphere2 → ℝ → ℝ := fun ω l ↦ deriv (realRadonTransform g ω) l
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) R₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  rw [planarFilteredBackprojection_eq_dualRadon, realDualRadonTransform_apply,
    show (∫ ω : Sphere2, realHilbertTransformPV (u ω) ⟪(0 : Plane2), ω.val⟫_ℝ
          ∂Measure.toSphere volume) =
        ∫ ω : Sphere2, (Real.pi⁻¹ * ∫ l in Ioc (0 : ℝ) R₀, (u ω (-l) - u ω l) / l)
          ∂Measure.toSphere volume from
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [inner_zero_left, hpv0 ω]),
    integral_const_mul, ← mul_assoc,
    show (4 * Real.pi)⁻¹ * Real.pi⁻¹ = (4 * Real.pi ^ 2)⁻¹ by field_simp]
  let Q : Sphere2 × ℝ → ℝ := fun p ↦ (u p.1 (-p.2) - u p.1 p.2) / p.2
  have hQ_meas : Measurable Q :=
    (((hu_joint.comp (continuous_fst.prodMk continuous_snd.neg)).sub hu_joint).measurable).div
      measurable_snd
  have hQ_int : Integrable Q
      ((Measure.toSphere (volume : Measure Plane2)).prod (volume.restrict (Ioc (0 : ℝ) R₀))) :=
    Integrable.of_bound hQ_meas.aestronglyMeasurable B
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun p hp ↦ hquot_le p.1 hp)
  rw [← MeasureTheory.integral_prod Q hQ_int, MeasureTheory.integral_prod_symm Q hQ_int]
  have hantip : ∀ l : ℝ,
      (∫ ω : Sphere2, (u ω (-l) - u ω l) / l ∂Measure.toSphere volume) =
      -2 * (l⁻¹ * ∫ ω : Sphere2, u ω l ∂Measure.toSphere volume) := fun l ↦ by
    have hc_u : ∀ s : ℝ, Integrable (fun ω : Sphere2 ↦ u ω s) (Measure.toSphere volume) := fun s ↦
      integrable_toSphere_of_continuous (hu_joint.comp (continuous_id.prodMk continuous_const))
    rw [show (fun ω : Sphere2 ↦ (u ω (-l) - u ω l) / l) = fun ω ↦ l⁻¹ * (u ω (-l) - u ω l) by
        ext; ring, integral_const_mul, integral_sub (hc_u (-l)) (hc_u l)]
    have hsym := integral_toSphere_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
      (fun ω ↦ u ω l)
    simp_rw [show ∀ ω : Sphere2,
        u (mapSphere (LinearIsometryEquiv.neg ℝ) ω) l = -u ω (-l) from
      fun ω ↦ deriv_realRadonTransform_neg hg1 hgsupp ω l] at hsym
    rw [integral_neg] at hsym
    rw [show (∫ ω : Sphere2, u ω (-l) ∂Measure.toSphere volume) =
      -∫ ω : Sphere2, u ω l ∂Measure.toSphere volume by linarith]; ring
  simp_rw [Q, hantip, integral_const_mul]
  have hl_cancel : EqOn (fun l : ℝ ↦ l⁻¹ * ∫ ω : Sphere2, u ω l ∂Measure.toSphere volume)
      (fun l : ℝ ↦ ∫ t in (-R₀)..R₀,
        deriv (sphereShellSum g) (Real.sqrt (l ^ 2 + t ^ 2)) / Real.sqrt (l ^ 2 + t ^ 2))
      (Ioc (0 : ℝ) R₀) := fun l ⟨hl0, _⟩ ↦ by
    dsimp only [u]; rw [sphere_integral_radon_deriv_eq hg hgsupp hR₀ hball hl0,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by field_simp [hl0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioc hl_cancel, radial_polar_eval hg hR₀ hball]
  field_simp [Real.pi_ne_zero]; ring

private lemma continuous_realHilbertTransformPV_deriv_realRadonTransform
    {f : Plane2 → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (x : Plane2) :
    Continuous fun ω : Sphere2 ↦
      realHilbertTransformPV (deriv (realRadonTransform f ω)) ⟪x, ω.val⟫_ℝ := by
  let g : Plane2 → ℝ := fun y ↦ f (y + x)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.add contDiff_const)
  have hgsupp : HasCompactSupport g := hsupp.comp_homeomorph (Homeomorph.addRight x)
  obtain ⟨R₀, _, B, _, _, hu_joint, _, hquot_le, hpv0⟩ :=
    exists_bound_deriv_realRadonTransform_zero hg hgsupp
  have hshift : (fun ω : Sphere2 ↦
      realHilbertTransformPV (deriv (realRadonTransform f ω)) ⟪x, ω.val⟫_ℝ) =
      fun ω ↦ Real.pi⁻¹ * ∫ l in Ioc (0 : ℝ) R₀,
        (deriv (realRadonTransform g ω) (-l) - deriv (realRadonTransform g ω) l) / l := by
    ext ω
    have hder : deriv (realRadonTransform g ω) =
        fun s ↦ deriv (realRadonTransform f ω) (s + ⟪x, ω.val⟫_ℝ) := by
      ext s
      rw [show realRadonTransform g ω =
          fun s' ↦ realRadonTransform f ω (s' + ⟪x, ω.val⟫_ℝ) from
        funext fun s' ↦ realRadonTransform_translate f x ω s', deriv_comp_add_const]
    rw [← hpv0 ω, hder,
      realHilbertTransformPV_translate
        (deriv (realRadonTransform f ω)) ⟪x, ω.val⟫_ℝ 0, zero_add]
  rw [hshift]
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun _ : ℝ ↦ B) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_)
  · exact fun ω ↦ ((((hu_joint.comp (continuous_const.prodMk continuous_neg)).sub
      (hu_joint.comp (continuous_const.prodMk continuous_id))).measurable).div
      measurable_id).aestronglyMeasurable
  · exact fun ω ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun l hl ↦ hquot_le ω hl
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun l _ ↦ ?_
    exact (((hu_joint.comp (continuous_id.prodMk continuous_const)).sub
      (hu_joint.comp (continuous_id.prodMk continuous_const))).div_const l)

/-- Radon's two-dimensional filtered backprojection inversion theorem on
$C^2_c(\mathbb{R}^2, \mathbb{R})$. -/
theorem planarFilteredBackprojection_realRadonTransform
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarFilteredBackprojection (realRadonTransform f) x = f x := by
  let g : Plane2 → ℝ := fun y ↦ f (y + x)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.add contDiff_const)
  have hgsupp : HasCompactSupport g := hsupp.comp_homeomorph (Homeomorph.addRight x)
  have hshift : planarFilteredBackprojection (realRadonTransform f) x =
      planarFilteredBackprojection (realRadonTransform g) 0 := by
    rw [planarFilteredBackprojection_eq_dualRadon, planarFilteredBackprojection_eq_dualRadon,
      realDualRadonTransform_apply, realDualRadonTransform_apply]
    congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp only
    have hder : deriv (realRadonTransform g ω) =
        fun s ↦ deriv (realRadonTransform f ω) (s + ⟪x, ω.val⟫_ℝ) := by
      ext s
      rw [show realRadonTransform g ω =
          fun s ↦ realRadonTransform f ω (s + ⟪x, ω.val⟫_ℝ) from
        funext fun s ↦ realRadonTransform_translate f x ω s, deriv_comp_add_const]
    rw [hder, inner_zero_left,
      realHilbertTransformPV_translate
        (deriv (realRadonTransform f ω)) ⟪x, ω.val⟫_ℝ 0, zero_add]
  rw [hshift, planarFilteredBackprojection_realRadonTransform_zero hg hgsupp]; simp [g]

/-- Injectivity of the real planar Radon transform on $C^2_c(\mathbb{R}^2, \mathbb{R})$. -/
theorem eq_of_realRadonTransform_eq {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hsupp₁ : HasCompactSupport f₁)
    (hf₂ : ContDiff ℝ 2 f₂) (hsupp₂ : HasCompactSupport f₂)
    (h : realRadonTransform f₁ = realRadonTransform f₂) : f₁ = f₂ := by
  ext x; rw [← planarFilteredBackprojection_realRadonTransform hf₁ hsupp₁ x,
    ← planarFilteredBackprojection_realRadonTransform hf₂ hsupp₂ x, h]

/-- Half-circle representation of `MeasureTheory.planarFilteredBackprojection` applied to
`MeasureTheory.realRadonTransform` on $C^2_c(\mathbb{R}^2, \mathbb{R})$. -/
theorem planarFilteredBackprojection_realRadonTransform_eq_half_circle
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarFilteredBackprojection (realRadonTransform f) x =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        realHilbertTransformPV (deriv (realRadonTransform f (unitCircleMap θ)))
          ⟪x, (unitCircleMap θ).val⟫_ℝ := by
  let F : Sphere2 → ℝ := fun ω ↦
    realHilbertTransformPV (deriv (realRadonTransform f ω)) ⟪x, ω.val⟫_ℝ
  have hF_cont : Continuous F :=
    continuous_realHilbertTransformPV_deriv_realRadonTransform hf hsupp x
  have h_unit_cont : Continuous (fun θ : ℝ ↦ F (unitCircleMap θ)) :=
    hF_cont.comp continuous_unitCircleMap
  have h_anti : ∀ θ : ℝ,
      F (unitCircleMap (θ + Real.pi)) = F (unitCircleMap θ) := fun θ ↦ by
    let ω := unitCircleMap θ
    have hunit : unitCircleMap (θ + Real.pi) = mapSphere (LinearIsometryEquiv.neg ℝ) ω := by
      apply Subtype.ext; apply PiLp.ext; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp [mapSphere, ω, unitCircleMap_ofLp_zero, Real.cos_add_pi]
      · simp [mapSphere, ω, unitCircleMap_ofLp_one, Real.sin_add_pi]
    have hder : deriv (realRadonTransform f (unitCircleMap (θ + Real.pi))) =
        fun s ↦ -deriv (realRadonTransform f ω) (-s) := funext fun s ↦ by
      rw [hunit]
      exact deriv_realRadonTransform_neg (hf.of_le (by norm_num)) hsupp ω s
    have hinner : ⟪x, (unitCircleMap (θ + Real.pi)).val⟫_ℝ = -⟪x, ω.val⟫_ℝ := by
      rw [hunit]; simp [mapSphere, inner_neg_right]
    have hω_supp : HasCompactSupport (deriv (realRadonTransform f ω)) :=
      (hasCompactSupport_realRadonTransform hsupp ω).deriv
    have hω_cd : ContDiff ℝ 1 (deriv (realRadonTransform f ω)) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (realRadonTransform f ω) from
        contDiff_realRadonTransform hsupp (hf.of_le (by norm_num)) ω)).2.2
    dsimp only [F]; rw [hder, hinner]
    exact realHilbertTransformPV_comp_neg hω_supp hω_cd ⟪x, ω.val⟫_ℝ
  rw [planarFilteredBackprojection_eq_dualRadon, realDualRadonTransform_apply,
    integral_toSphere_two_eq_intervalIntegral]
  change (4 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (unitCircleMap θ) =
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, F (unitCircleMap θ)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (h_unit_cont.intervalIntegrable 0 Real.pi)
      (h_unit_cont.intervalIntegrable Real.pi (2 * Real.pi)),
    show ∫ θ in Real.pi..(2 * Real.pi), F (unitCircleMap θ) =
      ∫ θ in (0 : ℝ)..Real.pi, F (unitCircleMap (θ + Real.pi)) from by
      simpa [zero_add, two_mul] using
        (intervalIntegral.integral_comp_add_right (fun θ ↦ F (unitCircleMap θ)) Real.pi
          (a := 0) (b := Real.pi)).symm]
  simp_rw [h_anti]
  ring

/-- **Two-dimensional Filtered Backprojection (FBP) inversion theorem** via
`Complex.hilbertTransformPV`: for every $f \in C^3_c(\mathbb{R}^2, \mathbb{R})$ and every
$x \in \mathbb{R}^2$,
$f(x) = (2\pi)^{-1} \int_0^\pi \mathrm{Re}\bigl(H(\partial_s (R f)(\omega(\theta), \cdot))
(\langle x, \omega(\theta)\rangle)\bigr)\,d\theta$. -/
theorem realRadonTransform_filtered_backprojection {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : HasCompactSupport f) (hf : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin 2)) :
    f x = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      (Complex.hilbertTransformPV
        (fun s ↦ ((deriv (realRadonTransform f (unitCircleMap θ)) s : ℝ) : ℂ))
        ⟪x, (unitCircleMap θ).val⟫_ℝ).re := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  calc f x = planarFilteredBackprojection (realRadonTransform f) x :=
        (planarFilteredBackprojection_realRadonTransform hf2 hsupp x).symm
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
          realHilbertTransformPV (deriv (realRadonTransform f (unitCircleMap θ)))
            ⟪x, (unitCircleMap θ).val⟫_ℝ :=
        planarFilteredBackprojection_realRadonTransform_eq_half_circle hf2 hsupp x
    _ = _ := by
        simp only [realHilbertTransformPV_apply]

/-- **Two-dimensional Filtered Backprojection (FBP) inversion theorem** in explicit Cauchy
principal-value limit form: for every $f \in C^3_c(\mathbb{R}^2, \mathbb{R})$ and every
$x \in \mathbb{R}^2$,
$f(x) = (2\pi^2)^{-1} \int_0^\pi \lim_{\delta \to 0^+}
\int_{|\langle x, \omega(\theta)\rangle - \rho| \ge \delta}
\frac{\partial_s (R f)(\omega(\theta), \rho)}{\langle x, \omega(\theta)\rangle - \rho}
\,d\rho\,d\theta$. -/
theorem realRadonTransform_filtered_backprojection_lim {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : HasCompactSupport f) (hf : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin 2)) :
    f x = (2 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      Filter.limUnder (𝓝[>] (0 : ℝ)) fun δ ↦
        ∫ ρ in {ρ : ℝ | δ ≤ |⟪x, (unitCircleMap θ).val⟫_ℝ - ρ|},
          deriv (realRadonTransform f (unitCircleMap θ)) ρ /
            (⟪x, (unitCircleMap θ).val⟫_ℝ - ρ) := by
  have hlim_eq : ∀ θ : ℝ,
      (Filter.limUnder (𝓝[>] (0 : ℝ)) fun δ ↦
        ∫ ρ in {ρ : ℝ | δ ≤ |⟪x, (unitCircleMap θ).val⟫_ℝ - ρ|},
          deriv (realRadonTransform f (unitCircleMap θ)) ρ /
            (⟪x, (unitCircleMap θ).val⟫_ℝ - ρ)) =
      Real.pi * realHilbertTransformPV (deriv (realRadonTransform f (unitCircleMap θ)))
        ⟪x, (unitCircleMap θ).val⟫_ℝ := fun θ ↦ by
    have hgs : HasCompactSupport (deriv (realRadonTransform f (unitCircleMap θ))) :=
      (hasCompactSupport_realRadonTransform hsupp (unitCircleMap θ)).deriv
    have hg_cd : ContDiff ℝ 3 (realRadonTransform f (unitCircleMap θ)) := by
      simpa using contDiff_realRadonTransform hsupp (n := 3) (by simpa using hf) (unitCircleMap θ)
    have hgc : ContDiff ℝ 1 (deriv (realRadonTransform f (unitCircleMap θ))) :=
      (show ContDiff ℝ 2 (deriv (realRadonTransform f (unitCircleMap θ))) by
        simpa using hg_cd.iterate_deriv' 2 1).of_le (by norm_num)
    have htend := (tendsto_realHilbertTransformPV_trunc hgs hgc
      ⟪x, (unitCircleMap θ).val⟫_ℝ).const_mul Real.pi
    refine (htend.congr' (Eventually.of_forall fun δ ↦ ?_)).limUnder_eq
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  simp_rw [hlim_eq, realHilbertTransformPV_apply]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc,
    show (2 * Real.pi ^ 2)⁻¹ * Real.pi = (2 * Real.pi)⁻¹ by field_simp [Real.pi_ne_zero]]
  exact realRadonTransform_filtered_backprojection hsupp hf x

/-- Non-vacuity witness: there exists $f \in C^\infty_c(\mathbb{R}^2, \mathbb{R})$ with $f(0) = 1$
and strictly positive filtered backprojection reconstruction at the origin. -/
theorem exists_contDiff_hasCompactSupport_filteredBackprojection_pos :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ f 0 = 1 ∧
        planarFilteredBackprojection (realRadonTransform f) 0 = 1 ∧
        0 < planarFilteredBackprojection (realRadonTransform f) 0 := by
  let f : Plane2 → ℝ := fun x ↦ Real.smoothTransition (2 - ‖x‖ ^ 2)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane2) 2)
      fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
      exact Function.mem_support.mp hx
        (Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x]))
  have hf0 : f 0 = 1 := by
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hrec := planarFilteredBackprojection_realRadonTransform
    (hf_smooth.of_le (by simp)) hf_supp 0
  rw [hf0] at hrec; exact ⟨f, hf_smooth, hf_supp, hf0, hrec, by linarith⟩

example :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasCompactSupport f ∧ ContDiff ℝ 3 f ∧ f 0 ≠ 0 ∧
      f 0 = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        (Complex.hilbertTransformPV
          (fun s ↦ ((deriv (realRadonTransform f (unitCircleMap θ)) s : ℝ) : ℂ))
          ⟪(0 : EuclideanSpace ℝ (Fin 2)), (unitCircleMap θ).val⟫_ℝ).re := by
  let f : Plane2 → ℝ := fun x ↦ Real.smoothTransition (1 - ‖x‖ ^ 2)
  have hf_supp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Plane2) 1) fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      exact Function.mem_support.mp hx
        (Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x]))
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hf_cd : ContDiff ℝ 3 f := hf_smooth.of_le (by simp)
  have hf0 : f 0 = 1 := by simp [f]
  exact ⟨f, hf_supp, hf_cd, by rw [hf0]; norm_num,
    realRadonTransform_filtered_backprojection hf_supp hf_cd 0⟩

end FilteredBackprojectionInversion

end MeasureTheory
