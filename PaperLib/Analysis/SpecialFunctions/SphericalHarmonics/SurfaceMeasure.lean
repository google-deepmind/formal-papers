/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Surface-Measure Integration on $\mathbb{S}^1$ and $\mathbb{S}^2$ and Real Tesseral Harmonics

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
angular surface-measure integration on $\mathbb{S}^1 \subset \mathbb{R}^2$ and
$\mathbb{S}^2 \subset \mathbb{R}^3$ for Mathlib's canonical surface measure `volume.toSphere`,
exact arc and latitude-longitude box indicator integrals, and $L^2(\mathbb{S}^2)$-orthonormal real
tesseral spherical harmonics.

## Main definitions

* `PaperLib.SphericalHarmonic.circleParam`, `PaperLib.SphericalHarmonic.circleParamSphere`:
  standard angular parametrization $\theta \mapsto (\cos\theta, \sin\theta)$ of $\mathbb{S}^1$.
* `PaperLib.SphericalHarmonic.circleArcClosed`, `PaperLib.SphericalHarmonic.circleArcOpen`:
  closed and open symmetric angular arcs $\{x \in \mathbb{S}^1 : |\theta| \le a\}$ and
  $\{x \in \mathbb{S}^1 : |\theta| < a\}$.
* `PaperLib.SphericalHarmonic.sphereParam`, `PaperLib.SphericalHarmonic.sphereParamSphere`:
  spherical-coordinate parametrization
  $(\theta, \varphi) \mapsto (\cos\varphi\cos\theta, \cos\varphi\sin\theta, \sin\varphi)$ of
  $\mathbb{S}^2$.
* `PaperLib.SphericalHarmonic.sphereParamMeasure`: surface-area weighted parameter measure
  $\cos\varphi\,d\theta\,d\varphi$ on $(-\pi, \pi) \times (-\pi/2, \pi/2)$.
* `PaperLib.SphericalHarmonic.sphereBoxOpen`: open spherical latitude-longitude box
  $|\varphi| < a \land |\theta| < b$ on $\mathbb{S}^2$.
* `PaperLib.SphericalHarmonic.realTesseralHarmonic`: $L^2(\mathbb{S}^2)$-orthonormal real
  tesseral spherical harmonics $Y_{n, m}(\theta, \psi)$ for $n \in \mathbb{N}$ and
  $m \in \mathbb{Z}$.

## Main results

* `PaperLib.SphericalHarmonic.toSphere_volume_fin_two_univ`,
  `PaperLib.SphericalHarmonic.toSphere_volume_fin_two_real_univ`: total surface measure $2\pi$ of
  $\mathbb{S}^1 \subset \mathbb{R}^2$.
* `PaperLib.SphericalHarmonic.map_circleParamSphere_restrict_Ioc_eq_toSphere`,
  `PaperLib.SphericalHarmonic.integral_toSphere_fin_two`,
  `PaperLib.SphericalHarmonic.integral_indicator_circleArcClosed`,
  `PaperLib.SphericalHarmonic.integral_indicator_circleArcOpen`: pushforward identification of
  `volume.toSphere` on $\mathbb{S}^1$ via the 2D polar Jacobian and arc-length formulas.
* `PaperLib.SphericalHarmonic.exists_sphereParam_eq`,
  `PaperLib.SphericalHarmonic.toSphere_volume_fin_three_univ`,
  `PaperLib.SphericalHarmonic.toSphere_volume_fin_three_real_univ`: surjectivity of `sphereParam`
  and total surface area $4\pi$ of $\mathbb{S}^2 \subset \mathbb{R}^3$.
* `PaperLib.SphericalHarmonic.map_sphereParamSphere_eq_toSphere`,
  `PaperLib.SphericalHarmonic.integral_toSphere_fin_three`,
  `PaperLib.SphericalHarmonic.integral_toSphere_fin_three_mul_eq_sphericalInnerReal`,
  `PaperLib.SphericalHarmonic.integral_indicator_sphereBoxOpen`: pushforward identification of
  `volume.toSphere` on $\mathbb{S}^2$ via the 3D spherical Jacobian, colatitude inner-product
  bridge, and box surface-area formula $4b\sin a$.
* `PaperLib.SphericalHarmonic.sphericalInnerReal_realTesseralHarmonic`: full
  $L^2(\mathbb{S}^2)$ Kronecker-delta orthonormality of real tesseral spherical harmonics.

## References

* K. Atkinson and W. Han, *Spherical Harmonics and Approximations on the Unit Sphere: An
  Introduction*, Springer, 2012. DOI: `10.1007/978-3-642-25983-8`.
* M. J. Caola, "Solid harmonics and their addition theorems," *J. Phys. A: Math. Gen.*
  11(2):L23–L25, 1978. DOI: `10.1088/0305-4470/11/2/001`.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer,
  2013. DOI: `10.1007/978-1-4614-6660-4`.
* H. Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge
  University Press, 1996. DOI: `10.1017/cbo9780511530005`.
* H. H. H. Homeier and E. O. Steinborn, "Some properties of the coupling coefficients of real
  spherical harmonics and their relation to Gaunt coefficients," *J. Mol. Struct. (THEOCHEM)*
  368:31–37, 1996. DOI: `10.1016/s0166-1280(96)04591-5`.
* C. Müller, *Spherical Harmonics*, Lecture Notes in Mathematics 17, Springer, 1966.
  DOI: `10.1007/bfb0094775`.
* T. Risbo, "Fourier transform summation of Legendre series and D-functions," *J. Geodesy*
  70(7):383–396, 1996. DOI: `10.1007/bf01090814`.
* Chun Kit Hung, Shingyu Leung, *A Simple Embedding Method for Scalar Hyperbolic Conservation
  Laws on Implicit Surfaces*, arXiv:2307.07151 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set SphericalHarmonic
open scoped ENNReal Pointwise Real Topology

namespace PaperLib.SphericalHarmonic

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 1: Unit Circle $\mathbb{S}^1 \subset \mathbb{R}^2$ Surface Measure -/

/-- Unit-circle parametrization $\theta \mapsto (\cos\theta, \sin\theta) \in \mathbb{R}^2$. -/
@[expose]
def circleParam (θ : ℝ) : E2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- First Cartesian coordinate of `circleParam θ` is `Real.cos θ`. -/
@[simp, grind =] lemma circleParam_zero (θ : ℝ) : circleParam θ 0 = Real.cos θ := rfl

/-- Second Cartesian coordinate of `circleParam θ` is `Real.sin θ`. -/
@[simp, grind =] lemma circleParam_one (θ : ℝ) : circleParam θ 1 = Real.sin θ := rfl

/-- Unit Euclidean norm of `circleParam θ`. -/
@[simp, grind =] theorem norm_circleParam (θ : ℝ) : ‖circleParam θ‖ = 1 := by
  have hsq : ‖circleParam θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Membership of `circleParam θ` in the unit circle `Metric.sphere 0 1`. -/
lemma circleParam_mem_sphere (θ : ℝ) : circleParam θ ∈ S1 := by simp [norm_circleParam]

/-- Continuity of `circleParam`. -/
theorem continuous_circleParam : Continuous circleParam :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

/-- Unit-circle parametrization valued in `Metric.sphere 0 1`. -/
@[expose]
def circleParamSphere (θ : ℝ) : S1 := ⟨circleParam θ, circleParam_mem_sphere θ⟩

/-- Coercion of `circleParamSphere θ` to $\mathbb{R}^2$ equals `circleParam θ`. -/
@[simp, grind =] lemma coe_circleParamSphere (θ : ℝ) :
    (circleParamSphere θ : E2) = circleParam θ := rfl

/-- Continuity of `circleParamSphere`. -/
theorem continuous_circleParamSphere : Continuous circleParamSphere :=
  continuous_circleParam.subtype_mk _

/-- Total surface measure of $\mathbb{S}^1 \subset \mathbb{R}^2$ is $2\pi$. -/
theorem toSphere_volume_fin_two_univ :
    (volume : Measure E2).toSphere Set.univ = ENNReal.ofReal (2 * π) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]

/-- Real-valued total surface measure of $\mathbb{S}^1 \subset \mathbb{R}^2$ is $2\pi$. -/
theorem toSphere_volume_fin_two_real_univ :
    (volume : Measure E2).toSphere.real Set.univ = 2 * π := by
  rw [Measure.real, toSphere_volume_fin_two_univ, ENNReal.toReal_ofReal (by positivity)]

private def polarConeFin2 (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0 * Real.cos (v 1), v 0 * Real.sin (v 1)]

private def polarConeJacobian (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos (v 1)
    | 0, 1 => -(v 0 * Real.sin (v 1))
    | 1, 0 => Real.sin (v 1)
    | 1, 1 => v 0 * Real.cos (v 1)

private lemma hasFDerivAt_polarConeFin2 (v : Fin 2 → ℝ) :
    HasFDerivAt polarConeFin2
      (polarConeJacobian v).mulVecLin.toContinuousLinearMap v := by
  set L := (polarConeJacobian v).mulVecLin.toContinuousLinearMap
  rw [show L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp L from
    by ext w i; rfl, hasFDerivAt_pi]
  intro i
  have hc (k : Fin 2) : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w k)
      (ContinuousLinearMap.proj (R := ℝ) k) v := hasFDerivAt_apply k v
  have hL (k : Fin 2) (f' : (Fin 2 → ℝ) →L[ℝ] ℝ)
      (h : ∀ w, f' w = (polarConeJacobian v).mulVec w k) :
      f' = (ContinuousLinearMap.proj (R := ℝ) k).comp L := ContinuousLinearMap.ext h
  fin_cases i
  · exact ((hc 0).mul ((Real.hasDerivAt_cos (v 1)).comp_hasFDerivAt v (hc 1))).congr_fderiv
      (hL 0 _ fun w ↦ by
        simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, polarConeJacobian,
          Matrix.of_apply]
        ring)
  · exact ((hc 0).mul ((Real.hasDerivAt_sin (v 1)).comp_hasFDerivAt v (hc 1))).congr_fderiv
      (hL 1 _ fun w ↦ by
        simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, polarConeJacobian,
          Matrix.of_apply]
        ring)

private lemma det_polarConeJacobian (v : Fin 2 → ℝ) :
    ((polarConeJacobian v).mulVecLin.toContinuousLinearMap).det = v 0 := by
  rw [LinearMap.det_toContinuousLinearMap, Matrix.det_mulVecLin, Matrix.det_fin_two]
  simp only [polarConeJacobian, Matrix.of_apply]
  linear_combination v 0 * Real.cos_sq_add_sin_sq (v 1)

private lemma injOn_circleParamSphere :
    Set.InjOn circleParamSphere (Set.Ioo (-π) π) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hval : circleParam θ₁ = circleParam θ₂ := congrArg Subtype.val heq
  have hc : Real.cos θ₁ = Real.cos θ₂ := by simpa using congrArg (fun x : E2 ↦ x 0) hval
  have hs : Real.sin θ₁ = Real.sin θ₂ := by simpa using congrArg (fun x : E2 ↦ x 1) hval
  have harg (θ : ℝ) (hθ : θ ∈ Set.Ioo (-π) π) :
      Complex.arg ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = θ := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
  rw [← harg θ₁ hθ₁, ← harg θ₂ hθ₂, hc, hs]

private lemma injOn_polarConeFin2 :
    Set.InjOn polarConeFin2
      (MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-π) π)) := by
  rintro v ⟨hv0, hv1⟩ w ⟨hw0, hw1⟩ heq
  have hsm (u : Fin 2 → ℝ) : WithLp.toLp 2 (polarConeFin2 u) = u 0 • circleParam (u 1) := by
    ext i; fin_cases i <;> simp [polarConeFin2]
  have hnorm (u : Fin 2 → ℝ) (hu : 0 < u 0) : ‖WithLp.toLp 2 (polarConeFin2 u)‖ = u 0 := by
    rw [hsm, norm_smul, norm_circleParam, mul_one, Real.norm_of_nonneg hu.le]
  have hr : v 0 = w 0 := by rw [← hnorm v hv0.1, ← hnorm w hw0.1, heq]
  have hθ := injOn_circleParamSphere hv1 hw1
    (Subtype.ext <| smul_right_injective E2 hv0.1.ne' (by
      change v 0 • circleParam (v 1) = v 0 • circleParam (w 1)
      rw [← hsm, heq, hsm, hr]))
  ext i; fin_cases i
  · exact hr
  · exact hθ

private lemma norm_fin2_eq_one_sq_sum {x : E2} (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x; rw [hx, one_pow, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private lemma circleParamSphere_image_open_eq :
    circleParamSphere '' Set.Ioo (-π) π = {x : S1 | 0 < (x : E2) 0 ∨ (x : E2) 1 ≠ 0} := by
  ext x; constructor
  · rintro ⟨θ, hθ, rfl⟩
    rcases eq_or_ne θ 0 with rfl | hθ0
    · left; simp
    · right
      exact fun h0 ↦
        hθ0 ((Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).mp (by simpa using h0))
  · intro hx
    have hsq := norm_fin2_eq_one_sq_sum (norm_eq_of_mem_sphere x)
    let z : ℂ := ((x : E2) 0 : ℂ) + ((x : E2) 1 : ℂ) * Complex.I
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_add_mul_I, hsq, Real.sqrt_one]
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
    refine ⟨Complex.arg z, ⟨Complex.neg_pi_lt_arg z, Complex.arg_lt_pi_iff.mpr
      ((by simpa [z] using hx : 0 < z.re ∨ z.im ≠ 0).imp le_of_lt id)⟩, Subtype.ext ?_⟩
    ext i; fin_cases i
    · change Real.cos (Complex.arg z) = (x : E2) 0
      rw [Complex.cos_arg hzne, hz_norm, div_one]; simp [z]
    · change Real.sin (Complex.arg z) = (x : E2) 1
      rw [Complex.sin_arg, hz_norm, div_one]; simp [z]

private lemma range_circleParamSphere_open_compl_null :
    (volume : Measure E2).toSphere ((circleParamSphere '' Set.Ioo (-π) π)ᶜ) = 0 := by
  let slit : Set S1 := {x | (x : E2) 1 = 0}
  have hslit_meas : MeasurableSet slit := measurableSet_eq_fun
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_subtypeVal)
    measurable_const
  let K : Submodule ℝ E2 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have hK0 : (volume : Measure E2) (K : Set E2) = 0 := Measure.addHaar_submodule _ _ fun htop ↦ by
    have hv : WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) ∈ K := by rw [htop]; trivial
    simp [K, LinearMap.mem_ker] at hv
  exact le_antisymm ((measure_mono (by
    rw [circleParamSphere_image_open_eq]; intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt, Classical.not_not] at hx
    exact hx.2 : _ ⊆ slit)).trans (by
      rw [Measure.toSphere_apply' _ hslit_meas, le_antisymm ((measure_mono (by
        rintro y ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
        change r * (u : E2) 1 = 0; rw [show (u : E2) 1 = 0 from hu, mul_zero] :
        _ ⊆ (K : Set E2))).trans hK0.le) bot_le, mul_zero])) bot_le

/-- `circleParamSphere` pushes `volume.restrict (Ioc (-π) π)` forward to `volume.toSphere`. -/
theorem map_circleParamSphere_restrict_Ioc_eq_toSphere :
    (volume.restrict (Set.Ioc (-π) π)).map circleParamSphere = (volume : Measure E2).toSphere := by
  let U : Set ℝ := Set.Ioo (-π) π
  have hψm : Measurable circleParamSphere := continuous_circleParamSphere.measurable
  have hψUm : MeasurableSet (circleParamSphere '' U) := by
    rw [circleParamSphere_image_open_eq]
    have hc (i : Fin 2) : Continuous (fun x : S1 ↦ (x : E2) i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_subtypeVal
    exact ((isOpen_lt continuous_const (hc 0)).union
      (isOpen_ne_fun (hc 1) continuous_const)).measurableSet
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  ext A hA
  rw [Measure.map_apply hψm hA, Measure.restrict_apply (hψm hA)]
  set B : Set ℝ := circleParamSphere ⁻¹' A ∩ U
  have hBm : MeasurableSet B := (hψm hA).inter measurableSet_Ioo
  rw [show (volume : Measure E2).toSphere A =
      (volume : Measure E2).toSphere (A ∩ circleParamSphere '' U) by
      rw [← measure_inter_add_sdiff A hψUm,
        le_antisymm ((measure_mono (Set.sdiff_subset_compl A (circleParamSphere '' U))).trans
          range_circleParamSphere_open_compl_null.le) bot_le, add_zero],
    Measure.toSphere_apply' _ (hA.inter hψUm), finrank_euclideanSpace_fin]
  let S : Set (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B)
  have hSm : MeasurableSet S := MeasurableEquiv.finTwoArrow.measurable (measurableSet_Ioo.prod hBm)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (polarConeFin2 '' S) =
      Set.Ioo (0 : ℝ) 1 • (((↑) : S1 → E2) '' (A ∩ circleParamSphere '' U)) := by
    ext z; constructor
    · rintro ⟨v, ⟨hr, hvA, hvU⟩, hvz⟩
      refine ⟨v 0, hr, (circleParamSphere (v 1) : E2),
        ⟨circleParamSphere (v 1), ⟨hvA, ⟨v 1, hvU, rfl⟩⟩, rfl⟩, ?_⟩
      ext i; have hi := congrFun hvz i
      fin_cases i <;> simpa [polarConeFin2] using hi
    · rintro ⟨r, hr, _, ⟨u, ⟨huA, ⟨θ, hθU, rfl⟩⟩, rfl⟩, rfl⟩
      refine ⟨![r, θ], ⟨hr, huA, hθU⟩, ?_⟩
      ext i; fin_cases i <;> simp [polarConeFin2]
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2)).measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  have hlint : volume (polarConeFin2 '' S) = ∫⁻ v in S, ENNReal.ofReal (v 0) := by
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
      (fun v _ ↦ (hasFDerivAt_polarConeFin2 v).hasFDerivWithinAt)
      (injOn_polarConeFin2.mono (Set.preimage_mono
        (Set.prod_mono Subset.rfl inter_subset_right))) (fun _ ↦ (1 : ℝ≥0∞))
    rw [setLIntegral_one] at h1; rw [h1]
    refine setLIntegral_congr_fun hSm fun v hv ↦ ?_
    have hv0 : 0 < v 0 := hv.1.1
    rw [det_polarConeJacobian, mul_one, abs_of_nonneg hv0.le]
  have hprod : ∫⁻ v in S, ENNReal.ofReal (v 0) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r) * volume B := by
    change ∫⁻ v in MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B), _ = _
    rw [show (fun v : Fin 2 → ℝ ↦ ENNReal.ofReal (v 0)) =
        fun v ↦ ENNReal.ofReal (MeasurableEquiv.finTwoArrow v).1 * 1 from
        funext fun v ↦ by simp,
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).setLIntegral_comp_preimage_emb
        MeasurableEquiv.finTwoArrow.measurableEmbedding
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * (1 : ℝ≥0∞)) (Set.Ioo (0 : ℝ) 1 ×ˢ B),
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using
      lintegral_prod_mul (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := volume.restrict B)
        (f := fun r : ℝ ↦ ENNReal.ofReal r) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
        (by fun_prop) (by fun_prop)
  have hrad : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2 : ℝ) := by
    have hpow1 : (fun r : ℝ ↦ ENNReal.ofReal r) = fun r ↦ ENNReal.ofReal (r ^ 1) := by
      ext r; simp
    rw [hpow1, setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((continuous_pow 1).integrableOn_Ioc (a := (0 : ℝ)) (b := 1))
        (ae_restrict_mem measurableSet_Ioc |>.mono fun r hr ↦ by simp [hr.1.le]),
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  rw [hlint, hprod, hrad, ← mul_assoc,
    show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.ofReal_one, one_mul]

/-- Surface integral on $\mathbb{S}^1$ equals the angular interval integral on $[-\pi, \pi]$. -/
theorem integral_toSphere_fin_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : S1 → F} (hf : AEStronglyMeasurable f (volume : Measure E2).toSphere) :
    ∫ x : S1, f x ∂(volume : Measure E2).toSphere = ∫ θ in (-π)..π, f (circleParamSphere θ) := by
  rw [← map_circleParamSphere_restrict_Ioc_eq_toSphere,
    integral_map continuous_circleParamSphere.measurable.aemeasurable
      (by rwa [map_circleParamSphere_restrict_Ioc_eq_toSphere]),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- Ambient-function form of `PaperLib.SphericalHarmonic.integral_toSphere_fin_two`. -/
theorem integral_toSphere_fin_two_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E2 → F} (hf : AEStronglyMeasurable (fun x : S1 ↦ f (x : E2))
      (volume : Measure E2).toSphere) :
    ∫ x : S1, f (x : E2) ∂(volume : Measure E2).toSphere = ∫ θ in (-π)..π, f (circleParam θ) :=
  integral_toSphere_fin_two hf

/-- Closed symmetric angular arc $\{x \in \mathbb{S}^1 : x_0 \ge \cos a\}$ ($|\theta| \le a$). -/
@[expose]
def circleArcClosed (a : ℝ) : Set S1 := {x | Real.cos a ≤ (x : E2) 0}

/-- Membership characterization for `circleArcClosed a`. -/
@[simp, grind =] lemma mem_circleArcClosed_iff (a : ℝ) (x : S1) :
    x ∈ circleArcClosed a ↔ Real.cos a ≤ (x : E2) 0 := Iff.rfl

/-- `circleArcClosed a` is a closed subset of $\mathbb{S}^1$. -/
lemma isClosed_circleArcClosed (a : ℝ) : IsClosed (circleArcClosed a) :=
  isClosed_le continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtypeVal)

/-- Open symmetric angular arc $\{x \in \mathbb{S}^1 : x_0 > \cos a\}$ ($|\theta| < a$). -/
@[expose]
def circleArcOpen (a : ℝ) : Set S1 := {x | Real.cos a < (x : E2) 0}

/-- Membership characterization for `circleArcOpen a`. -/
@[simp, grind =] lemma mem_circleArcOpen_iff (a : ℝ) (x : S1) :
    x ∈ circleArcOpen a ↔ Real.cos a < (x : E2) 0 := Iff.rfl

/-- `circleArcOpen a` is an open subset of $\mathbb{S}^1$. -/
lemma isOpen_circleArcOpen (a : ℝ) : IsOpen (circleArcOpen a) :=
  isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtypeVal)

/-- Angular characterization of `circleArcClosed a` for $0 \le a \le \pi$ and $|\theta| \le \pi$. -/
theorem circleParamSphere_mem_circleArcClosed_iff {a θ : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ π) (hθ : |θ| ≤ π) :
    circleParamSphere θ ∈ circleArcClosed a ↔ |θ| ≤ a := by
  rw [mem_circleArcClosed_iff, coe_circleParamSphere, circleParam_zero, ← Real.cos_abs θ]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨ha0, haπ⟩ ⟨abs_nonneg θ, hθ⟩

/-- Angular characterization of `circleArcOpen a` for $0 \le a \le \pi$ and $|\theta| \le \pi$. -/
theorem circleParamSphere_mem_circleArcOpen_iff {a θ : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ π) (hθ : |θ| ≤ π) :
    circleParamSphere θ ∈ circleArcOpen a ↔ |θ| < a := by
  rw [mem_circleArcOpen_iff, coe_circleParamSphere, circleParam_zero, ← Real.cos_abs θ]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨ha0, haπ⟩ ⟨abs_nonneg θ, hθ⟩

/-- Surface integral of $1_{|\theta| \le a}$ on $\mathbb{S}^1$ equals $2a$ ($0 \le a \le \pi$). -/
theorem integral_indicator_circleArcClosed {a : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ π) :
    ∫ x : S1, (circleArcClosed a).indicator (fun _ ↦ (1 : ℝ)) x
      ∂(volume : Measure E2).toSphere = 2 * a := by
  have hcongr : ∫ θ in Set.Ioc (-π) π,
      (circleArcClosed a).indicator (fun _ ↦ (1 : ℝ)) (circleParamSphere θ) =
      ∫ θ in Set.Ioc (-π) π, (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) θ :=
    setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ by
      classical simp only [Set.indicator_apply, Set.mem_Icc, ← abs_le,
        circleParamSphere_mem_circleArcClosed_iff ha0 haπ (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)]
  rw [integral_toSphere_fin_two
    (aestronglyMeasurable_const.indicator (isClosed_circleArcClosed a).measurableSet),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hcongr,
    setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    show volume (Set.Ioc (-π) π ∩ Set.Icc (-a) a) = ENNReal.ofReal (2 * a) from le_antisymm
      ((measure_mono Set.inter_subset_right).trans
        (by rw [Real.volume_Icc, show a - -a = 2 * a by ring]))
      ((by rw [Real.volume_Ioc, show a - -a = 2 * a by ring] :
        ENNReal.ofReal (2 * a) = volume (Set.Ioc (-a) a)).trans_le (measure_mono fun θ hθ ↦
          ⟨⟨lt_of_le_of_lt (neg_le_neg haπ) hθ.1, hθ.2.trans haπ⟩, ⟨hθ.1.le, hθ.2⟩⟩)),
    ENNReal.toReal_ofReal (by linarith)]

/-- Surface integral of $1_{|\theta| < a}$ on $\mathbb{S}^1$ equals $2a$ ($0 \le a \le \pi$). -/
theorem integral_indicator_circleArcOpen {a : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ π) :
    ∫ x : S1, (circleArcOpen a).indicator (fun _ ↦ (1 : ℝ)) x
      ∂(volume : Measure E2).toSphere = 2 * a := by
  have hcongr : ∫ θ in Set.Ioc (-π) π,
      (circleArcOpen a).indicator (fun _ ↦ (1 : ℝ)) (circleParamSphere θ) =
      ∫ θ in Set.Ioc (-π) π, (Set.Ioo (-a) a).indicator (fun _ ↦ (1 : ℝ)) θ :=
    setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ by
      classical simp only [Set.indicator_apply, Set.mem_Ioo, ← abs_lt,
        circleParamSphere_mem_circleArcOpen_iff ha0 haπ (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)]
  rw [integral_toSphere_fin_two
    (aestronglyMeasurable_const.indicator (isOpen_circleArcOpen a).measurableSet),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hcongr,
    setIntegral_indicator measurableSet_Ioo,
    show Set.Ioc (-π) π ∩ Set.Ioo (-a) a = Set.Ioo (-a) a from
      Set.inter_eq_right.mpr fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
    show a - -a = 2 * a by ring, ENNReal.toReal_ofReal (by linarith)]

/-! ## Section 2: Unit Sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ Surface Measure -/

/-- Spherical parametrization $(\cos\varphi \cos\theta, \cos\varphi \sin\theta, \sin\varphi)$ of
$\mathbb{S}^2 \subset \mathbb{R}^3$ ($\theta$ azimuth, $\varphi$ latitude). -/
@[expose]
def sphereParam (θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![Real.cos φ * Real.cos θ, Real.cos φ * Real.sin θ, Real.sin φ]

/-- First Cartesian coordinate of `sphereParam θ φ` is `Real.cos φ * Real.cos θ`. -/
@[simp, grind =] lemma sphereParam_zero (θ φ : ℝ) :
    sphereParam θ φ 0 = Real.cos φ * Real.cos θ := rfl

/-- Second Cartesian coordinate of `sphereParam θ φ` is `Real.cos φ * Real.sin θ`. -/
@[simp, grind =] lemma sphereParam_one (θ φ : ℝ) :
    sphereParam θ φ 1 = Real.cos φ * Real.sin θ := rfl

/-- Third Cartesian coordinate of `sphereParam θ φ` is `Real.sin φ`. -/
@[simp, grind =] lemma sphereParam_two (θ φ : ℝ) : sphereParam θ φ 2 = Real.sin φ := rfl

/-- Unit Euclidean norm of `sphereParam θ φ`. -/
@[simp, grind =] theorem norm_sphereParam (θ φ : ℝ) : ‖sphereParam θ φ‖ = 1 := by
  have hsq : ‖sphereParam θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, sphereParam_zero, sphereParam_one, sphereParam_two]
    linear_combination Real.cos φ ^ 2 * Real.cos_sq_add_sin_sq θ + Real.cos_sq_add_sin_sq φ
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Membership of `sphereParam θ φ` in the unit sphere `Metric.sphere 0 1`. -/
lemma sphereParam_mem_sphere (θ φ : ℝ) : sphereParam θ φ ∈ S2 := by simp [norm_sphereParam]

/-- Continuity of `(θ, φ) ↦ sphereParam θ φ`. -/
theorem continuous_sphereParam : Continuous (fun p : ℝ × ℝ ↦ sphereParam p.1 p.2) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

/-- Colatitude bridge ($\psi = \pi / 2 - \varphi$). -/
theorem sphereParam_colatitude (θ ψ : ℝ) : sphereParam θ (π / 2 - ψ) =
    WithLp.toLp 2 ![Real.sin ψ * Real.cos θ, Real.sin ψ * Real.sin θ, Real.cos ψ] := by
  ext i; fin_cases i <;> simp [sphereParam, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Unit-sphere parametrization valued in `Metric.sphere 0 1`. -/
@[expose]
def sphereParamSphere (θ φ : ℝ) : S2 := ⟨sphereParam θ φ, sphereParam_mem_sphere θ φ⟩

/-- Coercion of `sphereParamSphere θ φ` to $\mathbb{R}^3$ equals `sphereParam θ φ`. -/
@[simp, grind =] lemma coe_sphereParamSphere (θ φ : ℝ) :
    (sphereParamSphere θ φ : E3) = sphereParam θ φ := rfl

/-- Continuity of `(θ, φ) ↦ sphereParamSphere θ φ`. -/
theorem continuous_sphereParamSphere : Continuous (fun p : ℝ × ℝ ↦ sphereParamSphere p.1 p.2) :=
  continuous_sphereParam.subtype_mk _

private lemma norm_eq_one_sq_sum {x : E3} (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x; rw [hx, one_pow, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private lemma sphereParam_arg_arcsin {x : E3} (hx : ‖x‖ = 1) (hxy : 0 < x 0 ^ 2 + x 1 ^ 2) :
    let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
    sphereParam (Complex.arg z) (Real.arcsin (x 2)) = x ∧
      Real.arcsin (x 2) ∈ Set.Ioo (-π / 2) (π / 2) := by
  intro z; have hsq := norm_eq_one_sq_sum hx
  have hx2 : x 2 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (by rw [← sq_lt_one_iff_abs_lt_one]; linarith)
  have hrad : x 0 ^ 2 + x 1 ^ 2 = 1 - x 2 ^ 2 := by linarith
  have hz_norm : ‖z‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I]
  have hsne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hxy).ne'
  refine ⟨?_, ⟨by rw [neg_div]; exact Real.neg_pi_div_two_lt_arcsin.mpr hx2.1,
    Real.arcsin_lt_pi_div_two.mpr hx2.2⟩⟩
  ext i; fin_cases i
  · change Real.cos (Real.arcsin (x 2)) * Real.cos (Complex.arg z) = x 0
    rw [Real.cos_arcsin, ← hrad, Complex.cos_arg (fun h0 ↦ hsne (by rw [← hz_norm, h0, norm_zero])),
      hz_norm]; simpa [z] using mul_div_cancel₀ (x 0) hsne
  · change Real.cos (Real.arcsin (x 2)) * Real.sin (Complex.arg z) = x 1
    rw [Real.cos_arcsin, ← hrad, Complex.sin_arg, hz_norm]
    simpa [z] using mul_div_cancel₀ (x 1) hsne
  · exact Real.sin_arcsin hx2.1.le hx2.2.le

/-- Surjectivity of `sphereParam` from $[-\pi, \pi] \times [-\pi/2, \pi/2]$ onto $\mathbb{S}^2$. -/
theorem exists_sphereParam_eq {x : E3} (hx : ‖x‖ = 1) :
    ∃ θ ∈ Set.Icc (-π) π, ∃ φ ∈ Set.Icc (-π / 2) (π / 2), sphereParam θ φ = x := by
  have hsq := norm_eq_one_sq_sum hx
  by_cases h0 : x 0 ^ 2 + x 1 ^ 2 = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by rw [← sq_le_one_iff_abs_le_one]; linarith)
    refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, Real.arcsin (x 2),
      ⟨by rw [neg_div]; exact Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩, ?_⟩
    have hrad : 1 - x 2 ^ 2 = 0 := by linarith
    ext i; fin_cases i <;> simp [Real.cos_arcsin, hrad, hx0, hx1, Real.sin_arcsin hx2.1 hx2.2]
  · obtain ⟨heq, hφ⟩ := sphereParam_arg_arcsin hx (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    exact ⟨_, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, _, ⟨hφ.1.le, hφ.2.le⟩, heq⟩

/-- Total surface measure of $\mathbb{S}^2 \subset \mathbb{R}^3$ is $4\pi$. -/
theorem toSphere_volume_fin_three_univ :
    (volume : Measure E3).toSphere Set.univ = ENNReal.ofReal (4 * π) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three,
    show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num, ENNReal.ofReal_one, one_pow,
    one_mul, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]; congr 1; ring

/-- Real-valued total surface measure of $\mathbb{S}^2 \subset \mathbb{R}^3$ is $4\pi$. -/
theorem toSphere_volume_fin_three_real_univ :
    (volume : Measure E3).toSphere.real Set.univ = 4 * π := by
  rw [Measure.real, toSphere_volume_fin_three_univ, ENNReal.toReal_ofReal (by positivity)]

/-- Surface-area weighted parameter measure $\cos\varphi\,d\theta\,d\varphi$. -/
@[expose]
def sphereParamMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2))).withDensity
    (fun p ↦ ENNReal.ofReal (Real.cos p.2))

/-- Evaluation of `sphereParamMeasure` on a measurable set. -/
theorem sphereParamMeasure_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    sphereParamMeasure s =
      ∫⁻ p in s ∩ (Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2)),
        ENNReal.ofReal (Real.cos p.2) := by
  dsimp only [sphereParamMeasure]
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]

private def sphericalConeFin3 (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 * Real.cos (v 2) * Real.cos (v 1),
    v 0 * Real.cos (v 2) * Real.sin (v 1), v 0 * Real.sin (v 2)]

private def sphericalConeJacobian (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos (v 2) * Real.cos (v 1) | 0, 1 => -(v 0 * Real.cos (v 2) * Real.sin (v 1))
    | 0, 2 => -(v 0 * Real.sin (v 2) * Real.cos (v 1)) | 1, 0 => Real.cos (v 2) * Real.sin (v 1)
    | 1, 1 => v 0 * Real.cos (v 2) * Real.cos (v 1)
    | 1, 2 => -(v 0 * Real.sin (v 2) * Real.sin (v 1))
    | 2, 0 => Real.sin (v 2) | 2, 1 => 0 | 2, 2 => v 0 * Real.cos (v 2)

private lemma hasFDerivAt_sphericalConeFin3 (v : Fin 3 → ℝ) :
    HasFDerivAt sphericalConeFin3
      (sphericalConeJacobian v).mulVecLin.toContinuousLinearMap v := by
  set L := (sphericalConeJacobian v).mulVecLin.toContinuousLinearMap
  rw [show L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp L from
    by ext w i; rfl, hasFDerivAt_pi]; intro i
  have hc (k : Fin 3) : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w k)
      (ContinuousLinearMap.proj (R := ℝ) k) v := hasFDerivAt_apply k v
  have hL (k : Fin 3) (f' : (Fin 3 → ℝ) →L[ℝ] ℝ)
      (h : ∀ w, f' w = (sphericalConeJacobian v).mulVec w k) :
      f' = (ContinuousLinearMap.proj (R := ℝ) k).comp L := ContinuousLinearMap.ext h
  fin_cases i
  · exact (((hc 0).mul ((Real.hasDerivAt_cos (v 2)).comp_hasFDerivAt v (hc 2))).mul
      ((Real.hasDerivAt_cos (v 1)).comp_hasFDerivAt v (hc 1))).congr_fderiv (hL 0 _ fun w ↦ by
        simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
          Pi.mul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          sphericalConeJacobian, Matrix.of_apply]
        ring)
  · exact (((hc 0).mul ((Real.hasDerivAt_cos (v 2)).comp_hasFDerivAt v (hc 2))).mul
      ((Real.hasDerivAt_sin (v 1)).comp_hasFDerivAt v (hc 1))).congr_fderiv (hL 1 _ fun w ↦ by
        simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
          Pi.mul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          sphericalConeJacobian, Matrix.of_apply]
        ring)
  · exact ((hc 0).mul ((Real.hasDerivAt_sin (v 2)).comp_hasFDerivAt v (hc 2))).congr_fderiv
      (hL 2 _ fun w ↦ by
        simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphericalConeJacobian,
          Matrix.of_apply]
        ring)

private lemma det_sphericalConeJacobian (v : Fin 3 → ℝ) :
    ((sphericalConeJacobian v).mulVecLin.toContinuousLinearMap).det =
      v 0 ^ 2 * Real.cos (v 2) := by
  rw [LinearMap.det_toContinuousLinearMap, Matrix.det_mulVecLin, Matrix.det_fin_three]
  simp only [sphericalConeJacobian, Matrix.of_apply]
  linear_combination v 0 ^ 2 * Real.cos (v 2) * (Real.cos (v 2) ^ 2 + Real.sin (v 2) ^ 2) *
    Real.cos_sq_add_sin_sq (v 1) + v 0 ^ 2 * Real.cos (v 2) * Real.cos_sq_add_sin_sq (v 2)

private def fin3MeasEquivProd : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma volume_preserving_fin3MeasEquivProd :
    MeasurePreserving fin3MeasEquivProd volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)

private lemma injOn_sphereParamSphere :
    Set.InjOn (fun p : ℝ × ℝ ↦ sphereParamSphere p.1 p.2)
      (Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2)) := by
  rintro ⟨θ₁, φ₁⟩ ⟨hθ₁, hφ₁⟩ ⟨θ₂, φ₂⟩ ⟨hθ₂, hφ₂⟩ heq
  have hval : sphereParam θ₁ φ₁ = sphereParam θ₂ φ₂ := congrArg Subtype.val heq
  have hφ : φ₁ = φ₂ := Real.strictMonoOn_sin.injOn ⟨by linarith [hφ₁.1], hφ₁.2.le⟩
    ⟨by linarith [hφ₂.1], hφ₂.2.le⟩ (by simpa using congrArg (fun x : E3 ↦ x 2) hval)
  subst hφ
  have hcp : 0 < Real.cos φ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ₁.1], hφ₁.2⟩
  have hc : Real.cos θ₁ = Real.cos θ₂ :=
    mul_left_cancel₀ hcp.ne' (by simpa using congrArg (fun x : E3 ↦ x 0) hval)
  have hs : Real.sin θ₁ = Real.sin θ₂ :=
    mul_left_cancel₀ hcp.ne' (by simpa using congrArg (fun x : E3 ↦ x 1) hval)
  have harg (θ : ℝ) (hθ : θ ∈ Set.Ioo (-π) π) :
      Complex.arg ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = θ := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
  exact Prod.ext (by rw [← harg θ₁ hθ₁, ← harg θ₂ hθ₂, hc, hs]) rfl

private lemma injOn_sphericalConeFin3 :
    Set.InjOn sphericalConeFin3 (fin3MeasEquivProd ⁻¹'
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2)))) := by
  rintro v ⟨hv0, hv1, hv2⟩ w ⟨hw0, hw1, hw2⟩ heq
  have hsm (u : Fin 3 → ℝ) : WithLp.toLp 2 (sphericalConeFin3 u) = u 0 • sphereParam (u 1) (u 2) :=
    by ext i; fin_cases i <;> simp [sphericalConeFin3, mul_assoc]
  have hnorm (u : Fin 3 → ℝ) (hu : 0 < u 0) : ‖WithLp.toLp 2 (sphericalConeFin3 u)‖ = u 0 := by
    rw [hsm, norm_smul, norm_sphereParam, mul_one, Real.norm_of_nonneg hu.le]
  have hr : v 0 = w 0 := by rw [← hnorm v hv0.1, ← hnorm w hw0.1, heq]
  have hp := injOn_sphereParamSphere (x₁ := (v 1, v 2)) (x₂ := (w 1, w 2)) ⟨hv1, hv2⟩ ⟨hw1, hw2⟩
    (Subtype.ext <| smul_right_injective E3 hv0.1.ne' (by
      change v 0 • sphereParam (v 1) (v 2) = v 0 • sphereParam (w 1) (w 2)
      rw [← hsm, heq, hsm, hr]))
  ext i; fin_cases i; · exact hr
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp

private lemma sphereParamSphere_image_open_eq :
    (fun p : ℝ × ℝ ↦ sphereParamSphere p.1 p.2) ''
        (Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2)) =
      {x : S2 | 0 < (x : E3) 0 ∨ (x : E3) 1 ≠ 0} := by
  ext x; constructor
  · rintro ⟨⟨θ, φ⟩, ⟨hθ, hφ⟩, rfl⟩
    have hcp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
    rcases eq_or_ne θ 0 with rfl | hθ0
    · left; simp [hcp]
    · right; exact mul_ne_zero hcp.ne' fun h0 ↦
        hθ0 ((Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).mp h0)
  · intro hx
    have hxy : 0 < (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 := by
      rcases hx with h0 | h1; · positivity
      · have := sq_pos_of_ne_zero h1; positivity
    obtain ⟨heq, hφ⟩ := sphereParam_arg_arcsin (norm_eq_of_mem_sphere x) hxy
    let z : ℂ := ((x : E3) 0 : ℂ) + ((x : E3) 1 : ℂ) * Complex.I
    exact ⟨(Complex.arg z, Real.arcsin ((x : E3) 2)),
      ⟨⟨Complex.neg_pi_lt_arg z, Complex.arg_lt_pi_iff.mpr ((by simpa [z] using hx :
        0 < z.re ∨ z.im ≠ 0).imp le_of_lt id)⟩, hφ⟩, Subtype.ext heq⟩

private lemma range_sphereParamSphere_open_compl_null :
    (volume : Measure E3).toSphere (((fun p : ℝ × ℝ ↦ sphereParamSphere p.1 p.2) ''
      (Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2)))ᶜ) = 0 := by
  let slit : Set S2 := {x | (x : E3) 1 = 0}
  have hslit_meas : MeasurableSet slit := measurableSet_eq_fun
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable.comp measurable_subtypeVal)
    measurable_const
  let K : Submodule ℝ E3 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
  have hK0 : (volume : Measure E3) (K : Set E3) = 0 := Measure.addHaar_submodule _ _ fun htop ↦ by
    have hv : WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ) ∈ K := by rw [htop]; trivial
    simp [K, LinearMap.mem_ker] at hv
  exact le_antisymm ((measure_mono (by
    rw [sphereParamSphere_image_open_eq]; intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt, Classical.not_not] at hx
    exact hx.2 : _ ⊆ slit)).trans (by
      rw [Measure.toSphere_apply' _ hslit_meas, le_antisymm ((measure_mono (by
        rintro y ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
        change r * (u : E3) 1 = 0; rw [show (u : E3) 1 = 0 from hu, mul_zero] :
        _ ⊆ (K : Set E3))).trans hK0.le) bot_le, mul_zero])) bot_le

/-- `sphereParamSphere` pushes `sphereParamMeasure` forward to `(volume : Measure E3).toSphere`. -/
theorem map_sphereParamSphere_eq_toSphere :
    sphereParamMeasure.map (fun p : ℝ × ℝ ↦ sphereParamSphere p.1 p.2) =
      (volume : Measure E3).toSphere := by
  let U : Set (ℝ × ℝ) := Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2)
  let ψ : ℝ × ℝ → S2 := fun p ↦ sphereParamSphere p.1 p.2
  have hψm : Measurable ψ := continuous_sphereParamSphere.measurable
  have hψUm : MeasurableSet (ψ '' U) := by
    rw [sphereParamSphere_image_open_eq]
    have hc (i : Fin 3) : Continuous (fun x : S2 ↦ (x : E3) i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtypeVal
    exact ((isOpen_lt continuous_const (hc 0)).union
      (isOpen_ne_fun (hc 1) continuous_const)).measurableSet
  ext A hA
  rw [Measure.map_apply hψm hA]
  dsimp only [sphereParamMeasure]
  rw [withDensity_apply _ (hψm hA), Measure.restrict_restrict (hψm hA)]
  set B : Set (ℝ × ℝ) := ψ ⁻¹' A ∩ U
  have hBm : MeasurableSet B := (hψm hA).inter (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [show (volume : Measure E3).toSphere A = (volume : Measure E3).toSphere (A ∩ ψ '' U) by
      rw [← measure_inter_add_sdiff A hψUm,
        le_antisymm ((measure_mono (Set.sdiff_subset_compl A (ψ '' U))).trans
          range_sphereParamSphere_open_compl_null.le) bot_le, add_zero],
    Measure.toSphere_apply' _ (hA.inter hψUm), finrank_euclideanSpace_fin]
  let S : Set (Fin 3 → ℝ) := fin3MeasEquivProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B)
  have hSm : MeasurableSet S := fin3MeasEquivProd.measurable (measurableSet_Ioo.prod hBm)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (sphericalConeFin3 '' S) =
      Set.Ioo (0 : ℝ) 1 • (((↑) : S2 → E3) '' (A ∩ ψ '' U)) := by
    ext z; constructor
    · rintro ⟨v, ⟨hr, hvA, hvU⟩, hvz⟩
      refine ⟨v 0, hr, (ψ (v 1, v 2) : E3), ⟨ψ (v 1, v 2), ⟨hvA, ⟨(v 1, v 2), hvU, rfl⟩⟩, rfl⟩, ?_⟩
      ext i; have hi := congrFun hvz i
      fin_cases i <;> simpa [ψ, sphericalConeFin3, mul_assoc] using hi
    · rintro ⟨r, hr, _, ⟨u, ⟨huA, ⟨p, hpU, rfl⟩⟩, rfl⟩, rfl⟩
      refine ⟨![r, p.1, p.2], ⟨hr, huA, hpU⟩, ?_⟩
      ext i; fin_cases i <;> simp [ψ, sphericalConeFin3, mul_assoc]
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
  have hlint : volume (sphericalConeFin3 '' S) =
      ∫⁻ v in S, ENNReal.ofReal (v 0 ^ 2 * Real.cos (v 2)) := by
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
      (fun v _ ↦ (hasFDerivAt_sphericalConeFin3 v).hasFDerivWithinAt)
      (injOn_sphericalConeFin3.mono (Set.preimage_mono
        (Set.prod_mono Subset.rfl inter_subset_right))) (fun _ ↦ (1 : ℝ≥0∞))
    rw [setLIntegral_one] at h1; rw [h1]
    refine setLIntegral_congr_fun hSm fun v hv ↦ ?_
    have hv2 : v 2 ∈ Set.Ioo (-π / 2) (π / 2) := hv.2.2.2
    have hcp : 0 < Real.cos (v 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hv2.1], hv2.2⟩
    rw [det_sphericalConeJacobian, mul_one, abs_of_nonneg (mul_nonneg (sq_nonneg _) hcp.le)]
  have hprod : ∫⁻ v in S, ENNReal.ofReal (v 0 ^ 2 * Real.cos (v 2)) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) *
        ∫⁻ p in B, ENNReal.ofReal (Real.cos p.2) := by
    change ∫⁻ v in fin3MeasEquivProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B), _ = _
    rw [show (fun v : Fin 3 → ℝ ↦ ENNReal.ofReal (v 0 ^ 2 * Real.cos (v 2))) = fun v ↦
        ENNReal.ofReal ((fin3MeasEquivProd v).1 ^ 2) *
          ENNReal.ofReal (Real.cos (fin3MeasEquivProd v).2.2) from
        funext fun v ↦ ENNReal.ofReal_mul (sq_nonneg _),
      volume_preserving_fin3MeasEquivProd.setLIntegral_comp_preimage_emb
        fin3MeasEquivProd.measurableEmbedding
        (fun q : ℝ × (ℝ × ℝ) ↦ ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Real.cos q.2.2))
        (Set.Ioo (0 : ℝ) 1 ×ˢ B), Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_mul (f := fun r : ℝ ↦ ENNReal.ofReal (r ^ 2))
      (g := fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.cos p.2)) (by fun_prop) (by fun_prop)
  have hrad : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((continuous_pow 2).integrableOn_Ioc (a := (0 : ℝ)) (b := 1))
        (ae_of_all _ fun r ↦ sq_nonneg r),
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  rw [hlint, hprod, hrad, ← mul_assoc,
    show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, ENNReal.ofReal_one, one_mul]

/-- Iterated spherical-coordinate integral formula on $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
theorem integral_toSphere_fin_three {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : S2 → F} (hf : Integrable f (volume : Measure E3).toSphere) :
    ∫ x : S2, f x ∂(volume : Measure E3).toSphere =
      ∫ φ in (-π / 2)..(π / 2), Real.cos φ • ∫ θ in (-π)..π, f (sphereParamSphere θ φ) := by
  let U : Set (ℝ × ℝ) := Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2)
  have hUm : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  let ψ : ℝ × ℝ → S2 := fun p ↦ sphereParamSphere p.1 p.2
  have hψm : Measurable ψ := continuous_sphereParamSphere.measurable
  have hf_map : Integrable f (sphereParamMeasure.map ψ) := by
    rwa [map_sphereParamSphere_eq_toSphere]
  have hdm : Measurable fun p : ℝ × ℝ ↦ Real.toNNReal (Real.cos p.2) := by fun_prop
  have hcos : ∀ p ∈ U, Real.toNNReal (Real.cos p.2) • f (ψ p) = Real.cos p.2 • f (ψ p) :=
    fun p hp ↦ by
      have hcp : 0 < Real.cos p.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1], hp.2.2⟩
      simp [NNReal.smul_def, Real.coe_toNNReal _ hcp.le]
  have hf_prod : Integrable (fun p : ℝ × ℝ ↦ Real.cos p.2 • f (ψ p)) (volume.restrict U) := by
    have hp := (integrable_map_measure hf_map.aestronglyMeasurable hψm.aemeasurable).mp hf_map
    dsimp only [sphereParamMeasure] at hp
    refine ((integrable_withDensity_iff_integrable_smul hdm).mp
      (by simpa only [ENNReal.ofReal] using hp)).congr ?_
    filter_upwards [ae_restrict_mem hUm] with p hp using hcos p hp
  rw [← map_sphereParamSphere_eq_toSphere,
    integral_map hψm.aemeasurable hf_map.aestronglyMeasurable]
  dsimp only [sphereParamMeasure]
  rw [show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.cos p.2)) =
      fun p ↦ (Real.toNNReal (Real.cos p.2) : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hdm (fun p ↦ f (ψ p)), setIntegral_congr_fun hUm hcos]
  rw [show volume.restrict U =
      (volume.restrict (Set.Ioo (-π) π)).prod (volume.restrict (Set.Ioo (-π / 2) (π / 2)))
    by rw [Measure.volume_eq_prod, Measure.prod_restrict]] at hf_prod ⊢
  rw [integral_prod_symm _ hf_prod, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  dsimp only; rw [integral_smul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- Real-valued ambient-function form of
`PaperLib.SphericalHarmonic.integral_toSphere_fin_three`. -/
theorem integral_toSphere_fin_three_real {f : E3 → ℝ}
    (hf : Integrable (fun x : S2 ↦ f (x : E3)) (volume : Measure E3).toSphere) :
    ∫ x : S2, f (x : E3) ∂(volume : Measure E3).toSphere =
      ∫ φ in (-π / 2)..(π / 2), Real.cos φ * ∫ θ in (-π)..π, f (sphereParam θ φ) := by
  simpa only [smul_eq_mul, coe_sphereParamSphere] using integral_toSphere_fin_three hf

/-- Bridge between $\mathbb{S}^2$ surface-measure integration and `sphericalInnerReal` in
colatitude $\psi = \pi / 2 - \varphi$. -/
theorem integral_toSphere_fin_three_mul_eq_sphericalInnerReal {f g : E3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x : S2, f (x : E3) * g (x : E3) ∂(volume : Measure E3).toSphere =
      sphericalInnerReal (fun θ ψ ↦ f (sphereParam θ (π / 2 - ψ)))
        (fun θ ψ ↦ g (sphereParam θ (π / 2 - ψ))) := by
  rw [integral_toSphere_fin_three_real (f := fun y : E3 ↦ f y * g y)
    (((hf.comp continuous_subtypeVal).mul
      (hg.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), sphericalInnerReal_def]
  have hazim (φ : ℝ) : ∫ θ in (-π)..π, f (sphereParam θ φ) * g (sphereParam θ φ) =
      ∫ θ in (0 : ℝ)..(2 * π), f (sphereParam θ φ) * g (sphereParam θ φ) := by
    have hper : Function.Periodic (fun θ ↦ f (sphereParam θ φ) * g (sphereParam θ φ)) (2 * π) :=
      fun θ ↦ by
        dsimp only; rw [show sphereParam (θ + 2 * π) φ = sphereParam θ φ by
          ext i; fin_cases i <;> simp [sphereParam, Real.cos_add_two_pi, Real.sin_add_two_pi]]
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0
  simp_rw [hazim]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
    (fun φ : ℝ ↦ Real.cos φ * ∫ θ in (0 : ℝ)..(2 * π), f (sphereParam θ φ) * g (sphereParam θ φ))
    (π / 2)
  rw [sub_zero, show π / 2 - π = -π / 2 by ring] at hsub; rw [← hsub]
  exact intervalIntegral.integral_congr fun ψ _ ↦ by rw [Real.cos_pi_div_two_sub, mul_comm]

/-- Open spherical latitude-longitude box $|\varphi| < a \land |\theta| < b$ on $\mathbb{S}^2$. -/
@[expose]
def sphereBoxOpen (a b : ℝ) : Set S2 :=
  {x | |(x : E3) 2| < Real.sin a ∧
    Real.cos b * Real.sqrt ((x : E3) 0 ^ 2 + (x : E3) 1 ^ 2) < (x : E3) 0}

/-- Membership characterization for `sphereBoxOpen a b`. -/
@[grind =] lemma mem_sphereBoxOpen_iff (a b : ℝ) (x : S2) :
    x ∈ sphereBoxOpen a b ↔ |(x : E3) 2| < Real.sin a ∧
      Real.cos b * Real.sqrt ((x : E3) 0 ^ 2 + (x : E3) 1 ^ 2) < (x : E3) 0 := Iff.rfl

/-- `sphereBoxOpen a b` is an open subset of $\mathbb{S}^2$. -/
lemma isOpen_sphereBoxOpen (a b : ℝ) : IsOpen (sphereBoxOpen a b) := by
  have hc (i : Fin 3) : Continuous (fun x : S2 ↦ (x : E3) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtypeVal
  exact (isOpen_lt (hc 2).abs continuous_const).inter
    (isOpen_lt (continuous_const.mul (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt) (hc 0))

/-- Angular characterization of `sphereBoxOpen a b` on $(-\pi, \pi) \times (-\pi/2, \pi/2)$. -/
theorem sphereParamSphere_mem_sphereBoxOpen_iff {a b θ φ : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ π / 2) (hb0 : 0 ≤ b) (hb : b ≤ π)
    (hθ : θ ∈ Set.Ioo (-π) π) (hφ : φ ∈ Set.Ioo (-π / 2) (π / 2)) :
    sphereParamSphere θ φ ∈ sphereBoxOpen a b ↔ |θ| < b ∧ |φ| < a := by
  have hcp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
  have hrad : Real.sqrt ((sphereParam θ φ 0) ^ 2 + (sphereParam θ φ 1) ^ 2) = Real.cos φ := by
    simp only [sphereParam_zero, sphereParam_one]
    rw [show (Real.cos φ * Real.cos θ) ^ 2 + (Real.cos φ * Real.sin θ) ^ 2 =
        Real.cos φ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hcp.le]
  have hlat : |Real.sin φ| < Real.sin a ↔ |φ| < a := by
    rw [show |Real.sin φ| = Real.sin |φ| by
      rcases le_total 0 φ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [hφ.2, Real.pi_pos]))]
      · rw [abs_of_nonpos h0, ← abs_neg, ← Real.sin_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ.1, Real.pi_pos]))]]
    exact Real.strictMonoOn_sin.lt_iff_lt
      ⟨by linarith [abs_nonneg φ, Real.pi_pos], (abs_lt.mpr ⟨by linarith [hφ.1], hφ.2⟩).le⟩
      ⟨by linarith [Real.pi_pos], ha⟩
  have haz : Real.cos b * Real.cos φ < Real.cos φ * Real.cos θ ↔ |θ| < b := by
    rw [mul_comm (Real.cos b) (Real.cos φ), mul_lt_mul_iff_right₀ hcp, ← Real.cos_abs θ]
    exact Real.strictAntiOn_cos.lt_iff_gt ⟨hb0, hb⟩ ⟨abs_nonneg θ, (abs_lt.mpr hθ).le⟩
  rw [mem_sphereBoxOpen_iff, coe_sphereParamSphere, hrad, sphereParam_two, sphereParam_zero,
    hlat, haz, and_comm]

/-- Surface integral of $1_{|\varphi| < a \land |\theta| < b}$ on $\mathbb{S}^2$ equals
$4 b \sin a$ ($0 \le a \le \pi / 2$, $0 \le b \le \pi$). -/
theorem integral_indicator_sphereBoxOpen {a b : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ π / 2) (hb0 : 0 ≤ b) (hb : b ≤ π) :
    ∫ x : S2, (sphereBoxOpen a b).indicator (fun _ ↦ (1 : ℝ)) x
      ∂(volume : Measure E3).toSphere = 4 * b * Real.sin a := by
  have hm := (isOpen_sphereBoxOpen a b).measurableSet
  rw [integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one, Measure.real,
    ← map_sphereParamSphere_eq_toSphere,
    Measure.map_apply continuous_sphereParamSphere.measurable hm]
  dsimp only [sphereParamMeasure]
  rw [withDensity_apply _ (continuous_sphereParamSphere.measurable hm),
    Measure.restrict_restrict (continuous_sphereParamSphere.measurable hm)]
  have hpre : (fun p : ℝ × ℝ ↦ sphereParamSphere p.1 p.2) ⁻¹' sphereBoxOpen a b ∩
      (Set.Ioo (-π) π ×ˢ Set.Ioo (-π / 2) (π / 2)) = Set.Ioo (-b) b ×ˢ Set.Ioo (-a) a := by
    ext ⟨θ, φ⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    refine ⟨fun ⟨h, hθ, hφ⟩ ↦ let ⟨h1, h2⟩ :=
        (sphereParamSphere_mem_sphereBoxOpen_iff ha0 ha hb0 hb hθ hφ).mp h
        ⟨abs_lt.mp h1, abs_lt.mp h2⟩, fun ⟨hθ, hφ⟩ ↦ ?_⟩
    have hθU : θ ∈ Set.Ioo (-π) π := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hφU : φ ∈ Set.Ioo (-π / 2) (π / 2) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    exact ⟨(sphereParamSphere_mem_sphereBoxOpen_iff ha0 ha hb0 hb hθU hφU).mpr
      ⟨abs_lt.mpr hθ, abs_lt.mpr hφ⟩, hθU, hφU⟩
  have hlat : ∫⁻ φ in Set.Ioo (-a) a, ENNReal.ofReal (Real.cos φ) =
      ENNReal.ofReal (2 * Real.sin a) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (Real.continuous_cos.integrableOn_Ioc)]
    · rw [← intervalIntegral.integral_of_le (by linarith), integral_cos, Real.sin_neg]
      congr 1; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hsin_nn : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict,
    show ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.cos p.2)
        ∂((volume.restrict (Set.Ioo (-b) b)).prod (volume.restrict (Set.Ioo (-a) a))) =
        volume (Set.Ioo (-b) b) * ENNReal.ofReal (2 * Real.sin a) by
      rw [← hlat]; simpa only [one_mul, lintegral_const, Measure.restrict_apply_univ] using
        lintegral_prod_mul (μ := volume.restrict (Set.Ioo (-b) b))
          (ν := volume.restrict (Set.Ioo (-a) a)) (f := fun _ : ℝ ↦ (1 : ℝ≥0∞))
          (g := fun φ : ℝ ↦ ENNReal.ofReal (Real.cos φ)) (by fun_prop) (by fun_prop),
    Real.volume_Ioo, show b - -b = 2 * b by ring, ← ENNReal.ofReal_mul (by linarith),
    ENNReal.toReal_ofReal (mul_nonneg (by linarith) (mul_nonneg (by norm_num) hsin_nn))]; ring

/-! ## Section 3: Real Tesseral Spherical Harmonics -/

/-- $L^2(\mathbb{S}^2)$-orthonormal real tesseral spherical harmonic $Y_{n, m}(\theta, \psi)$
($\theta$ azimuth, $\psi \in [0, \pi]$ colatitude). -/
@[expose]
def realTesseralHarmonic (n : ℕ) (m : ℤ) (θ ψ : ℝ) : ℝ :=
  if m < 0 then Real.sqrt 2 * (-1 : ℝ) ^ m * sphericalHarmonicIm n (-m) θ ψ
  else if m = 0 then sphericalHarmonicRe n 0 θ ψ
  else Real.sqrt 2 * (-1 : ℝ) ^ m * sphericalHarmonicRe n m θ ψ

/-- Zonal ($m = 0$) evaluation of `realTesseralHarmonic`. -/
@[simp, grind =] theorem realTesseralHarmonic_zero_right (n : ℕ) (θ ψ : ℝ) :
    realTesseralHarmonic n 0 θ ψ = sphericalHarmonicRe n 0 θ ψ := by
  simp [realTesseralHarmonic]

/-- Negative-order ($m < 0$) evaluation of `realTesseralHarmonic`. -/
theorem realTesseralHarmonic_of_neg (n : ℕ) {m : ℤ} (hm : m < 0) (θ ψ : ℝ) :
    realTesseralHarmonic n m θ ψ =
      Real.sqrt 2 * (-1 : ℝ) ^ m * sphericalHarmonicIm n (-m) θ ψ := by
  simp [realTesseralHarmonic, hm]

/-- Positive-order ($0 < m$) evaluation of `realTesseralHarmonic`. -/
theorem realTesseralHarmonic_of_pos (n : ℕ) {m : ℤ} (hm : 0 < m) (θ ψ : ℝ) :
    realTesseralHarmonic n m θ ψ =
      Real.sqrt 2 * (-1 : ℝ) ^ m * sphericalHarmonicRe n m θ ψ := by
  simp [realTesseralHarmonic, not_lt.mpr hm.le, hm.ne']

/-- Vanishing of `realTesseralHarmonic` for `m < -(n : ℤ)`. -/
@[simp, grind =] theorem realTesseralHarmonic_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (θ ψ : ℝ) : realTesseralHarmonic n m θ ψ = 0 := by
  rw [realTesseralHarmonic_of_neg n (by omega), sphericalHarmonicIm_eq_zero_of_gt (by omega),
    mul_zero]

/-- Vanishing of `realTesseralHarmonic` for `(n : ℤ) < m`. -/
@[simp, grind =] theorem realTesseralHarmonic_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (θ ψ : ℝ) : realTesseralHarmonic n m θ ψ = 0 := by
  rw [realTesseralHarmonic_of_pos n (by omega), sphericalHarmonicRe_eq_zero_of_gt hm, mul_zero]

private lemma realTesseralHarmonic_eq_scale (n : ℕ) (m : ℤ) :
    realTesseralHarmonic n m =
      fun θ ψ ↦ (if m = 0 then 1 else Real.sqrt 2 * (-1 : ℝ) ^ m) *
        (if m < 0 then sphericalHarmonicIm n (-m) θ ψ else sphericalHarmonicRe n m θ ψ) := by
  ext θ ψ; rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [realTesseralHarmonic_of_neg n hm, hm.ne, hm]
  · simp
  · simp [realTesseralHarmonic_of_pos n hm, hm.ne', not_lt.mpr hm.le]

/-- Full $L^2(\mathbb{S}^2)$ Kronecker-delta orthonormality of `realTesseralHarmonic`. -/
theorem sphericalInnerReal_realTesseralHarmonic {n₁ n₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (n₁ : ℤ)) (hm₂ : |m₂| ≤ (n₂ : ℤ)) :
    sphericalInnerReal (realTesseralHarmonic n₁ m₁) (realTesseralHarmonic n₂ m₂) =
      if (n₁, m₁) = (n₂, m₂) then 1 else 0 := by
  have hsq (m : ℤ) : (Real.sqrt 2 * (-1 : ℝ) ^ m) * (Real.sqrt 2 * (-1 : ℝ) ^ m) = 2 := by
    have h1 : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_zpow]; norm_num
    linear_combination ((-1 : ℝ) ^ m) ^ 2 * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2) + 2 * h1
  rw [realTesseralHarmonic_eq_scale n₁ m₁, realTesseralHarmonic_eq_scale n₂ m₂,
    sphericalInnerReal_const_mul]
  rcases lt_or_ge m₁ 0 with h₁ | h₁ <;> rcases lt_or_ge m₂ 0 with h₂ | h₂
  · simp only [h₁, h₂, ↓reduceIte, h₁.ne, h₂.ne]
    by_cases heq : (n₁, m₁) = (n₂, m₂)
    · rw [ite_eq_left heq]; rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      rw [sphericalInnerReal_im_self (by rwa [abs_neg]) (by omega), hsq]; norm_num
    · rw [ite_eq_right heq]; by_cases hm : m₁ = m₂
      · subst hm
        rw [sphericalInnerReal_im_im_of_ne_degree (-m₁) (fun hn ↦ heq (Prod.ext hn rfl)), mul_zero]
      · rw [sphericalInnerReal_im_im_of_abs_ne n₁ n₂
          (by rw [abs_of_pos (by omega), abs_of_pos (by omega)]; omega), mul_zero]
  · simp only [h₁, not_lt.mpr h₂, ↓reduceIte]
    rw [sphericalInnerReal_comm, sphericalInnerReal_re_im, mul_zero,
      ite_eq_right (fun h ↦ by have := (Prod.ext_iff.mp h).2; omega)]
  · simp only [not_lt.mpr h₁, h₂, ↓reduceIte]
    rw [sphericalInnerReal_re_im, mul_zero,
      ite_eq_right (fun h ↦ by have := (Prod.ext_iff.mp h).2; omega)]
  · simp only [not_lt.mpr h₁, not_lt.mpr h₂, ↓reduceIte]
    by_cases heq : (n₁, m₁) = (n₂, m₂)
    · rw [ite_eq_left heq]; rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      by_cases hm0 : m₁ = 0
      · subst hm0; rw [ite_eq_left rfl, mul_one, one_mul]
        exact (sphericalInnerReal_re_self (n := n₁) (m := 0) (by simp)).trans (ite_eq_left rfl)
      · rw [ite_eq_right hm0, sphericalInnerReal_re_self hm₁, ite_eq_right hm0, hsq]; norm_num
    · rw [ite_eq_right heq]; by_cases hm : m₁ = m₂
      · subst hm
        rw [sphericalInnerReal_re_re_of_ne_degree m₁ (fun hn ↦ heq (Prod.ext hn rfl)), mul_zero]
      · rw [sphericalInnerReal_re_re_of_abs_ne n₁ n₂
          (by rw [abs_of_nonneg h₁, abs_of_nonneg h₂]; exact hm), mul_zero]

end PaperLib.SphericalHarmonic

end
