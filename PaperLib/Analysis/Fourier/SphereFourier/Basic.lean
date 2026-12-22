module

public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Fourier Transform of the Uniform Sphere Measure and Exact Bessel Representation

This module defines the Euclidean Fourier transform `MeasureTheory.sphereMeasureFourier` of the
normalized uniform probability measure `TauCeti.Probability.uniformSphereMeasure` on the unit
sphere $S^{d - 1} \subset \mathbb{R}^d$, establishes its orthogonal invariance, antipodal parity,
reality, cosine integral formula, $C^\infty$ smoothness, and sharp uniform operator-norm derivative
bounds $\lVert D^k \widehat{\sigma}_d(\xi) \rVert \le (2\pi)^k$, proves the exact radial Bessel
identity for $d \ge 2$ together with global stationary-phase decay
$\lvert \widehat{\sigma}_d(\xi) \rvert \le C (1 + \lVert \xi \rVert)^{-(d - 1) / 2}$, and evaluates
the low-dimensional circle and sphere formulas in dimensions $d = 2$ and $d = 3$.

## Main declarations

* `MeasureTheory.sphereMeasureFourier`, `MeasureTheory.sphereMeasureFourier_zero`,
  `MeasureTheory.norm_sphereMeasureFourier_le_one`,
  `MeasureTheory.sphereMeasureFourier_comp_linearIsometryEquiv`,
  `MeasureTheory.sphereMeasureFourier_eq_of_norm_eq`, `MeasureTheory.sphereMeasureFourier_neg`,
  `MeasureTheory.sphereMeasureFourier_im_eq_zero`,
  `MeasureTheory.sphereMeasureFourier_eq_integral_cos`.
* `MeasureTheory.contDiff_sphereMeasureFourier`,
  `MeasureTheory.iteratedFDeriv_sphereMeasureFourier_apply`,
  `MeasureTheory.norm_iteratedFDeriv_sphereMeasureFourier_le`,
  `MeasureTheory.exists_norm_iteratedFDeriv_sphereMeasureFourier_le`.
* `MeasureTheory.sphereMeasureFourier_eq_besselJ`,
  `MeasureTheory.exists_norm_sphereMeasureFourier_le`.
* `MeasureTheory.sphereMeasureFourier_two`, `MeasureTheory.sphereMeasureFourier_three`,
  `MeasureTheory.sphereMeasureFourier_three_half_single_eq_zero`.
-/

public section

noncomputable section

open Filter Set Complex
open scoped Nat Topology Real ContDiff ComplexConjugate ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Definition, invariance, reality, smoothness, and uniform derivative bounds -/

/-- The Euclidean Fourier transform
`∫_{S^{d - 1}} exp(-2 π i ⟪ξ, y⟫) dσ_d(y)` of the normalized uniform measure on the unit sphere in
`EuclideanSpace ℝ (Fin d)`. -/
def sphereMeasureFourier (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

/-- Unfolding formula for `MeasureTheory.sphereMeasureFourier`. -/
theorem sphereMeasureFourier_def (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereMeasureFourier d ξ =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by rfl

private lemma norm_exp_neg_two_pi_I_mul_real (s : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]

/-- The Fourier character `y ↦ exp(-2 π i ⟪ξ, y⟫)` is integrable with respect to
`uniformSphereMeasure` in every dimension `d : ℕ`. -/
theorem integrable_exp_inner_uniformSphereMeasure_complex (d : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ ?_)
  exact (norm_exp_neg_two_pi_I_mul_real _).le

/-- In dimension zero, the unit sphere is empty and `sphereMeasureFourier 0` vanishes. -/
@[simp, grind =]
theorem sphereMeasureFourier_zero_dim (ξ : EuclideanSpace ℝ (Fin 0)) :
    sphereMeasureFourier 0 ξ = 0 := by
  have hempty : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
    refine ⟨fun y ↦ ?_⟩
    have hy : ‖(y : EuclideanSpace ℝ (Fin 0))‖ = 1 := by simp
    have h0 : (y : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero] at hy
    exact zero_ne_one hy
  rw [sphereMeasureFourier_def, integral_of_isEmpty]

/-- For every positive dimension `0 < d`, `sphereMeasureFourier d 0 = 1`. -/
theorem sphereMeasureFourier_zero {d : ℕ} (hd : 0 < d) :
    sphereMeasureFourier d 0 = 1 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  rw [sphereMeasureFourier_def]
  simp only [inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero, integral_const,
    probReal_univ, one_smul]

@[simp, grind =]
theorem sphereMeasureFourier_succ_zero (d : ℕ) :
    sphereMeasureFourier (d + 1) 0 = 1 :=
  sphereMeasureFourier_zero (Nat.succ_pos d)

/-- Uniform $L^\infty$ bound `‖sphereMeasureFourier d ξ‖ ≤ 1` in all dimensions `d : ℕ`. -/
theorem norm_sphereMeasureFourier_le_one (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖sphereMeasureFourier d ξ‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    rw [sphereMeasureFourier_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_exp_neg_two_pi_I_mul_real]
    simp

/-- **Orthogonal invariance**: `sphereMeasureFourier d` is invariant under every linear isometric
equivalence of `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem sphereMeasureFourier_comp_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereMeasureFourier d (U ξ) = sphereMeasureFourier d ξ := by
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hg : Measurable g := U.continuous.measurable.subtype_map _
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map g =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    U.map_uniformSphereMeasure
  calc
    sphereMeasureFourier d (U ξ)
      = ∫ y, Complex.exp (-2 * Real.pi * Complex.I * ⟪U ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map g) := by
          rw [hmap, sphereMeasureFourier_def]
    _ = sphereMeasureFourier d ξ := by
          rw [integral_map hg.aemeasurable (by fun_prop), sphereMeasureFourier_def]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hinner : ⟪U ξ, (g y : EuclideanSpace ℝ (Fin d))⟫_ℝ =
              ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
            U.inner_map_map ξ (y : EuclideanSpace ℝ (Fin d))
          rw [hinner]

/-- **Radial invariance**: `sphereMeasureFourier d` depends only on `‖ξ‖`. -/
theorem sphereMeasureFourier_eq_of_norm_eq {d : ℕ} {ξ η : EuclideanSpace ℝ (Fin d)}
    (h : ‖ξ‖ = ‖η‖) :
    sphereMeasureFourier d ξ = sphereMeasureFourier d η := by
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Submodule.reflection (ℝ ∙ (ξ - η))ᗮ
  have hU : U ξ = η := Submodule.reflection_sub h
  rw [← hU, sphereMeasureFourier_comp_linearIsometryEquiv]

/-- **Antipodal parity**: `sphereMeasureFourier d (-ξ) = sphereMeasureFourier d ξ`. -/
@[simp, grind =]
theorem sphereMeasureFourier_neg (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereMeasureFourier d (-ξ) = sphereMeasureFourier d ξ :=
  sphereMeasureFourier_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) ξ

/-- `sphereMeasureFourier d ξ` is fixed by complex conjugation. -/
@[simp, grind =]
theorem conj_sphereMeasureFourier (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    conj (sphereMeasureFourier d ξ) = sphereMeasureFourier d ξ := by
  calc
    conj (sphereMeasureFourier d ξ)
      = ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          conj (Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
          rw [sphereMeasureFourier_def, ← integral_conj]
    _ = sphereMeasureFourier d (-ξ) := by
          rw [sphereMeasureFourier_def]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_mul, map_neg, conj_ofNat, conj_ofReal, conj_I, inner_neg_left, ofReal_neg]
          ring
    _ = sphereMeasureFourier d ξ := sphereMeasureFourier_neg d ξ

/-- **Reality**: the imaginary part of `sphereMeasureFourier d ξ` vanishes identically. -/
@[simp, grind =]
theorem sphereMeasureFourier_im_eq_zero (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (sphereMeasureFourier d ξ).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_sphereMeasureFourier d ξ)

/-- Real-part reconstruction `((sphereMeasureFourier d ξ).re : ℂ) = sphereMeasureFourier d ξ`. -/
theorem ofReal_re_sphereMeasureFourier (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ((sphereMeasureFourier d ξ).re : ℂ) = sphereMeasureFourier d ξ :=
  Complex.conj_eq_iff_re.mp (conj_sphereMeasureFourier d ξ)

/-- Cosine integral representation of `sphereMeasureFourier d ξ`. -/
theorem sphereMeasureFourier_eq_integral_cos (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereMeasureFourier d ξ =
      ((∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Real.cos (2 * Real.pi * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) : ℝ) : ℂ) := by
  rw [← ofReal_re_sphereMeasureFourier, sphereMeasureFourier_def]
  congr 1
  have hcomm := Complex.reCLM.integral_comp_comm
    (integrable_exp_inner_uniformSphereMeasure_complex d ξ)
  change (Complex.reCLM (∫ y, _ ∂_)) = _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  change (Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)).re = _
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ : ℂ) =
      ((-2 * Real.pi * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re,
    show -2 * Real.pi * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      -(2 * Real.pi * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) by ring,
    Real.cos_neg]

private lemma memLp_id_map_uniformSphereMeasure (d k : ℕ) :
    MemLp id k
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) := by
  have hmeas : Measurable (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)) :=
    measurable_subtypeVal
  have : IsFiniteMeasure
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) :=
    Measure.isFiniteMeasure_map _ _
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  exact (ae_map_iff hmeas.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
    (Eventually.of_forall fun y ↦ by simp)

private lemma sphereMeasureFourier_eq_charFun (d : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sphereMeasureFourier d ξ =
      charFun
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val)
        ((-2 * Real.pi) • ξ) := by
  rw [charFun_apply, integral_map measurable_subtypeVal.aemeasurable (by fun_prop),
    sphereMeasureFourier_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  congr 1
  rw [inner_smul_right, real_inner_comm]
  push_cast
  ring

/-- `sphereMeasureFourier d` is $C^\infty$-smooth on all of `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem contDiff_sphereMeasureFourier (d : ℕ) :
    ContDiff ℝ ∞ (sphereMeasureFourier d) := by
  have : IsFiniteMeasure
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) :=
    Measure.isFiniteMeasure_map _ _
  have hchar : ContDiff ℝ ∞
      (charFun ((TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin d))).map Subtype.val)) :=
    contDiff_charFun' (memLp_id_map_uniformSphereMeasure d)
  have hfun : sphereMeasureFourier d =
      fun ξ ↦ charFun
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val)
        ((-2 * Real.pi) • ξ) :=
    funext (sphereMeasureFourier_eq_charFun d)
  rw [hfun]
  exact hchar.comp (contDiff_id.const_smul (-2 * Real.pi))

/-- `sphereMeasureFourier d` is differentiable everywhere on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem differentiable_sphereMeasureFourier (d : ℕ) :
    Differentiable ℝ (sphereMeasureFourier d) :=
  (contDiff_sphereMeasureFourier d).differentiable (by simp)

/-- `sphereMeasureFourier d` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_sphereMeasureFourier (d : ℕ) :
    Continuous (sphereMeasureFourier d) :=
  (contDiff_sphereMeasureFourier d).continuous

/-- Explicit $k$-th Fréchet derivative of `sphereMeasureFourier d` as an oscillatory moment
integral over the unit sphere. -/
theorem iteratedFDeriv_sphereMeasureFourier_apply (d k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ k (sphereMeasureFourier d) ξ v =
      (-2 * Real.pi * Complex.I) ^ k *
        ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∏ i, (⟪(y : EuclideanSpace ℝ (Fin d)), v i⟫_ℝ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let μ := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hfun : sphereMeasureFourier d = fun η ↦ charFun μ ((-2 * Real.pi) • η) :=
    funext (sphereMeasureFourier_eq_charFun d)
  have hchar : ContDiff ℝ k (charFun μ) :=
    contDiff_charFun (memLp_id_map_uniformSphereMeasure d k)
  have hsmul : iteratedFDeriv ℝ k (fun η ↦ charFun μ ((-2 * Real.pi) • η)) ξ =
      (-2 * Real.pi) ^ k • iteratedFDeriv ℝ k (charFun μ) ((-2 * Real.pi) • ξ) :=
    congrFun (iteratedFDeriv_comp_const_smul (i := k) (-2 * Real.pi) hchar) ξ
  rw [hfun, hsmul, smul_apply, Complex.real_smul,
    iteratedFDeriv_charFun (memLp_id_map_uniformSphereMeasure d k) v,
    integral_map measurable_subtypeVal.aemeasurable (by fun_prop), ← mul_assoc,
    show (((-2 * Real.pi) ^ k : ℝ) : ℂ) * Complex.I ^ k = (-2 * Real.pi * Complex.I) ^ k by
      push_cast; ring]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ofReal_prod]
  congr 2
  rw [inner_smul_right, real_inner_comm]
  push_cast
  ring

/-- **Sharp uniform derivative bound**: for all `d, k : ℕ` and `ξ : EuclideanSpace ℝ (Fin d)`,
`‖iteratedFDeriv ℝ k (sphereMeasureFourier d) ξ‖ ≤ (2 * π) ^ k`. -/
theorem norm_iteratedFDeriv_sphereMeasureFourier_le (d k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (sphereMeasureFourier d) ξ‖ ≤ (2 * Real.pi) ^ k := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_sphereMeasureFourier_apply, norm_mul, norm_pow,
    show ‖-2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_two,
        Complex.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
      refine ⟨fun y ↦ ?_⟩
      have hy : ‖(y : EuclideanSpace ℝ (Fin 0))‖ = 1 := by simp
      rw [Subsingleton.elim (y : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hy
      exact zero_ne_one hy
    rw [integral_of_isEmpty, norm_zero, mul_zero]
    positivity
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    have hint_le :
        ‖∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∏ i, (⟪(y : EuclideanSpace ℝ (Fin d)), v i⟫_ℝ : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))‖ ≤
          ∏ i, ‖v i‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖(∏ i, (⟪(y : EuclideanSpace ℝ (Fin d)), v i⟫_ℝ : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)‖ ≤
          ∏ i, ‖v i‖ := fun y ↦ by
        rw [norm_mul, norm_exp_neg_two_pi_I_mul_real, mul_one, norm_prod]
        gcongr with i
        rw [Complex.norm_real, Real.norm_eq_abs]
        calc |⟪(y : EuclideanSpace ℝ (Fin d)), v i⟫_ℝ|
            ≤ ‖(y : EuclideanSpace ℝ (Fin d))‖ * ‖v i‖ := abs_real_inner_le_norm _ _
          _ = ‖v i‖ := by rw [norm_eq_of_mem_sphere y, one_mul]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Eventually.of_forall hpt)).trans ?_
      simp
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- Uniform global bound on the $k$-th Fréchet derivative of `sphereMeasureFourier d` with explicit
witness constant `(2 * π) ^ k > 0`. -/
theorem exists_norm_iteratedFDeriv_sphereMeasureFourier_le (d k : ℕ) :
    ∃ C > 0, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (sphereMeasureFourier d) ξ‖ ≤ C :=
  ⟨(2 * Real.pi) ^ k, by positivity, norm_iteratedFDeriv_sphereMeasureFourier_le d k⟩

/-! ### Section 2: Exact radial Bessel representation (`d ≥ 2`) and global decay -/

/-- **Exact radial Bessel representation**: for `2 ≤ d` and `ξ ≠ 0`,
`sphereMeasureFourier d ξ = Γ(d / 2) * (π * ‖ξ‖)^(-(d - 2) / 2) * J_{(d - 2) / 2}(2 * π * ‖ξ‖)`. -/
theorem sphereMeasureFourier_eq_besselJ {d : ℕ} (hd : 2 ≤ d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    sphereMeasureFourier d ξ =
      ((Real.Gamma ((d : ℝ) / 2) * (Real.pi * ‖ξ‖) ^ (-((d : ℝ) - 2) / 2) *
        Real.besselJ (((d : ℝ) - 2) / 2) (2 * Real.pi * ‖ξ‖) : ℝ) : ℂ) := by
  rw [sphereMeasureFourier_eq_integral_cos]
  congr 1
  set ν : ℝ := ((d : ℝ) - 2) / 2
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha : 0 < a := by dsimp [a]; linarith
  have hν : -1 / 2 < ν := by dsimp [ν]; linarith
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h2pir : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
  have hpir : 0 < Real.pi * ‖ξ‖ := by positivity
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hd_finrank : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hdim.symm ▸ hd
  have hproj : ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Real.cos (2 * Real.pi * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ z : ℝ, Real.cos ((2 * Real.pi * ‖ξ‖) * z)
        ∂((ProbabilityTheory.betaMeasure a a).map (fun x ↦ -1 + 2 * x)) := by
    have hmap1 := TauCeti.Probability.map_inner_uniformSphereMeasure hd_finrank ξ
    rw [hdim] at hmap1
    have h1 : ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          Real.cos (2 * Real.pi * ⟪ξ, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
        ∫ s : ℝ, Real.cos (2 * Real.pi * s)
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
            (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              ⟪ξ, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ)) :=
      (integral_map (by fun_prop)
        (f := fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) (by fun_prop)).symm
    rw [h1, hmap1]
    change ∫ s : ℝ, Real.cos (2 * Real.pi * s)
        ∂((ProbabilityTheory.betaMeasure a a).map (fun x ↦ ‖ξ‖ * (-1 + 2 * x))) = _
    have hmap2 : (ProbabilityTheory.betaMeasure a a).map (fun x : ℝ ↦ ‖ξ‖ * (-1 + 2 * x)) =
        ((ProbabilityTheory.betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x)).map
          (fun z : ℝ ↦ ‖ξ‖ * z) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmap2, integral_map (by fun_prop)
      (f := fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; ring_nf)
  rw [hproj, TauCeti.Probability.betaMeasure_map_centered_eq_withDensity a]
  let dens : ℝ → ℝ≥0∞ := (Ioo (-1 : ℝ) 1).indicator fun z ↦
    ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a)
  have hdens_meas : Measurable dens := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.sub (measurable_id.pow_const 2)).pow_const (a - 1)).div_const _)
  have hdens_lt_top : ∀ᵐ z : ℝ ∂volume, dens z < ⊤ := by
    refine Eventually.of_forall fun z ↦ ?_
    dsimp [dens]
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [hz]
  change ∫ z : ℝ, Real.cos ((2 * Real.pi * ‖ξ‖) * z) ∂(volume.withDensity dens) = _
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
  have hbeta_pos : 0 < ProbabilityTheory.beta (1 / 2) a :=
    ProbabilityTheory.beta_pos (by norm_num) ha
  have hind : (fun z : ℝ ↦ (dens z).toReal • Real.cos ((2 * Real.pi * ‖ξ‖) * z)) =
      (Ioo (-1 : ℝ) 1).indicator fun z ↦
        (ProbabilityTheory.beta (1 / 2) a)⁻¹ *
          ((1 - z ^ 2) ^ (ν - 1 / 2) * Real.cos ((2 * Real.pi * ‖ξ‖) * z)) := by
    ext z
    dsimp [dens]
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have hnonneg : 0 ≤ (1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a :=
        div_nonneg (Real.rpow_nonneg h1z.le _) hbeta_pos.le
      rw [indicator_of_mem hz, indicator_of_mem hz, ENNReal.toReal_ofReal hnonneg,
        show a - 1 = ν - 1 / 2 by dsimp [a, ν]; ring]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.toReal_zero, zero_mul]
  rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hpoiss := Real.besselJ_eq_poisson_integral hν h2pir
  have hdiv2 : 2 * Real.pi * ‖ξ‖ / 2 = Real.pi * ‖ξ‖ := by ring
  rw [hdiv2, show ν + 1 / 2 = a by dsimp [a, ν]; ring] at hpoiss
  have hbeta_eq : ProbabilityTheory.beta (1 / 2) a =
      Real.sqrt Real.pi * Real.Gamma a / Real.Gamma ((d : ℝ) / 2) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + a = (d : ℝ) / 2 by dsimp [a]; ring]
  have hpow_inv : (Real.pi * ‖ξ‖) ^ (-((d : ℝ) - 2) / 2) * (Real.pi * ‖ξ‖) ^ ν = 1 := by
    rw [show -((d : ℝ) - 2) / 2 = -ν by dsimp [ν]; ring, ← Real.rpow_add hpir, neg_add_cancel,
      Real.rpow_zero]
  rw [hpoiss, hbeta_eq]
  set I_int := ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (ν - 1 / 2) * Real.cos ((2 * Real.pi * ‖ξ‖) * z)
  calc (Real.sqrt Real.pi * Real.Gamma a / Real.Gamma ((d : ℝ) / 2))⁻¹ * I_int
      = Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma a) * I_int * 1 := by
          rw [inv_div, mul_one]
    _ = Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma a) * I_int *
          ((Real.pi * ‖ξ‖) ^ (-((d : ℝ) - 2) / 2) * (Real.pi * ‖ξ‖) ^ ν) := by rw [hpow_inv]
    _ = Real.Gamma ((d : ℝ) / 2) * (Real.pi * ‖ξ‖) ^ (-((d : ℝ) - 2) / 2) *
          ((Real.pi * ‖ξ‖) ^ ν / (Real.sqrt Real.pi * Real.Gamma a) * I_int) := by ring

/-- **Global stationary-phase decay**: for `2 ≤ d`, there exists `C > 0` such that
`‖sphereMeasureFourier d ξ‖ ≤ C * (1 + ‖ξ‖)^(-(d - 1) / 2)` for all
`ξ : EuclideanSpace ℝ (Fin d)`. -/
theorem exists_norm_sphereMeasureFourier_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖sphereMeasureFourier d ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-((d : ℝ) - 1) / 2) := by
  set ν : ℝ := ((d : ℝ) - 2) / 2
  set α : ℝ := ((d : ℝ) - 1) / 2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hν : -1 / 2 < ν := by dsimp [ν]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨C₁, hC₁, hJ⟩ := Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel hν
  set K₁ : ℝ := (2 : ℝ) ^ α
  set K₂ : ℝ := Real.Gamma ((d : ℝ) / 2) * Real.pi ^ (-ν) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
    (C₁ + 1) * (2 : ℝ) ^ α
  refine ⟨max K₁ K₂, lt_max_of_lt_left (by positivity), fun ξ ↦ ?_⟩
  have h1norm_pos : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hexp_eq : -((d : ℝ) - 1) / 2 = -α := by dsimp [α]; ring
  rw [hexp_eq]
  by_cases hle : ‖ξ‖ < 1
  · have hpow_ge : (2 : ℝ) ^ (-α) ≤ (1 + ‖ξ‖) ^ (-α) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_neg h1norm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1norm_pos α)
        (Real.rpow_le_rpow h1norm_pos.le (by linarith) hα.le)
    have hmul : 1 ≤ K₁ * (1 + ‖ξ‖) ^ (-α) := by
      calc (1 : ℝ) = (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) := by
              rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ K₁ * (1 + ‖ξ‖) ^ (-α) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    exact (norm_sphereMeasureFourier_le_one d ξ).trans
      (hmul.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg h1norm_pos.le _)))
  · push Not at hle
    have hr : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hle
    have hξ : ξ ≠ 0 := norm_pos_iff.mp hr
    have h2pir_ge : 1 ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [Real.pi_gt_three]
    have hJb := hJ (2 * Real.pi * ‖ξ‖) h2pir_ge
    rw [sphereMeasureFourier_eq_besselJ hd hξ, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
      show -((d : ℝ) - 2) / 2 = -ν by dsimp [ν]; ring,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) (-ν)),
      Real.mul_rpow Real.pi_pos.le hr.le]
    have h2pir_pow : (2 * Real.pi * ‖ξ‖) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ‖ξ‖ ^ (-(1 / 2 : ℝ)) :=
      Real.mul_rpow (by positivity) hr.le
    have hr_comb : ‖ξ‖ ^ (-ν) * ‖ξ‖ ^ (-(1 / 2 : ℝ)) = ‖ξ‖ ^ (-α) := by
      rw [← Real.rpow_add hr]; congr 1; dsimp [ν, α]; ring
    have hr_cmp : ‖ξ‖ ^ (-α) ≤ (2 : ℝ) ^ α * (1 + ‖ξ‖) ^ (-α) := by
      have h1le : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖ := by linarith
      have hle_pow : (1 + ‖ξ‖) ^ α ≤ (2 : ℝ) ^ α * ‖ξ‖ ^ α := by
        calc (1 + ‖ξ‖) ^ α ≤ (2 * ‖ξ‖) ^ α := Real.rpow_le_rpow h1norm_pos.le h1le hα.le
          _ = (2 : ℝ) ^ α * ‖ξ‖ ^ α := Real.mul_rpow zero_le_two hr.le
      rw [Real.rpow_neg hr.le, Real.rpow_neg h1norm_pos.le]
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hr α) (Real.rpow_pos_of_pos h1norm_pos α)]
      linarith
    have hJb' : |Real.besselJ ν (2 * Real.pi * ‖ξ‖)| ≤
        (C₁ + 1) * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ‖ξ‖ ^ (-(1 / 2 : ℝ))) := by
      rw [← h2pir_pow]
      exact hJb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc Real.Gamma ((d : ℝ) / 2) * (Real.pi ^ (-ν) * ‖ξ‖ ^ (-ν)) *
          |Real.besselJ ν (2 * Real.pi * ‖ξ‖)|
        ≤ Real.Gamma ((d : ℝ) / 2) * (Real.pi ^ (-ν) * ‖ξ‖ ^ (-ν)) *
            ((C₁ + 1) * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ‖ξ‖ ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hJb' (by positivity)
      _ = Real.Gamma ((d : ℝ) / 2) * Real.pi ^ (-ν) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (C₁ + 1) *
            (‖ξ‖ ^ (-ν) * ‖ξ‖ ^ (-(1 / 2 : ℝ))) := by ring
      _ = Real.Gamma ((d : ℝ) / 2) * Real.pi ^ (-ν) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (C₁ + 1) *
            ‖ξ‖ ^ (-α) := by rw [hr_comb]
      _ ≤ Real.Gamma ((d : ℝ) / 2) * Real.pi ^ (-ν) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (C₁ + 1) *
            ((2 : ℝ) ^ α * (1 + ‖ξ‖) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hr_cmp (by positivity)
      _ = K₂ * (1 + ‖ξ‖) ^ (-α) := by dsimp [K₂]; ring
      _ ≤ max K₁ K₂ * (1 + ‖ξ‖) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1norm_pos.le _)

/-! ### Section 3: Low-dimensional exact evaluations (`d = 2` and `d = 3`) -/

/-- **Two-dimensional circle Fourier transform**: for every `ξ : EuclideanSpace ℝ (Fin 2)`
(including `ξ = 0`), `sphereMeasureFourier 2 ξ = J_0(2 π ‖ξ‖)`. -/
theorem sphereMeasureFourier_two (ξ : EuclideanSpace ℝ (Fin 2)) :
    sphereMeasureFourier 2 ξ = (Real.besselJ 0 (2 * Real.pi * ‖ξ‖) : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [sphereMeasureFourier_zero (by decide), norm_zero, mul_zero,
      show (Real.besselJ 0 0 : ℂ) = Complex.besselJ (0 : ℤ) 0 by
        simpa using Real.ofReal_besselJ_intCast 0 0,
      Int.cast_zero, Complex.besselJ_zero]
    simp
  · rw [sphereMeasureFourier_eq_besselJ (by decide) hξ]
    congr 1
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
      show -(((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num,
      show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num, Real.rpow_zero, mul_one, one_mul]

/-- **Three-dimensional sphere sinc formula**: for `ξ : EuclideanSpace ℝ (Fin 3)` with `ξ ≠ 0`,
`sphereMeasureFourier 3 ξ = sin(2 π ‖ξ‖) / (2 π ‖ξ‖)`. -/
theorem sphereMeasureFourier_three {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    sphereMeasureFourier 3 ξ =
      ((Real.sin (2 * Real.pi * ‖ξ‖) / (2 * Real.pi * ‖ξ‖) : ℝ) : ℂ) := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h2pir : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
  rw [sphereMeasureFourier_eq_besselJ (by decide) hξ]
  congr 1
  have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((3 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpow : (Real.pi * ‖ξ‖) ^ (-(((3 : ℕ) : ℝ) - 2) / 2) =
      (Real.sqrt (Real.pi * ‖ξ‖))⁻¹ := by
    rw [show -(((3 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hsq2 : Real.sqrt (2 / (Real.pi * (2 * Real.pi * ‖ξ‖))) =
      (Real.sqrt (Real.pi * ‖ξ‖))⁻¹ * (Real.sqrt Real.pi)⁻¹ := by
    rw [show 2 / (Real.pi * (2 * Real.pi * ‖ξ‖)) = (Real.pi * ‖ξ‖)⁻¹ * Real.pi⁻¹ by
        field_simp [Real.pi_ne_zero, hr.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_inv]
  rw [hG, hpow, show (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 by norm_num,
    Real.besselJ_one_half h2pir, hsq2]
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : (Real.sqrt (Real.pi * ‖ξ‖))⁻¹ *
      (Real.sqrt (Real.pi * ‖ξ‖))⁻¹ = (Real.pi * ‖ξ‖)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc Real.sqrt Real.pi / 2 * (Real.sqrt (Real.pi * ‖ξ‖))⁻¹ *
        ((Real.sqrt (Real.pi * ‖ξ‖))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
          Real.sin (2 * Real.pi * ‖ξ‖))
      = (Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹) *
          ((Real.sqrt (Real.pi * ‖ξ‖))⁻¹ * (Real.sqrt (Real.pi * ‖ξ‖))⁻¹) / 2 *
          Real.sin (2 * Real.pi * ‖ξ‖) := by ring
    _ = Real.sin (2 * Real.pi * ‖ξ‖) / (2 * Real.pi * ‖ξ‖) := by
        rw [mul_inv_cancel₀ hsq_pi, one_mul, h1]
        field_simp [Real.pi_ne_zero, hr.ne']

/-- Non-vacuity nodal witness in `d = 3`: `sphereMeasureFourier 3` vanishes at `(1 / 2) • e_0`,
showing that `sphereMeasureFourier` changes sign and is non-constant. -/
theorem sphereMeasureFourier_three_half_single_eq_zero :
    sphereMeasureFourier 3 (EuclideanSpace.single 0 (1 / 2 : ℝ)) = 0 := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hne : EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  rw [sphereMeasureFourier_three hne, hnorm, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    Real.sin_pi, zero_div, ofReal_zero]

end MeasureTheory

end
