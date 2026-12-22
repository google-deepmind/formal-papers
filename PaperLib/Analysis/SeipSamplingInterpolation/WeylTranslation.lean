module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel

import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Bargmann–Fock Weyl Translations, Scale Dilations, and Phase-Space Covariance

For a Gaussian scale parameter `α > 0`, this module constructs the projective unitary Weyl
translation group and unitary scale dilations on `Complex.BargmannFockSpace α` and establishes
phase-space covariance of sampling and interpolating sets:
1. **RKHS kernel bridges**: identifies `RKHS.scalarKer (BargmannFockSpace α)` with `fockKernel α`
   and `RKHS.normKerFun (BargmannFockSpace α)` with `fockNormKernel α`, and registers positivity of
   the rescaled Gaussian parameter `α / ‖c‖ ^ 2` for `[NeZero c]`.
2. **Weyl unitary translations (`Complex.weylTranslation`)**: constructs the surjective `ℂ`-linear
   isometry `(weylTranslation α w f) z = f (z - w) * exp (α * conj w * z - α / 2 * ‖w‖ ^ 2)`,
   proving Gaussian-weighted modulus covariance, `T_{α, 0} = id`, `T_{α, w}⁻¹ = T_{α, w}^* =
   T_{α, -w}`, the Weyl cocycle `T_{α, u} ∘ T_{α, v} = exp (i α Im(conj u * v)) T_{α, u + v}`,
   and coherent-state covariance `T_{α, w} k̃_ζ = exp (i α Im(conj w * ζ)) k̃_{ζ + w}`.
3. **Fock scale dilations (`Complex.fockDilation`)**: constructs the surjective `ℂ`-linear isometry
   `fockDilation α c : BargmannFockSpace α ≃ₗᵢ[ℂ] BargmannFockSpace (α / ‖c‖ ^ 2)` (`(D_{α, c} f) z
   = f (z / c)`) with inverse `(D_{α, c}⁻¹ g) ζ = g (c * ζ)` and coherent-state covariance
   `D_{α, c} k̃_ζ^{(α)} = k̃_{c ζ}^{(α / ‖c‖ ^ 2)}`.
4. **Sampling and interpolation covariance**: proves invariance of `(A, B)`-sampling and
   `M`-interpolating sets under translations `Λ + w` and scale covariance under `c • Λ`.

## Main declarations

- `Complex.scalarKer_bargmannFockSpace`, `Complex.normKerFun_bargmannFockSpace`,
  `Complex.scalarKer_bargmannFockSpace_ne_zero`, `Complex.instFactDivNormSqPos`
- `Complex.weylTranslation`, `Complex.weylTranslation_apply`,
  `Complex.norm_weylTranslation_apply_mul_exp`, `Complex.weylTranslation_zero`,
  `Complex.weylTranslation_apply_weylTranslation`, `Complex.weylTranslation_comp`,
  `Complex.weylTranslation_symm`, `Complex.adjoint_weylTranslation`,
  `Complex.weylTranslation_fockNormKernel`
- `Complex.fockDilation`, `Complex.fockDilation_apply`, `Complex.fockDilation_symm_apply`,
  `Complex.fockDilation_fockNormKernel`
- `Complex.isSamplingSet_bargmannFock_image_add_right_iff`,
  `Complex.isInterpolatingSet_bargmannFock_image_add_right_iff`,
  `Complex.isSamplingSet_bargmannFock_image_mul_left_iff`,
  `Complex.isInterpolatingSet_bargmannFock_image_mul_left_iff`

## References

* Trevor Camper, Mishko Mitkovski, *A Semi-Classical Szegő-type Limit Theorem for Toeplitz
  Operators*, arXiv:2411.19298 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open MeasureTheory InnerProductSpace
open scoped Real ENNReal ComplexConjugate lp

namespace Complex

/-! ### 1. RKHS Kernel Bridges and Rescaled Parameter Instance -/

/-- Identification of the abstract scalar RKHS kernel on `BargmannFockSpace α` with
`fockKernel α`. -/
@[simp] theorem scalarKer_bargmannFockSpace (α : ℝ) [Fact (0 < α)] (z : ℂ) :
    RKHS.scalarKer (BargmannFockSpace α) z = fockKernel α z :=
  (RKHS.scalarKer_def (BargmannFockSpace α) z).trans (fockKernel_eq_kerFun z).symm

/-- Identification of the abstract normalized RKHS kernel on `BargmannFockSpace α` with
`fockNormKernel α`. -/
@[simp] theorem normKerFun_bargmannFockSpace (α : ℝ) [Fact (0 < α)] (z : ℂ) :
    RKHS.normKerFun (BargmannFockSpace α) z = fockNormKernel α z := by
  rw [RKHS.normKerFun_def, scalarKer_bargmannFockSpace, fockNormKernel_def]

/-- Nonvanishing of the scalar RKHS reproducing kernel on `BargmannFockSpace α`. -/
theorem scalarKer_bargmannFockSpace_ne_zero (α : ℝ) [Fact (0 < α)] (z : ℂ) :
    RKHS.scalarKer (BargmannFockSpace α) z ≠ 0 := by
  rw [scalarKer_bargmannFockSpace]
  exact fockKernel_ne_zero z

/-- Positivity of the dilated Gaussian scale parameter `α / ‖c‖ ^ 2` for `α > 0` and `c ≠ 0`. -/
scoped instance instFactDivNormSqPos (α : ℝ) (c : ℂ) [hα : Fact (0 < α)] [hc : NeZero c] :
    Fact (0 < α / ‖c‖ ^ 2) :=
  ⟨div_pos hα.out (sq_pos_of_pos (norm_pos_iff.mpr hc.out))⟩

/-! ### 2. Weyl Unitary Translations and Symplectic Cocycle -/

private def weylRaw (α : ℝ) (w : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (z - w) * Complex.exp ((α : ℂ) * conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))

private lemma norm_weylRaw_mul_exp (α : ℝ) (w : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    ‖weylRaw α w f z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      ‖f (z - w)‖ * Real.exp (-(α / 2) * ‖z - w‖ ^ 2) := by
  rw [weylRaw, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, normSq_apply]
  ring

private lemma mul_exp_norm_weylRaw_sq (α : ℝ) (w : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • ‖weylRaw α w f z‖ ^ 2 =
      ((α / π) * Real.exp (-α * ‖z - w‖ ^ 2)) • ‖f (z - w)‖ ^ 2 := by
  have h := congrArg (fun t : ℝ ↦ (α / π) * t ^ 2) (norm_weylRaw_mul_exp α w f z)
  have hexp : ∀ (a r : ℝ), (α / π) * (a * Real.exp (-(α / 2) * r)) ^ 2 =
      ((α / π) * Real.exp (-α * r)) • a ^ 2 := fun a r ↦ by
    rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, smul_eq_mul,
      show 2 * (-(α / 2) * r) = -α * r by ring]
    ring
  exact (hexp _ _).symm.trans (h.trans (hexp _ _))

private lemma differentiable_weylRaw {α : ℝ} [Fact (0 < α)] (w : ℂ) (f : BargmannFockSpace α) :
    Differentiable ℂ (weylRaw α w f) := by
  have hf := f.differentiable
  change Differentiable ℂ (fun z : ℂ ↦
    f (z - w) * Complex.exp ((α : ℂ) * conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)))
  fun_prop

private lemma memLp_weylRaw {α : ℝ} [hα : Fact (0 < α)] (w : ℂ) (f : BargmannFockSpace α) :
    MemLp (weylRaw α w f) 2 (gaussianPlanarMeasure α) := by
  rw [memLp_two_iff_integrable_sq_norm (differentiable_weylRaw w f).continuous.aestronglyMeasurable,
    integrable_gaussianPlanarMeasure_iff hα.out.le]
  simp_rw [mul_exp_norm_weylRaw_sq]
  exact ((integrable_gaussianPlanarMeasure_iff hα.out.le).mp f.integrable_norm_sq).comp_sub_right w

private def weylTranslationLI (α : ℝ) [hα : Fact (0 < α)] (w : ℂ) :
    BargmannFockSpace α →ₗᵢ[ℂ] BargmannFockSpace α where
  toFun f := BargmannFockSpace.ofEntire (differentiable_weylRaw w f) (memLp_weylRaw w f)
  map_add' f g := RKHS.ext fun z ↦ by
    rw [BargmannFockSpace.ofEntire_apply (differentiable_weylRaw w (f + g))
        (memLp_weylRaw w (f + g)) z,
      RKHS.coe_add f g, RKHS.coe_add, Pi.add_apply,
      BargmannFockSpace.ofEntire_apply (differentiable_weylRaw w f) (memLp_weylRaw w f) z,
      BargmannFockSpace.ofEntire_apply (differentiable_weylRaw w g) (memLp_weylRaw w g) z,
      weylRaw, weylRaw, weylRaw, Pi.add_apply, add_mul]
  map_smul' c f := RKHS.ext fun z ↦ by
    rw [BargmannFockSpace.ofEntire_apply (differentiable_weylRaw w (c • f))
        (memLp_weylRaw w (c • f)) z,
      RingHom.id_apply, RKHS.coe_smul f c, RKHS.coe_smul, Pi.smul_apply,
      BargmannFockSpace.ofEntire_apply (differentiable_weylRaw w f) (memLp_weylRaw w f) z,
      weylRaw, weylRaw, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [BargmannFockSpace.norm_sq_eq_integral, BargmannFockSpace.norm_sq_eq_integral,
      integral_gaussianPlanarMeasure hα.out.le, integral_gaussianPlanarMeasure hα.out.le]
    simp_rw [BargmannFockSpace.ofEntire_apply (differentiable_weylRaw w f) (memLp_weylRaw w f),
      mul_exp_norm_weylRaw_sq]
    exact integral_sub_right_eq_self (μ := volume)
      (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • ‖f z‖ ^ 2) w

private lemma weylTranslationLI_neg_comp (α : ℝ) [Fact (0 < α)] (w : ℂ) (f : BargmannFockSpace α) :
    weylTranslationLI α (-w) (weylTranslationLI α w f) = f := by
  ext z
  simp only [weylTranslationLI, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    BargmannFockSpace.ofEntire_apply, weylRaw, sub_neg_eq_add, add_sub_cancel_right, map_neg,
    norm_neg]
  rw [mul_assoc, ← Complex.exp_add]
  have h0 : (α : ℂ) * conj w * (z + w) - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ) +
      ((α : ℂ) * -conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    have hcw : conj w * w = (‖w‖ ^ 2 : ℂ) := Complex.conj_mul' w
    push_cast
    linear_combination (α : ℂ) * hcw
  rw [h0, Complex.exp_zero, mul_one]

/-- The Bargmann–Fock Weyl unitary translation `T_{α, w}` on `BargmannFockSpace α` (`α > 0`),
acting on entire representatives by
`(T_{α, w} f) z = f (z - w) * exp (α * conj w * z - α / 2 * ‖w‖ ^ 2)`. -/
def weylTranslation (α : ℝ) [Fact (0 < α)] (w : ℂ) :
    BargmannFockSpace α ≃ₗᵢ[ℂ] BargmannFockSpace α :=
  LinearIsometryEquiv.ofLinearIsometry (weylTranslationLI α w) (weylTranslationLI α (-w))
    (LinearMap.ext fun f ↦ by simpa using weylTranslationLI_neg_comp α (-w) f)
    (LinearMap.ext (weylTranslationLI_neg_comp α w))

section WeylAPI

variable {α : ℝ} [Fact (0 < α)]

/-- Function-level characterization of `weylTranslation α w f`. -/
theorem weylTranslation_def (w : ℂ) (f : BargmannFockSpace α) :
    (weylTranslation α w f : ℂ → ℂ) =
      fun z ↦ f (z - w) * Complex.exp ((α : ℂ) * conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) :=
  funext fun z ↦
    BargmannFockSpace.ofEntire_apply (differentiable_weylRaw w f) (memLp_weylRaw w f) z

/-- Pointwise evaluation of `Complex.weylTranslation α w f`. -/
@[simp, grind =] theorem weylTranslation_apply (w : ℂ) (f : BargmannFockSpace α) (z : ℂ) :
    weylTranslation α w f z =
      f (z - w) * Complex.exp ((α : ℂ) * conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) :=
  BargmannFockSpace.ofEntire_apply (differentiable_weylRaw w f) (memLp_weylRaw w f) z

/-- Gaussian-weighted pointwise modulus covariance of `weylTranslation α w`. -/
theorem norm_weylTranslation_apply_mul_exp (w : ℂ) (f : BargmannFockSpace α) (z : ℂ) :
    ‖weylTranslation α w f z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      ‖f (z - w)‖ * Real.exp (-(α / 2) * ‖z - w‖ ^ 2) := by
  rw [weylTranslation_apply]; exact norm_weylRaw_mul_exp α w f z

/-- Identity law `T_{α, 0} = id` for Weyl translations. -/
@[simp] theorem weylTranslation_zero :
    weylTranslation α 0 = LinearIsometryEquiv.refl ℂ (BargmannFockSpace α) := by
  ext f z; simp

/-- Projective symplectic cocycle identity for Weyl translations:
`T_{α, u} (T_{α, v} f) = exp (I * α * Im (conj u * v)) • T_{α, u + v} f`. -/
theorem weylTranslation_apply_weylTranslation (u v : ℂ) (f : BargmannFockSpace α) :
    weylTranslation α u (weylTranslation α v f) =
      Complex.exp (Complex.I * (α : ℂ) * ((starRingEnd ℂ u * v).im : ℂ)) •
        weylTranslation α (u + v) f := by
  ext z
  simp only [weylTranslation_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, sub_sub]
  rw [mul_assoc, ← Complex.exp_add, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2
  rw [map_add]
  apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sq_norm, normSq_apply]
      ring

/-- Operator composition form of the projective Weyl cocycle identity. -/
theorem weylTranslation_comp (u v : ℂ) :
    (weylTranslation α u).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (weylTranslation α v).toContinuousLinearEquiv.toContinuousLinearMap =
      Complex.exp (Complex.I * (α : ℂ) * ((starRingEnd ℂ u * v).im : ℂ)) •
        (weylTranslation α (u + v)).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext f z; exact DFunLike.congr_fun (weylTranslation_apply_weylTranslation u v f) z

/-- Inversion law `(weylTranslation α w).symm = weylTranslation α (-w)`. -/
@[simp] theorem weylTranslation_symm (w : ℂ) :
    (weylTranslation α w).symm = weylTranslation α (-w) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Hilbert adjoint law `T_{α, w}^* = T_{α, -w}`. -/
theorem adjoint_weylTranslation (w : ℂ) :
    (weylTranslation α w).toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      (weylTranslation α (-w)).toContinuousLinearEquiv.toContinuousLinearMap := by
  simp [weylTranslation_symm]

/-- Action of `weylTranslation α w` on normalized Bargmann–Fock reproducing kernels:
`T_{α, w} k̃_ζ = exp (I * α * Im (conj w * ζ)) • k̃_{ζ + w}`. -/
theorem weylTranslation_fockNormKernel (w ζ : ℂ) :
    weylTranslation α w (fockNormKernel α ζ) =
      Complex.exp (Complex.I * (α : ℂ) * ((starRingEnd ℂ w * ζ).im : ℂ)) •
        fockNormKernel α (ζ + w) := by
  have h0 : ∀ u : ℂ, weylTranslation α u (fockNormKernel α 0) = fockNormKernel α u := fun u ↦ by
    ext z; simp [weylTranslation_apply, fockNormKernel_apply]
  rw [← h0 ζ, weylTranslation_apply_weylTranslation, h0 (w + ζ), add_comm w ζ]

end WeylAPI

/-! ### 3. Fock Scale Dilations -/

private lemma map_mulLeft_volume {c : ℂ} (hc : c ≠ 0) :
    Measure.map (c * ·) (volume : Measure ℂ) = ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) • volume := by
  let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ c).restrictScalars ℝ
  have hdet : LinearMap.det L = ‖c‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_mulLeft, Complex.normSq_eq_norm_sq]
  have hdet_ne : LinearMap.det L ≠ 0 := by rw [hdet]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) (f := L) hdet_ne
  have hcoe : (L : ℂ → ℂ) = (c * ·) := rfl
  rwa [hcoe, hdet, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))] at h

private lemma integrable_comp_mul_left_iff {E : Type*} [NormedAddCommGroup E] {c : ℂ} (hc : c ≠ 0)
    {F : ℂ → E} :
    Integrable (fun η : ℂ ↦ F (c * η)) volume ↔ Integrable F volume := by
  have he : MeasurableEmbedding (c * ·) := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have hne : ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))
  rw [← Function.comp_def, ← he.integrable_map_iff, map_mulLeft_volume hc,
    integrable_smul_measure hne ENNReal.ofReal_ne_top]

private lemma integral_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℂ} (hc : c ≠ 0) (F : ℂ → E) :
    ∫ z : ℂ, F z = ‖c‖ ^ 2 • ∫ η : ℂ, F (c * η) := by
  have he : MeasurableEmbedding (c * ·) := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have hpos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  rw [← he.integral_map, map_mulLeft_volume hc, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_inv_smul₀ hpos.ne']

private lemma dilation_density_comp (α : ℝ) {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℂ) (η : ℂ) :
    (((α / ‖c‖ ^ 2) / π) * Real.exp (-(α / ‖c‖ ^ 2) * ‖c * η‖ ^ 2)) • ‖f (c * η / c)‖ ^ 2 =
      (‖c‖ ^ 2)⁻¹ • (((α / π) * Real.exp (-α * ‖η‖ ^ 2)) • ‖f η‖ ^ 2) := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [mul_div_cancel_left₀ η hc, norm_mul, mul_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show -(α / ‖c‖ ^ 2) * (‖c‖ ^ 2 * ‖η‖ ^ 2) = -α * ‖η‖ ^ 2 by field_simp [hc2]]
  field_simp [hc2]

private lemma differentiable_div_const {α : ℝ} [Fact (0 < α)] (c : ℂ) (f : BargmannFockSpace α) :
    Differentiable ℂ (fun z : ℂ ↦ (f : ℂ → ℂ) (z / c)) := by
  have hf := f.differentiable; fun_prop

private lemma memLp_div_const {α : ℝ} [hα : Fact (0 < α)] (c : ℂ) [hc : NeZero c]
    (f : BargmannFockSpace α) :
    MemLp (fun z : ℂ ↦ (f : ℂ → ℂ) (z / c)) 2 (gaussianPlanarMeasure (α / ‖c‖ ^ 2)) := by
  have hpos' : 0 < α / ‖c‖ ^ 2 := (instFactDivNormSqPos α c).out
  rw [memLp_two_iff_integrable_sq_norm
      (differentiable_div_const c f).continuous.aestronglyMeasurable,
    integrable_gaussianPlanarMeasure_iff hpos'.le, ← integrable_comp_mul_left_iff hc.out]
  simp_rw [dilation_density_comp α hc.out f]
  exact (((integrable_gaussianPlanarMeasure_iff hα.out.le).mp f.integrable_norm_sq).const_mul _)

private lemma differentiable_mul_const {α : ℝ} [Fact (0 < α)] (c : ℂ) [NeZero c]
    (g : BargmannFockSpace (α / ‖c‖ ^ 2)) :
    Differentiable ℂ (fun ζ : ℂ ↦ (g : ℂ → ℂ) (c * ζ)) := by
  have hg := g.differentiable; fun_prop

private lemma memLp_mul_const {α : ℝ} [hα : Fact (0 < α)] (c : ℂ) [hc : NeZero c]
    (g : BargmannFockSpace (α / ‖c‖ ^ 2)) :
    MemLp (fun ζ : ℂ ↦ (g : ℂ → ℂ) (c * ζ)) 2 (gaussianPlanarMeasure α) := by
  have hpos' : 0 < α / ‖c‖ ^ 2 := (instFactDivNormSqPos α c).out
  rw [memLp_two_iff_integrable_sq_norm
      (differentiable_mul_const c g).continuous.aestronglyMeasurable,
    integrable_gaussianPlanarMeasure_iff hα.out.le]
  have hint := (integrable_comp_mul_left_iff hc.out).mpr
    ((integrable_gaussianPlanarMeasure_iff hpos'.le).mp g.integrable_norm_sq)
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc.out
  refine (hint.const_mul (‖c‖ ^ 2)).congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [norm_mul, mul_pow,
    show -(α / ‖c‖ ^ 2) * (‖c‖ ^ 2 * ‖ζ‖ ^ 2) = -α * ‖ζ‖ ^ 2 by field_simp [hcn]]
  field_simp [hcn]

/-- The Bargmann–Fock unitary scale dilation
`D_{α, c} : BargmannFockSpace α ≃ₗᵢ[ℂ] BargmannFockSpace (α / ‖c‖ ^ 2)` (`c ≠ 0`), acting on
entire representatives by `(D_{α, c} f) z = f (z / c)`. -/
def fockDilation (α : ℝ) [hα : Fact (0 < α)] (c : ℂ) [hc : NeZero c] :
    BargmannFockSpace α ≃ₗᵢ[ℂ] BargmannFockSpace (α / ‖c‖ ^ 2) where
  toFun f := BargmannFockSpace.ofEntire (differentiable_div_const c f) (memLp_div_const c f)
  map_add' f g := RKHS.ext fun z ↦ by
    rw [BargmannFockSpace.ofEntire_apply (differentiable_div_const c (f + g))
        (memLp_div_const c (f + g)) z,
      RKHS.coe_add f g, Pi.add_apply, RKHS.coe_add, Pi.add_apply,
      BargmannFockSpace.ofEntire_apply (differentiable_div_const c f) (memLp_div_const c f) z,
      BargmannFockSpace.ofEntire_apply (differentiable_div_const c g) (memLp_div_const c g) z]
  map_smul' a f := RKHS.ext fun z ↦ by
    rw [BargmannFockSpace.ofEntire_apply (differentiable_div_const c (a • f))
        (memLp_div_const c (a • f)) z,
      RingHom.id_apply, RKHS.coe_smul f a, Pi.smul_apply, RKHS.coe_smul, Pi.smul_apply,
      BargmannFockSpace.ofEntire_apply (differentiable_div_const c f) (memLp_div_const c f) z]
  invFun g := BargmannFockSpace.ofEntire (differentiable_mul_const c g) (memLp_mul_const c g)
  left_inv f := RKHS.ext fun ζ ↦ by
    rw [BargmannFockSpace.ofEntire_apply (differentiable_mul_const c _) (memLp_mul_const c _) ζ,
      BargmannFockSpace.ofEntire_apply (differentiable_div_const c f) (memLp_div_const c f) (c * ζ),
      mul_div_cancel_left₀ ζ hc.out]
  right_inv g := RKHS.ext fun z ↦ by
    rw [BargmannFockSpace.ofEntire_apply (differentiable_div_const c _) (memLp_div_const c _) z,
      BargmannFockSpace.ofEntire_apply (differentiable_mul_const c g) (memLp_mul_const c g) (z / c),
      mul_div_cancel₀ z hc.out]
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hpos' : 0 < α / ‖c‖ ^ 2 := (instFactDivNormSqPos α c).out
    have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc.out)
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [BargmannFockSpace.norm_sq_eq_integral, BargmannFockSpace.norm_sq_eq_integral,
      integral_gaussianPlanarMeasure hpos'.le, integral_gaussianPlanarMeasure hα.out.le]
    simp_rw [BargmannFockSpace.ofEntire_apply (differentiable_div_const c f) (memLp_div_const c f)]
    rw [integral_comp_mul_left hc.out]
    simp_rw [dilation_density_comp α hc.out f]
    rw [integral_smul, smul_inv_smul₀ hc2]

section DilationAPI

variable {α : ℝ} [Fact (0 < α)]

/-- Function-level characterization of `fockDilation α c f`. -/
theorem fockDilation_def (c : ℂ) [NeZero c] (f : BargmannFockSpace α) :
    (fockDilation α c f : ℂ → ℂ) = fun z ↦ f (z / c) :=
  funext fun z ↦
    BargmannFockSpace.ofEntire_apply (differentiable_div_const c f) (memLp_div_const c f) z

/-- Pointwise evaluation `fockDilation α c f z = f (z / c)`. -/
@[simp, grind =] theorem fockDilation_apply (c : ℂ) [NeZero c] (f : BargmannFockSpace α) (z : ℂ) :
    fockDilation α c f z = f (z / c) :=
  BargmannFockSpace.ofEntire_apply (differentiable_div_const c f) (memLp_div_const c f) z

/-- Pointwise evaluation `(fockDilation α c).symm g ζ = g (c * ζ)`. -/
@[simp, grind =] theorem fockDilation_symm_apply (c : ℂ) [NeZero c]
    (g : BargmannFockSpace (α / ‖c‖ ^ 2)) (ζ : ℂ) :
    (fockDilation α c).symm g ζ = g (c * ζ) :=
  BargmannFockSpace.ofEntire_apply (differentiable_mul_const c g) (memLp_mul_const c g) ζ

/-- Action of `fockDilation α c` on normalized Bargmann–Fock reproducing kernels:
`D_{α, c} k̃_ζ^{(α)} = k̃_{c * ζ}^{(α / ‖c‖ ^ 2)}`. -/
theorem fockDilation_fockNormKernel (c : ℂ) [hc : NeZero c] (ζ : ℂ) :
    fockDilation α c (fockNormKernel α ζ) = fockNormKernel (α / ‖c‖ ^ 2) (c * ζ) := by
  have hc0 : c ≠ 0 := hc.out
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc0
  have hconj : conj c * c = (‖c‖ ^ 2 : ℂ) := Complex.conj_mul' c
  have hconj0 : conj c ≠ 0 := star_ne_zero.mpr hc0
  ext z
  rw [fockDilation_apply, fockNormKernel_apply, fockNormKernel_apply]
  congr 1
  rw [norm_mul, mul_pow,
    show (α / ‖c‖ ^ 2) / 2 * (‖c‖ ^ 2 * ‖ζ‖ ^ 2) = α / 2 * ‖ζ‖ ^ 2 by field_simp [hcn], map_mul]
  push_cast
  rw [← hconj]
  field_simp [hc0, hconj0]

end DilationAPI

/-! ### 4. Sampling and Interpolation Covariance -/

private lemma memℓp_phase_reindex {ι ι' : Type*} (σ : ι ≃ ι') (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (c : lp (fun _ : ι' ↦ ℂ) 2) :
    Memℓp (fun i : ι ↦ u i * c (σ i)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun j : ι' ↦ ‖(c : ι' → ℂ) j‖ ^ (2 : ℝ)) :=
    (lp.memℓp c).summable (by rw [h2]; positivity)
  refine memℓp_gen ?_
  rw [h2]
  exact (σ.summable_iff.mpr hsum).congr fun i ↦ by simp [hu i]

private def lpPhaseReindex {ι ι' : Type*} (σ : ι ≃ ι') (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (c : lp (fun _ : ι' ↦ ℂ) 2) : lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨fun i ↦ u i * c (σ i), memℓp_phase_reindex σ u hu c⟩

private lemma lpPhaseReindex_apply {ι ι' : Type*} (σ : ι ≃ ι') (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (c : lp (fun _ : ι' ↦ ℂ) 2) (i : ι) :
    lpPhaseReindex σ u hu c i = u i * c (σ i) :=
  rfl

private lemma norm_lpPhaseReindex {ι ι' : Type*} (σ : ι ≃ ι') (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (c : lp (fun _ : ι' ↦ ℂ) 2) :
    ‖lpPhaseReindex σ u hu c‖ = ‖c‖ := by
  have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hpos.ne').mp ?_
  rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos, ← σ.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [lpPhaseReindex_apply, norm_mul, hu i, one_mul]

private lemma isSamplingSet_image_iff_of_unitary {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ ℂ ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ ℂ ℂ]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (ϕ : ℂ ≃ ℂ) (u : ℂ → ℂ) (hu : ∀ z, ‖u z‖ = 1)
    (hker₁ : ∀ z, RKHS.scalarKer H₁ z ≠ 0) (hker₂ : ∀ z, RKHS.scalarKer H₂ z ≠ 0)
    (hcov : ∀ z, U (RKHS.normKerFun H₁ z) = u z • RKHS.normKerFun H₂ (ϕ z))
    (Λ : Set ℂ) (A B : ℝ) :
    RKHS.IsSamplingSet H₂ ((ϕ : ℂ → ℂ) '' Λ) A B ↔ RKHS.IsSamplingSet H₁ Λ A B := by
  let σ : Λ ≃ ↥((ϕ : ℂ → ℂ) '' Λ) := Equiv.Set.image ϕ Λ ϕ.injective
  rw [RKHS.isSamplingSet_iff_isHilbertFrame (fun x _ ↦ hker₂ x),
    RKHS.isSamplingSet_iff_isHilbertFrame (fun x _ ↦ hker₁ x),
    ← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ,
    ← InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff U]
  simp only [InnerProductSpace.isHilbertFrame_iff, Function.comp_def]
  have hnorm : ∀ (g : H₂) (x : Λ),
      ‖⟪RKHS.normKerFun H₂ (σ x : ℂ), g⟫_ℂ‖ = ‖⟪U (RKHS.normKerFun H₁ x.val), g⟫_ℂ‖ := fun g x ↦ by
    change ‖⟪RKHS.normKerFun H₂ (ϕ x.val), g⟫_ℂ‖ = _
    rw [hcov x.val, inner_smul_left, norm_mul, RCLike.norm_conj, hu x.val, one_mul]
  simp_rw [hnorm]

private lemma isInterpolatingSet_image_iff_of_unitary {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [RKHS ℂ H₁ ℂ ℂ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [RKHS ℂ H₂ ℂ ℂ]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (ϕ : ℂ ≃ ℂ) (u : ℂ → ℂ) (hu : ∀ z, ‖u z‖ = 1)
    (hker₁ : ∀ z, RKHS.scalarKer H₁ z ≠ 0) (hker₂ : ∀ z, RKHS.scalarKer H₂ z ≠ 0)
    (hcov : ∀ z, U (RKHS.normKerFun H₁ z) = u z • RKHS.normKerFun H₂ (ϕ z))
    (Λ : Set ℂ) (M : ℝ) :
    RKHS.IsInterpolatingSet H₂ ((ϕ : ℂ → ℂ) '' Λ) M ↔ RKHS.IsInterpolatingSet H₁ Λ M := by
  let σ : Λ ≃ ↥((ϕ : ℂ → ℂ) '' Λ) := Equiv.Set.image ϕ Λ ϕ.injective
  rw [RKHS.isInterpolatingSet_iff, RKHS.isInterpolatingSet_iff]
  simp_rw [← RKHS.inner_normKerFun_left]
  have hinner : ∀ (z : ℂ) (f : H₁),
      ⟪RKHS.normKerFun H₂ (ϕ z), U f⟫_ℂ = u z * ⟪RKHS.normKerFun H₁ z, f⟫_ℂ := fun z f ↦ by
    have h1 : ⟪RKHS.normKerFun H₁ z, f⟫_ℂ = conj (u z) * ⟪RKHS.normKerFun H₂ (ϕ z), U f⟫_ℂ := by
      rw [← U.inner_map_map, hcov z, inner_smul_left]
    rw [h1, ← mul_assoc, mul_comm (u z), Complex.conj_mul', hu z, Complex.ofReal_one, one_pow,
      one_mul]
  refine ⟨fun ⟨hM, _, hc⟩ ↦ ⟨hM, fun x _ ↦ hker₁ x, fun c₁ ↦ ?_⟩,
    fun ⟨hM, _, hc⟩ ↦ ⟨hM, fun x _ ↦ hker₂ x, fun c₂ ↦ ?_⟩⟩
  · let c₂ := lpPhaseReindex σ.symm (fun y ↦ u (σ.symm y).val) (fun y ↦ hu _) c₁
    obtain ⟨g, hgeq, hgn⟩ := hc c₂
    refine ⟨U.symm g, fun x ↦ ?_, ?_⟩
    · have hy := hgeq (σ x)
      have hx : ⟪RKHS.normKerFun H₂ (ϕ x.val), U (U.symm g)⟫_ℂ = c₂ (σ x) := by
        simpa [σ, Equiv.Set.image_apply] using hy
      rw [hinner x.val (U.symm g)] at hx
      dsimp only [c₂] at hx
      rw [lpPhaseReindex_apply, σ.symm_apply_apply] at hx
      have hu0 : u x.val ≠ 0 := by rw [← norm_ne_zero_iff, hu x.val]; exact one_ne_zero
      exact mul_left_cancel₀ hu0 hx
    · rw [U.symm.norm_map, ← norm_lpPhaseReindex σ.symm (fun y ↦ u (σ.symm y).val)
        (fun y ↦ hu _) c₁]
      exact hgn
  · let c₁ := lpPhaseReindex σ (fun x ↦ conj (u x.val)) (fun x ↦ by simp [hu x.val]) c₂
    obtain ⟨f, hfeq, hfn⟩ := hc c₁
    refine ⟨U f, fun y ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := σ.surjective y
      change ⟪RKHS.normKerFun H₂ (ϕ x.val), U f⟫_ℂ = c₂ (σ x)
      rw [hinner x.val f, hfeq x]
      dsimp only [c₁]
      rw [lpPhaseReindex_apply, ← mul_assoc, mul_comm (u x.val), Complex.conj_mul', hu x.val,
        Complex.ofReal_one, one_pow, one_mul]
    · rw [U.norm_map, ← norm_lpPhaseReindex σ (fun x ↦ conj (u x.val))
        (fun x ↦ by simp [hu x.val]) c₂]
      exact hfn

private lemma norm_weylPhase (α : ℝ) (w z : ℂ) :
    ‖Complex.exp (Complex.I * (α : ℂ) * ((starRingEnd ℂ w * z).im : ℂ))‖ = 1 := by
  rw [show Complex.I * (α : ℂ) * ((starRingEnd ℂ w * z).im : ℂ) =
    (((α * (starRingEnd ℂ w * z).im : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

section Covariance

variable {α : ℝ} [Fact (0 < α)]

/-- Translation invariance of `(A, B)`-sampling sets in `BargmannFockSpace α`. -/
theorem isSamplingSet_bargmannFock_image_add_right_iff (Λ : Set ℂ) (w : ℂ) (A B : ℝ) :
    RKHS.IsSamplingSet (BargmannFockSpace α) ((· + w) '' Λ) A B ↔
      RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B :=
  isSamplingSet_image_iff_of_unitary (weylTranslation α w) (Equiv.addRight w)
    (fun z ↦ Complex.exp (Complex.I * (α : ℂ) * ((starRingEnd ℂ w * z).im : ℂ)))
    (norm_weylPhase α w)
    (scalarKer_bargmannFockSpace_ne_zero α)
    (scalarKer_bargmannFockSpace_ne_zero α)
    (fun z ↦ by simp [weylTranslation_fockNormKernel]) Λ A B

/-- Translation invariance of `M`-interpolating sets in `BargmannFockSpace α`. -/
theorem isInterpolatingSet_bargmannFock_image_add_right_iff (Λ : Set ℂ) (w : ℂ) (M : ℝ) :
    RKHS.IsInterpolatingSet (BargmannFockSpace α) ((· + w) '' Λ) M ↔
      RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M :=
  isInterpolatingSet_image_iff_of_unitary (weylTranslation α w) (Equiv.addRight w)
    (fun z ↦ Complex.exp (Complex.I * (α : ℂ) * ((starRingEnd ℂ w * z).im : ℂ)))
    (norm_weylPhase α w)
    (scalarKer_bargmannFockSpace_ne_zero α)
    (scalarKer_bargmannFockSpace_ne_zero α)
    (fun z ↦ by simp [weylTranslation_fockNormKernel]) Λ M

/-- Scale covariance of `(A, B)`-sampling sets between `BargmannFockSpace α` and
`BargmannFockSpace (α / ‖c‖ ^ 2)` (`c ≠ 0`). -/
theorem isSamplingSet_bargmannFock_image_mul_left_iff (Λ : Set ℂ) (c : ℂ) [hc : NeZero c]
    (A B : ℝ) :
    RKHS.IsSamplingSet (BargmannFockSpace (α / ‖c‖ ^ 2)) ((c * ·) '' Λ) A B ↔
      RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B :=
  isSamplingSet_image_iff_of_unitary (fockDilation α c) (Equiv.mulLeft₀ c hc.out)
    (fun _ ↦ 1) (fun _ ↦ norm_one)
    (scalarKer_bargmannFockSpace_ne_zero α)
    (scalarKer_bargmannFockSpace_ne_zero (α / ‖c‖ ^ 2))
    (fun z ↦ by simp [fockDilation_fockNormKernel]) Λ A B

/-- Scale covariance of `M`-interpolating sets between `BargmannFockSpace α` and
`BargmannFockSpace (α / ‖c‖ ^ 2)` (`c ≠ 0`). -/
theorem isInterpolatingSet_bargmannFock_image_mul_left_iff (Λ : Set ℂ) (c : ℂ) [hc : NeZero c]
    (M : ℝ) :
    RKHS.IsInterpolatingSet (BargmannFockSpace (α / ‖c‖ ^ 2)) ((c * ·) '' Λ) M ↔
      RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M :=
  isInterpolatingSet_image_iff_of_unitary (fockDilation α c) (Equiv.mulLeft₀ c hc.out)
    (fun _ ↦ 1) (fun _ ↦ norm_one)
    (scalarKer_bargmannFockSpace_ne_zero α)
    (scalarKer_bargmannFockSpace_ne_zero (α / ‖c‖ ^ 2))
    (fun z ↦ by simp [fockDilation_fockNormKernel]) Λ M

end Covariance

end Complex
