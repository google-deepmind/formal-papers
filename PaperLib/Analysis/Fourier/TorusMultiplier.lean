module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Multivariate Torus Convolution and Operator-Valued $L^2$ Fourier Multipliers

This module develops periodic convolution, bounded scalar complex $L^2$ Fourier multipliers,
basis-free real-Hilbert-space-valued Fourier analysis, spatial mean/fluctuation orthogonal
projections, and even operator-valued $L^2$ Fourier multipliers on the $d$-dimensional unit torus
`UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`) equipped with normalized Haar probability measure
`volume`.

## Main declarations

* `UnitAddTorus.torusConv`, `UnitAddTorus.torusConv_comm`, `UnitAddTorus.integrable_torusConv`,
  `UnitAddTorus.mFourierCoeff_torusConv`: periodic convolution, commutativity, integrability, and
  Fourier-coefficient multiplicativity.
* `UnitAddTorus.scalarMultiplierCLM`, `UnitAddTorus.mFourierCoeff_scalarMultiplierCLM`,
  `UnitAddTorus.norm_scalarMultiplierCLM_le`, `UnitAddTorus.scalarMultiplierCLM_comp`,
  `UnitAddTorus.scalarMultiplierCLM_add`, `UnitAddTorus.scalarMultiplierCLM_smul`,
  `UnitAddTorus.scalarMultiplierCLM_const`, `UnitAddTorus.inner_scalarMultiplierCLM`: bounded
  scalar complex $L^2$ Fourier multipliers and their norm, algebra, and adjoint properties.
* `UnitAddTorus.torusCosCoeff`, `UnitAddTorus.torusSinCoeff`,
  `UnitAddTorus.hasSum_inner_torusCoeff`, `UnitAddTorus.hasSum_norm_sq_torusCoeff`,
  `UnitAddTorus.eq_of_torusCoeff_eq`: basis-free real cosine/sine Fourier coefficients, Real
  Parseval/Plancherel identities, and uniqueness on $L^2(\mathbb{T}^d; E)$.
* `UnitAddTorus.torusMean`, `UnitAddTorus.torusMeanProj`, `UnitAddTorus.torusFluctProj`,
  `UnitAddTorus.inner_torusMeanProj_torusFluctProj`,
  `UnitAddTorus.norm_sq_eq_norm_sq_mean_add_fluct`: spatial mean and fluctuation projections.
* `UnitAddTorus.torusOpMultiplierCLM`, `UnitAddTorus.torusCosCoeff_torusOpMultiplierCLM`,
  `UnitAddTorus.torusSinCoeff_torusOpMultiplierCLM`, `UnitAddTorus.torusMean_torusOpMultiplierCLM`,
  `UnitAddTorus.eq_torusOpMultiplierCLM_iff`, `UnitAddTorus.norm_torusOpMultiplierCLM_le`,
  `UnitAddTorus.torusOpMultiplierCLM_add`, `UnitAddTorus.torusOpMultiplierCLM_smul`,
  `UnitAddTorus.torusOpMultiplierCLM_comp`, `UnitAddTorus.torusOpMultiplierCLM_const`,
  `UnitAddTorus.inner_torusOpMultiplierCLM`, `UnitAddTorus.inner_torusOpMultiplierCLM_self_adjoint`,
  `UnitAddTorus.inner_torusOpMultiplierCLM_nonneg`,
  `UnitAddTorus.inner_torusOpMultiplierCLM_eq_zero`,
  `UnitAddTorus.torusOpMultiplierCLM_zero_mode_eq_fluct`,
  `UnitAddTorus.exists_nontrivial_torusOpMultiplierCLM_witness`: even operator-valued $L^2$
  Fourier multipliers and concrete nontriviality witnesses.
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped ComplexConjugate Convolution ENNReal InnerProductSpace

namespace UnitAddTorus

/-! ### 0. Internal Bridge Between Global `volume` and Product `haarAddCircle` -/

section VolumeBridge

private def lpCastMeasure {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (n : d → ℤ) :
    mFourierCoeff (lpCastMeasure h f) n = mFourierCoeff f n := by subst h; rfl

private theorem integral_conj_mul_lpCastMeasure {d : Type*}
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f g : Lp ℂ 2 μ₁) :
    ∫ t, conj ((lpCastMeasure h f) t) * (lpCastMeasure h g) t ∂μ₂ =
      ∫ t, conj (f t) * g t ∂μ₁ := by subst h; rfl

variable {d : Type*} [Fintype d]

private def mFourierReprVol :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))).trans
    mFourierBasis.repr

private theorem mFourierReprVol_apply (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (n : d → ℤ) : mFourierReprVol f n = mFourierCoeff f n :=
  (mFourierBasis_repr _ n).trans (mFourierCoeff_lpCastMeasure _ f n)

private theorem hasSum_prod_mFourierCoeff_vol
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun n ↦ conj (mFourierCoeff f n) * mFourierCoeff g n) (∫ t, conj (f t) * g t) := by
  let e := lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))
  have hL : (fun n ↦ conj (mFourierCoeff (e f) n) * mFourierCoeff (e g) n) =
      fun n ↦ conj (mFourierCoeff f n) * mFourierCoeff g n :=
    funext fun n ↦ by rw [mFourierCoeff_lpCastMeasure, mFourierCoeff_lpCastMeasure]
  have hR := integral_conj_mul_lpCastMeasure
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d)) f g
  exact hL ▸ hR ▸ hasSum_prod_mFourierCoeff (e f) (e g)

private theorem hasSum_sq_mFourierCoeff_vol (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun n ↦ ‖mFourierCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_vol f f)
  have hL : (fun n ↦ Complex.reCLM (conj (mFourierCoeff f n) * mFourierCoeff f n)) =
      fun n ↦ ‖mFourierCoeff f n‖ ^ 2 :=
    funext fun n ↦ by rw [Complex.reCLM_apply, Complex.conj_mul', ← ofReal_pow, ofReal_re]
  have hR : Complex.reCLM (∫ t, conj (f t) * f t) = ‖f‖ ^ 2 := by
    have hint : (∫ t, conj (f t) * f t) = ⟪f, f⟫_ℂ := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only; rw [RCLike.inner_apply, mul_comm])
    rw [hint, Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL, hR] at h

end VolumeBridge

/-! ### 1. Multivariate Periodic Convolution on `UnitAddTorus d` -/

section Convolution

variable {d : Type*} [Fintype d]

/-- **Multivariate periodic convolution** on `UnitAddTorus d` with respect to normalized Haar
probability measure `volume`: `(torusConv f g) x = ∫ y, f (x - y) * g y`. -/
def torusConv (f g : UnitAddTorus d → ℂ) (x : UnitAddTorus d) : ℂ :=
  ∫ y : UnitAddTorus d, f (x - y) * g y

/-- Definitional unfolding of `torusConv`. -/
theorem torusConv_def (f g : UnitAddTorus d → ℂ) :
    torusConv f g = fun x ↦ ∫ y : UnitAddTorus d, f (x - y) * g y := by rfl

/-- Pointwise evaluation formula for `torusConv`. -/
theorem torusConv_apply (f g : UnitAddTorus d → ℂ) (x : UnitAddTorus d) :
    torusConv f g x = ∫ y : UnitAddTorus d, f (x - y) * g y := by rfl

private theorem torusConv_eq_convolution (f g : UnitAddTorus d → ℂ) :
    torusConv f g = (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := by
  ext x; simp only [torusConv_apply, convolution_def, ContinuousLinearMap.mul_apply', mul_comm]

/-- **Commutativity of multivariate periodic convolution** on `UnitAddTorus d`. -/
theorem torusConv_comm (f g : UnitAddTorus d → ℂ) : torusConv f g = torusConv g f := by
  ext x
  rw [torusConv_apply, torusConv_apply,
    ← integral_sub_left_eq_self (fun y ↦ f (x - y) * g y) volume x]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [sub_sub_cancel, mul_comm])

/-- Periodic convolution of integrable functions on `UnitAddTorus d` is integrable. -/
theorem integrable_torusConv {f g : UnitAddTorus d → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (torusConv f g) := by
  rw [torusConv_eq_convolution]; exact hg.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf

/-- **Multivariate Fourier Convolution Theorem** on `UnitAddTorus d`: for integrable `f` and `g`,
the `n`-th Fourier coefficient of `torusConv f g` equals `mFourierCoeff f n * mFourierCoeff g n`. -/
theorem mFourierCoeff_torusConv {f g : UnitAddTorus d → ℂ}
    (hf : Integrable f) (hg : Integrable g) (n : d → ℤ) :
    mFourierCoeff (torusConv f g) n = mFourierCoeff f n * mFourierCoeff g n := by
  have hprod : Integrable (fun p : UnitAddTorus d × UnitAddTorus d ↦ f (p.1 - p.2) * g p.2)
      (volume.prod volume) := by
    simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
      hg.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf
  have hprod_f : Integrable
      (fun p : UnitAddTorus d × UnitAddTorus d ↦ mFourier (-n) p.1 * (f (p.1 - p.2) * g p.2))
      (volume.prod volume) :=
    hprod.bdd_smul 1 ((mFourier (-n)).continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ (norm_mFourier_apply (-n) p.1).le)
  have hslice : ∀ᵐ x : UnitAddTorus d, Integrable (fun y ↦ f (x - y) * g y) :=
    (hg.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hf).mono fun x hx ↦ by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', mul_comm] using hx
  calc
    mFourierCoeff (torusConv f g) n
        = ∫ x, mFourier (-n) x * ∫ y, f (x - y) * g y := by
          simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusConv_apply,
            smul_eq_mul]
    _ = ∫ x, ∫ y, mFourier (-n) x * (f (x - y) * g y) :=
          integral_congr_ae (hslice.mono fun _ _ ↦ (integral_const_mul _ _).symm)
    _ = ∫ y, ∫ x, mFourier (-n) x * (f (x - y) * g y) := integral_integral_swap hprod_f
    _ = ∫ y, (mFourier (-n) y * g y) * mFourierCoeff f n := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          have hterm (x : UnitAddTorus d) : mFourier (-n) x * (f (x - y) * g y) =
              (mFourier (-n) y * g y) * (mFourier (-n) (x - y) * f (x - y)) := by
            conv_lhs => rw [← add_sub_cancel y x, mFourier_apply_add]
            rw [show y + (x - y) - y = x - y by abel]; ring
          simp_rw [hterm, integral_const_mul,
            integral_sub_right_eq_self (fun z ↦ mFourier (-n) z * f z) y]
          rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp only [smul_eq_mul]
    _ = mFourierCoeff f n * mFourierCoeff g n := by
          rw [integral_mul_const, mul_comm]
          congr 1
          rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          simp only [smul_eq_mul]

end Convolution

/-! ### 2. Scalar Complex `L²` Fourier Multipliers on `UnitAddTorus d` -/

section ScalarMultiplier

private def lpMulCLM {ι : Type*} [Nonempty ι] (m : ι → ℂ) (hm : ∃ C, ∀ n, ‖m n‖ ≤ C) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 := by
  have hC : ∃ C, 0 ≤ C ∧ ∀ n, ‖m n‖ ≤ C := by
    obtain ⟨C, hC⟩ := hm; obtain ⟨n₀⟩ := ‹Nonempty ι›
    exact ⟨C, (norm_nonneg (m n₀)).trans (hC n₀), hC⟩
  let C : ℝ := hC.choose
  have hC0 : 0 ≤ C := hC.choose_spec.1
  have hCb : ∀ n, ‖m n‖ ≤ C := hC.choose_spec.2
  have hpt (x : lp (fun _ : ι ↦ ℂ) 2) (n : ι) :
      ‖m n * x n‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ‖x n‖ ^ (2 : ℝ) := by
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hCb n) (by norm_num)) (by positivity)
  have hmem (x : lp (fun _ : ι ↦ ℂ) 2) : Memℓp (fun n ↦ m n * x n) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact (((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 x.memℓp).mul_left
      (C ^ (2 : ℝ))).of_nonneg_of_le (fun _ ↦ by positivity) (hpt x)
  refine LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ m n * x n, hmem x⟩
      map_add' := fun x y ↦ by
        ext n; simp only [lp.coe_mk, FunLike.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ by
        ext n
        simp only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm] }
    C fun x ↦ ?_
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hx := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 x.memℓp
  have hmx := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (hmem x)
  have hsum : ∑' n, ‖m n * x n‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ∑' n, ‖x n‖ ^ (2 : ℝ) := by
    rw [← tsum_mul_left]; exact hmx.tsum_le_tsum (hpt x) (hx.mul_left _)
  calc
    (∑' n, ‖(⟨fun k ↦ m k * x k, hmem x⟩ : lp (fun _ : ι ↦ ℂ) 2) n‖ ^ (2 : ℝ≥0∞).toReal) ^
        (1 / (2 : ℝ≥0∞).toReal)
        = (∑' n, ‖m n * x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by simp only [lp.coe_mk]; norm_num
    _ ≤ (C ^ (2 : ℝ) * ∑' n, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hsum (by norm_num)
    _ = C * (∑' n, ‖x n‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          rw [Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
            ← Real.rpow_mul hC0]; norm_num

private theorem lpMulCLM_apply {ι : Type*} [Nonempty ι] (m : ι → ℂ)
    (hm : ∃ C, ∀ n, ‖m n‖ ≤ C) (x : lp (fun _ : ι ↦ ℂ) 2) (n : ι) :
    lpMulCLM m hm x n = m n * x n := rfl

variable {d : Type*} [Fintype d]

/-- Two elements of `L²(UnitAddTorus d, ℂ)` with identical Fourier coefficients are equal. -/
theorem eq_of_mFourierCoeff_eq {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (h : ∀ n : d → ℤ, mFourierCoeff f n = mFourierCoeff g n) : f = g :=
  mFourierReprVol.injective (by ext n; rw [mFourierReprVol_apply, mFourierReprVol_apply, h n])

/-- **Scalar complex `L²` Fourier multiplier** on `UnitAddTorus d` associated with a uniformly
bounded symbol `m : (d → ℤ) → ℂ`. -/
def scalarMultiplierCLM (m : (d → ℤ) → ℂ) (hm : ∃ C, ∀ n, ‖m n‖ ≤ C) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  mFourierReprVol.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lpMulCLM m hm).comp mFourierReprVol.toLinearIsometry.toContinuousLinearMap)

/-- The `n`-th Fourier coefficient of `scalarMultiplierCLM m hm f` is `m n * mFourierCoeff f n`. -/
@[simp]
theorem mFourierCoeff_scalarMultiplierCLM (m : (d → ℤ) → ℂ) (hm : ∃ C, ∀ n, ‖m n‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    mFourierCoeff (scalarMultiplierCLM m hm f) n = m n * mFourierCoeff f n := by
  rw [← mFourierReprVol_apply]
  simp only [scalarMultiplierCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply, lpMulCLM_apply, mFourierReprVol_apply]

/-- **Operator-norm bound** for a scalar `L²` Fourier multiplier on `UnitAddTorus d`. -/
theorem norm_scalarMultiplierCLM_le (m : (d → ℤ) → ℂ) (hm : ∃ C, ∀ n, ‖m n‖ ≤ C)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ n, ‖m n‖ ≤ C) : ‖scalarMultiplierCLM m hm‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  have hsq : ‖scalarMultiplierCLM m hm f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n ↦ ?_) (hasSum_sq_mFourierCoeff_vol _)
      ((hasSum_sq_mFourierCoeff_vol f).mul_left (C ^ 2))
    rw [mFourierCoeff_scalarMultiplierCLM, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (scalarMultiplierCLM m hm f), mul_nonneg hC (norm_nonneg f)]

/-- Composition of scalar `L²` Fourier multipliers corresponds to pointwise product of symbols. -/
theorem scalarMultiplierCLM_comp {m₁ m₂ : (d → ℤ) → ℂ}
    (h₁ : ∃ C, ∀ n, ‖m₁ n‖ ≤ C) (h₂ : ∃ C, ∀ n, ‖m₂ n‖ ≤ C)
    (h₁₂ : ∃ C, ∀ n, ‖m₁ n * m₂ n‖ ≤ C) :
    scalarMultiplierCLM (fun n ↦ m₁ n * m₂ n) h₁₂ =
      (scalarMultiplierCLM m₁ h₁).comp (scalarMultiplierCLM m₂ h₂) := by
  ext f : 1; refine eq_of_mFourierCoeff_eq fun n ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, mFourierCoeff_scalarMultiplierCLM, mul_assoc]

/-- Addition of scalar `L²` Fourier multipliers corresponds to pointwise sum of symbols. -/
theorem scalarMultiplierCLM_add {m₁ m₂ : (d → ℤ) → ℂ}
    (h₁ : ∃ C, ∀ n, ‖m₁ n‖ ≤ C) (h₂ : ∃ C, ∀ n, ‖m₂ n‖ ≤ C)
    (h₁₂ : ∃ C, ∀ n, ‖m₁ n + m₂ n‖ ≤ C) :
    scalarMultiplierCLM (fun n ↦ m₁ n + m₂ n) h₁₂ =
      scalarMultiplierCLM m₁ h₁ + scalarMultiplierCLM m₂ h₂ := by
  ext f : 1; refine eq_of_mFourierCoeff_eq fun n ↦ ?_
  rw [add_apply, mFourierCoeff_scalarMultiplierCLM, ← mFourierReprVol_apply (_ + _), map_add,
    FunLike.coe_add, Pi.add_apply, mFourierReprVol_apply, mFourierReprVol_apply,
    mFourierCoeff_scalarMultiplierCLM, mFourierCoeff_scalarMultiplierCLM, add_mul]

/-- Scalar multiplication of a scalar `L²` Fourier multiplier scales its symbol. -/
theorem scalarMultiplierCLM_smul (c : ℂ) {m : (d → ℤ) → ℂ}
    (hm : ∃ C, ∀ n, ‖m n‖ ≤ C) (hcm : ∃ C, ∀ n, ‖c * m n‖ ≤ C) :
    scalarMultiplierCLM (fun n ↦ c * m n) hcm = c • scalarMultiplierCLM m hm := by
  ext f : 1; refine eq_of_mFourierCoeff_eq fun n ↦ ?_
  rw [smul_apply, mFourierCoeff_scalarMultiplierCLM, ← mFourierReprVol_apply (c • _), map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mFourierReprVol_apply,
    mFourierCoeff_scalarMultiplierCLM, mul_assoc]

/-- A constant symbol `c` induces scalar multiplication `c • id` on `L²(UnitAddTorus d, ℂ)`. -/
theorem scalarMultiplierCLM_const (c : ℂ) (hc : ∃ C, ∀ _ : d → ℤ, ‖c‖ ≤ C) :
    scalarMultiplierCLM (fun _ ↦ c) hc = c • ContinuousLinearMap.id ℂ _ := by
  ext f : 1; refine eq_of_mFourierCoeff_eq fun n ↦ ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, mFourierCoeff_scalarMultiplierCLM,
    ← mFourierReprVol_apply (c • _), map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mFourierReprVol_apply]

/-- **Adjoint identity** for scalar `L²` Fourier multipliers: the adjoint of symbol `m` has
complex-conjugate symbol `conj ∘ m`. -/
theorem inner_scalarMultiplierCLM {m : (d → ℤ) → ℂ}
    (hm : ∃ C, ∀ n, ‖m n‖ ≤ C) (hm' : ∃ C, ∀ n, ‖conj (m n)‖ ≤ C)
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    ⟪scalarMultiplierCLM m hm f, g⟫_ℂ =
      ⟪f, scalarMultiplierCLM (fun n ↦ conj (m n)) hm' g⟫_ℂ := by
  have h1 := hasSum_prod_mFourierCoeff_vol (scalarMultiplierCLM m hm f) g
  have h2 := hasSum_prod_mFourierCoeff_vol f (scalarMultiplierCLM (fun n ↦ conj (m n)) hm' g)
  have hEq : (fun n ↦ conj (mFourierCoeff (scalarMultiplierCLM m hm f) n) * mFourierCoeff g n) =
      fun n ↦ conj (mFourierCoeff f n) *
        mFourierCoeff (scalarMultiplierCLM (fun n ↦ conj (m n)) hm' g) n :=
    funext fun n ↦ by simp only [mFourierCoeff_scalarMultiplierCLM, map_mul]; ring
  rw [hEq] at h1
  simpa only [L2.inner_def, RCLike.inner_apply, mul_comm] using h1.unique h2

end ScalarMultiplier

/-! ### 3. Basis-Free Real-Hilbert-Space Fourier Coefficients -/

section RealFourierCoeff

variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cosine Fourier coefficient** of `f : UnitAddTorus d → E`:
`torusCosCoeff f n = ∫ x, (mFourier (-n) x).re • f x`. -/
def torusCosCoeff (f : UnitAddTorus d → E) (n : d → ℤ) : E :=
  ∫ x : UnitAddTorus d, (mFourier (-n) x).re • f x

/-- **Sine Fourier coefficient** of `f : UnitAddTorus d → E`:
`torusSinCoeff f n = ∫ x, (mFourier (-n) x).im • f x`. -/
def torusSinCoeff (f : UnitAddTorus d → E) (n : d → ℤ) : E :=
  ∫ x : UnitAddTorus d, (mFourier (-n) x).im • f x

/-- Definitional unfolding of `torusCosCoeff`. -/
theorem torusCosCoeff_def (f : UnitAddTorus d → E) (n : d → ℤ) :
    torusCosCoeff f n = ∫ x : UnitAddTorus d, (mFourier (-n) x).re • f x := by rfl

/-- Definitional unfolding of `torusSinCoeff`. -/
theorem torusSinCoeff_def (f : UnitAddTorus d → E) (n : d → ℤ) :
    torusSinCoeff f n = ∫ x : UnitAddTorus d, (mFourier (-n) x).im • f x := by rfl

/-- `torusCosCoeff` respects a.e. equality. -/
theorem torusCosCoeff_congr_ae {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) (n : d → ℤ) :
    torusCosCoeff f n = torusCosCoeff g n :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- `torusSinCoeff` respects a.e. equality. -/
theorem torusSinCoeff_congr_ae {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) (n : d → ℤ) :
    torusSinCoeff f n = torusSinCoeff g n :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- The zero-frequency cosine Fourier coefficient equals the spatial integral. -/
@[simp]
theorem torusCosCoeff_zero (f : UnitAddTorus d → E) :
    torusCosCoeff f 0 = ∫ x : UnitAddTorus d, f x := by simp [torusCosCoeff, mFourier_zero]

/-- The zero-frequency sine Fourier coefficient vanishes identically. -/
@[simp]
theorem torusSinCoeff_zero (f : UnitAddTorus d → E) :
    torusSinCoeff f 0 = 0 := by simp [torusSinCoeff, mFourier_zero]

/-- Cosine Fourier coefficients are even in the frequency `n`. -/
@[simp]
theorem torusCosCoeff_neg (f : UnitAddTorus d → E) (n : d → ℤ) :
    torusCosCoeff f (-n) = torusCosCoeff f n := by
  simp only [torusCosCoeff, neg_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [mFourier_neg, conj_re])

/-- Sine Fourier coefficients are odd in the frequency `n`. -/
@[simp]
theorem torusSinCoeff_neg (f : UnitAddTorus d → E) (n : d → ℤ) :
    torusSinCoeff f (-n) = -torusSinCoeff f n := by
  simp only [torusSinCoeff, neg_neg, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [mFourier_neg, conj_im, neg_smul, neg_neg])

private lemma integrable_re_mFourier_smul {f : UnitAddTorus d → E} (hf : Integrable f) (n : d → ℤ) :
    Integrable (fun x : UnitAddTorus d ↦ (mFourier (-n) x).re • f x) :=
  hf.bdd_smul 1 (Complex.continuous_re.comp (mFourier (-n)).continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦
      (Complex.abs_re_le_norm (mFourier (-n) x)).trans (norm_mFourier_apply (-n) x).le)

private lemma integrable_im_mFourier_smul {f : UnitAddTorus d → E} (hf : Integrable f) (n : d → ℤ) :
    Integrable (fun x : UnitAddTorus d ↦ (mFourier (-n) x).im • f x) :=
  hf.bdd_smul 1 (Complex.continuous_im.comp (mFourier (-n)).continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦
      (Complex.abs_im_le_norm (mFourier (-n) x)).trans (norm_mFourier_apply (-n) x).le)

/-- Additivity of `torusCosCoeff` on integrable functions. -/
theorem torusCosCoeff_add {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (n : d → ℤ) : torusCosCoeff (f + g) n = torusCosCoeff f n + torusCosCoeff g n := by
  simp only [torusCosCoeff, Pi.add_apply, smul_add]
  exact integral_add (integrable_re_mFourier_smul hf n) (integrable_re_mFourier_smul hg n)

/-- Additivity of `torusSinCoeff` on integrable functions. -/
theorem torusSinCoeff_add {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (n : d → ℤ) : torusSinCoeff (f + g) n = torusSinCoeff f n + torusSinCoeff g n := by
  simp only [torusSinCoeff, Pi.add_apply, smul_add]
  exact integral_add (integrable_im_mFourier_smul hf n) (integrable_im_mFourier_smul hg n)

/-- Real homogeneity of `torusCosCoeff`. -/
@[simp]
theorem torusCosCoeff_smul (c : ℝ) (f : UnitAddTorus d → E) (n : d → ℤ) :
    torusCosCoeff (c • f) n = c • torusCosCoeff f n := by
  simp only [torusCosCoeff, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- Real homogeneity of `torusSinCoeff`. -/
@[simp]
theorem torusSinCoeff_smul (c : ℝ) (f : UnitAddTorus d → E) (n : d → ℤ) :
    torusSinCoeff (c • f) n = c • torusSinCoeff f n := by
  simp only [torusSinCoeff, Pi.smul_apply, smul_comm _ c, integral_smul]

private theorem torusCosCoeff_sub_lp (f g : Lp E 2 (volume : Measure (UnitAddTorus d)))
    (n : d → ℤ) : torusCosCoeff (f - g) n = torusCosCoeff f n - torusCosCoeff g n := by
  rw [torusCosCoeff_congr_ae (Lp.coeFn_sub f g), sub_eq_add_neg,
    torusCosCoeff_add ((Lp.memLp f).integrable one_le_two)
      ((Lp.memLp g).integrable one_le_two).neg]
  have hneg : torusCosCoeff (-(g : UnitAddTorus d → E)) n = -torusCosCoeff g n := by
    simpa only [neg_one_smul] using torusCosCoeff_smul (-1 : ℝ) g n
  rw [hneg, sub_eq_add_neg]

private theorem torusSinCoeff_sub_lp (f g : Lp E 2 (volume : Measure (UnitAddTorus d)))
    (n : d → ℤ) : torusSinCoeff (f - g) n = torusSinCoeff f n - torusSinCoeff g n := by
  rw [torusSinCoeff_congr_ae (Lp.coeFn_sub f g), sub_eq_add_neg,
    torusSinCoeff_add ((Lp.memLp f).integrable one_le_two)
      ((Lp.memLp g).integrable one_le_two).neg]
  have hneg : torusSinCoeff (-(g : UnitAddTorus d → E)) n = -torusSinCoeff g n := by
    simpa only [neg_one_smul] using torusSinCoeff_smul (-1 : ℝ) g n
  rw [hneg, sub_eq_add_neg]

/-- Postcomposition with a continuous real-linear map commutes with `torusCosCoeff`. -/
theorem torusCosCoeff_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F)
    {f : UnitAddTorus d → E} (hf : Integrable f) (n : d → ℤ) :
    torusCosCoeff (fun x ↦ A (f x)) n = A (torusCosCoeff f n) := by
  simp only [torusCosCoeff]
  rw [← A.integral_comp_comm (integrable_re_mFourier_smul hf n)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [map_smul])

/-- Postcomposition with a continuous real-linear map commutes with `torusSinCoeff`. -/
theorem torusSinCoeff_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F)
    {f : UnitAddTorus d → E} (hf : Integrable f) (n : d → ℤ) :
    torusSinCoeff (fun x ↦ A (f x)) n = A (torusSinCoeff f n) := by
  simp only [torusSinCoeff]
  rw [← A.integral_comp_comm (integrable_im_mFourier_smul hf n)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [map_smul])

private theorem integral_mFourier_eq (n : d → ℤ) :
    ∫ x : UnitAddTorus d, mFourier n x = (Pi.single n 1 : (d → ℤ) → ℂ) 0 := by
  have h := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := d) n 0
  simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, mFourier_zero,
    one_apply, smul_eq_mul, one_mul] using h

private theorem integral_re_mFourier_neg (n : d → ℤ) :
    ∫ x : UnitAddTorus d, (mFourier (-n) x).re = if n = 0 then 1 else 0 := by
  have hcomm := Complex.reCLM.integral_comp_comm
    ((mFourier (-n)).continuous.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _))
  change ∫ x, (mFourier (-n) x).re = (∫ x, mFourier (-n) x).re at hcomm
  rw [hcomm, integral_mFourier_eq]
  by_cases hn : n = 0 <;> simp [hn, eq_comm]

private theorem integral_im_mFourier_neg (n : d → ℤ) :
    ∫ x : UnitAddTorus d, (mFourier (-n) x).im = 0 := by
  have hcomm := Complex.imCLM.integral_comp_comm
    ((mFourier (-n)).continuous.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _))
  change ∫ x, (mFourier (-n) x).im = (∫ x, mFourier (-n) x).im at hcomm
  rw [hcomm, integral_mFourier_eq]
  by_cases hn : n = 0 <;> simp [hn, eq_comm]

/-- Cosine Fourier coefficients of a constant function vanish at nonzero frequencies and equal `c`
at `0`. -/
theorem torusCosCoeff_const [CompleteSpace E] (c : E) (n : d → ℤ) :
    torusCosCoeff (fun _ ↦ c) n = if n = 0 then c else 0 := by
  rw [torusCosCoeff, integral_smul_const, integral_re_mFourier_neg]; split_ifs <;> simp

/-- Sine Fourier coefficients of a constant function vanish at every frequency. -/
@[simp]
theorem torusSinCoeff_const [CompleteSpace E] (c : E) (n : d → ℤ) :
    torusSinCoeff (fun _ ↦ c) n = 0 := by
  rw [torusSinCoeff, integral_smul_const, integral_im_mFourier_neg, zero_smul]

/-- **Spatial mean** of `f : L²(UnitAddTorus d, E)`: `torusMean f = ∫ x, f x`. -/
def torusMean (f : Lp E 2 (volume : Measure (UnitAddTorus d))) : E :=
  ∫ x : UnitAddTorus d, f x

/-- Definitional unfolding of `torusMean`. -/
theorem torusMean_def (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    torusMean f = ∫ x : UnitAddTorus d, f x := by rfl

/-- The spatial mean coincides with the zero-frequency cosine Fourier coefficient. -/
theorem torusMean_eq_torusCosCoeff_zero (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    torusMean f = torusCosCoeff f 0 := (torusCosCoeff_zero f).symm

/-- The spatial mean of a constant `L²` function is that constant. -/
@[simp]
theorem torusMean_const [CompleteSpace E] (c : E) :
    torusMean (Lp.const (α := UnitAddTorus d) 2 volume c) = c := by
  rw [torusMean_def, integral_congr_ae (Lp.coeFn_const 2 volume c)]
  change ∫ _ : UnitAddTorus d, c = c
  rw [integral_const, MeasureTheory.probReal_univ, one_smul]

end RealFourierCoeff

/-! ### 4. Real Parseval/Plancherel and Mean/Fluctuation Projections -/

section RealParsevalAndProjections

variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def coordCLM {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (i : ι) :
    Lp E 2 (volume : Measure (UnitAddTorus d)) →L[ℝ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  (Complex.ofRealCLM.comp (innerSL ℝ (b i))).compLpL 2 volume

private theorem coordCLM_ae {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (i : ι)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    (coordCLM b i f : UnitAddTorus d → ℂ) =ᵐ[volume] fun x ↦ (⟪b i, f x⟫_ℝ : ℂ) :=
  (Complex.ofRealCLM.comp (innerSL ℝ (b i))).coeFn_compLpL f

variable [FiniteDimensional ℝ E]

private theorem mFourierCoeff_coordCLM {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (i : ι) (f : Lp E 2 (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    mFourierCoeff (coordCLM b i f) n =
      (⟪b i, torusCosCoeff f n⟫_ℝ : ℂ) + (⟪b i, torusSinCoeff f n⟫_ℝ : ℂ) * I := by
  have hf : Integrable f := (Lp.memLp f).integrable one_le_two
  have hEq : mFourierCoeff (coordCLM b i f) n =
      ∫ x : UnitAddTorus d, mFourier (-n) x * (⟪b i, f x⟫_ℝ : ℂ) := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae ((coordCLM_ae b i f).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, smul_eq_mul])
  have hint : Integrable (fun x : UnitAddTorus d ↦ mFourier (-n) x * (⟪b i, f x⟫_ℝ : ℂ)) :=
    ((Complex.ofRealCLM.comp (innerSL ℝ (b i))).integrable_comp hf).bdd_smul 1
      (mFourier (-n)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_mFourier_apply (-n) x).le)
  apply Complex.ext
  · rw [hEq, show (∫ x, mFourier (-n) x * (⟪b i, f x⟫_ℝ : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-n) x * (⟪b i, f x⟫_ℝ : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    rw [show ⟪b i, torusCosCoeff f n⟫_ℝ = innerSL ℝ (b i) (torusCosCoeff f n) from rfl,
      ← torusCosCoeff_comp_clm (innerSL ℝ (b i)) hf n, torusCosCoeff]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Complex.mul_re, smul_eq_mul])
  · rw [hEq, show (∫ x, mFourier (-n) x * (⟪b i, f x⟫_ℝ : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-n) x * (⟪b i, f x⟫_ℝ : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
    rw [show ⟪b i, torusSinCoeff f n⟫_ℝ = innerSL ℝ (b i) (torusSinCoeff f n) from rfl,
      ← torusSinCoeff_comp_clm (innerSL ℝ (b i)) hf n, torusSinCoeff]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Complex.mul_im, smul_eq_mul])

/-- **Real Parseval identity** on `L²(UnitAddTorus d, E)`: the inner product `⟪f, g⟫_ℝ` equals the
sum over frequencies of `⟪torusCosCoeff f n, torusCosCoeff g n⟫_ℝ +
⟪torusSinCoeff f n, torusSinCoeff g n⟫_ℝ`. -/
theorem hasSum_inner_torusCoeff (f g : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun n : d → ℤ ↦
      ⟪torusCosCoeff f n, torusCosCoeff g n⟫_ℝ + ⟪torusSinCoeff f n, torusSinCoeff g n⟫_ℝ)
      ⟪f, g⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      HasSum (fun n : d → ℤ ↦
        ⟪b i, torusCosCoeff f n⟫_ℝ * ⟪b i, torusCosCoeff g n⟫_ℝ +
          ⟪b i, torusSinCoeff f n⟫_ℝ * ⟪b i, torusSinCoeff g n⟫_ℝ)
        (∫ x : UnitAddTorus d, ⟪b i, f x⟫_ℝ * ⟪b i, g x⟫_ℝ) := by
    have h := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_vol (coordCLM b i f) (coordCLM b i g))
    have hL : (fun n ↦ Complex.reCLM (conj (mFourierCoeff (coordCLM b i f) n) *
          mFourierCoeff (coordCLM b i g) n)) =
        fun n ↦ ⟪b i, torusCosCoeff f n⟫_ℝ * ⟪b i, torusCosCoeff g n⟫_ℝ +
          ⟪b i, torusSinCoeff f n⟫_ℝ * ⟪b i, torusSinCoeff g n⟫_ℝ := by
      funext n
      simp only [Complex.reCLM_apply, mFourierCoeff_coordCLM, map_add, map_mul, conj_ofReal,
        conj_I, Complex.mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_neg, neg_re, neg_im,
        Complex.I_re, Complex.I_im, mul_I_im]
      ring
    have hR : Complex.reCLM (∫ x, conj (coordCLM b i f x) * coordCLM b i g x) =
        ∫ x, ⟪b i, f x⟫_ℝ * ⟪b i, g x⟫_ℝ := by
      have hint : Integrable (fun x ↦ conj (coordCLM b i f x) * coordCLM b i g x) :=
        (L2.integrable_inner (𝕜 := ℂ) (coordCLM b i f) (coordCLM b i g)).congr
          (Eventually.of_forall fun _ ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])
      rw [← Complex.reCLM.integral_comp_comm hint]
      exact integral_congr_ae ((coordCLM_ae b i f).mp ((coordCLM_ae b i g).mono fun _ hgx hfx ↦ by
        dsimp only at hfx hgx ⊢
        rw [hfx, hgx, Complex.reCLM_apply, conj_ofReal, ← ofReal_mul, ofReal_re]))
    rwa [hL, hR] at h
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hterm : (fun n : d → ℤ ↦ ∑ i, (⟪b i, torusCosCoeff f n⟫_ℝ * ⟪b i, torusCosCoeff g n⟫_ℝ +
        ⟪b i, torusSinCoeff f n⟫_ℝ * ⟪b i, torusSinCoeff g n⟫_ℝ)) =
      fun n ↦ ⟪torusCosCoeff f n, torusCosCoeff g n⟫_ℝ +
        ⟪torusSinCoeff f n, torusSinCoeff g n⟫_ℝ := funext fun n ↦ by
    rw [Finset.sum_add_distrib]
    congr 1 <;> simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner _ _
  have htot : ∑ i, (∫ x : UnitAddTorus d, ⟪b i, f x⟫_ℝ * ⟪b i, g x⟫_ℝ) = ⟪f, g⟫_ℝ := by
    rw [← integral_finsetSum]
    · rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (f x) (g x))
    · intro i _
      refine (Complex.reCLM.integrable_comp
        (L2.integrable_inner (𝕜 := ℂ) (coordCLM b i f) (coordCLM b i g))).congr ?_
      filter_upwards [coordCLM_ae b i f, coordCLM_ae b i g] with x hfx hgx
      rw [Complex.reCLM_apply, RCLike.inner_apply, hfx, hgx, conj_ofReal, ← ofReal_mul, ofReal_re,
        mul_comm]
  rwa [hterm, htot] at hsum

/-- **Real Plancherel identity** on `L²(UnitAddTorus d, E)`: `‖f‖ ^ 2` equals the sum over
frequencies of `‖torusCosCoeff f n‖ ^ 2 + ‖torusSinCoeff f n‖ ^ 2`. -/
theorem hasSum_norm_sq_torusCoeff (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun n : d → ℤ ↦ ‖torusCosCoeff f n‖ ^ 2 + ‖torusSinCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using hasSum_inner_torusCoeff f f

/-- Two elements of `L²(UnitAddTorus d, E)` with identical cosine and sine Fourier coefficients
are equal. -/
theorem eq_of_torusCoeff_eq {f g : Lp E 2 (volume : Measure (UnitAddTorus d))}
    (hcos : ∀ n : d → ℤ, torusCosCoeff f n = torusCosCoeff g n)
    (hsin : ∀ n : d → ℤ, torusSinCoeff f n = torusSinCoeff g n) : f = g := by
  have hsub := hasSum_norm_sq_torusCoeff (f - g)
  have hzero : (fun n : d → ℤ ↦ ‖torusCosCoeff (f - g) n‖ ^ 2 + ‖torusSinCoeff (f - g) n‖ ^ 2) =
      fun _ ↦ 0 := funext fun n ↦ by
    rw [torusCosCoeff_sub_lp, torusSinCoeff_sub_lp, hcos n, hsin n, sub_self, sub_self]; simp
  rw [hzero] at hsub
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (hsub.unique hasSum_zero)))

/-- The spatial mean is bounded in norm by the `L²` norm: `‖torusMean f‖ ≤ ‖f‖`. -/
theorem norm_torusMean_le (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ‖torusMean f‖ ≤ ‖f‖ := by
  have hsum := hasSum_norm_sq_torusCoeff f
  have hle : ‖torusCosCoeff f 0‖ ^ 2 + ‖torusSinCoeff f 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← hsum.tsum_eq]; exact hsum.summable.le_tsum 0 fun _ _ ↦ by positivity
  rw [← torusMean_eq_torusCosCoeff_zero, torusSinCoeff_zero, norm_zero, zero_pow two_ne_zero,
    add_zero] at hle
  nlinarith [norm_nonneg (torusMean f), norm_nonneg f]

private def torusMeanCLM : Lp E 2 (volume : Measure (UnitAddTorus d)) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := torusMean
      map_add' := fun f g ↦ by
        rw [torusMean_def, torusMean_def, torusMean_def, integral_congr_ae (Lp.coeFn_add f g)]
        exact integral_add ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two)
      map_smul' := fun c f ↦ by
        rw [torusMean_def, integral_congr_ae (Lp.coeFn_smul c f)]
        simp [torusMean_def, integral_smul] }
    1 fun f ↦ (norm_torusMean_le f).trans_eq (one_mul _).symm

/-- **Spatial mean orthogonal projection** on `L²(UnitAddTorus d, E)`, sending `f` to the constant
function `torusMean f`. -/
def torusMeanProj :
    Lp E 2 (volume : Measure (UnitAddTorus d)) →L[ℝ]
      Lp E 2 (volume : Measure (UnitAddTorus d)) :=
  (Lp.constL 2 (volume : Measure (UnitAddTorus d)) ℝ).comp torusMeanCLM

/-- **Zero-mean fluctuation orthogonal projection** on `L²(UnitAddTorus d, E)`:
`torusFluctProj = id - torusMeanProj`. -/
def torusFluctProj :
    Lp E 2 (volume : Measure (UnitAddTorus d)) →L[ℝ]
      Lp E 2 (volume : Measure (UnitAddTorus d)) :=
  ContinuousLinearMap.id ℝ _ - torusMeanProj

/-- Evaluation of `torusMeanProj` as `Lp.const 2 volume (torusMean f)`. -/
theorem torusMeanProj_apply (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    torusMeanProj f = Lp.const 2 (volume : Measure (UnitAddTorus d)) (torusMean f) := by rfl

/-- Evaluation of `torusFluctProj` as `f - torusMeanProj f`. -/
theorem torusFluctProj_apply (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    torusFluctProj f = f - torusMeanProj f := by rfl

/-- Decomposition into mean and fluctuation components: `torusMeanProj f + torusFluctProj f = f`. -/
@[simp]
theorem torusMeanProj_add_torusFluctProj (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    torusMeanProj f + torusFluctProj f = f := add_sub_cancel (torusMeanProj f) f

/-- The spatial mean of `torusMeanProj f` equals `torusMean f`. -/
@[simp]
theorem torusMean_torusMeanProj (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    torusMean (torusMeanProj f) = torusMean f := torusMean_const (torusMean f)

/-- The spatial mean of `torusFluctProj f` is zero. -/
@[simp]
theorem torusMean_torusFluctProj (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    torusMean (torusFluctProj f) = 0 := by
  have h : torusMean (torusFluctProj f) = torusMeanCLM (f - torusMeanProj f) := rfl
  rw [h, map_sub]; change torusMean f - torusMean (torusMeanProj f) = 0
  rw [torusMean_torusMeanProj, sub_self]

/-- The `L²` norm of `torusMeanProj f` equals the norm of `torusMean f`. -/
@[simp]
theorem norm_torusMeanProj (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ‖torusMeanProj f‖ = ‖torusMean f‖ := by
  rw [torusMeanProj_apply]
  simpa [MeasureTheory.probReal_univ] using Lp.norm_const'
    (μ := (volume : Measure (UnitAddTorus d))) (p := 2) (c := torusMean f)
    (by norm_num) (by norm_num)

/-- **Orthogonality** of the spatial mean projection and the zero-mean fluctuation projection on
`L²(UnitAddTorus d, E)`. -/
theorem inner_torusMeanProj_torusFluctProj (f g : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ⟪torusMeanProj f, torusFluctProj g⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have h1 : (fun x ↦ ⟪torusMeanProj f x, torusFluctProj g x⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪torusMean f, torusFluctProj g x⟫_ℝ :=
    (Lp.coeFn_const 2 volume (torusMean f)).mono fun _ hx ↦ by
      dsimp only [Function.const] at hx ⊢; rw [torusMeanProj_apply, hx]
  rw [integral_congr_ae h1, integral_inner ((Lp.memLp (torusFluctProj g)).integrable one_le_two)]
  change ⟪torusMean f, torusMean (torusFluctProj g)⟫_ℝ = 0
  rw [torusMean_torusFluctProj, inner_zero_right]

/-- **Pythagorean energy splitting** into spatial mean and zero-mean fluctuation components. -/
theorem norm_sq_eq_norm_sq_mean_add_fluct (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ‖f‖ ^ 2 = ‖torusMean f‖ ^ 2 + ‖torusFluctProj f‖ ^ 2 := by
  conv_lhs => rw [← torusMeanProj_add_torusFluctProj f]
  rw [norm_add_sq_real, inner_torusMeanProj_torusFluctProj, mul_zero, add_zero, norm_torusMeanProj]

end RealParsevalAndProjections

/-! ### 5. Even Operator-Valued `L²` Fourier Multipliers -/

section OperatorMultiplier

private theorem coeFn_finset_sum {d ι E : Type*} [Fintype d] [NormedAddCommGroup E]
    (s : Finset ι) (g : ι → Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ((∑ i ∈ s, g i : Lp E 2 (volume : Measure (UnitAddTorus d))) : UnitAddTorus d → E) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero E 2 (volume : Measure (UnitAddTorus d))] with _ hx
      rw [Finset.sum_empty, Finset.sum_empty]; exact hx
  | insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with _ hadd hih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact hadd.trans (by rw [Pi.add_apply, hih])

variable {d : Type*} [Fintype d]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def opMultiplierCoordCLM (M : (d → ℤ) → (E →L[ℝ] E)) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (i : Fin (Module.finrank ℝ E)) :
    Lp E 2 (volume : Measure (UnitAddTorus d)) →L[ℝ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  let b := stdOrthonormalBasis ℝ E
  ∑ j : Fin (Module.finrank ℝ E),
    have hij : ∃ C, ∀ n, ‖(⟪b i, M n (b j)⟫_ℝ : ℂ)‖ ≤ C := by
      obtain ⟨C, hC⟩ := hBound
      refine ⟨C, fun n ↦ ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc
        |⟪b i, M n (b j)⟫_ℝ| ≤ ‖b i‖ * ‖M n (b j)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖M n‖ * ‖b j‖) := by
          rw [b.orthonormal.1 i]
          exact mul_le_mul_of_nonneg_left ((M n).le_opNorm _) zero_le_one
        _ ≤ C := by rw [b.orthonormal.1 j, mul_one, one_mul]; exact hC n
    ((scalarMultiplierCLM (fun n ↦ (⟪b i, M n (b j)⟫_ℝ : ℂ)) hij).restrictScalars ℝ).comp
      (coordCLM b j)

private theorem mFourierCoeff_opMultiplierCoordCLM (M : (d → ℤ) → (E →L[ℝ] E))
    (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C) (i : Fin (Module.finrank ℝ E))
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    mFourierCoeff (opMultiplierCoordCLM M hBound i f) n =
      (⟪stdOrthonormalBasis ℝ E i, M n (torusCosCoeff f n)⟫_ℝ : ℂ) +
        (⟪stdOrthonormalBasis ℝ E i, M n (torusSinCoeff f n)⟫_ℝ : ℂ) * I := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : mFourierCoeff (opMultiplierCoordCLM M hBound i f) n =
      ∑ j, (⟪b i, M n (b j)⟫_ℝ : ℂ) * mFourierCoeff (coordCLM b j f) n := by
    rw [← mFourierReprVol_apply]
    simp only [opMultiplierCoordCLM, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_sum,
      FunLike.coe_sum, mFourierReprVol_apply, mFourierCoeff_scalarMultiplierCLM]; rfl
  have hlin (v : E) : ∑ j, ⟪b i, M n (b j)⟫_ℝ * ⟪b j, v⟫_ℝ = ⟪b i, M n v⟫_ℝ := by
    conv_rhs => rw [← b.sum_repr' v]
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_right, mul_comm]
  rw [hsum]
  calc
    ∑ j, (⟪b i, M n (b j)⟫_ℝ : ℂ) * mFourierCoeff (coordCLM b j f) n
        = ∑ j, (((⟪b i, M n (b j)⟫_ℝ * ⟪b j, torusCosCoeff f n⟫_ℝ : ℝ) : ℂ) +
            ((⟪b i, M n (b j)⟫_ℝ * ⟪b j, torusSinCoeff f n⟫_ℝ : ℝ) : ℂ) * I) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [mFourierCoeff_coordCLM, mul_add, ← ofReal_mul, ← mul_assoc, ← ofReal_mul]
    _ = ((∑ j, ⟪b i, M n (b j)⟫_ℝ * ⟪b j, torusCosCoeff f n⟫_ℝ : ℝ) : ℂ) +
          ((∑ j, ⟪b i, M n (b j)⟫_ℝ * ⟪b j, torusSinCoeff f n⟫_ℝ : ℝ) : ℂ) * I := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ofReal_sum, ofReal_sum]
    _ = _ := by rw [hlin, hlin]

private theorem opMultiplierCoordCLM_im_eq_zero_ae (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (i : Fin (Module.finrank ℝ E)) (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ∀ᵐ x : UnitAddTorus d, (opMultiplierCoordCLM M hBound i f x).im = 0 := by
  let g := opMultiplierCoordCLM M hBound i f
  let gConj := (Complex.conjCLE.toContinuousLinearMap).compLpL 2 volume g
  have hEq : gConj = g := eq_of_mFourierCoeff_eq fun n ↦ by
    have hconj : mFourierCoeff gConj n = conj (mFourierCoeff g (-n)) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have h1 : ∫ x, mFourier (-n) x • gConj x = ∫ x, conj (mFourier (- -n) x • g x) :=
        integral_congr_ae (((Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL g).mono
          fun x hx ↦ by
            dsimp only at hx ⊢
            rw [show gConj x = conj (g x) from hx, neg_neg, smul_eq_mul, smul_eq_mul, map_mul,
              ← mFourier_neg])
      rw [h1]
      exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (((Lp.memLp g).integrable one_le_two).bdd_smul 1
          (mFourier (- -n)).continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ (norm_mFourier_apply _ x).le))
    rw [hconj, mFourierCoeff_opMultiplierCoordCLM, mFourierCoeff_opMultiplierCoordCLM]
    simp only [hEven n, torusCosCoeff_neg, torusSinCoeff_neg, map_neg, inner_neg_right,
      ofReal_neg, map_add, map_mul, conj_ofReal, conj_I, neg_mul, mul_neg, neg_neg]
  have hae : (gConj : UnitAddTorus d → ℂ) =ᵐ[volume] g := by rw [hEq]
  filter_upwards [hae, (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL g] with x h1 h2
  have him : -(g x).im = (g x).im := by simpa using congrArg Complex.im (h2.symm.trans h1)
  linarith

private def opMultiplierRaw (M : (d → ℤ) → (E →L[ℝ] E)) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C) :
    Lp E 2 (volume : Measure (UnitAddTorus d)) →ₗ[ℝ]
      Lp E 2 (volume : Measure (UnitAddTorus d)) :=
  let b := stdOrthonormalBasis ℝ E
  (∑ i : Fin (Module.finrank ℝ E),
    ((Complex.reCLM.smulRight (b i)).compLpL 2 volume).comp
      (opMultiplierCoordCLM M hBound i)).toLinearMap

private theorem coordCLM_opMultiplierRaw (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (i : Fin (Module.finrank ℝ E)) (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    coordCLM (stdOrthonormalBasis ℝ E) i (opMultiplierRaw M hBound f) =
      opMultiplierCoordCLM M hBound i f := by
  let b := stdOrthonormalBasis ℝ E
  ext1
  have h1 : (opMultiplierRaw M hBound f : UnitAddTorus d → E) =ᵐ[volume]
      fun x ↦ ∑ k, ((Complex.reCLM.smulRight (b k)).compLpL 2 volume
        (opMultiplierCoordCLM M hBound k f)) x := by
    simpa only [opMultiplierRaw, ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply] using
      coeFn_finset_sum Finset.univ (fun k : Fin (Module.finrank ℝ E) ↦
        (Complex.reCLM.smulRight (b k)).compLpL 2 volume (opMultiplierCoordCLM M hBound k f))
  have h2 : ∀ k : Fin (Module.finrank ℝ E), ∀ᵐ x : UnitAddTorus d,
      ((Complex.reCLM.smulRight (b k)).compLpL 2 volume (opMultiplierCoordCLM M hBound k f)) x =
        (opMultiplierCoordCLM M hBound k f x).re • b k := fun k ↦
    (Complex.reCLM.smulRight (b k)).coeFn_compLpL _
  filter_upwards [coordCLM_ae b i (opMultiplierRaw M hBound f), h1, ae_all_iff.2 h2,
    opMultiplierCoordCLM_im_eq_zero_ae M hEven hBound i f] with x hcx hx1 hx2 him
  rw [hcx, hx1, Finset.sum_congr rfl fun k _ ↦ hx2 k, inner_sum]
  have hinner : ∑ k, ⟪b i, (opMultiplierCoordCLM M hBound k f x).re • b k⟫_ℝ =
      (opMultiplierCoordCLM M hBound i f x).re := by
    rw [Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    · intro k _ hki; rw [real_inner_smul_right, b.orthonormal.2 hki.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner]; exact Complex.ext (by simp) (by simp [him])

private theorem torusCosCoeff_opMultiplierRaw (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    torusCosCoeff (opMultiplierRaw M hBound f) n = M n (torusCosCoeff f n) := by
  let b := stdOrthonormalBasis ℝ E
  apply b.repr.injective; ext i
  have h1 := mFourierCoeff_coordCLM b i (opMultiplierRaw M hBound f) n
  rw [coordCLM_opMultiplierRaw M hEven hBound, mFourierCoeff_opMultiplierCoordCLM] at h1
  simpa only [OrthonormalBasis.repr_apply_apply, add_re, ofReal_re, mul_I_re, ofReal_im,
    neg_zero, add_zero] using (congrArg Complex.re h1).symm

private theorem torusSinCoeff_opMultiplierRaw (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    torusSinCoeff (opMultiplierRaw M hBound f) n = M n (torusSinCoeff f n) := by
  let b := stdOrthonormalBasis ℝ E
  apply b.repr.injective; ext i
  have h1 := mFourierCoeff_coordCLM b i (opMultiplierRaw M hBound f) n
  rw [coordCLM_opMultiplierRaw M hEven hBound, mFourierCoeff_opMultiplierCoordCLM] at h1
  simpa only [OrthonormalBasis.repr_apply_apply, add_im, ofReal_im, mul_I_im, ofReal_re,
    zero_add] using (congrArg Complex.im h1).symm

private theorem norm_opMultiplierRaw_le (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ n, ‖M n‖ ≤ C)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ‖opMultiplierRaw M hBound f‖ ≤ C * ‖f‖ := by
  have hsq : ‖opMultiplierRaw M hBound f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq_torusCoeff _)
      ((hasSum_norm_sq_torusCoeff f).mul_left (C ^ 2))
    rw [torusCosCoeff_opMultiplierRaw M hEven hBound,
      torusSinCoeff_opMultiplierRaw M hEven hBound, mul_add]
    have hbd (v : E) : ‖M n v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((M n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))) 2
    exact add_le_add (hbd _) (hbd _)
  nlinarith [norm_nonneg (opMultiplierRaw M hBound f), mul_nonneg hC (norm_nonneg f)]

/-- **Even operator-valued `L²` Fourier multiplier** on `L²(UnitAddTorus d, E)` associated with an
even uniformly bounded operator symbol `M : (d → ℤ) → (E →L[ℝ] E)`. -/
def torusOpMultiplierCLM (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C) :
    Lp E 2 (volume : Measure (UnitAddTorus d)) →L[ℝ]
      Lp E 2 (volume : Measure (UnitAddTorus d)) :=
  LinearMap.mkContinuous (opMultiplierRaw M hBound) hBound.choose
    (norm_opMultiplierRaw_le M hEven hBound ((norm_nonneg (M 0)).trans (hBound.choose_spec 0))
      hBound.choose_spec)

/-- Action of `torusOpMultiplierCLM` on cosine Fourier coefficients. -/
@[simp]
theorem torusCosCoeff_torusOpMultiplierCLM (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    torusCosCoeff (torusOpMultiplierCLM M hEven hBound f) n = M n (torusCosCoeff f n) :=
  torusCosCoeff_opMultiplierRaw M hEven hBound f n

/-- Action of `torusOpMultiplierCLM` on sine Fourier coefficients. -/
@[simp]
theorem torusSinCoeff_torusOpMultiplierCLM (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    torusSinCoeff (torusOpMultiplierCLM M hEven hBound f) n = M n (torusSinCoeff f n) :=
  torusSinCoeff_opMultiplierRaw M hEven hBound f n

/-- Action of `torusOpMultiplierCLM` on the spatial mean. -/
@[simp]
theorem torusMean_torusOpMultiplierCLM (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    torusMean (torusOpMultiplierCLM M hEven hBound f) = M 0 (torusMean f) := by
  rw [torusMean_eq_torusCosCoeff_zero, torusCosCoeff_torusOpMultiplierCLM,
    ← torusMean_eq_torusCosCoeff_zero]

/-- Characterization of `torusOpMultiplierCLM M hEven hBound f` by its cosine and sine Fourier
coefficients. -/
theorem eq_torusOpMultiplierCLM_iff (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (f g : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    g = torusOpMultiplierCLM M hEven hBound f ↔
      (∀ n : d → ℤ, torusCosCoeff g n = M n (torusCosCoeff f n)) ∧
      (∀ n : d → ℤ, torusSinCoeff g n = M n (torusSinCoeff f n)) :=
  ⟨fun h ↦ h ▸ ⟨torusCosCoeff_torusOpMultiplierCLM M hEven hBound f,
      torusSinCoeff_torusOpMultiplierCLM M hEven hBound f⟩,
    fun ⟨hc, hs⟩ ↦ eq_of_torusCoeff_eq
      (fun n ↦ (hc n).trans (torusCosCoeff_torusOpMultiplierCLM M hEven hBound f n).symm)
      (fun n ↦ (hs n).trans (torusSinCoeff_torusOpMultiplierCLM M hEven hBound f n).symm)⟩

/-- **Operator-norm bound** for an even operator-valued `L²` Fourier multiplier on
`UnitAddTorus d`. -/
theorem norm_torusOpMultiplierCLM_le (M : (d → ℤ) → (E →L[ℝ] E))
    (hEven : ∀ n, M (-n) = M n) (hBound : ∃ C, ∀ n, ‖M n‖ ≤ C)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ n, ‖M n‖ ≤ C) :
    ‖torusOpMultiplierCLM M hEven hBound‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦
    norm_opMultiplierRaw_le M hEven hBound hC hM f

/-- Addition of even operator-valued `L²` Fourier multipliers corresponds to pointwise addition of
symbols. -/
theorem torusOpMultiplierCLM_add {M₁ M₂ : (d → ℤ) → (E →L[ℝ] E)}
    (hE₁ : ∀ n, M₁ (-n) = M₁ n) (hB₁ : ∃ C, ∀ n, ‖M₁ n‖ ≤ C)
    (hE₂ : ∀ n, M₂ (-n) = M₂ n) (hB₂ : ∃ C, ∀ n, ‖M₂ n‖ ≤ C)
    (hE₁₂ : ∀ n, (M₁ (-n) + M₂ (-n)) = M₁ n + M₂ n)
    (hB₁₂ : ∃ C, ∀ n, ‖M₁ n + M₂ n‖ ≤ C) :
    torusOpMultiplierCLM (fun n ↦ M₁ n + M₂ n) hE₁₂ hB₁₂ =
      torusOpMultiplierCLM M₁ hE₁ hB₁ + torusOpMultiplierCLM M₂ hE₂ hB₂ := by
  ext f : 1; symm; rw [eq_torusOpMultiplierCLM_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [add_apply, torusCosCoeff_congr_ae (Lp.coeFn_add _ _),
      torusCosCoeff_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
      torusCosCoeff_torusOpMultiplierCLM, torusCosCoeff_torusOpMultiplierCLM, add_apply]
  · rw [add_apply, torusSinCoeff_congr_ae (Lp.coeFn_add _ _),
      torusSinCoeff_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
      torusSinCoeff_torusOpMultiplierCLM, torusSinCoeff_torusOpMultiplierCLM, add_apply]

/-- Scalar multiplication of an even operator-valued `L²` Fourier multiplier scales its symbol. -/
theorem torusOpMultiplierCLM_smul (c : ℝ) {M : (d → ℤ) → (E →L[ℝ] E)}
    (hE : ∀ n, M (-n) = M n) (hB : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (hEc : ∀ n, c • M (-n) = c • M n) (hBc : ∃ C, ∀ n, ‖c • M n‖ ≤ C) :
    torusOpMultiplierCLM (fun n ↦ c • M n) hEc hBc = c • torusOpMultiplierCLM M hE hB := by
  ext f : 1; symm; rw [eq_torusOpMultiplierCLM_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [smul_apply, torusCosCoeff_congr_ae (Lp.coeFn_smul c _), torusCosCoeff_smul,
      torusCosCoeff_torusOpMultiplierCLM, smul_apply]
  · rw [smul_apply, torusSinCoeff_congr_ae (Lp.coeFn_smul c _), torusSinCoeff_smul,
      torusSinCoeff_torusOpMultiplierCLM, smul_apply]

/-- Composition of even operator-valued `L²` Fourier multipliers corresponds to pointwise
composition of symbols. -/
theorem torusOpMultiplierCLM_comp {M₁ M₂ : (d → ℤ) → (E →L[ℝ] E)}
    (hE₁ : ∀ n, M₁ (-n) = M₁ n) (hB₁ : ∃ C, ∀ n, ‖M₁ n‖ ≤ C)
    (hE₂ : ∀ n, M₂ (-n) = M₂ n) (hB₂ : ∃ C, ∀ n, ‖M₂ n‖ ≤ C)
    (hE₁₂ : ∀ n, (M₁ (-n)).comp (M₂ (-n)) = (M₁ n).comp (M₂ n))
    (hB₁₂ : ∃ C, ∀ n, ‖(M₁ n).comp (M₂ n)‖ ≤ C) :
    torusOpMultiplierCLM (fun n ↦ (M₁ n).comp (M₂ n)) hE₁₂ hB₁₂ =
      (torusOpMultiplierCLM M₁ hE₁ hB₁).comp (torusOpMultiplierCLM M₂ hE₂ hB₂) := by
  ext f : 1; symm; rw [eq_torusOpMultiplierCLM_iff]
  exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- A constant operator symbol `A : E →L[ℝ] E` induces pointwise postcomposition
`A.compLpL 2 volume` on `L²(UnitAddTorus d, E)`. -/
theorem torusOpMultiplierCLM_const (A : E →L[ℝ] E)
    (hE : ∀ _ : d → ℤ, A = A) (hB : ∃ C, ∀ _ : d → ℤ, ‖A‖ ≤ C) :
    torusOpMultiplierCLM (fun _ ↦ A) hE hB = A.compLpL 2 volume := by
  ext f : 1; symm; rw [eq_torusOpMultiplierCLM_iff]
  have hf : Integrable f := (Lp.memLp f).integrable one_le_two
  exact ⟨fun n ↦ by rw [torusCosCoeff_congr_ae (A.coeFn_compLpL f), torusCosCoeff_comp_clm A hf n],
    fun n ↦ by rw [torusSinCoeff_congr_ae (A.coeFn_compLpL f), torusSinCoeff_comp_clm A hf n]⟩

/-- Pointwise a.e. action of a constant operator-valued `L²` Fourier multiplier. -/
theorem torusOpMultiplierCLM_const_ae (A : E →L[ℝ] E)
    (hE : ∀ _ : d → ℤ, A = A) (hB : ∃ C, ∀ _ : d → ℤ, ‖A‖ ≤ C)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    (torusOpMultiplierCLM (fun _ ↦ A) hE hB f : UnitAddTorus d → E) =ᵐ[volume]
      fun x ↦ A (f x) := by
  rw [torusOpMultiplierCLM_const A hE hB]; exact A.coeFn_compLpL f

/-- **Adjoint identity** for even operator-valued `L²` Fourier multipliers. -/
theorem inner_torusOpMultiplierCLM {M N : (d → ℤ) → (E →L[ℝ] E)}
    (hEM : ∀ n, M (-n) = M n) (hBM : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (hEN : ∀ n, N (-n) = N n) (hBN : ∃ C, ∀ n, ‖N n‖ ≤ C)
    (hAdj : ∀ n u v, ⟪M n u, v⟫_ℝ = ⟪u, N n v⟫_ℝ)
    (f g : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ⟪torusOpMultiplierCLM M hEM hBM f, g⟫_ℝ = ⟪f, torusOpMultiplierCLM N hEN hBN g⟫_ℝ := by
  have h1 := hasSum_inner_torusCoeff (torusOpMultiplierCLM M hEM hBM f) g
  have hEq : (fun n ↦ ⟪torusCosCoeff (torusOpMultiplierCLM M hEM hBM f) n, torusCosCoeff g n⟫_ℝ +
        ⟪torusSinCoeff (torusOpMultiplierCLM M hEM hBM f) n, torusSinCoeff g n⟫_ℝ) =
      fun n ↦ ⟪torusCosCoeff f n, torusCosCoeff (torusOpMultiplierCLM N hEN hBN g) n⟫_ℝ +
        ⟪torusSinCoeff f n, torusSinCoeff (torusOpMultiplierCLM N hEN hBN g) n⟫_ℝ :=
    funext fun n ↦ by
      simp only [torusCosCoeff_torusOpMultiplierCLM, torusSinCoeff_torusOpMultiplierCLM, hAdj]
  rw [hEq] at h1
  exact h1.unique (hasSum_inner_torusCoeff f (torusOpMultiplierCLM N hEN hBN g))

/-- Self-adjointness of an even operator-valued `L²` Fourier multiplier with pointwise
self-adjoint symbol. -/
theorem inner_torusOpMultiplierCLM_self_adjoint {M : (d → ℤ) → (E →L[ℝ] E)}
    (hE : ∀ n, M (-n) = M n) (hB : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (hSymm : ∀ n u v, ⟪M n u, v⟫_ℝ = ⟪u, M n v⟫_ℝ)
    (f g : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ⟪torusOpMultiplierCLM M hE hB f, g⟫_ℝ = ⟪f, torusOpMultiplierCLM M hE hB g⟫_ℝ :=
  inner_torusOpMultiplierCLM hE hB hE hB hSymm f g

/-- Nonnegativity of the quadratic form `⟪T_M f, f⟫_ℝ` for an even operator-valued `L²` Fourier
multiplier with pointwise positive-semidefinite symbol. -/
theorem inner_torusOpMultiplierCLM_nonneg {M : (d → ℤ) → (E →L[ℝ] E)}
    (hE : ∀ n, M (-n) = M n) (hB : ∃ C, ∀ n, ‖M n‖ ≤ C)
    (hPos : ∀ n v, 0 ≤ ⟪M n v, v⟫_ℝ)
    (f : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    0 ≤ ⟪torusOpMultiplierCLM M hE hB f, f⟫_ℝ := by
  rw [← (hasSum_inner_torusCoeff (torusOpMultiplierCLM M hE hB f) f).tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  rw [torusCosCoeff_torusOpMultiplierCLM, torusSinCoeff_torusOpMultiplierCLM]
  exact add_nonneg (hPos n _) (hPos n _)

/-- **Spectral orthogonality** of two even operator-valued `L²` Fourier multipliers whose symbol
ranges are pointwise orthogonal at every frequency. -/
theorem inner_torusOpMultiplierCLM_eq_zero {M₁ M₂ : (d → ℤ) → (E →L[ℝ] E)}
    (hE₁ : ∀ n, M₁ (-n) = M₁ n) (hB₁ : ∃ C, ∀ n, ‖M₁ n‖ ≤ C)
    (hE₂ : ∀ n, M₂ (-n) = M₂ n) (hB₂ : ∃ C, ∀ n, ‖M₂ n‖ ≤ C)
    (hOrth : ∀ n u v, ⟪M₁ n u, M₂ n v⟫_ℝ = 0)
    (f g : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    ⟪torusOpMultiplierCLM M₁ hE₁ hB₁ f, torusOpMultiplierCLM M₂ hE₂ hB₂ g⟫_ℝ = 0 := by
  have h := hasSum_inner_torusCoeff
    (torusOpMultiplierCLM M₁ hE₁ hB₁ f) (torusOpMultiplierCLM M₂ hE₂ hB₂ g)
  have hzero : (fun n ↦ ⟪torusCosCoeff (torusOpMultiplierCLM M₁ hE₁ hB₁ f) n,
          torusCosCoeff (torusOpMultiplierCLM M₂ hE₂ hB₂ g) n⟫_ℝ +
        ⟪torusSinCoeff (torusOpMultiplierCLM M₁ hE₁ hB₁ f) n,
          torusSinCoeff (torusOpMultiplierCLM M₂ hE₂ hB₂ g) n⟫_ℝ) = fun _ ↦ 0 :=
    funext fun n ↦ by
      simp only [torusCosCoeff_torusOpMultiplierCLM, torusSinCoeff_torusOpMultiplierCLM, hOrth,
        add_zero]
  rw [hzero] at h
  exact h.unique hasSum_zero

/-- The Fourier multiplier deleting the zero frequency and acting as the identity on all nonzero
frequencies coincides with the zero-mean fluctuation projection `torusFluctProj`. -/
theorem torusOpMultiplierCLM_zero_mode_eq_fluct
    (hE : ∀ n : d → ℤ,
      (if -n = 0 then (0 : E →L[ℝ] E) else ContinuousLinearMap.id ℝ E) =
      if n = 0 then 0 else ContinuousLinearMap.id ℝ E)
    (hB : ∃ C, ∀ n : d → ℤ,
      ‖if n = 0 then (0 : E →L[ℝ] E) else ContinuousLinearMap.id ℝ E‖ ≤ C) :
    torusOpMultiplierCLM
        (fun n : d → ℤ ↦ if n = 0 then (0 : E →L[ℝ] E) else ContinuousLinearMap.id ℝ E) hE hB =
      torusFluctProj := by
  ext f : 1; symm; rw [eq_torusOpMultiplierCLM_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [torusFluctProj_apply, torusCosCoeff_sub_lp, torusMeanProj_apply,
      torusCosCoeff_congr_ae (Lp.coeFn_const 2 volume (torusMean f)),
      show Function.const (UnitAddTorus d) (torusMean f) = fun _ ↦ torusMean f from rfl,
      torusCosCoeff_const]
    by_cases hn : n = 0 <;> simp [hn, torusMean_eq_torusCosCoeff_zero]
  · rw [torusFluctProj_apply, torusSinCoeff_sub_lp, torusMeanProj_apply,
      torusSinCoeff_congr_ae (Lp.coeFn_const 2 volume (torusMean f)),
      show Function.const (UnitAddTorus d) (torusMean f) = fun _ ↦ torusMean f from rfl,
      torusSinCoeff_const, sub_zero]
    by_cases hn : n = 0 <;> simp [hn]

end OperatorMultiplier

/-! ### 6. Concrete Nontriviality Witnesses on `UnitAddTorus (Fin 1)` -/

section Witnesses

/-- `torusFluctProj` annihilates every constant function in `L²(UnitAddTorus d, E)`. -/
@[simp]
theorem torusFluctProj_const_eq_zero {d : Type*} [Fintype d]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c : E) :
    torusFluctProj (Lp.const (α := UnitAddTorus d) 2 volume c) = 0 := by
  rw [torusFluctProj_apply, torusMeanProj_apply, torusMean_const, sub_self]

/-- On the nontrivial carrier `L²(UnitAddTorus (Fin 1), ℝ)`, the zero-mode-deleting operator-valued
Fourier multiplier `torusFluctProj` is both nonzero (fixing the nonzero real cosine mode at
frequency `1`) and distinct from the identity (annihilating the nonzero constant `1`). -/
theorem exists_nontrivial_torusOpMultiplierCLM_witness :
    ∃ (M : (Fin 1 → ℤ) → (ℝ →L[ℝ] ℝ)) (hE : ∀ n, M (-n) = M n) (hB : ∃ C, ∀ n, ‖M n‖ ≤ C)
      (f₁ f₀ : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))),
      f₁ ≠ 0 ∧ f₀ ≠ 0 ∧
      torusOpMultiplierCLM M hE hB f₁ = f₁ ∧
      torusOpMultiplierCLM M hE hB f₀ = 0 ∧
      torusOpMultiplierCLM M hE hB ≠ 0 ∧
      torusOpMultiplierCLM M hE hB ≠ ContinuousLinearMap.id ℝ _ := by
  let M : (Fin 1 → ℤ) → (ℝ →L[ℝ] ℝ) := fun n ↦ if n = 0 then 0 else ContinuousLinearMap.id ℝ ℝ
  have hE : ∀ n : Fin 1 → ℤ, M (-n) = M n := fun n ↦ by simp [M]
  have hB : ∃ C, ∀ n : Fin 1 → ℤ, ‖M n‖ ≤ C :=
    ⟨1, fun n ↦ by by_cases hn : n = 0 <;> simp [M, hn]⟩
  have hT : torusOpMultiplierCLM M hE hB = torusFluctProj :=
    torusOpMultiplierCLM_zero_mode_eq_fluct hE hB
  let n₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hn₁ : n₁ ≠ 0 := fun h ↦ by simpa [n₁] using congrFun h 0
  let f₁Cont : C(UnitAddTorus (Fin 1), ℝ) :=
    ⟨fun x ↦ (mFourier n₁ x).re, Complex.continuous_re.comp (mFourier n₁).continuous⟩
  let f₁ : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℝ f₁Cont
  let f₀ : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
    Lp.const 2 (volume : Measure (UnitAddTorus (Fin 1))) (1 : ℝ)
  have hf₁_ae : (f₁ : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] fun x ↦ (mFourier n₁ x).re :=
    ContinuousMap.coeFn_toLp volume f₁Cont
  have hmean₁ : torusMean f₁ = 0 := by
    rw [torusMean_def, integral_congr_ae hf₁_ae]
    have hcomm := Complex.reCLM.integral_comp_comm
      ((mFourier n₁).continuous.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _))
    change ∫ x, (mFourier n₁ x).re = (∫ x, mFourier n₁ x).re at hcomm
    rw [hcomm, integral_mFourier_eq, Pi.single_eq_of_ne hn₁.symm, Complex.zero_re]
  have hcos₁ : torusCosCoeff f₁ n₁ = (1 / 2 : ℝ) := by
    rw [torusCosCoeff_congr_ae hf₁_ae]
    have hpt (x : UnitAddTorus (Fin 1)) : (mFourier (-n₁) x).re * (mFourier n₁ x).re =
        ((1 / 2 : ℂ) * (1 + mFourier (n₁ + n₁) x)).re := by
      rw [mFourier_neg, conj_re, mFourier_add, Complex.mul_re]
      have hsq : (mFourier n₁ x).re ^ 2 + (mFourier n₁ x).im ^ 2 = 1 := by
        have h := Complex.normSq_apply (mFourier n₁ x)
        have h1 : Complex.normSq (mFourier n₁ x) = 1 := by
          rw [Complex.normSq_eq_norm_sq, norm_mFourier_apply, one_pow]
        nlinarith
      simp only [one_div, add_re, one_re, Complex.mul_re, inv_re, re_ofNat, normSq_ofNat,
        inv_im, im_ofNat, neg_zero, zero_div, zero_mul, sub_zero]
      nlinarith
    have hcont : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        (1 / 2 : ℂ) * (1 + mFourier (n₁ + n₁) x)) :=
      (continuous_const.mul
        (continuous_const.add (mFourier (n₁ + n₁)).continuous)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    rw [torusCosCoeff]; simp_rw [smul_eq_mul, hpt]
    have hcomm := Complex.reCLM.integral_comp_comm hcont
    change ∫ x, ((1 / 2 : ℂ) * (1 + mFourier (n₁ + n₁) x)).re =
      (∫ x, (1 / 2 : ℂ) * (1 + mFourier (n₁ + n₁) x)).re at hcomm
    rw [hcomm, integral_const_mul, integral_add (integrable_const _)
      ((mFourier (n₁ + n₁)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_mFourier_eq]
    have h2n : n₁ + n₁ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [n₁] at h0
    rw [Pi.single_eq_of_ne h2n.symm, add_zero, integral_const, MeasureTheory.probReal_univ,
      one_smul, mul_one]
    norm_num
  have hf₁_ne : f₁ ≠ 0 := fun h ↦ by
    have hc : torusCosCoeff f₁ n₁ = 0 := by
      rw [h, torusCosCoeff_congr_ae (Lp.coeFn_zero ℝ 2 volume)]; simp [torusCosCoeff]
    linarith
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ one_ne_zero <| by
    have hm : torusMean f₀ = 0 := by
      rw [h, torusMean_def, integral_congr_ae (Lp.coeFn_zero ℝ 2 volume)]; simp
    rwa [torusMean_const] at hm
  have hTf₁ : torusOpMultiplierCLM M hE hB f₁ = f₁ := by
    rw [hT, torusFluctProj_apply, torusMeanProj_apply, hmean₁, map_zero, sub_zero]
  have hTf₀ : torusOpMultiplierCLM M hE hB f₀ = 0 := by
    rw [hT]; exact torusFluctProj_const_eq_zero (1 : ℝ)
  refine ⟨M, hE, hB, f₁, f₀, hf₁_ne, hf₀_ne, hTf₁, hTf₀,
    fun hz ↦ hf₁_ne (by rw [← hTf₁, hz, zero_apply]),
    fun hi ↦ hf₀_ne (by simpa only [hTf₀, ContinuousLinearMap.id_apply] using
      (congrArg (fun T ↦ T f₀) hi).symm)⟩

end Witnesses

end UnitAddTorus
