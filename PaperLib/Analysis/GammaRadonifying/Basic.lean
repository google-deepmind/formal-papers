/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
public import TauCeti.Analysis.OperatorIdeal.Carrier
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.Normed.Module.GaussianSum.Comparison
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Circular complex Gaussian sums and `γ`-radonifying operators

This module constructs circular complex Gaussian second moments, the `γ_∞`-operator gauge,
and the Banach operator ideal `TauCeti.GammaRadonifying H X` from a complex Hilbert space `H`
into a complex Banach space `X`.

## Main declarations

* `TauCeti.complexGaussianSecondMoment`: circular complex Gaussian second moment of a finite family.
* `TauCeti.complexGaussianSecondMoment_le_of_weakTwo_le`: complex weak-`L²` comparison.
* `TauCeti.gammaInftyGauge`, `TauCeti.lowerSemicontinuous_gammaInftyGauge`: the `γ_∞`-operator
  gauge on `H →L[ℂ] X` and its operator-norm lower semicontinuity.
* `TauCeti.finiteRankGammaSubmodule`, `TauCeti.GammaRadonifying`: finite-rank operators and their
  closure in `(gammaInftyGauge H X).Carrier`, forming a Banach space when `X` is complete.
* `TauCeti.GammaRadonifying.rankOne`, `TauCeti.GammaRadonifying.norm_sum_rankOne_orthonormal`:
  rank-one operators and the exact Gaussian norm identity on finite orthonormal sums.
* `TauCeti.GammaRadonifying.compLeft`, `TauCeti.GammaRadonifying.compRight`,
  `TauCeti.GammaRadonifying.comp`: the two-sided ideal property `‖B T A‖_γ ≤ ‖B‖ ‖T‖_γ ‖A‖`.
* `TauCeti.GammaRadonifying.hilbertSchmidtEquiv`: isometric identification with Hilbert--Schmidt
  operators for complex Hilbert targets.
* `TauCeti.GammaRadonifying.bochnerRankOne`: universal Bochner rank-one integral.

## References

* R. Shahmurov, V. Shahmurov, *$γ$-Valued Stein--Tomas Restriction for Schatten Classes*,
  arXiv:2610.40044 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Topology lp

namespace TauCeti

/-! ### Circular complex Gaussian second moments -/

section ComplexGaussian

variable {ι κ X Y : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private def realify (x : ι → X) (p : ι × Fin 2) : X :=
  if p.2 = 0 then ((1 / √2 : ℝ) : ℂ) • x p.1 else (Complex.I / √2) • x p.1

private lemma sum_realify (x : ι → X) (g : EuclideanSpace ℝ (ι × Fin 2)) :
    (∑ p : ι × Fin 2, g p • realify x p) =
      ∑ i : ι, (((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2) • x i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [realify, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  rw [← Complex.coe_smul (g (i, 0)), ← Complex.coe_smul (g (i, 1)), smul_smul, smul_smul,
    ← add_smul]
  congr 1; push_cast; ring

/-- The second moment `(𝔼 ‖∑ i, γᵢ xᵢ‖²)^(1/2)` of a finite circular standard complex Gaussian
sum in a complex normed space, with `γᵢ = (g_{i,0} + i g_{i,1}) / √2`. -/
def complexGaussianSecondMoment (x : ι → X) : ℝ :=
  gaussianSecondMoment fun p : ι × Fin 2 ↦
    if p.2 = 0 then ((1 / √2 : ℝ) : ℂ) • x p.1 else (Complex.I / √2) • x p.1

/-- The defining expression of `complexGaussianSecondMoment`. -/
theorem complexGaussianSecondMoment_def (x : ι → X) :
    complexGaussianSecondMoment x =
      gaussianSecondMoment fun p : ι × Fin 2 ↦
        if p.2 = 0 then ((1 / √2 : ℝ) : ℂ) • x p.1 else (Complex.I / √2) • x p.1 := (rfl)

/-- Circular complex Gaussian second moments are nonnegative. -/
theorem complexGaussianSecondMoment_nonneg (x : ι → X) : 0 ≤ complexGaussianSecondMoment x :=
  gaussianSecondMoment_nonneg _

/-- Squaring `complexGaussianSecondMoment` recovers the expected squared norm of the circular
complex Gaussian sum. -/
theorem complexGaussianSecondMoment_sq (x : ι → X) :
    complexGaussianSecondMoment x ^ 2 =
      ∫ g : EuclideanSpace ℝ (ι × Fin 2),
        ‖∑ i : ι, (((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2) • x i‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2)) := by
  rw [complexGaussianSecondMoment_def, gaussianSecondMoment_sq]
  refine integral_congr_ae (.of_forall fun g ↦ ?_); dsimp only; rw [← sum_realify]; rfl

@[simp] theorem complexGaussianSecondMoment_zero : complexGaussianSecondMoment (0 : ι → X) = 0 := by
  have h : realify (0 : ι → X) = 0 := by ext p; simp only [realify]; split_ifs <;> simp
  rw [complexGaussianSecondMoment_def, ← gaussianSecondMoment_zero (ι := ι × Fin 2) (Y := X)]
  exact congrArg gaussianSecondMoment h

@[simp] theorem complexGaussianSecondMoment_of_isEmpty [IsEmpty ι] (x : ι → X) :
    complexGaussianSecondMoment x = 0 := by
  rw [complexGaussianSecondMoment_def, gaussianSecondMoment_of_isEmpty]

/-- Complex scaling homogeneity of `complexGaussianSecondMoment`. -/
theorem complexGaussianSecondMoment_smul (c : ℂ) (x : ι → X) :
    complexGaussianSecondMoment (fun i ↦ c • x i) = ‖c‖ * complexGaussianSecondMoment x := by
  apply (sq_eq_sq₀ (complexGaussianSecondMoment_nonneg _)
    (mul_nonneg (norm_nonneg c) (complexGaussianSecondMoment_nonneg x))).1
  rw [mul_pow, complexGaussianSecondMoment_sq, complexGaussianSecondMoment_sq]
  have hs (g : EuclideanSpace ℝ (ι × Fin 2)) :
      (∑ i : ι, (((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2) • (c • x i)) =
        c • ∑ i : ι, (((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2) • x i := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  simp_rw [hs, norm_smul, mul_pow, integral_const_mul]

@[simp] theorem complexGaussianSecondMoment_neg (x : ι → X) :
    complexGaussianSecondMoment (-x) = complexGaussianSecondMoment x := by
  have h : -x = fun i ↦ (-1 : ℂ) • x i := by ext i; simp
  rw [h, complexGaussianSecondMoment_smul]; simp

/-- Subadditivity (Minkowski inequality in `L²`) of `complexGaussianSecondMoment`. -/
theorem complexGaussianSecondMoment_add_le (x y : ι → X) :
    complexGaussianSecondMoment (x + y) ≤
      complexGaussianSecondMoment x + complexGaussianSecondMoment y := by
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  set fx := fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∑ p : ι × Fin 2, g p • realify x p
  set fy := fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∑ p : ι × Fin 2, g p • realify y p
  have he (z : ι → X) :
      eLpNorm (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∑ p, g p • realify z p) 2 μ =
        ENNReal.ofReal (complexGaussianSecondMoment z) := by
    have hmz := (memLp_gaussianSum (realify z) 2 (by simp)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hmz, ENNReal.toReal_ofNat,
      complexGaussianSecondMoment_def, gaussianSecondMoment_def, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_gaussianSum _)
        (.of_forall fun _ ↦ sq_nonneg _)]
    congr 1; refine lintegral_congr fun g ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl
  have hadd : (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∑ p, g p • realify (x + y) p) = fx + fy := by
    ext g; simp only [fx, fy, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [realify, Pi.add_apply]; split_ifs <;> simp [smul_add]
  have htri := eLpNorm_add_le (f := fx) (g := fy) (μ := μ) one_le_two
  rw [← hadd, he (x + y), he x, he y, ← ENNReal.ofReal_add (complexGaussianSecondMoment_nonneg _)
    (complexGaussianSecondMoment_nonneg _)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (complexGaussianSecondMoment_nonneg _)
    (complexGaussianSecondMoment_nonneg _))).1 htri

/-- Applying a bounded `ℂ`-linear map scales `complexGaussianSecondMoment` by at most its
operator norm. -/
theorem _root_.ContinuousLinearMap.complexGaussianSecondMoment_comp_le
    (L : X →L[ℂ] Y) (x : ι → X) :
    complexGaussianSecondMoment (fun i ↦ L (x i)) ≤ ‖L‖ * complexGaussianSecondMoment x := by
  apply (sq_le_sq₀ (complexGaussianSecondMoment_nonneg _)
    (mul_nonneg (norm_nonneg L) (complexGaussianSecondMoment_nonneg x))).1
  rw [mul_pow, complexGaussianSecondMoment_sq, complexGaussianSecondMoment_sq, ← integral_const_mul]
  have hiY := integrable_norm_sq_gaussianSum (realify fun i ↦ L (x i))
  have hiX := integrable_norm_sq_gaussianSum (realify x)
  simp_rw [sum_realify] at hiY hiX
  refine integral_mono hiY (hiX.const_mul _) fun g ↦ ?_
  have hL : (∑ i : ι, (((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2) • L (x i)) =
      L (∑ i : ι, (((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2) • x i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (map_smul L _ _).symm
  rw [hL, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

private def realDualToComplex (ℓ : StrongDual ℝ X) : StrongDual ℂ X :=
  LinearMap.mkContinuous
    { toFun v := (ℓ v : ℂ) - Complex.I * (ℓ (Complex.I • v) : ℂ)
      map_add' u v := by simp only [smul_add, map_add, Complex.ofReal_add]; ring
      map_smul' c v := by
        have hcv : c • v = c.re • v + c.im • (Complex.I • v) := by
          conv_lhs => rw [← Complex.re_add_im c]
          rw [add_smul, Complex.coe_smul, mul_comm (c.im : ℂ) Complex.I, mul_smul,
            Complex.coe_smul, smul_comm]
        have hicv : Complex.I • (c • v) = c.re • (Complex.I • v) + (-c.im) • v := by
          rw [hcv, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, ← mul_smul,
            Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul]
        simp only [RingHom.id_apply]
        rw [hicv, hcv, ℓ.map_add, ℓ.map_add, ℓ.map_smul, ℓ.map_smul, ℓ.map_smul, ℓ.map_smul]
        apply Complex.ext
        · simp
        · simp; ring }
    (2 * ‖ℓ‖) fun v ↦ by
      have h1 : ‖(ℓ v : ℂ)‖ ≤ ‖ℓ‖ * ‖v‖ := by simpa [Complex.norm_real] using ℓ.le_opNorm v
      have hv : ‖Complex.I • v‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      have h2 : ‖Complex.I * (ℓ (Complex.I • v) : ℂ)‖ ≤ ‖ℓ‖ * ‖v‖ := by
        simpa [Complex.norm_real, hv] using ℓ.le_opNorm (Complex.I • v)
      exact (norm_sub_le (ℓ v : ℂ) (Complex.I * (ℓ (Complex.I • v) : ℂ))).trans (by linarith)

private lemma sum_sq_realDual_realify (ℓ : StrongDual ℝ X) (x : ι → X) :
    (∑ p : ι × Fin 2, |ℓ (realify x p)| ^ 2) =
      (1 / 2 : ℝ) * ∑ i : ι, ‖realDualToComplex ℓ (x i)‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [realify, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  have hnorm : ‖realDualToComplex ℓ (x i)‖ ^ 2 = |ℓ (x i)| ^ 2 + |ℓ (Complex.I • x i)| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]
    simp only [realDualToComplex, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im, Complex.mul_im, one_mul,
      zero_sub]
    ring
  have h0 : ((1 / √2 : ℝ) : ℂ) • x i = (1 / √2 : ℝ) • x i := Complex.coe_smul _ _
  have h1 : (Complex.I / √2 : ℂ) • x i = (1 / √2 : ℝ) • (Complex.I • x i) := by
    rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, ← one_div, mul_smul, Complex.coe_smul]
  rw [hnorm, h0, h1, ℓ.map_smul, ℓ.map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    mul_pow, mul_pow, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- **Complex weak-`L²` comparison for circular complex Gaussian sums.** If every complex
continuous linear functional has squared coefficient sum on `x` dominated by `C²` times that on
`y`, then `complexGaussianSecondMoment x ≤ C * complexGaussianSecondMoment y`. -/
theorem complexGaussianSecondMoment_le_of_weakTwo_le (x : ι → X) (y : κ → X) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ φ : StrongDual ℂ X, ∑ i, ‖φ (x i)‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖φ (y j)‖ ^ 2) :
    complexGaussianSecondMoment x ≤ C * complexGaussianSecondMoment y := by
  have hCnorm : ‖(C : ℂ)‖ = C := by rw [Complex.norm_real, Real.norm_of_nonneg hC]
  rw [← hCnorm, ← complexGaussianSecondMoment_smul (C : ℂ) y,
    complexGaussianSecondMoment_def, complexGaussianSecondMoment_def]
  refine gaussianSecondMoment_le_of_weakTwo_le
    (realify x) (realify fun j ↦ (C : ℂ) • y j) fun ℓ ↦ ?_
  rw [sum_sq_realDual_realify, sum_sq_realDual_realify]
  refine mul_le_mul_of_nonneg_left ((h (realDualToComplex ℓ)).trans_eq ?_) (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, norm_smul, mul_pow, hCnorm]

/-- Reindexing a finite family along an equivalence preserves `complexGaussianSecondMoment`. -/
theorem complexGaussianSecondMoment_comp_equiv (σ : ι ≃ κ) (x : κ → X) :
    complexGaussianSecondMoment (x ∘ σ) = complexGaussianSecondMoment x :=
  le_antisymm
    (by simpa only [one_mul] using complexGaussianSecondMoment_le_of_weakTwo_le (x ∘ σ) x
          zero_le_one fun φ ↦ by simpa using (Equiv.sum_comp σ fun j ↦ ‖φ (x j)‖ ^ 2).le)
    (by simpa only [one_mul] using complexGaussianSecondMoment_le_of_weakTwo_le x (x ∘ σ)
          zero_le_one fun φ ↦ by simpa using (Equiv.sum_comp σ fun j ↦ ‖φ (x j)‖ ^ 2).ge)

private lemma memLp_coord_stdGaussian (p : κ) :
    MemLp (fun g : EuclideanSpace ℝ κ ↦ g p) 2 (stdGaussian (EuclideanSpace ℝ κ)) := by
  simpa only [EuclideanSpace.coe_proj, Function.comp_id] using
    (EuclideanSpace.proj (𝕜 := ℝ) p).comp_memLp'
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ κ)))

private lemma integral_coord_mul_stdGaussian [DecidableEq κ] (p q : κ) :
    ∫ g : EuclideanSpace ℝ κ, g p * g q ∂stdGaussian (EuclideanSpace ℝ κ) =
      if p = q then 1 else 0 := by
  set μ := stdGaussian (EuclideanSpace ℝ κ)
  have hinner (r : κ) : (fun g : EuclideanSpace ℝ κ ↦ ⟪EuclideanSpace.basisFun κ ℝ r, g⟫_ℝ) =
      fun g ↦ g r :=
    funext fun g ↦ by simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hmean (r : κ) : ∫ g : EuclideanSpace ℝ κ, g r ∂μ = 0 := by
    simpa only [EuclideanSpace.coe_proj] using
      integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) r)
  have hcov : cov[fun g : EuclideanSpace ℝ κ ↦ g p, fun g ↦ g q; μ] =
      ⟪EuclideanSpace.basisFun κ ℝ p, EuclideanSpace.basisFun κ ℝ q⟫_ℝ := by
    have h1 := covarianceBilin_apply_eq_cov (μ := μ) IsGaussian.memLp_two_id
      (EuclideanSpace.basisFun κ ℝ p) (EuclideanSpace.basisFun κ ℝ q)
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h1
    simpa only [hinner] using h1.symm
  rw [covariance_eq_sub (memLp_coord_stdGaussian p) (memLp_coord_stdGaussian q),
    hmean p, hmean q, mul_zero, sub_zero] at hcov
  exact hcov.trans (orthonormal_iff_ite.1 (EuclideanSpace.basisFun κ ℝ).orthonormal p q)

/-- In a complex inner product space, the circular complex Gaussian second moment is the
Euclidean `ℓ²` norm of the family. -/
theorem complexGaussianSecondMoment_innerProductSpace {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : ι → K) :
    complexGaussianSecondMoment v = √(∑ i : ι, ‖v i‖ ^ 2) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  apply (sq_eq_sq₀ (complexGaussianSecondMoment_nonneg _) (Real.sqrt_nonneg _)).1
  rw [complexGaussianSecondMoment_def, gaussianSecondMoment_sq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hexp (g : EuclideanSpace ℝ (ι × Fin 2)) :
      ‖∑ p : ι × Fin 2, g p • realify v p‖ ^ 2 =
        ∑ p : ι × Fin 2, ∑ q : ι × Fin 2, (g p * g q) * (⟪realify v p, realify v q⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Complex.coe_smul (g p), ← Complex.coe_smul (g q), inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, RCLike.re_eq_complex_re, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
  have hint (p q : ι × Fin 2) :
      Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
        (g p * g q) * (⟪realify v p, realify v q⟫_ℂ).re) μ :=
    ((memLp_coord_stdGaussian p).integrable_mul (memLp_coord_stdGaussian q)).mul_const _
  change ∫ g, ‖∑ p, g p • realify v p‖ ^ 2 ∂μ = _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  have hsum : (∑ p : ι × Fin 2,
      ∫ g : EuclideanSpace ℝ (ι × Fin 2), ∑ q, (g p * g q) * (⟪realify v p, realify v q⟫_ℂ).re ∂μ) =
      ∑ p : ι × Fin 2, ‖realify v p‖ ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ hint p q]
    simp_rw [integral_mul_const, μ, integral_coord_mul_stdGaussian]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul]
      simpa [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) (realify v p)
    · intro q _ hqp; simp [hqp.symm]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [realify, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, norm_smul, norm_div,
    Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    Real.norm_of_nonneg (one_div_nonneg.2 (Real.sqrt_nonneg 2)), mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The circular complex Gaussian second moment of a singleton family is the norm of its
vector. -/
theorem complexGaussianSecondMoment_singleton (v : X) :
    complexGaussianSecondMoment (fun _ : Unit ↦ v) = ‖v‖ := by
  have h1 : complexGaussianSecondMoment (fun _ : Unit ↦ (1 : ℂ)) = 1 := by
    simp [complexGaussianSecondMoment_innerProductSpace]
  apply (sq_eq_sq₀ (complexGaussianSecondMoment_nonneg _) (norm_nonneg v)).1
  rw [complexGaussianSecondMoment_sq]
  have hpt (g : EuclideanSpace ℝ (Unit × Fin 2)) :
      ‖∑ i : Unit, (((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2) • v‖ ^ 2 =
        ‖∑ i : Unit, (((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2) • (1 : ℂ)‖ ^ 2 *
          ‖v‖ ^ 2 := by simp [norm_smul, mul_pow]
  simp_rw [hpt, integral_mul_const, ← complexGaussianSecondMoment_sq, h1, one_pow, one_mul]

private lemma norm_sq_sum_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ι → H} (he : Orthonormal ℂ e) (c : ι → ℂ) :
    ‖∑ i : ι, c i • e i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, map_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 he i i]
    simp [Complex.sq_norm, Complex.normSq_apply]
  · intro k _ hki; rw [inner_smul_left, inner_smul_right, he.2 hki.symm]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Bessel domination: evaluating a finite orthonormal rank-one sum on any finite orthonormal
family does not increase the circular complex Gaussian second moment. -/
theorem complexGaussianSecondMoment_apply_orthonormal_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ι → H} (he : Orthonormal ℂ e) (v : ι → X)
    {f : κ → H} (hf : Orthonormal ℂ f) :
    complexGaussianSecondMoment (fun j ↦ ∑ i, ⟪e i, f j⟫_ℂ • v i) ≤
      complexGaussianSecondMoment v := by
  simpa only [one_mul] using complexGaussianSecondMoment_le_of_weakTwo_le
    (fun j ↦ ∑ i, ⟪e i, f j⟫_ℂ • v i) v zero_le_one fun φ ↦ by
      simp only [one_pow, one_mul]
      set z : H := ∑ i : ι, star (φ (v i)) • e i
      have hφ (j : κ) : ‖φ (∑ i, ⟪e i, f j⟫_ℂ • v i)‖ ^ 2 = ‖⟪f j, z⟫_ℂ‖ ^ 2 := by
        rw [norm_inner_symm]; congr 2; rw [map_sum, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, smul_eq_mul, inner_smul_left]; simp [mul_comm]
      calc ∑ j : κ, ‖φ (∑ i, ⟪e i, f j⟫_ℂ • v i)‖ ^ 2
          = ∑ j : κ, ‖⟪f j, z⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ hφ j
        _ ≤ ‖z‖ ^ 2 := hf.sum_inner_products_le z
        _ = ∑ i : ι, ‖φ (v i)‖ ^ 2 := by
            simpa only [z, norm_star] using norm_sq_sum_orthonormal he (fun i ↦ star (φ (v i)))

/-- Unitary/orthonormal invariance: two finite orthonormal expansions of the same operator have
the same circular complex Gaussian second moment. -/
theorem complexGaussianSecondMoment_eq_of_sum_inner_smul_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ι → H} (he : Orthonormal ℂ e) (v : ι → X)
    {f : κ → H} (hf : Orthonormal ℂ f) (w : κ → X)
    (heq : ∀ u : H, ∑ i, ⟪e i, u⟫_ℂ • v i = ∑ j, ⟪f j, u⟫_ℂ • w j) :
    complexGaussianSecondMoment v = complexGaussianSecondMoment w := by
  have hv (i : ι) : ∑ j, ⟪f j, e i⟫_ℂ • w j = v i := by
    rw [← heq (e i), Finset.sum_eq_single i]
    · simp [he.1 i]
    · intro k _ hki; simp [he.2 hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hw (j : κ) : ∑ i, ⟪e i, f j⟫_ℂ • v i = w j := by
    rw [heq (f j), Finset.sum_eq_single j]
    · simp [hf.1 j]
    · intro k _ hkj; simp [hf.2 hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact le_antisymm
    (by simpa only [hv] using complexGaussianSecondMoment_apply_orthonormal_le hf w he)
    (by simpa only [hw] using complexGaussianSecondMoment_apply_orthonormal_le he v hf)

private lemma complexGaussianSecondMoment_apply_comp_orthonormal_le {H₀ H : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] X) (A : H₀ →L[ℂ] H) {f : κ → H₀} (hf : Orthonormal ℂ f) :
    ∃ (d : ℕ) (e : Fin d → H), Orthonormal ℂ e ∧
      complexGaussianSecondMoment (fun j ↦ T (A (f j))) ≤
        ‖A‖ * complexGaussianSecondMoment (fun i ↦ T (e i)) := by
  set V : Submodule ℂ H := Submodule.span ℂ (Set.range fun j ↦ A (f j))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let b := stdOrthonormalBasis ℂ V
  let e : Fin (Module.finrank ℂ V) → H := fun i ↦ (b i : H)
  have he : Orthonormal ℂ e := ⟨fun i ↦ b.orthonormal.1 i, fun _ _ h ↦ b.orthonormal.2 h⟩
  refine ⟨Module.finrank ℂ V, e, he,
    complexGaussianSecondMoment_le_of_weakTwo_le _ _ (norm_nonneg A) fun φ ↦ ?_⟩
  set z : H := ∑ i, star (φ (T (e i))) • e i
  have hAf (j : κ) : A (f j) = ∑ i, ⟪e i, A (f j)⟫_ℂ • e i := by
    simpa [e, b.repr_apply_apply] using
      congrArg Subtype.val (b.sum_repr ⟨A (f j), Submodule.subset_span ⟨j, rfl⟩⟩).symm
  set ψ : StrongDual ℂ H₀ := (innerSL ℂ z).comp A
  have hφ (j : κ) : φ (T (A (f j))) = ψ (f j) := by
    conv_lhs => rw [hAf j]
    rw [map_sum, map_sum]; change _ = ⟪z, A (f j)⟫_ℂ; rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, smul_eq_mul, inner_smul_left]; simp [mul_comm]
  set u : H₀ := ∑ j : κ, star (ψ (f j)) • f j
  have hu : ‖u‖ ^ 2 = ∑ j : κ, ‖ψ (f j)‖ ^ 2 := by
    simpa [u] using norm_sq_sum_orthonormal hf (fun j ↦ star (ψ (f j)))
  have hψu : (ψ u).re = ∑ j : κ, ‖ψ (f j)‖ ^ 2 := by
    rw [map_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul]; simp [Complex.sq_norm, Complex.normSq_apply]
  have hsum_le : ∑ j : κ, ‖ψ (f j)‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    have hle : ‖u‖ ^ 2 ≤ ‖ψ‖ * ‖u‖ := by
      rw [hu, ← hψu]; exact (Complex.re_le_norm _).trans (ψ.le_opNorm u)
    by_cases h0 : ‖u‖ = 0
    · rw [← hu, h0, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [← hu]; exact pow_le_pow_left₀ (norm_nonneg u)
        (le_of_mul_le_mul_right (by simpa only [sq] using hle)
          (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0))) 2
  calc ∑ j : κ, ‖φ (T (A (f j)))‖ ^ 2
      = ∑ j : κ, ‖ψ (f j)‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [hφ]
    _ ≤ ‖ψ‖ ^ 2 := hsum_le
    _ ≤ (‖A‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg ψ)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
          (by rw [innerSL_apply_norm, mul_comm])) 2
    _ = ‖A‖ ^ 2 * ∑ i, ‖φ (T (e i))‖ ^ 2 := by
        rw [mul_pow]; congr 1
        simpa [z] using norm_sq_sum_orthonormal he (fun i ↦ star (φ (T (e i))))

private lemma complexGaussianSecondMoment_le_sum_norm (x : ι → X) :
    complexGaussianSecondMoment x ≤ ∑ i : ι, ‖x i‖ := by
  classical
  have hsingle (i : ι) : complexGaussianSecondMoment (Pi.single i (x i)) ≤ ‖x i‖ := by
    rw [← complexGaussianSecondMoment_singleton (x i)]
    simpa only [one_mul] using complexGaussianSecondMoment_le_of_weakTwo_le
      (Pi.single i (x i)) (fun _ : Unit ↦ x i) zero_le_one fun φ ↦ by
        simp only [one_pow, one_mul, Fintype.sum_unique]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_le (s : Finset ι) (f : ι → (ι → X)) :
      complexGaussianSecondMoment (∑ i ∈ s, f i) ≤ ∑ i ∈ s, complexGaussianSecondMoment (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (complexGaussianSecondMoment_add_le _ _).trans (add_le_add_right ih _)
  calc complexGaussianSecondMoment x
      = complexGaussianSecondMoment (∑ i : ι, Pi.single i (x i)) := by congr 1; ext j; simp
    _ ≤ ∑ i : ι, complexGaussianSecondMoment (Pi.single i (x i)) := hsum_le _ _
    _ ≤ ∑ i : ι, ‖x i‖ := Finset.sum_le_sum fun i _ ↦ hsingle i

end ComplexGaussian

/-! ### The `γ_∞`-operator gauge and its Banach carrier -/

section GammaInftyGauge

variable (H X : Type*)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The extended `γ_∞`-operator gauge on bounded `ℂ`-linear operators `H →L[ℂ] X`. -/
def gammaInftyGauge : OperatorGauge ℂ H X where
  toFun T :=
    ⨆ (n : ℕ) (e : {f : Fin n → H // Orthonormal ℂ f}),
      ENNReal.ofReal (complexGaussianSecondMoment fun i ↦ T (e.val i))
  map_add_le' S T := iSup_le fun n ↦ iSup_le fun e ↦
    (ENNReal.ofReal_le_ofReal (complexGaussianSecondMoment_add_le _ _)).trans <| by
      rw [ENNReal.ofReal_add (complexGaussianSecondMoment_nonneg _)
        (complexGaussianSecondMoment_nonneg _)]
      exact add_le_add (le_iSup₂_of_le n e le_rfl) (le_iSup₂_of_le n e le_rfl)
  map_smul' c T := by
    simp_rw [smul_apply, complexGaussianSecondMoment_smul,
      ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm, ← ENNReal.mul_iSup]
  enorm_le' T := T.opENorm_le_bound fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
      let e : Fin 1 → H := fun _ ↦ ((‖u‖⁻¹ : ℝ) : ℂ) • u
      have he : Orthonormal ℂ e :=
        ⟨fun _ ↦ by simp [e, norm_smul, inv_mul_cancel₀ hu_pos.ne'],
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
      have hmom : complexGaussianSecondMoment (fun i : Fin 1 ↦ T (e i)) = ‖u‖⁻¹ * ‖T u‖ := by
        change complexGaussianSecondMoment
          ((fun _ : Unit ↦ T (((‖u‖⁻¹ : ℝ) : ℂ) • u)) ∘ Equiv.equivPUnit (Fin 1)) = _
        rw [complexGaussianSecondMoment_comp_equiv, complexGaussianSecondMoment_singleton,
          map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le)]
      calc ‖T u‖ₑ = ENNReal.ofReal (‖u‖⁻¹ * ‖T u‖) * ‖u‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hu_pos.ne']
        _ ≤ _ := mul_le_mul_left (hmom ▸ le_iSup₂_of_le 1 ⟨e, he⟩ le_rfl) ‖u‖ₑ

variable {H X}

/-- The defining supremum of `gammaInftyGauge`. -/
theorem gammaInftyGauge_def (T : H →L[ℂ] X) :
    gammaInftyGauge H X T =
      ⨆ (n : ℕ) (e : {f : Fin n → H // Orthonormal ℂ f}),
        ENNReal.ofReal (complexGaussianSecondMoment fun i ↦ T (e.val i)) := (rfl)

/-- Two-sided ideal inequality for `gammaInftyGauge`. -/
theorem gammaInftyGauge_comp_le {H₀ Y : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : X →L[ℂ] Y) (T : H →L[ℂ] X) (A : H₀ →L[ℂ] H) :
    gammaInftyGauge H₀ Y (B ∘L T ∘L A) ≤ ‖B‖ₑ * gammaInftyGauge H X T * ‖A‖ₑ := by
  refine iSup_le fun n ↦ iSup_le fun f ↦ ?_
  obtain ⟨d, e, he, hA⟩ := complexGaussianSecondMoment_apply_comp_orthonormal_le T A f.property
  calc ENNReal.ofReal (complexGaussianSecondMoment fun i ↦ (B ∘L T ∘L A) (f.val i))
      ≤ ENNReal.ofReal (‖B‖ * complexGaussianSecondMoment (fun i ↦ T (e i)) * ‖A‖) :=
        ENNReal.ofReal_le_ofReal (((B.complexGaussianSecondMoment_comp_le _).trans
          (mul_le_mul_of_nonneg_left hA (norm_nonneg B))).trans_eq (by ring))
    _ = ‖B‖ₑ * ENNReal.ofReal (complexGaussianSecondMoment fun i ↦ T (e i)) * ‖A‖ₑ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg B) (complexGaussianSecondMoment_nonneg _)),
          ENNReal.ofReal_mul (norm_nonneg B), ofReal_norm, ofReal_norm]
    _ ≤ ‖B‖ₑ * gammaInftyGauge H X T * ‖A‖ₑ := by gcongr; exact le_iSup₂_of_le d ⟨e, he⟩ le_rfl

/-- Exact evaluation of `gammaInftyGauge` on a finite orthonormal rank-one sum. -/
theorem gammaInftyGauge_sum_smulRight_orthonormal {ι : Type*} [Fintype ι]
    {e : ι → H} (he : Orthonormal ℂ e) (v : ι → X) :
    gammaInftyGauge H X (∑ i : ι, (innerSL ℂ (e i)).smulRight (v i)) =
      ENNReal.ofReal (complexGaussianSecondMoment v) := by
  set T : H →L[ℂ] X := ∑ i : ι, (innerSL ℂ (e i)).smulRight (v i)
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ iSup_le fun f ↦ ENNReal.ofReal_le_ofReal ?_
    have hTf (j : Fin n) : T (f.val j) = ∑ i, ⟪e i, f.val j⟫_ℂ • v i := by simp [T]
    simp_rw [hTf]; exact complexGaussianSecondMoment_apply_orthonormal_le he v f.property
  · let σ := (Fintype.equivFin ι).symm
    let e' : Fin (Fintype.card ι) → H := e ∘ σ
    have hTe' (k : Fin (Fintype.card ι)) : T (e' k) = v (σ k) := by
      simp only [T, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, e', Function.comp_apply]
      rw [Finset.sum_eq_single (σ k)]
      · simp [he.1 (σ k)]
      · intro i _ hi; simp [he.2 hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmom : complexGaussianSecondMoment (fun k ↦ T (e' k)) = complexGaussianSecondMoment v := by
      simp_rw [hTe']; exact complexGaussianSecondMoment_comp_equiv σ v
    rw [← hmom]; exact le_iSup₂_of_le (Fintype.card ι) ⟨e', he.comp σ σ.injective⟩ le_rfl

/-- Exact evaluation of `gammaInftyGauge` on a rank-one operator. -/
theorem gammaInftyGauge_smulRight (h : H) (v : X) :
    gammaInftyGauge H X ((innerSL ℂ h).smulRight v) = ‖h‖ₑ * ‖v‖ₑ := by
  by_cases hh : h = 0
  · simp [hh]
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh
    let e : Fin 1 → H := fun _ ↦ ((‖h‖⁻¹ : ℝ) : ℂ) • h
    have he : Orthonormal ℂ e :=
      ⟨fun _ ↦ by simp [e, norm_smul, inv_mul_cancel₀ hh_pos.ne'],
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    have hEq : (innerSL ℂ h).smulRight v =
        ∑ i : Fin 1, (innerSL ℂ (e i)).smulRight ((‖h‖ : ℂ) • v) := by
      ext u; simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Fin.sum_univ_one,
        e, inner_smul_left, smul_smul, Complex.conj_ofReal]
      congr 1; rw [mul_right_comm, ← Complex.ofReal_mul, inv_mul_cancel₀ hh_pos.ne']; simp
    rw [hEq, gammaInftyGauge_sum_smulRight_orthonormal he]
    change ENNReal.ofReal (complexGaussianSecondMoment
      ((fun _ : Unit ↦ ((‖h‖ : ℂ) • v)) ∘ Equiv.equivPUnit (Fin 1))) = _
    rw [complexGaussianSecondMoment_comp_equiv, complexGaussianSecondMoment_singleton,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
      ENNReal.ofReal_mul hh_pos.le, ofReal_norm, ofReal_norm]

/-- `gammaInftyGauge H X` is lower semicontinuous for the operator-norm topology. -/
theorem lowerSemicontinuous_gammaInftyGauge : LowerSemicontinuous (gammaInftyGauge H X) := by
  have hcont (n : ℕ) (e : {f : Fin n → H // Orthonormal ℂ f}) :
      Continuous fun T : H →L[ℂ] X ↦
        ENNReal.ofReal (complexGaussianSecondMoment fun i ↦ T (e.val i)) := by
    refine ENNReal.continuous_ofReal.comp
      (LipschitzWith.continuous (K := (n : NNReal)) fun S T ↦ ?_)
    rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlip (A B : H →L[ℂ] X) :
        complexGaussianSecondMoment (fun i ↦ A (e.val i)) -
          complexGaussianSecondMoment (fun i ↦ B (e.val i)) ≤ (n : ℝ) * ‖A - B‖ := by
      have h1 := (show (fun i ↦ A (e.val i)) =
        (fun i ↦ (A - B) (e.val i)) + (fun i ↦ B (e.val i)) by
        ext i; simp) ▸ complexGaussianSecondMoment_add_le
          (fun i ↦ (A - B) (e.val i)) (fun i ↦ B (e.val i))
      have h2 : complexGaussianSecondMoment (fun i ↦ (A - B) (e.val i)) ≤ (n : ℝ) * ‖A - B‖ :=
        (complexGaussianSecondMoment_le_sum_norm _).trans <|
          (Finset.sum_le_sum fun i _ ↦ by
            simpa [e.property.1 i] using (A - B).le_opNorm (e.val i)).trans
            (by simp)
      linarith
    rw [abs_sub_le_iff, dist_eq_norm]
    exact ⟨hlip S T, by simpa [norm_sub_rev] using hlip T S⟩
  change LowerSemicontinuous fun T : H →L[ℂ] X ↦
    ⨆ (n : ℕ) (e : {f : Fin n → H // Orthonormal ℂ f}),
      ENNReal.ofReal (complexGaussianSecondMoment fun i ↦ T (e.val i))
  exact lowerSemicontinuous_iSup fun n ↦
    lowerSemicontinuous_iSup fun e ↦ (hcont n e).lowerSemicontinuous

/-- When `X` is complete, `(gammaInftyGauge H X).Carrier` is a Banach space. -/
instance [CompleteSpace X] : CompleteSpace (gammaInftyGauge H X).Carrier :=
  OperatorGauge.completeSpace_carrier_of_lowerSemicontinuous lowerSemicontinuous_gammaInftyGauge

end GammaInftyGauge

/-! ### The Banach ideal `GammaRadonifying H X` -/

section GammaRadonifyingSpace

variable (H X : Type*)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The finite-rank submodule of `(gammaInftyGauge H X).Carrier`, spanned by rank-one lifts
`(innerSL ℂ h).smulRight v`. -/
def finiteRankGammaSubmodule : Submodule ℂ (gammaInftyGauge H X).Carrier :=
  Submodule.span ℂ
    {T : (gammaInftyGauge H X).Carrier |
      ∃ (h : H) (v : X), T.toContinuousLinearMap = (innerSL ℂ h).smulRight v}

/-- The space of `γ`-radonifying operators from a complex inner product space `H` to a complex
normed space `X`, defined as the norm closure of finite-rank operators inside
`(gammaInftyGauge H X).Carrier`. -/
@[ext]
structure GammaRadonifying where
  /-- The underlying operator in `(gammaInftyGauge H X).Carrier`. -/
  toCarrier : (gammaInftyGauge H X).Carrier
  /-- Membership in the norm closure of finite-rank operators. -/
  mem_closure : toCarrier ∈ (finiteRankGammaSubmodule H X).topologicalClosure

namespace GammaRadonifying

variable {H X}

/-- The underlying bounded `ℂ`-linear operator `H →L[ℂ] X`. -/
def toContinuousLinearMap (T : GammaRadonifying H X) : H →L[ℂ] X :=
  T.toCarrier.toContinuousLinearMap

theorem toCarrier_injective :
    Function.Injective (toCarrier : GammaRadonifying H X → (gammaInftyGauge H X).Carrier) :=
  fun _ _ ↦ GammaRadonifying.ext

theorem toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap : GammaRadonifying H X → H →L[ℂ] X) :=
  OperatorGauge.Carrier.toContinuousLinearMap_injective.comp toCarrier_injective

instance : FunLike (GammaRadonifying H X) H X where
  coe T := T.toContinuousLinearMap
  coe_injective _ _ h := toContinuousLinearMap_injective (DFunLike.coe_injective h)

@[ext] theorem ext_apply {S T : GammaRadonifying H X} (h : ∀ u, S u = T u) : S = T :=
  DFunLike.ext S T h

@[simp] theorem coe_toContinuousLinearMap (T : GammaRadonifying H X) :
    ⇑T.toContinuousLinearMap = ⇑T := (rfl)

instance : Zero (GammaRadonifying H X) :=
  ⟨⟨0, (finiteRankGammaSubmodule H X).topologicalClosure.zero_mem⟩⟩

instance : Add (GammaRadonifying H X) :=
  ⟨fun S T ↦ ⟨S.toCarrier + T.toCarrier,
    (finiteRankGammaSubmodule H X).topologicalClosure.add_mem S.mem_closure T.mem_closure⟩⟩

instance : Neg (GammaRadonifying H X) :=
  ⟨fun T ↦ ⟨-T.toCarrier,
    (finiteRankGammaSubmodule H X).topologicalClosure.neg_mem T.mem_closure⟩⟩

instance : Sub (GammaRadonifying H X) :=
  ⟨fun S T ↦ ⟨S.toCarrier - T.toCarrier,
    (finiteRankGammaSubmodule H X).topologicalClosure.sub_mem S.mem_closure T.mem_closure⟩⟩

instance {R : Type*} [SMul R ℂ] [SMul R (H →L[ℂ] X)]
    [IsScalarTower R ℂ (H →L[ℂ] X)] : SMul R (GammaRadonifying H X) :=
  ⟨fun c T ↦ ⟨c • T.toCarrier, by
    rw [show c • T.toCarrier = (c • (1 : ℂ)) • T.toCarrier from
      OperatorGauge.Carrier.ext (by simp [smul_assoc])]
    exact (finiteRankGammaSubmodule H X).topologicalClosure.smul_mem _ T.mem_closure⟩⟩

@[simp] theorem toCarrier_zero : (0 : GammaRadonifying H X).toCarrier = 0 := (rfl)

@[simp] theorem toCarrier_add (S T : GammaRadonifying H X) :
    (S + T).toCarrier = S.toCarrier + T.toCarrier := (rfl)

@[simp] theorem toCarrier_neg (T : GammaRadonifying H X) : (-T).toCarrier = -T.toCarrier := (rfl)

@[simp] theorem toCarrier_sub (S T : GammaRadonifying H X) :
    (S - T).toCarrier = S.toCarrier - T.toCarrier := (rfl)

@[simp] theorem toCarrier_smul (c : ℂ) (T : GammaRadonifying H X) :
    (c • T).toCarrier = c • T.toCarrier := (rfl)

@[simp] theorem toContinuousLinearMap_zero :
    (0 : GammaRadonifying H X).toContinuousLinearMap = 0 := (rfl)

@[simp] theorem toContinuousLinearMap_add (S T : GammaRadonifying H X) :
    (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap := (rfl)

@[simp] theorem toContinuousLinearMap_neg (T : GammaRadonifying H X) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := (rfl)

@[simp] theorem toContinuousLinearMap_sub (S T : GammaRadonifying H X) :
    (S - T).toContinuousLinearMap = S.toContinuousLinearMap - T.toContinuousLinearMap := (rfl)

@[simp] theorem toContinuousLinearMap_smul (c : ℂ) (T : GammaRadonifying H X) :
    (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := (rfl)

@[simp] theorem zero_apply (u : H) : (0 : GammaRadonifying H X) u = 0 := (rfl)

@[simp] theorem add_apply (S T : GammaRadonifying H X) (u : H) : (S + T) u = S u + T u := (rfl)

@[simp] theorem neg_apply (T : GammaRadonifying H X) (u : H) : (-T) u = -T u := (rfl)

@[simp] theorem sub_apply (S T : GammaRadonifying H X) (u : H) : (S - T) u = S u - T u := (rfl)

@[simp] theorem smul_apply (c : ℂ) (T : GammaRadonifying H X) (u : H) : (c • T) u = c • T u := (rfl)

instance : AddCommGroup (GammaRadonifying H X) :=
  toCarrier_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (GammaRadonifying H X) :=
  toCarrier_injective.module ℂ
    { toFun := toCarrier, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- The `γ`-norm on `GammaRadonifying H X`, induced from `(gammaInftyGauge H X).Carrier`. -/
def addGroupNorm : AddGroupNorm (GammaRadonifying H X) where
  toFun T := ‖T.toCarrier‖
  map_zero' := norm_zero
  add_le' S T := norm_add_le S.toCarrier T.toCarrier
  neg' T := norm_neg T.toCarrier
  eq_zero_of_map_eq_zero' _ hT := GammaRadonifying.ext (norm_eq_zero.1 hT)

instance : NormedAddCommGroup (GammaRadonifying H X) :=
  (addGroupNorm (H := H) (X := X)).toNormedAddCommGroup

/-- The norm of a `γ`-radonifying operator is the norm of its carrier element. -/
theorem norm_def (T : GammaRadonifying H X) : ‖T‖ = ‖T.toCarrier‖ := (rfl)

@[simp] theorem enorm_eq_gauge (T : GammaRadonifying H X) :
    ‖T‖ₑ = gammaInftyGauge H X T.toContinuousLinearMap := by
  rw [← ofReal_norm, norm_def, OperatorGauge.Carrier.ofReal_norm_eq_gauge]; rfl

instance : NormedSpace ℂ (GammaRadonifying H X) where
  norm_smul_le c T := by rw [norm_def, norm_def, toCarrier_smul]; exact norm_smul_le c T.toCarrier

variable (H X) in
/-- Linear isometric embedding `GammaRadonifying H X →ₗᵢ[ℂ] (gammaInftyGauge H X).Carrier`. -/
def toCarrierL : GammaRadonifying H X →ₗᵢ[ℂ] (gammaInftyGauge H X).Carrier where
  toFun := toCarrier
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem toCarrierL_apply (T : GammaRadonifying H X) : toCarrierL H X T = T.toCarrier :=
  (rfl)

/-- When `X` is complete, `GammaRadonifying H X` is a Banach space. -/
instance [CompleteSpace X] : CompleteSpace (GammaRadonifying H X) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
      ((toCarrierL H X).isometry.uniformContinuous.comp_cauchySeq hu)
    exact ⟨⟨L, (finiteRankGammaSubmodule H X).isClosed_topologicalClosure.mem_of_tendsto hL
      (.of_forall fun n ↦ (u n).mem_closure)⟩, (toCarrierL H X).isometry.tendsto_nhds_iff.2 hL⟩

/-- The operator norm is dominated by the `γ`-norm. -/
theorem norm_toContinuousLinearMap_le (T : GammaRadonifying H X) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T‖ := T.toCarrier.norm_toContinuousLinearMap_le

variable (H X) in
/-- The contractive continuous linear inclusion `GammaRadonifying H X →L[ℂ] (H →L[ℂ] X)`. -/
def toContinuousLinearMapCLM : GammaRadonifying H X →L[ℂ] (H →L[ℂ] X) :=
  (OperatorGauge.Carrier.toContinuousLinearMapL (gammaInftyGauge H X)).comp
    (toCarrierL H X).toContinuousLinearMap

@[simp] theorem toContinuousLinearMapCLM_apply (T : GammaRadonifying H X) :
    toContinuousLinearMapCLM H X T = T.toContinuousLinearMap := by
  simp [toContinuousLinearMapCLM, toContinuousLinearMap]

/-- The inclusion `toContinuousLinearMapCLM` has operator norm at most `1`. -/
theorem norm_toContinuousLinearMapCLM_le : ‖toContinuousLinearMapCLM H X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    simpa using norm_toContinuousLinearMap_le T

@[simp] theorem toContinuousLinearMap_sum {ι : Type*} (s : Finset ι)
    (f : ι → GammaRadonifying H X) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  simpa only [toContinuousLinearMapCLM_apply] using map_sum (toContinuousLinearMapCLM H X) f s

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → GammaRadonifying H X) (u : H) :
    (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := by
  change (∑ i ∈ s, f i).toContinuousLinearMap u = _
  rw [toContinuousLinearMap_sum, FunLike.coe_sum, Finset.sum_apply]; rfl

/-! #### Rank-one operators, Gaussian norm formula, and density -/

/-- The rank-one `γ`-radonifying operator `u ↦ ⟪h, u⟫_ℂ • v`. -/
def rankOne (h : H) (v : X) : GammaRadonifying H X :=
  ⟨⟨(innerSL ℂ h).smulRight v, by
      rw [OperatorGauge.mem_finiteSubmodule, gammaInftyGauge_smulRight]
      exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top⟩,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h, v, rfl⟩)⟩

@[simp] theorem rankOne_toContinuousLinearMap (h : H) (v : X) :
    (rankOne h v).toContinuousLinearMap = (innerSL ℂ h).smulRight v := (rfl)

@[simp] theorem rankOne_apply (h : H) (v : X) (u : H) : rankOne h v u = ⟪h, u⟫_ℂ • v := (rfl)

/-- The `γ`-norm of a rank-one operator is the product of the norms of its factors. -/
@[simp] theorem norm_rankOne (h : H) (v : X) : ‖rankOne h v‖ = ‖h‖ * ‖v‖ := by
  rw [norm_def, OperatorGauge.Carrier.norm_def]
  change (gammaInftyGauge H X (rankOne h v).toContinuousLinearMap).toReal = _
  rw [rankOne_toContinuousLinearMap, gammaInftyGauge_smulRight,
    ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

@[simp] theorem rankOne_zero_left (v : X) : rankOne (0 : H) v = 0 := by ext u; simp

@[simp] theorem rankOne_zero_right (h : H) : rankOne h (0 : X) = 0 := by ext u; simp

/-- Continuity of the rank-one map `(h, v) ↦ rankOne h v`. -/
theorem continuous_rankOne : Continuous fun p : H × X ↦ rankOne p.1 p.2 :=
  Metric.continuous_iff.2 fun ⟨h₀, v₀⟩ ε hε ↦ by
    set M : ℝ := ‖h₀‖ + ‖v₀‖ + 1; have hM : 0 < M := by positivity
    refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (div_pos hε (by positivity)), fun ⟨h, v⟩ hd ↦ ?_⟩
    have h1 : ‖h - h₀‖ < min 1 (ε / (2 * M)) := by
      simpa [Prod.dist_eq, dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hd
    have h2 : ‖v - v₀‖ < min 1 (ε / (2 * M)) := by
      simpa [Prod.dist_eq, dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hd
    have hh : ‖h‖ ≤ ‖h₀‖ + 1 := by
      have := norm_add_le (h - h₀) h₀; rw [sub_add_cancel] at this
      linarith [lt_of_lt_of_le h1 (min_le_left _ _)]
    have hsub : rankOne h v - rankOne h₀ v₀ = rankOne (h - h₀) v₀ + rankOne h (v - v₀) := by
      ext u; simp [inner_sub_left, sub_smul, smul_sub]
    rw [dist_eq_norm, hsub]
    calc ‖rankOne (h - h₀) v₀ + rankOne h (v - v₀)‖
        ≤ ‖h - h₀‖ * ‖v₀‖ + ‖h‖ * ‖v - v₀‖ := by
          simpa only [norm_rankOne] using norm_add_le (rankOne (h - h₀) v₀) (rankOne h (v - v₀))
      _ ≤ ‖h - h₀‖ * M + M * ‖v - v₀‖ := by gcongr <;> linarith [norm_nonneg h₀, norm_nonneg v₀]
      _ < (ε / (2 * M)) * M + M * (ε / (2 * M)) := by
          gcongr
          · exact lt_of_lt_of_le h1 (min_le_right _ _)
          · exact lt_of_lt_of_le h2 (min_le_right _ _)
      _ = ε := by field_simp [hM.ne']; ring

/-- **Exact Gaussian norm formula.** On a finite orthonormal sum `∑ i, rankOne (e i) (v i)`,
the `γ`-norm equals `complexGaussianSecondMoment v`. -/
theorem norm_sum_rankOne_orthonormal {ι : Type*} [Fintype ι]
    {e : ι → H} (he : Orthonormal ℂ e) (v : ι → X) :
    ‖∑ i : ι, rankOne (e i) (v i)‖ = complexGaussianSecondMoment v := by
  rw [norm_def, OperatorGauge.Carrier.norm_def]
  change (gammaInftyGauge H X (∑ i : ι, rankOne (e i) (v i)).toContinuousLinearMap).toReal = _
  rw [toContinuousLinearMap_sum]; simp_rw [rankOne_toContinuousLinearMap]
  rw [gammaInftyGauge_sum_smulRight_orthonormal he,
    ENNReal.toReal_ofReal (complexGaussianSecondMoment_nonneg v)]

private lemma exists_orthonormal_sum_of_mem_finiteRank
    {T : (gammaInftyGauge H X).Carrier} (hT : T ∈ finiteRankGammaSubmodule H X) :
    ∃ (n : ℕ) (e : Fin n → H) (v : Fin n → X),
      Orthonormal ℂ e ∧ (∑ i : Fin n, rankOne (e i) (v i)).toCarrier = T := by
  have hrep : ∃ (m : ℕ) (h : Fin m → H) (w : Fin m → X),
      T.toContinuousLinearMap = ∑ k : Fin m, (innerSL ℂ (h k)).smulRight (w k) := by
    refine Submodule.span_induction (p := fun S _ ↦
      ∃ (m : ℕ) (h : Fin m → H) (w : Fin m → X),
        S.toContinuousLinearMap = ∑ k : Fin m, (innerSL ℂ (h k)).smulRight (w k)) ?_ ?_ ?_ ?_ hT
    · rintro S ⟨h, v, hS⟩; exact ⟨1, fun _ ↦ h, fun _ ↦ v, by rw [Fin.sum_univ_one]; exact hS⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    · rintro S₁ S₂ _ _ ⟨m₁, h₁, w₁, hS₁⟩ ⟨m₂, h₂, w₂, hS₂⟩
      refine ⟨m₁ + m₂, Fin.append h₁ h₂, Fin.append w₁ w₂, ?_⟩
      rw [OperatorGauge.Carrier.toContinuousLinearMap_add, hS₁, hS₂, Fin.sum_univ_add]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
        first | simp only [Fin.append_left] | simp only [Fin.append_right]
    · rintro c S _ ⟨m, h, w, hS⟩
      refine ⟨m, h, fun k ↦ c • w k, ?_⟩
      rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, hS, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext u; change c • (⟪h k, u⟫_ℂ • w k) = ⟪h k, u⟫_ℂ • (c • w k); exact smul_comm c _ _
  obtain ⟨m, h, w, hT_eq⟩ := hrep
  set V : Submodule ℂ H := Submodule.span ℂ (Set.range h)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range h)
  let b := stdOrthonormalBasis ℂ V
  let e : Fin (Module.finrank ℂ V) → H := fun i ↦ (b i : H)
  let v : Fin (Module.finrank ℂ V) → X := fun i ↦ ∑ k : Fin m, star ⟪e i, h k⟫_ℂ • w k
  refine ⟨Module.finrank ℂ V, e, v, ⟨fun i ↦ b.orthonormal.1 i, fun _ _ h ↦ b.orthonormal.2 h⟩,
    OperatorGauge.Carrier.ext ?_⟩
  change (∑ i, rankOne (e i) (v i)).toContinuousLinearMap = T.toContinuousLinearMap
  rw [hT_eq, toContinuousLinearMap_sum]; ext u
  simp only [FunLike.coe_sum, Finset.sum_apply, rankOne_toContinuousLinearMap,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hhk (k : Fin m) : h k = ∑ i, ⟪e i, h k⟫_ℂ • e i := by
    simpa [e, b.repr_apply_apply] using
      congrArg Subtype.val (b.sum_repr ⟨h k, Submodule.subset_span ⟨k, rfl⟩⟩).symm
  calc ∑ i, ⟪e i, u⟫_ℂ • v i
      = ∑ i, ∑ k, (⟪e i, u⟫_ℂ * star ⟪e i, h k⟫_ℂ) • w k :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [v, Finset.smul_sum, smul_smul]
    _ = ∑ k, (∑ i, star ⟪e i, h k⟫_ℂ * ⟪e i, u⟫_ℂ) • w k := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    _ = ∑ k, ⟪h k, u⟫_ℂ • w k := Finset.sum_congr rfl fun k _ ↦ by
          conv_rhs => rw [hhk k, sum_inner]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_smul_left]; rfl

/-- Density of finite orthonormal rank-one sums in `GammaRadonifying H X`. -/
theorem exists_orthonormal_sum_norm_sub_lt (T : GammaRadonifying H X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (e : Fin n → H) (v : Fin n → X),
      Orthonormal ℂ e ∧ ‖T - ∑ i : Fin n, rankOne (e i) (v i)‖ < ε := by
  obtain ⟨S, hS, hdist⟩ := Metric.mem_closure_iff.1 T.mem_closure ε hε
  obtain ⟨n, e, v, he, hEq⟩ := exists_orthonormal_sum_of_mem_finiteRank hS
  exact ⟨n, e, v, he, by rw [norm_def, toCarrier_sub, ← dist_eq_norm, hEq]; exact hdist⟩

/-- Sequential density: every `T : GammaRadonifying H X` is the norm limit of a sequence of
finite orthonormal rank-one sums. -/
theorem exists_tendsto_orthonormal_sum (T : GammaRadonifying H X) :
    ∃ (n : ℕ → ℕ) (e : ∀ k, Fin (n k) → H) (v : ∀ k, Fin (n k) → X),
      (∀ k, Orthonormal ℂ (e k)) ∧
      Filter.Tendsto (fun k ↦ ∑ i : Fin (n k), rankOne (e k i) (v k i)) Filter.atTop (𝓝 T) := by
  have h (k : ℕ) := exists_orthonormal_sum_norm_sub_lt T (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  choose n e v he hlt using h
  refine ⟨n, e, v, he, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun k hk ↦ by
    rw [dist_comm, dist_eq_norm]
    exact (hlt k).trans (lt_of_le_of_lt (by gcongr) hN)⟩

/-! #### Two-sided ideal property -/

section MapGamma

variable {H' X' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup X'] [NormedSpace ℂ X']
  (F : (H →L[ℂ] X) →ₗ[ℂ] (H' →L[ℂ] X')) {C : ℝ} (hC : 0 ≤ C)
  (hgauge : ∀ S, gammaInftyGauge H' X' (F S) ≤ ENNReal.ofReal C * gammaInftyGauge H X S)
  (hrank : ∀ (h : H) (v : X), ∃ (h' : H') (v' : X'),
    F ((innerSL ℂ h).smulRight v) = (innerSL ℂ h').smulRight v')

private def mapGamma : GammaRadonifying H X →L[ℂ] GammaRadonifying H' X' :=
  let toCarrierFun (S : (gammaInftyGauge H X).Carrier) : (gammaInftyGauge H' X').Carrier :=
    ⟨F S.toContinuousLinearMap, by
      rw [OperatorGauge.mem_finiteSubmodule]
      exact (hgauge _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top S.gauge_lt_top)⟩
  have hnorm (S : (gammaInftyGauge H X).Carrier) : ‖toCarrierFun S‖ ≤ C * ‖S‖ := by
    rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
      ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal S.gauge_lt_top.ne,
      ENNReal.ofReal_toReal (toCarrierFun S).gauge_lt_top.ne]
    exact hgauge S.toContinuousLinearMap
  let carrierMap : (gammaInftyGauge H X).Carrier →L[ℂ] (gammaInftyGauge H' X').Carrier :=
    LinearMap.mkContinuous
      { toFun := toCarrierFun
        map_add' _ _ := OperatorGauge.Carrier.ext (map_add F _ _)
        map_smul' c _ := OperatorGauge.Carrier.ext (map_smul F c _) } C hnorm
  have hmaps : Set.MapsTo carrierMap
      (finiteRankGammaSubmodule H X).topologicalClosure
      (finiteRankGammaSubmodule H' X').topologicalClosure := by
    have hsub : (finiteRankGammaSubmodule H X).map carrierMap.toLinearMap ≤
        finiteRankGammaSubmodule H' X' := by
      rw [finiteRankGammaSubmodule, Submodule.map_span_le]
      rintro S ⟨h, v, hS⟩; obtain ⟨h', v', hF⟩ := hrank h v
      exact Submodule.subset_span ⟨h', v', by change F S.toContinuousLinearMap = _; rw [hS, hF]⟩
    intro S hS
    have hS' : S ∈ closure (finiteRankGammaSubmodule H X : Set _) := hS
    exact closure_mono (by rintro _ ⟨T, hT, rfl⟩; exact hsub ⟨T, hT, rfl⟩)
      (image_closure_subset_closure_image carrierMap.continuous ⟨S, hS', rfl⟩)
  LinearMap.mkContinuous
    { toFun T := ⟨carrierMap T.toCarrier, hmaps T.mem_closure⟩
      map_add' _ _ := GammaRadonifying.ext (map_add carrierMap _ _)
      map_smul' c _ := GammaRadonifying.ext (map_smul carrierMap c _) } C fun T ↦ hnorm T.toCarrier

private lemma norm_mapGamma_le : ‖mapGamma F hC hgauge hrank‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun T ↦ ?_
  rw [norm_def, norm_def, OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal T.toCarrier.gauge_lt_top.ne,
    ENNReal.ofReal_toReal (mapGamma F hC hgauge hrank T).toCarrier.gauge_lt_top.ne]
  exact hgauge T.toContinuousLinearMap

end MapGamma

section Ideal

variable {H₀ Y : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Left composition `T ↦ B ∘ T` as a continuous linear map
`GammaRadonifying H X →L[ℂ] GammaRadonifying H Y`. -/
def compLeft (B : X →L[ℂ] Y) : GammaRadonifying H X →L[ℂ] GammaRadonifying H Y :=
  mapGamma
    { toFun := fun S ↦ B ∘L S, map_add' := fun _ _ ↦ ContinuousLinearMap.comp_add _ _ _,
      map_smul' := fun _ _ ↦ by ext u; simp }
    (norm_nonneg B)
    (fun S ↦ by
      have hid : ‖ContinuousLinearMap.id ℂ H‖ₑ ≤ 1 := by
        rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]
        exact_mod_cast ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
      simpa [ofReal_norm] using
        (gammaInftyGauge_comp_le B S (ContinuousLinearMap.id ℂ H)).trans
          (mul_le_of_le_one_right' hid))
    (fun h v ↦ ⟨h, B v, by ext u; simp⟩)

@[simp] theorem compLeft_apply (B : X →L[ℂ] Y) (T : GammaRadonifying H X) (u : H) :
    compLeft B T u = B (T u) := (rfl)

theorem norm_compLeft_le (B : X →L[ℂ] Y) : ‖compLeft (H := H) B‖ ≤ ‖B‖ :=
  norm_mapGamma_le _ _ _ _

theorem norm_compLeft_apply_le (B : X →L[ℂ] Y) (T : GammaRadonifying H X) :
    ‖compLeft B T‖ ≤ ‖B‖ * ‖T‖ :=
  ((compLeft B).le_opNorm T).trans (mul_le_mul_of_nonneg_right (norm_compLeft_le B) (norm_nonneg T))

/-- Right composition `T ↦ T ∘ A` from a complex Hilbert space `H₀`, as a continuous linear map
`GammaRadonifying H X →L[ℂ] GammaRadonifying H₀ X`. -/
def compRight [CompleteSpace H₀] (A : H₀ →L[ℂ] H) :
    GammaRadonifying H X →L[ℂ] GammaRadonifying H₀ X :=
  mapGamma
    { toFun := fun S ↦ S ∘L A, map_add' := fun _ _ ↦ ContinuousLinearMap.add_comp _ _ _,
      map_smul' := fun _ _ ↦ by ext u; simp }
    (norm_nonneg A)
    (fun S ↦ by
      have hid : ‖ContinuousLinearMap.id ℂ X‖ₑ ≤ 1 := by
        rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]
        exact_mod_cast ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X)
      have h := (gammaInftyGauge_comp_le (ContinuousLinearMap.id ℂ X) S A).trans
        (mul_le_mul_left (mul_le_of_le_one_left' hid) ‖A‖ₑ)
      simpa [ofReal_norm, mul_comm] using h)
    (fun h v ↦ by
      set h₀ : H₀ := (InnerProductSpace.toDual ℂ H₀).symm ((innerSL ℂ h).comp A)
      refine ⟨h₀, v, ?_⟩; ext u; change ⟪h, A u⟫_ℂ • v = ⟪h₀, u⟫_ℂ • v
      have hh₀ : ⟪h₀, u⟫_ℂ = ⟪h, A u⟫_ℂ := by simp [h₀]
      rw [hh₀])

@[simp] theorem compRight_apply [CompleteSpace H₀] (A : H₀ →L[ℂ] H)
    (T : GammaRadonifying H X) (u : H₀) : compRight A T u = T (A u) := (rfl)

theorem norm_compRight_le [CompleteSpace H₀] (A : H₀ →L[ℂ] H) :
    ‖compRight (X := X) A‖ ≤ ‖A‖ := norm_mapGamma_le _ _ _ _

theorem norm_compRight_apply_le [CompleteSpace H₀] (A : H₀ →L[ℂ] H)
    (T : GammaRadonifying H X) : ‖compRight A T‖ ≤ ‖T‖ * ‖A‖ := by
  rw [mul_comm]
  exact ((compRight A).le_opNorm T).trans
    (mul_le_mul_of_nonneg_right (norm_compRight_le A) (norm_nonneg T))

/-- **Two-sided ideal composition** `B ∘ T ∘ A` for `T : GammaRadonifying H X`,
`B : X →L[ℂ] Y`, and `A : H₀ →L[ℂ] H`. -/
def comp [CompleteSpace H₀] (B : X →L[ℂ] Y) (T : GammaRadonifying H X) (A : H₀ →L[ℂ] H) :
    GammaRadonifying H₀ Y := compRight A (compLeft B T)

@[simp] theorem comp_apply [CompleteSpace H₀] (B : X →L[ℂ] Y) (T : GammaRadonifying H X)
    (A : H₀ →L[ℂ] H) (u : H₀) : (T.comp B A) u = B (T (A u)) := by
  rw [comp, compRight_apply, compLeft_apply]

/-- **Two-sided ideal inequality**: `‖B ∘ T ∘ A‖_γ ≤ ‖B‖ * ‖T‖_γ * ‖A‖`. -/
theorem norm_comp_le [CompleteSpace H₀] (B : X →L[ℂ] Y) (T : GammaRadonifying H X)
    (A : H₀ →L[ℂ] H) : ‖T.comp B A‖ ≤ ‖B‖ * ‖T‖ * ‖A‖ :=
  (norm_compRight_apply_le A (compLeft B T)).trans
    (mul_le_mul_of_nonneg_right (norm_compLeft_apply_le B T) (norm_nonneg A))

end Ideal

/-- Non-vacuity witness: `GammaRadonifying H X` is nontrivial whenever both `H` and `X` are
nontrivial. -/
instance [Nontrivial H] [Nontrivial X] : Nontrivial (GammaRadonifying H X) := by
  obtain ⟨h, hh⟩ := exists_ne (0 : H); obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨⟨rankOne h v, 0, fun heq ↦ ?_⟩⟩
  have hnorm : ‖rankOne h v‖ = 0 := by rw [heq, norm_zero]
  rw [norm_rankOne, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm; exact hnorm.elim hh hv

end GammaRadonifying

end GammaRadonifyingSpace

/-! ### Hilbert-target coincidence with Hilbert--Schmidt operators -/

section HilbertCoincidence

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For complex Hilbert spaces `H` and `K`, `gammaInftyGauge H K` coincides with the
Hilbert--Schmidt operator gauge. -/
theorem gammaInftyGauge_eq_hilbertSchmidt :
    gammaInftyGauge H K = (OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H K := by
  ext T; obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H; obtain ⟨_, c, -⟩ := exists_hilbertBasis ℂ K
  rw [OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.gauge_hilbertSchmidt T b]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ iSup_le fun e ↦ ?_
    rw [complexGaussianSecondMoment_innerProductSpace]
    have hsq : ENNReal.ofReal (∑ i : Fin n, ‖T (e.val i)‖ ^ 2) ≤ T.hilbertSchmidtEnergy b := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      calc ∑ i : Fin n, ‖T (e.val i)‖ₑ ^ 2
          = ∑' i : Fin n, ∑' j, ‖⟪c j, T (e.val i)⟫_ℂ‖ₑ ^ 2 := by
              rw [tsum_fintype]; simp_rw [c.tsum_eNorm_inner_sq]
        _ = ∑' j, ∑ i : Fin n, ‖⟪c j, T (e.val i)⟫_ℂ‖ₑ ^ 2 := by
              rw [tsum_comm]; simp_rw [tsum_fintype]
        _ ≤ ∑' j, ‖ContinuousLinearMap.adjoint T (c j)‖ₑ ^ 2 := _root_.tsum_le_tsum fun j ↦ by
              have hb := e.property.sum_inner_products_le (s := Finset.univ)
                (ContinuousLinearMap.adjoint T (c j))
              have hi (i : Fin n) : ‖⟪c j, T (e.val i)⟫_ℂ‖ₑ ^ 2 =
                  ENNReal.ofReal (‖⟪e.val i, ContinuousLinearMap.adjoint T (c j)⟫_ℂ‖ ^ 2) := by
                rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
                  ← ContinuousLinearMap.adjoint_inner_left, ← ofReal_norm, ← ofReal_norm,
                  norm_inner_symm]
              simp_rw [hi]; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
                ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal hb
        _ = (ContinuousLinearMap.adjoint T).hilbertSchmidtEnergy c :=
              (ContinuousLinearMap.hilbertSchmidtEnergy_def _ c).symm
        _ = T.hilbertSchmidtEnergy b := T.hilbertSchmidtEnergy_adjoint b c
    calc ENNReal.ofReal √(∑ i : Fin n, ‖T (e.val i)‖ ^ 2)
        = ENNReal.ofReal (∑ i : Fin n, ‖T (e.val i)‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
      _ ≤ T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) := by gcongr
  · have hsq : T.hilbertSchmidtEnergy b ≤ gammaInftyGauge H K T ^ 2 := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      let e : Fin s.card → H := fun k ↦ b ((s.equivFin.symm k).val)
      have he : Orthonormal ℂ e := b.orthonormal.comp (fun k ↦ (s.equivFin.symm k).val)
        fun _ _ h ↦ s.equivFin.symm.injective (Subtype.ext h)
      have hsum : ∑ i ∈ s, ‖T (b i)‖ₑ ^ 2 =
          ENNReal.ofReal (complexGaussianSecondMoment (fun k ↦ T (e k))) ^ 2 := by
        rw [complexGaussianSecondMoment_innerProductSpace,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [← Finset.sum_coe_sort s]
        exact (Equiv.sum_comp s.equivFin.symm fun x : s ↦ ‖T (b x.val)‖ₑ ^ 2).symm
      rw [hsum]; exact pow_le_pow_left (le_iSup₂_of_le s.card ⟨e, he⟩ le_rfl :
        ENNReal.ofReal (complexGaussianSecondMoment (fun k ↦ T (e k))) ≤ gammaInftyGauge H K T) 2
    calc T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ)
        ≤ (gammaInftyGauge H K T ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = gammaInftyGauge H K T := ENNReal.sq_rpow_one_half _

/-- **Hilbert-target coincidence.** When `K` is a complex Hilbert space, `GammaRadonifying H K`
is linearly isometrically equivalent to the Hilbert--Schmidt carrier. -/
def GammaRadonifying.hilbertSchmidtEquiv :
    GammaRadonifying H K ≃ₗᵢ[ℂ]
      ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H K).Carrier := by
  have hmem_hs (T : H →L[ℂ] K) :
      T ∈ (gammaInftyGauge H K).finiteSubmodule ↔
        T ∈ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H K).finiteSubmodule := by
    simp [OperatorGauge.mem_finiteSubmodule, gammaInftyGauge_eq_hilbertSchmidt]
  have hclosure (S : ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H K).Carrier) :
      (⟨S.toContinuousLinearMap, (hmem_hs _).2 S.mem_finiteSubmodule⟩ :
        (gammaInftyGauge H K).Carrier) ∈ (finiteRankGammaSubmodule H K).topologicalClosure := by
    classical
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
    have hE := (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).1
      S.mem_finiteSubmodule
    set f : ℓ²(ι, K) := ⟨fun i ↦ S.toContinuousLinearMap (b i),
      (S.toContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_memℓp b).1 hE⟩
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.1 (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top f))
      ε hε
    set R : (gammaInftyGauge H K).Carrier :=
      ∑ i ∈ s, (GammaRadonifying.rankOne (b i) (f i)).toCarrier
    have hRop : R.toContinuousLinearMap = b.columnOperator (∑ i ∈ s, lp.single 2 i (f i)) := by
      have hsum : R = (∑ i ∈ s, GammaRadonifying.rankOne (b i) (f i)).toCarrier := by
        simpa only [GammaRadonifying.toCarrierL_apply] using
          (map_sum (GammaRadonifying.toCarrierL H K)
            (fun i ↦ GammaRadonifying.rankOne (b i) (f i)) s).symm
      rw [hsum]; change (∑ i ∈ s, GammaRadonifying.rankOne (b i) (f i)).toContinuousLinearMap = _
      rw [GammaRadonifying.toContinuousLinearMap_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [GammaRadonifying.rankOne_toContinuousLinearMap, b.columnOperator_single]
    refine ⟨R, Submodule.sum_mem (finiteRankGammaSubmodule H K) fun i _ ↦
      Submodule.subset_span ⟨b i, f i, rfl⟩, ?_⟩
    have hgauge : gammaInftyGauge H K (S.toContinuousLinearMap - R.toContinuousLinearMap) =
        (OperatorIdealFamily.hilbertSchmidt ℂ).gauge
          (S.toContinuousLinearMap - R.toContinuousLinearMap) :=
      (congrArg (fun g : OperatorGauge ℂ H K ↦
        g (S.toContinuousLinearMap - R.toContinuousLinearMap))
        gammaInftyGauge_eq_hilbertSchmidt).trans (OperatorIdealFamily.operatorGauge_apply _)
    rw [dist_eq_norm, OperatorGauge.Carrier.norm_def,
      OperatorGauge.Carrier.toContinuousLinearMap_sub]
    change (gammaInftyGauge H K (S.toContinuousLinearMap - R.toContinuousLinearMap)).toReal < ε
    rw [hgauge, OperatorIdealFamily.toReal_gauge_hilbertSchmidt, hRop,
      ← b.columnOperator_mk S.toContinuousLinearMap f.memℓp, ← map_sub,
      b.hilbertSchmidtNorm_columnOperator, ← dist_eq_norm, dist_comm]
    exact hs s le_rfl
  exact
    { toFun T := ⟨T.toContinuousLinearMap, (hmem_hs _).1 T.toCarrier.mem_finiteSubmodule⟩
      invFun S := ⟨⟨S.toContinuousLinearMap, (hmem_hs _).2 S.mem_finiteSubmodule⟩, hclosure S⟩
      left_inv T := by ext; rfl
      right_inv S := by ext; rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' T := by
        rw [OperatorGauge.Carrier.norm_def, GammaRadonifying.norm_def,
          OperatorGauge.Carrier.norm_def]
        exact congrArg ENNReal.toReal
          (congrArg (fun g : OperatorGauge ℂ H K ↦ g T.toContinuousLinearMap)
            gammaInftyGauge_eq_hilbertSchmidt.symm) }

@[simp] theorem GammaRadonifying.hilbertSchmidtEquiv_apply_toContinuousLinearMap
    (T : GammaRadonifying H K) :
    (GammaRadonifying.hilbertSchmidtEquiv T).toContinuousLinearMap = T.toContinuousLinearMap :=
  (rfl)

@[simp] theorem GammaRadonifying.hilbertSchmidtEquiv_symm_apply_toContinuousLinearMap
    (S : ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H K).Carrier) :
    (GammaRadonifying.hilbertSchmidtEquiv.symm S).toContinuousLinearMap =
      S.toContinuousLinearMap := (rfl)

end HilbertCoincidence

/-! ### Universal Bochner rank-one integral -/

section BochnerRankOne

variable {α H X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A measurable rank-one kernel `x ↦ rankOne (k x) (f x)` is Bochner integrable in
`GammaRadonifying H X` whenever `x ↦ ‖k x‖ * ‖f x‖` is integrable. -/
theorem GammaRadonifying.integrable_rankOne {k : α → H} {f : α → X}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ ‖k x‖ * ‖f x‖) μ) :
    Integrable (fun x ↦ GammaRadonifying.rankOne (k x) (f x)) μ :=
  hint.mono' (GammaRadonifying.continuous_rankOne.comp_aestronglyMeasurable (hk.prodMk hf))
    (.of_forall fun x ↦ by rw [GammaRadonifying.norm_rankOne])

/-- The Bochner integral `∫ x, rankOne (k x) (f x) ∂μ` in `GammaRadonifying H X`. -/
def GammaRadonifying.bochnerRankOne (μ : Measure α) (k : α → H) (f : α → X) :
    GammaRadonifying H X :=
  ∫ x, GammaRadonifying.rankOne (k x) (f x) ∂μ

/-- The defining Bochner integral of `GammaRadonifying.bochnerRankOne`. -/
theorem GammaRadonifying.bochnerRankOne_def (μ : Measure α) (k : α → H) (f : α → X) :
    GammaRadonifying.bochnerRankOne μ k f = ∫ x, GammaRadonifying.rankOne (k x) (f x) ∂μ := (rfl)

/-- Norm bound for `GammaRadonifying.bochnerRankOne`. -/
theorem GammaRadonifying.norm_bochnerRankOne_le (μ : Measure α) (k : α → H) (f : α → X) :
    ‖GammaRadonifying.bochnerRankOne μ k f‖ ≤ ∫ x, ‖k x‖ * ‖f x‖ ∂μ := by
  rw [GammaRadonifying.bochnerRankOne_def]
  simpa only [GammaRadonifying.norm_rankOne] using
    norm_integral_le_integral_norm fun x ↦ GammaRadonifying.rankOne (k x) (f x)

/-- Pointwise evaluation of `GammaRadonifying.bochnerRankOne` on any vector `u : H`. -/
theorem GammaRadonifying.bochnerRankOne_apply [CompleteSpace X]
    {k : α → H} {f : α → X}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ ‖k x‖ * ‖f x‖) μ) (u : H) :
    GammaRadonifying.bochnerRankOne μ k f u = ∫ x, ⟪k x, u⟫_ℂ • f x ∂μ := by
  let eval : GammaRadonifying H X →L[ℂ] X :=
    (ContinuousLinearMap.apply ℂ X u).comp (GammaRadonifying.toContinuousLinearMapCLM H X)
  have heval (T : GammaRadonifying H X) : eval T = T u := by simp [eval]
  rw [← heval, GammaRadonifying.bochnerRankOne_def,
    ← eval.integral_comp_comm (GammaRadonifying.integrable_rankOne hk hf hint)]
  simp only [heval, GammaRadonifying.rankOne_apply]

end BochnerRankOne

end TauCeti
