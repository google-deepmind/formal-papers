/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Basic.Real.Sign
public import TauCeti.NumberTheory.LFunctions.Theta.Decay
public import TauCeti.NumberTheory.LFunctions.Theta.GammaIntegral
public import TauCeti.NumberTheory.LFunctions.Theta.Inversion
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Shifted, twisted, and odd-parity archimedean theta series

This file extends `TauCeti`'s archimedean theta machinery from even Gaussians on unshifted lattices
to shifted, additively twisted, and odd-parity Gaussians indexed by a finset `S` of real infinite
places of a number field `K`. These theta kernels govern Hecke's functional equation for arbitrary
primitive ray class characters, including characters with odd parity at a subset `S` of the real
places.

## Main definitions

* `TauCeti.LFunctions.realParityPoly`: odd-parity polynomial factor `∏ w ∈ S, (x.1 w : ℂ)`.
* `TauCeti.LFunctions.realParityWeight`: real-place square-root weight `∏ w ∈ S, √(y w.1)`.
* `TauCeti.LFunctions.archGaussianOdd`: odd-parity archimedean Gaussian
  `realParityPoly S x * archGaussian y x`.
* `TauCeti.LFunctions.archGaussianOddSchwartz`: `archGaussianOdd S y` as a Schwartz function.
* `TauCeti.LFunctions.shiftedLatticeTheta`: shifted, twisted, odd-parity lattice theta series
  `∑' v : L, exp (2πi ⟨b, v⟩) * archGaussianOdd S y (v + a)`.
* `TauCeti.LFunctions.shiftedLatticeThetaConst`: the `v + a = 0` constant term of
  `shiftedLatticeTheta`, equal to `exp (-2πi ⟨a, b⟩)` when `S = ∅` and `a ∈ L`, and `0` otherwise.

## Main results

* `TauCeti.LFunctions.mixedFourier_archGaussianOdd_one` and
  `TauCeti.LFunctions.mixedFourier_archGaussianOdd`: exact Fourier transform of
  `archGaussianOdd S y`.
* `TauCeti.LFunctions.shiftedLatticeTheta_inv`,
  `TauCeti.LFunctions.shiftedLatticeTheta_inv_dual`, and
  `TauCeti.LFunctions.realParityWeight_mul_shiftedLatticeTheta_inv`: shifted and twisted Poisson
  summation transformation laws.
* `TauCeti.LFunctions.shiftedLatticeTheta_unitScale` and
  `TauCeti.LFunctions.realParityWeight_mul_shiftedLatticeTheta_unitScale`: unit-scaling
  equivariance by `∏ w ∈ S, Real.sign (embedding_of_isReal w.2 u)`.
* `TauCeti.LFunctions.shiftedLatticeTheta_map_traceToEuclidean`: compatibility with
  `traceToEuclidean K`.
* `TauCeti.LFunctions.exists_norm_shiftedLatticeTheta_surfaceScale_sub_le` and
  `TauCeti.LFunctions.isBigO_shiftedLatticeTheta_surfaceScale_sub_rpow`: uniform
  stretched-exponential and rapid decay on bounded subsets of `normOneSurface K`.
* `TauCeti.LFunctions.continuousAt_shiftedLatticeTheta`: continuity on positive parameters.
* `TauCeti.LFunctions.integral_archGaussianOdd_mul_archNorm_cpow` and
  `TauCeti.LFunctions.integral_archGaussianOdd_mul_archNorm_cpow_eq_Gammaℂ`: the archimedean
  Mellin–Gamma integral yielding `Γ_ℝ(s)^(r₁ - |S|) Γ_ℝ(s + 1)^|S| Γ_ℝ(2s)^r₂`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  Set TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units
open scoped ContDiff FourierTransform LineDeriv Real RealInnerProductSpace SchwartzMap Topology

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

/-! ### Helper lemmas on signs and square roots -/

private theorem ofReal_inv_sqrt_eq_cpow {r : ℝ} (hr : 0 < r) :
    (((√r)⁻¹ : ℝ) : ℂ) = (r : ℂ) ^ (-(1 / 2 : ℂ)) := by
  rw [Complex.cpow_neg, Complex.ofReal_inv, inv_inj, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hr.le]
  norm_num

private theorem real_sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

private theorem abs_mul_inv_eq_sign {r : ℝ} (hr : r ≠ 0) : |r| * r⁻¹ = Real.sign r := by
  have hs2 : Real.sign r * Real.sign r = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero r hr with hs | hs <;> simp [hs]
  calc |r| * r⁻¹ = Real.sign r * (Real.sign r * |r|) * r⁻¹ := by rw [← mul_assoc, hs2, one_mul]
    _ = Real.sign r * (r * r⁻¹) := by rw [real_sign_mul_abs, mul_assoc]
    _ = Real.sign r := by rw [mul_inv_cancel₀ hr, mul_one]

private theorem mul_abs_inv_eq_sign {r : ℝ} (hr : r ≠ 0) : r * |r|⁻¹ = Real.sign r := by
  calc r * |r|⁻¹ = Real.sign r * |r| * |r|⁻¹ := by rw [real_sign_mul_abs]
    _ = Real.sign r := by rw [mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hr), mul_one]

private theorem exp_two_pi_I_intCast (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-! ### Odd-parity polynomial and weight -/

section Field

variable {K : Type*} [Field K]

/-- The odd-parity polynomial factor `∏ w ∈ S, (x.1 w : ℂ)` on the mixed space for a finset `S`
of real infinite places. -/
def realParityPoly (S : Finset {w : InfinitePlace K // w.IsReal}) (x : mixedSpace K) : ℂ :=
  ∏ w ∈ S, (x.1 w : ℂ)

theorem realParityPoly_def (S : Finset {w : InfinitePlace K // w.IsReal}) (x : mixedSpace K) :
    realParityPoly S x = ∏ w ∈ S, (x.1 w : ℂ) := (rfl)

@[simp]
theorem realParityPoly_empty (x : mixedSpace K) :
    realParityPoly (∅ : Finset {w : InfinitePlace K // w.IsReal}) x = 1 := by
  simp [realParityPoly_def]

@[simp]
theorem realParityPoly_one (S : Finset {w : InfinitePlace K // w.IsReal}) :
    realParityPoly S 1 = 1 := by
  simp [realParityPoly_def]

@[simp]
theorem realParityPoly_mul (S : Finset {w : InfinitePlace K // w.IsReal}) (x y : mixedSpace K) :
    realParityPoly S (x * y) = realParityPoly S x * realParityPoly S y := by
  simp [realParityPoly_def, Finset.prod_mul_distrib]

@[simp]
theorem realParityPoly_neg (S : Finset {w : InfinitePlace K // w.IsReal}) (x : mixedSpace K) :
    realParityPoly S (-x) = (-1 : ℂ) ^ S.card * realParityPoly S x := by
  simp only [realParityPoly_def, Prod.fst_neg, Pi.neg_apply, Complex.ofReal_neg]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ by ring

theorem realParityPoly_zero_of_nonempty {S : Finset {w : InfinitePlace K // w.IsReal}}
    (hS : S.Nonempty) : realParityPoly S 0 = 0 := by
  obtain ⟨w, hw⟩ := hS
  exact Finset.prod_eq_zero hw (by simp)

@[simp]
theorem realParityPoly_mixedSpaceOfRealSpace (S : Finset {w : InfinitePlace K // w.IsReal})
    (r : realSpace K) :
    realParityPoly S (mixedSpaceOfRealSpace r) = ∏ w ∈ S, (r w.val : ℂ) := by
  refine Finset.prod_congr rfl fun w _ ↦ by simp [mixedSpaceOfRealSpace_apply]

theorem realParityPoly_unit_smul (S : Finset {w : InfinitePlace K // w.IsReal})
    (u : (𝓞 K)ˣ) (x : mixedSpace K) :
    realParityPoly S (u • x) =
      (∏ w ∈ S, (embedding_of_isReal w.property (u : K) : ℂ)) * realParityPoly S x := by
  rw [unitSMul_smul, realParityPoly_mul]
  congr 1

@[simp]
theorem realParityPoly_traceToEuclidean (S : Finset {w : InfinitePlace K // w.IsReal})
    (x : mixedSpace K) :
    realParityPoly S (traceToEuclidean K x) = realParityPoly S x :=
  Finset.prod_congr rfl fun w _ ↦ by simp [traceToEuclidean_apply_isReal]

theorem norm_realParityPoly (S : Finset {w : InfinitePlace K // w.IsReal}) (x : mixedSpace K) :
    ‖realParityPoly S x‖ = ∏ w ∈ S, normAtPlace w.val x := by
  rw [realParityPoly_def, norm_prod]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [Complex.norm_real,
    normAtPlace_apply_of_isReal w.property]

@[fun_prop]
theorem continuous_realParityPoly (S : Finset {w : InfinitePlace K // w.IsReal}) :
    Continuous (realParityPoly S) :=
  continuous_finsetProd S fun w _ ↦
    Complex.continuous_ofReal.comp ((continuous_apply w).comp continuous_fst)

/-- The archimedean parity weight `∏ w ∈ S, √(y w.1)` attached to a finset `S` of real places.
Multiplying `shiftedLatticeTheta` by this weight turns the theta transformation law into the
pure `N(y)^(-1/2)` inversion law and makes the unit action act purely by real signs. -/
def realParityWeight (S : Finset {w : InfinitePlace K // w.IsReal}) (y : realSpace K) : ℝ :=
  ∏ w ∈ S, √(y w.val)

theorem realParityWeight_def (S : Finset {w : InfinitePlace K // w.IsReal}) (y : realSpace K) :
    realParityWeight S y = ∏ w ∈ S, √(y w.val) := (rfl)

@[simp]
theorem realParityWeight_empty (y : realSpace K) :
    realParityWeight (∅ : Finset {w : InfinitePlace K // w.IsReal}) y = 1 := by
  simp [realParityWeight_def]

@[simp]
theorem realParityWeight_one (S : Finset {w : InfinitePlace K // w.IsReal}) :
    realParityWeight S 1 = 1 := by
  simp [realParityWeight_def]

theorem realParityWeight_nonneg (S : Finset {w : InfinitePlace K // w.IsReal}) (y : realSpace K) :
    0 ≤ realParityWeight S y :=
  Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem realParityWeight_pos (S : Finset {w : InfinitePlace K // w.IsReal}) {y : realSpace K}
    (hy : ∀ w, 0 < y w) : 0 < realParityWeight S y :=
  Finset.prod_pos fun w _ ↦ Real.sqrt_pos.mpr (hy w.val)

theorem realParityWeight_inv (S : Finset {w : InfinitePlace K // w.IsReal}) (y : realSpace K) :
    realParityWeight S y⁻¹ = (realParityWeight S y)⁻¹ := by
  simp [realParityWeight_def, Real.sqrt_inv, Finset.prod_inv_distrib]

theorem realParityWeight_mul_prod_inv (S : Finset {w : InfinitePlace K // w.IsReal})
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    (realParityWeight S y : ℂ) * (∏ w ∈ S, (y w.val : ℂ)⁻¹) = (realParityWeight S y⁻¹ : ℂ) := by
  rw [realParityWeight_def, realParityWeight_def, Complex.ofReal_prod, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Pi.inv_apply, Real.sqrt_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  exact eq_inv_of_mul_eq_one_left (by
    rw [mul_right_comm, Real.mul_self_sqrt (hy w.val).le, mul_inv_cancel₀ (hy w.val).ne'])

theorem realParityWeight_unitScale (S : Finset {w : InfinitePlace K // w.IsReal})
    (u : (𝓞 K)ˣ) (y : realSpace K) :
    realParityWeight S (unitScale u y) = (∏ w ∈ S, w.val (u : K)) * realParityWeight S y := by
  simp only [realParityWeight_def, unitScale_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (apply_nonneg w.val _)]

@[fun_prop]
theorem continuous_realParityWeight (S : Finset {w : InfinitePlace K // w.IsReal}) :
    Continuous (realParityWeight S) :=
  continuous_finsetProd S fun w _ ↦ Real.continuous_sqrt.comp (continuous_apply w.val)

end Field

variable {K : Type*} [Field K] [NumberField K]

theorem norm_realParityPoly_le (S : Finset {w : InfinitePlace K // w.IsReal}) (x : mixedSpace K) :
    ‖realParityPoly S x‖ ≤ ‖x‖ ^ S.card := by
  rw [norm_realParityPoly, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun w _ ↦ normAtPlace_nonneg w.val x) fun w _ ↦ ?_
  rw [normAtPlace_apply_of_isReal w.property]
  exact (norm_le_pi_norm x.1 w).trans (le_max_left _ _)

theorem hasTemperateGrowth_realParityPoly (S : Finset {w : InfinitePlace K // w.IsReal}) :
    (realParityPoly S).HasTemperateGrowth := by
  induction S using Finset.induction with
  | empty =>
    simp [show realParityPoly (∅ : Finset {w : InfinitePlace K // w.IsReal}) = fun _ ↦ (1 : ℂ)
      from funext realParityPoly_empty]
  | @insert w T hw ih =>
    have hfun : realParityPoly (insert w T) =
        (fun x : mixedSpace K ↦ (x.1 w : ℂ)) * realParityPoly T := by
      ext x; simp [realParityPoly_def, Finset.prod_insert hw]
    rw [hfun]
    let L : mixedSpace K →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℝ _ _))
    exact L.hasTemperateGrowth.mul ih

theorem realParityWeight_surfaceScale (S : Finset {w : InfinitePlace K // w.IsReal})
    (x : realSpace K) {u : ℝ} (hu : 0 ≤ u) :
    realParityWeight S (surfaceScale x u) =
      realParityWeight S x * u ^ ((S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) := by
  simp only [realParityWeight_def, surfaceScale_apply]
  have hprod : ∏ w ∈ S, √(x w.val * u ^ (1 / (Module.finrank ℚ K : ℝ))) =
      (∏ w ∈ S, √(x w.val)) * ∏ _w ∈ S, √(u ^ (1 / (Module.finrank ℚ K : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by
      rw [mul_comm, Real.sqrt_mul (Real.rpow_nonneg hu _), mul_comm]
  rw [hprod, Finset.prod_const, Real.sqrt_eq_rpow, ← Real.rpow_mul hu, ← Real.rpow_natCast,
    ← Real.rpow_mul hu]
  congr 2
  ring

/-! ### Odd-parity archimedean Gaussian and its Schwartz structure -/

/-- The odd-parity archimedean Gaussian `realParityPoly S x * archGaussian y x`. -/
def archGaussianOdd (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (x : mixedSpace K) : ℂ :=
  realParityPoly S x * archGaussian y x

theorem archGaussianOdd_apply (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (x : mixedSpace K) :
    archGaussianOdd S y x = realParityPoly S x * archGaussian y x := (rfl)

@[simp]
theorem archGaussianOdd_empty (y : realSpace K) (x : mixedSpace K) :
    archGaussianOdd (∅ : Finset {w : InfinitePlace K // w.IsReal}) y x = archGaussian y x := by
  simp [archGaussianOdd_apply]

theorem archGaussianOdd_zero_of_nonempty {S : Finset {w : InfinitePlace K // w.IsReal}}
    (hS : S.Nonempty) (y : realSpace K) : archGaussianOdd S y 0 = 0 := by
  rw [archGaussianOdd_apply, realParityPoly_zero_of_nonempty hS, zero_mul]

@[simp]
theorem archGaussianOdd_neg (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (x : mixedSpace K) :
    archGaussianOdd S y (-x) = (-1 : ℂ) ^ S.card * archGaussianOdd S y x := by
  have hg : archGaussian y (-x) = archGaussian y x := by
    simp only [archGaussian_apply, normAtPlace_neg]
  rw [archGaussianOdd_apply, realParityPoly_neg, hg, archGaussianOdd_apply, mul_assoc]

theorem archGaussianOdd_unit_smul (S : Finset {w : InfinitePlace K // w.IsReal})
    (u : (𝓞 K)ˣ) (y : realSpace K) (x : mixedSpace K) :
    archGaussianOdd S y (u • x) =
      (∏ w ∈ S, (embedding_of_isReal w.property (u : K) : ℂ)) *
        archGaussianOdd S (unitScale u y) x := by
  rw [archGaussianOdd_apply, realParityPoly_unit_smul, archGaussian_unit_smul,
    archGaussianOdd_apply, mul_assoc]

theorem norm_archGaussianOdd_le (S : Finset {w : InfinitePlace K // w.IsReal})
    {y y' : realSpace K} (h : ∀ w, y' w ≤ y w) (x : mixedSpace K) :
    ‖archGaussianOdd S y x‖ ≤ ‖archGaussianOdd S y' x‖ := by
  simp only [archGaussianOdd_apply, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_archGaussian_le h x) (norm_nonneg _)

@[fun_prop]
theorem continuous_archGaussianOdd (S : Finset {w : InfinitePlace K // w.IsReal})
    (x : mixedSpace K) : Continuous fun y : realSpace K ↦ archGaussianOdd S y x :=
  continuous_const.mul (continuous_archGaussian x)

/-- The odd-parity archimedean Gaussian as a Schwartz function on `mixedSpace K`. -/
def archGaussianOddSchwartz (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (hy : ∀ w, 0 < y w) : 𝓢(mixedSpace K, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (realParityPoly S) (archGaussianSchwartz y hy)

@[simp]
theorem archGaussianOddSchwartz_apply (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (hy : ∀ w, 0 < y w) (x : mixedSpace K) :
    archGaussianOddSchwartz S y hy x = archGaussianOdd S y x := by
  rw [archGaussianOddSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_realParityPoly S),
    smul_eq_mul, archGaussianSchwartz_apply, archGaussianOdd_apply]

/-! ### Fourier transform of the odd-parity archimedean Gaussian -/

private def realPlaceBasisVec (w : {w : InfinitePlace K // w.IsReal}) : euclidean.mixedSpace K :=
  (euclidean.toMixed K).symm (Pi.single w (1 : ℝ), 0)

private theorem inner_realPlaceBasisVec (x : euclidean.mixedSpace K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    ⟪x, realPlaceBasisVec w⟫ = (euclidean.toMixed K x).1 w := by
  rw [← mixedInner_toMixed, realPlaceBasisVec, ContinuousLinearEquiv.apply_symm_apply,
    mixedInner_def]
  simp [Pi.single_apply]

private def euclideanOddGaussian (S : Finset {w : InfinitePlace K // w.IsReal}) :
    𝓢(euclidean.mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed K)
    (archGaussianOddSchwartz S 1 fun _ ↦ zero_lt_one)

private theorem euclideanOddGaussian_apply (S : Finset {w : InfinitePlace K // w.IsReal})
    (x : euclidean.mixedSpace K) :
    euclideanOddGaussian S x =
      (∏ w ∈ S, ((euclidean.toMixed K x).1 w : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  rw [euclideanOddGaussian, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    archGaussianOddSchwartz_apply, archGaussianOdd_apply, realParityPoly_def, archGaussian_one,
    mixedInner_toMixed, real_inner_self_eq_norm_sq]
  push_cast
  ring_nf

private theorem lineDeriv_euclideanOddGaussian {T : Finset {w : InfinitePlace K // w.IsReal}}
    {w : {w : InfinitePlace K // w.IsReal}} (hw : w ∉ T) (ξ : euclidean.mixedSpace K) :
    ∂_{realPlaceBasisVec w} (euclideanOddGaussian T) ξ =
      (-(2 * (Real.pi : ℂ))) * euclideanOddGaussian (insert w T) ξ := by
  set e := realPlaceBasisVec w
  rw [SchwartzMap.lineDerivOp_apply, lineDeriv]
  have hpoly (t : ℝ) :
      ∏ v ∈ T, ((euclidean.toMixed K (ξ + t • e)).1 v : ℂ) =
        ∏ v ∈ T, ((euclidean.toMixed K ξ).1 v : ℂ) :=
    Finset.prod_congr rfl fun v hv ↦ by
      have hne : v ≠ w := fun h ↦ hw (h ▸ hv)
      simp [map_add, map_smul, e, realPlaceBasisVec, Pi.single_eq_of_ne hne]
  have hnorm (t : ℝ) : ‖ξ + t • e‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ⟪ξ, e⟫ * t + ‖e‖ ^ 2 * t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, _root_.norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hfun : (fun t : ℝ ↦ euclideanOddGaussian T (ξ + t • e)) =
      fun t : ℝ ↦ (∏ v ∈ T, ((euclidean.toMixed K ξ).1 v : ℂ)) *
        Complex.exp ((-(Real.pi : ℂ)) *
          ((‖ξ‖ ^ 2 + 2 * ⟪ξ, e⟫ * t + ‖e‖ ^ 2 * t ^ 2 : ℝ) : ℂ)) :=
    funext fun t ↦ by rw [euclideanOddGaussian_apply, hpoly t, ← Complex.ofReal_pow, hnorm t]
  rw [hfun]
  have hq : HasDerivAt (fun t : ℝ ↦ ‖ξ‖ ^ 2 + 2 * ⟪ξ, e⟫ * t + ‖e‖ ^ 2 * t ^ 2)
      (2 * ⟪ξ, e⟫) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ‖ξ‖ ^ 2 + 2 * ⟪ξ, e⟫ * t) (0 + 2 * ⟪ξ, e⟫ * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (‖ξ‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪ξ, e⟫))
    have h2 : HasDerivAt (fun t : ℝ ↦ ‖e‖ ^ 2 * t ^ 2) (‖e‖ ^ 2 * (2 * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖e‖ ^ 2)
    convert h1.add h2 using 1
    ring
  have hexp := ((hq.ofReal_comp.const_mul (-(Real.pi : ℂ))).cexp).const_mul
    (∏ v ∈ T, ((euclidean.toMixed K ξ).1 v : ℂ))
  rw [hexp.deriv, euclideanOddGaussian_apply, Finset.prod_insert hw]
  simp only [mul_zero, add_zero, zero_pow two_ne_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  have hinner : ⟪ξ, e⟫ = (euclidean.toMixed K ξ).1 w := inner_realPlaceBasisVec ξ w
  rw [hinner]
  ring

private theorem fourier_euclideanOddGaussian (S : Finset {w : InfinitePlace K // w.IsReal}) :
    𝓕 (euclideanOddGaussian S) = (-Complex.I) ^ S.card • euclideanOddGaussian S := by
  induction S using Finset.induction with
  | empty =>
    ext ξ
    rw [Finset.card_empty, pow_zero, one_smul, SchwartzMap.fourier_coe]
    have hfun : (euclideanOddGaussian (∅ : Finset {w : InfinitePlace K // w.IsReal}) :
        euclidean.mixedSpace K → ℂ) = fun x ↦ archGaussian 1 (euclidean.toMixed K x) :=
      funext fun x ↦ by simp [euclideanOddGaussian]
    rw [hfun, ← mixedFourier_toMixed, mixedFourier_archGaussian_one]
  | @insert w T hw ih =>
    set e := realPlaceBasisVec w
    have hsmul : euclideanOddGaussian (insert w T) =
        SchwartzMap.smulLeftCLM ℂ (inner ℝ · e) (euclideanOddGaussian T) := by
      ext x
      have htg : (inner ℝ · e : euclidean.mixedSpace K → ℝ).HasTemperateGrowth :=
        ((innerSL ℝ).flip e).hasTemperateGrowth
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul, inner_realPlaceBasisVec,
        euclideanOddGaussian_apply, euclideanOddGaussian_apply, Finset.prod_insert hw]
      ring
    have hline := SchwartzMap.lineDerivOp_fourier_eq (euclideanOddGaussian T) e
    rw [ih, LineDeriv.lineDerivOp_smul, ← hsmul, FourierTransform.fourier_smul] at hline
    ext ξ
    have hξ := DFunLike.congr_fun hline ξ
    have hld : ∂_{e} (euclideanOddGaussian T) ξ =
        (-(2 * (Real.pi : ℂ))) * euclideanOddGaussian (insert w T) ξ :=
      lineDeriv_euclideanOddGaussian hw ξ
    simp only [smul_apply, smul_eq_mul, hld] at hξ
    have hcoeff : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ hcoeff
    rw [← hξ, Finset.card_insert_of_notMem hw, pow_succ]
    simp only [smul_apply, smul_eq_mul]
    have hI : (-Complex.I) * (-(2 * (Real.pi : ℂ) * Complex.I)) = -(2 * (Real.pi : ℂ)) := by
      linear_combination 2 * (Real.pi : ℂ) * Complex.I_mul_I
    linear_combination -((-Complex.I) ^ T.card * euclideanOddGaussian (insert w T) ξ) * hI

/-- **Fourier transform of the odd-parity Gaussian at parameter `1`**:
`mixedFourier K (archGaussianOdd S 1) ξ = (-I)^|S| * archGaussianOdd S 1 ξ`. -/
@[simp]
theorem mixedFourier_archGaussianOdd_one (S : Finset {w : InfinitePlace K // w.IsReal})
    (ξ : mixedSpace K) :
    mixedFourier K (archGaussianOdd S 1) ξ = (-Complex.I) ^ S.card * archGaussianOdd S 1 ξ := by
  obtain ⟨η, rfl⟩ := (euclidean.toMixed K).surjective ξ
  rw [mixedFourier_toMixed]
  have hfun : (fun x : euclidean.mixedSpace K ↦ archGaussianOdd S 1 (euclidean.toMixed K x)) =
      (euclideanOddGaussian S : euclidean.mixedSpace K → ℂ) :=
    funext fun x ↦ by
      rw [euclideanOddGaussian, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, archGaussianOddSchwartz_apply]
  rw [hfun, ← SchwartzMap.fourier_coe, fourier_euclideanOddGaussian, smul_apply,
    smul_eq_mul, ← hfun]

/-- **Fourier transform of the odd-parity archimedean Gaussian** at positive parameters `y`. -/
theorem mixedFourier_archGaussianOdd (S : Finset {w : InfinitePlace K // w.IsReal})
    (y : realSpace K) (hy : ∀ w, 0 < y w) (ξ : mixedSpace K) :
    mixedFourier K (archGaussianOdd S y) ξ =
      (-Complex.I) ^ S.card * (∏ w ∈ S, (y w.val : ℂ)⁻¹) *
        (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * archGaussianOdd S y⁻¹ ξ := by
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  set c : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ √(y w)
  set c' : mixedSpace K := mixedSpaceOfRealSpace fun w ↦ √(y⁻¹ w)
  have hcc' : c * c' = 1 := by
    ext w <;> simp [c, c', mixedSpaceOfRealSpace_apply, (Real.sqrt_pos.mpr (hy _)).ne']
  have hc : mixedEmbedding.norm c = √(archNorm y) :=
    norm_mixedSpaceOfRealSpace_sqrt fun w ↦ (hy w).le
  have hscale (x : mixedSpace K) :
      archGaussianOdd S y x =
        (∏ w ∈ S, ((√(y w.val) : ℂ)⁻¹)) * archGaussianOdd S 1 (c * x) := by
    rw [archGaussianOdd_apply, archGaussianOdd_apply, realParityPoly_mul,
      realParityPoly_mixedSpaceOfRealSpace, ← archGaussianDilation_apply y hy,
      archGaussian_one_archGaussianDilation y hy]
    have hprod : (∏ w ∈ S, (√(y w.val) : ℂ)⁻¹) * (∏ w ∈ S, (√(y w.val) : ℂ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ ↦
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hy w.val)).ne')
    linear_combination -realParityPoly S x * archGaussian y x * hprod
  have hint (x : mixedSpace K) :
      𝐞 (-mixedInner K x ξ) • archGaussianOdd S y x =
        (∏ w ∈ S, (√(y w.val) : ℂ)⁻¹) *
          (𝐞 (-mixedInner K (c * x) (c' * ξ)) • archGaussianOdd S 1 (c * x)) := by
    rw [hscale x, mixedInner_mixedSpaceOfRealSpace_mul, ← mul_assoc, hcc', one_mul,
      Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [mixedFourier_apply]
  simp_rw [hint]
  rw [integral_const_mul,
    integral_comp_mul_left (fun z ↦ 𝐞 (-mixedInner K z (c' * ξ)) • archGaussianOdd S 1 z) c,
    ← mixedFourier_apply, mixedFourier_archGaussianOdd_one, hc, Complex.real_smul,
    ofReal_inv_sqrt_eq_cpow (archNorm_pos hy)]
  have hc'val : archGaussianOdd S 1 (c' * ξ) =
      (∏ w ∈ S, (√(y w.val) : ℂ)⁻¹) * archGaussianOdd S y⁻¹ ξ := by
    rw [archGaussianOdd_apply, archGaussianOdd_apply, realParityPoly_mul,
      realParityPoly_mixedSpaceOfRealSpace, ← archGaussianDilation_apply y⁻¹ hy',
      archGaussian_one_archGaussianDilation y⁻¹ hy']
    have hprod : ∏ w ∈ S, (√(y⁻¹ w.val) : ℂ) = ∏ w ∈ S, (√(y w.val) : ℂ)⁻¹ :=
      Finset.prod_congr rfl fun w _ ↦ by rw [Pi.inv_apply, Real.sqrt_inv, Complex.ofReal_inv]
    rw [hprod]; ring
  have hsq : (∏ w ∈ S, (√(y w.val) : ℂ)⁻¹) * (∏ w ∈ S, (√(y w.val) : ℂ)⁻¹) =
      ∏ w ∈ S, (y w.val : ℂ)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hy w.val).le]
  rw [hc'val]
  linear_combination (-Complex.I) ^ S.card * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
    archGaussianOdd S y⁻¹ ξ * hsq

/-! ### Shifted and twisted lattice theta series -/

/-- The shifted, additively twisted, odd-parity lattice theta series:
`∑' v : L, exp (2πi ⟨b, v⟩) * archGaussianOdd S y (v + a)`. -/
def shiftedLatticeTheta (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) (a b : mixedSpace K) (y : realSpace K) : ℂ :=
  ∑' v : L, Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) *
    archGaussianOdd S y ((v : mixedSpace K) + a)

theorem shiftedLatticeTheta_def (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) (a b : mixedSpace K) (y : realSpace K) :
    shiftedLatticeTheta S L a b y =
      ∑' v : L, Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) *
        archGaussianOdd S y ((v : mixedSpace K) + a) := (rfl)

@[simp]
theorem shiftedLatticeTheta_empty_zero_zero (L : Submodule ℤ (mixedSpace K)) (y : realSpace K) :
    shiftedLatticeTheta (∅ : Finset {w : InfinitePlace K // w.IsReal}) L 0 0 y =
      latticeTheta L y := by
  rw [shiftedLatticeTheta_def, latticeTheta_def]
  exact tsum_congr fun v ↦ by simp [← mixedInnerBilin_apply]

theorem shiftedLatticeTheta_neg_neg (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) (a b : mixedSpace K) (y : realSpace K) :
    shiftedLatticeTheta S L (-a) (-b) y =
      (-1 : ℂ) ^ S.card * shiftedLatticeTheta S L a b y := by
  rw [shiftedLatticeTheta_def, shiftedLatticeTheta_def, ← tsum_mul_left, ← (Equiv.neg L).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have hinner : mixedInner K (-b) (-(v : mixedSpace K)) = mixedInner K b (v : mixedSpace K) := by
    simp only [← mixedInnerBilin_apply, map_neg, LinearMap.neg_apply, neg_neg]
  have hadd : (-(v : mixedSpace K)) + (-a) = -((v : mixedSpace K) + a) := by abel
  simp only [Equiv.neg_apply, Submodule.coe_neg, hinner, hadd, archGaussianOdd_neg]
  ring

/-- The constant (`v + a = 0`) term of `shiftedLatticeTheta S L a b y`: equal to
`exp (-2πi ⟨a, b⟩)` when `S = ∅` and `a ∈ L`, and `0` otherwise. -/
def shiftedLatticeThetaConst (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) (a b : mixedSpace K) : ℂ :=
  if S = ∅ ∧ a ∈ L then Complex.exp (-2 * Real.pi * Complex.I * mixedInner K a b) else 0

theorem shiftedLatticeThetaConst_of_nonempty {S : Finset {w : InfinitePlace K // w.IsReal}}
    (hS : S.Nonempty) (L : Submodule ℤ (mixedSpace K)) (a b : mixedSpace K) :
    shiftedLatticeThetaConst S L a b = 0 := by
  simp [shiftedLatticeThetaConst, hS.ne_empty]

theorem shiftedLatticeThetaConst_of_not_mem (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) {a : mixedSpace K} (ha : a ∉ L) (b : mixedSpace K) :
    shiftedLatticeThetaConst S L a b = 0 := by
  simp [shiftedLatticeThetaConst, ha]

theorem shiftedLatticeThetaConst_empty_of_mem (L : Submodule ℤ (mixedSpace K))
    {a : mixedSpace K} (ha : a ∈ L) (b : mixedSpace K) :
    shiftedLatticeThetaConst (∅ : Finset {w : InfinitePlace K // w.IsReal}) L a b =
      Complex.exp (-2 * Real.pi * Complex.I * mixedInner K a b) := by
  simp [shiftedLatticeThetaConst, ha]

@[simp]
theorem shiftedLatticeThetaConst_empty_zero (L : Submodule ℤ (mixedSpace K))
    (b : mixedSpace K) :
    shiftedLatticeThetaConst (∅ : Finset {w : InfinitePlace K // w.IsReal}) L 0 b = 1 := by
  rw [shiftedLatticeThetaConst_empty_of_mem L L.zero_mem b]
  simp [← mixedInnerBilin_apply]

/-- Absolute convergence of the odd-parity shifted archimedean Gaussian over a discrete lattice. -/
theorem summable_norm_archGaussianOdd (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a : mixedSpace K) (y : realSpace K) (hy : ∀ w, 0 < y w) :
    Summable fun v : L ↦ ‖archGaussianOdd S y ((v : mixedSpace K) + a)‖ :=
  (ZLattice.summable_norm_poisson_left L (archGaussianOddSchwartz S y hy) a).congr fun v ↦ by
    rw [archGaussianOddSchwartz_apply, add_comm]

/-- Absolute convergence of the summand of `shiftedLatticeTheta` over a discrete lattice. -/
theorem summable_norm_shiftedLatticeTheta (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) (y : realSpace K) (hy : ∀ w, 0 < y w) :
    Summable fun v : L ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) *
        archGaussianOdd S y ((v : mixedSpace K) + a)‖ := by
  refine (summable_norm_archGaussianOdd S L a y hy).congr fun v ↦ ?_
  have hphase :
      ‖Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [norm_mul, hphase, one_mul]

/-- Summability of the defining series of `shiftedLatticeTheta` over a discrete lattice. -/
theorem summable_shiftedLatticeTheta (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) (y : realSpace K) (hy : ∀ w, 0 < y w) :
    Summable fun v : L ↦
      Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) *
        archGaussianOdd S y ((v : mixedSpace K) + a) :=
  (summable_norm_shiftedLatticeTheta S L a b y hy).of_norm

/-- Subtracting the constant term isolates the sum over lattice vectors with `v + a ≠ 0`. -/
theorem shiftedLatticeTheta_sub_const (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) (y : realSpace K) (hy : ∀ w, 0 < y w) :
    shiftedLatticeTheta S L a b y - shiftedLatticeThetaConst S L a b =
      ∑' v : {v : L // (v : mixedSpace K) + a ≠ 0},
        Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) *
          archGaussianOdd S y ((v : mixedSpace K) + a) := by
  by_cases ha : a ∈ L
  · let v₀ : L := ⟨-a, neg_mem ha⟩
    have hsplit := (summable_shiftedLatticeTheta S L a b y hy).sum_add_tsum_subtype_compl {v₀}
    rw [Finset.sum_singleton] at hsplit
    have hconst : Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v₀ : mixedSpace K)) *
        archGaussianOdd S y ((v₀ : mixedSpace K) + a) = shiftedLatticeThetaConst S L a b := by
      rw [show (v₀ : mixedSpace K) + a = 0 from neg_add_cancel a]
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [shiftedLatticeThetaConst_empty_of_mem L ha b, archGaussianOdd_empty,
          archGaussian_zero, mul_one]
        congr 1
        have hinner : mixedInner K b (-a) = -mixedInner K a b := by
          rw [← mixedInnerBilin_apply, map_neg, mixedInnerBilin_apply, mixedInner_comm]
        change 2 * (Real.pi : ℂ) * Complex.I * (mixedInner K b (-a) : ℂ) = _
        rw [hinner, Complex.ofReal_neg]; ring
      · rw [shiftedLatticeThetaConst_of_nonempty hS, archGaussianOdd_zero_of_nonempty hS, mul_zero]
    rw [shiftedLatticeTheta_def, ← hsplit, hconst, add_sub_cancel_left]
    let e : {v : L // v ∉ ({v₀} : Finset L)} ≃ {v : L // (v : mixedSpace K) + a ≠ 0} :=
      Equiv.subtypeEquivRight fun v ↦ by
        simp only [Finset.mem_singleton, ne_eq]
        exact ⟨fun h hv ↦ h (Subtype.ext (eq_neg_of_add_eq_zero_left hv)),
          fun h hv ↦ h (hv ▸ neg_add_cancel a)⟩
    exact e.tsum_eq fun v ↦
      Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) *
        archGaussianOdd S y ((v : mixedSpace K) + a)
  · rw [shiftedLatticeThetaConst_of_not_mem S L ha b, sub_zero, shiftedLatticeTheta_def]
    have hne : ∀ v : L, (v : mixedSpace K) + a ≠ 0 := fun v hv ↦
      ha ((eq_neg_of_add_eq_zero_right hv) ▸ neg_mem v.property)
    let e : L ≃ {v : L // (v : mixedSpace K) + a ≠ 0} :=
      ⟨fun v ↦ ⟨v, hne v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact e.tsum_eq fun v ↦
      Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) *
        archGaussianOdd S y ((v : mixedSpace K) + a)

/-! ### Shifted and twisted Poisson summation -/

private theorem hasTemperateGrowth_exp_mixedInner (b : mixedSpace K) :
    (fun x : mixedSpace K ↦
      Complex.exp (2 * Real.pi * Complex.I * mixedInner K b x)).HasTemperateGrowth := by
  let L : mixedSpace K →L[ℝ] ℝ :=
    ((2 * Real.pi) • ((innerSL ℝ).flip ((euclidean.toMixed K).symm b))).comp
      (euclidean.toMixed K).symm.toContinuousLinearMap
  have hfun : (fun x : mixedSpace K ↦
      Complex.exp (2 * Real.pi * Complex.I * mixedInner K b x)) =
      fun x ↦ Complex.exp ((L x : ℂ) * Complex.I) := by
    ext x
    have hLx : L x = 2 * Real.pi * mixedInner K b x := by
      simp only [L, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearEquiv.coe_coe,
        smul_eq_mul, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
      rw [real_inner_comm, ← mixedInner_toMixed, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [hLx, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; ring
  rw [hfun]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp L.hasTemperateGrowth

private theorem mixedFourier_exp_mul (f : mixedSpace K → ℂ) (b m : mixedSpace K) :
    mixedFourier K (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * mixedInner K b x) * f x) m =
      mixedFourier K f (m - b) := by
  rw [mixedFourier_apply, mixedFourier_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hinner : mixedInner K x (m - b) = mixedInner K x m - mixedInner K b x := by
    rw [← mixedInnerBilin_apply, map_sub, mixedInnerBilin_apply, mixedInnerBilin_apply,
      mixedInner_comm K x b]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
    hinner]
  congr 2; push_cast; ring

/-- **Shifted and twisted Poisson summation for `shiftedLatticeTheta`**:
relates `(S, L, a, b, y)` to `(S, mixedDual K L, -b, a, y⁻¹)` with the exact factor
`covol(L)⁻¹ * (-I)^|S| * (∏_{w ∈ S} y_w⁻¹) * N(y)^(-1/2) * exp (-2πi ⟨a, b⟩)`. -/
theorem shiftedLatticeTheta_inv (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    (a b : mixedSpace K) (y : realSpace K) (hy : ∀ w, 0 < y w) :
    shiftedLatticeTheta S L a b y =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ S.card *
        (∏ w ∈ S, (y w.val : ℂ)⁻¹) * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * mixedInner K a b) *
        shiftedLatticeTheta S (mixedDual K L) (-b) a y⁻¹ := by
  let g : 𝓢(mixedSpace K, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ
      (fun x : mixedSpace K ↦ Complex.exp (2 * Real.pi * Complex.I * mixedInner K b x))
      (archGaussianOddSchwartz S y hy)
  have hg (x : mixedSpace K) :
      g x = Complex.exp (2 * Real.pi * Complex.I * mixedInner K b x) *
        archGaussianOdd S y x := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_mixedInner b),
      smul_eq_mul, archGaussianOddSchwartz_apply]
  have hF (m : mixedSpace K) :
      mixedFourier K g m =
        (-Complex.I) ^ S.card * (∏ w ∈ S, (y w.val : ℂ)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) * archGaussianOdd S y⁻¹ (m + (-b)) := by
    rw [show (g : mixedSpace K → ℂ) = fun x ↦
        Complex.exp (2 * Real.pi * Complex.I * mixedInner K b x) * archGaussianOdd S y x
      from funext hg, mixedFourier_exp_mul, mixedFourier_archGaussianOdd S y hy, sub_eq_add_neg]
  have hpois := tsum_eq_tsum_mixedDual_mixedFourier K L g a
  have hLHS : ∑' v : L, g (a + (v : mixedSpace K)) =
      Complex.exp (2 * Real.pi * Complex.I * mixedInner K a b) *
        shiftedLatticeTheta S L a b y := by
    rw [shiftedLatticeTheta_def, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    rw [hg, add_comm a (v : mixedSpace K)]
    have hadd : mixedInner K b ((v : mixedSpace K) + a) =
        mixedInner K b (v : mixedSpace K) + mixedInner K a b := by
      rw [← mixedInnerBilin_apply, map_add, mixedInnerBilin_apply, mixedInnerBilin_apply,
        mixedInner_comm K b a]
    rw [hadd, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  have hRHS : ∑' m : mixedDual K L,
      mixedFourier K g m * Complex.exp (2 * Real.pi * Complex.I * mixedInner K a m) =
        (-Complex.I) ^ S.card * (∏ w ∈ S, (y w.val : ℂ)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
          shiftedLatticeTheta S (mixedDual K L) (-b) a y⁻¹ := by
    rw [shiftedLatticeTheta_def, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [hF]; ring
  rw [hLHS, hRHS] at hpois
  have hphase : Complex.exp (-2 * Real.pi * Complex.I * mixedInner K a b) *
      Complex.exp (2 * Real.pi * Complex.I * mixedInner K a b) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  calc shiftedLatticeTheta S L a b y
      = Complex.exp (-2 * Real.pi * Complex.I * mixedInner K a b) *
          (Complex.exp (2 * Real.pi * Complex.I * mixedInner K a b) *
            shiftedLatticeTheta S L a b y) := by rw [← mul_assoc, hphase, one_mul]
    _ = _ := by rw [hpois]; ring

/-- Reflected form of shifted Poisson summation, relating `(S, L, a, b, y)` to
`(S, mixedDual K L, b, -a, y⁻¹)` with the factor `I^|S|`. -/
theorem shiftedLatticeTheta_inv_dual (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    (a b : mixedSpace K) (y : realSpace K) (hy : ∀ w, 0 < y w) :
    shiftedLatticeTheta S L a b y =
      (ZLattice.covolume L : ℂ)⁻¹ * Complex.I ^ S.card *
        (∏ w ∈ S, (y w.val : ℂ)⁻¹) * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * mixedInner K a b) *
        shiftedLatticeTheta S (mixedDual K L) b (-a) y⁻¹ := by
  have hneg := shiftedLatticeTheta_neg_neg S (mixedDual K L) (-b) a y⁻¹
  rw [neg_neg] at hneg
  have hneg' : shiftedLatticeTheta S (mixedDual K L) (-b) a y⁻¹ =
      (-1 : ℂ) ^ S.card * shiftedLatticeTheta S (mixedDual K L) b (-a) y⁻¹ := by
    rw [hneg, ← mul_assoc, ← mul_pow]; norm_num
  have hI : (-Complex.I) ^ S.card * (-1 : ℂ) ^ S.card = Complex.I ^ S.card := by
    rw [← mul_pow]; simp
  rw [shiftedLatticeTheta_inv S L a b y hy, hneg']
  linear_combination (ZLattice.covolume L : ℂ)⁻¹ * (∏ w ∈ S, (y w.val : ℂ)⁻¹) *
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
    Complex.exp (-2 * Real.pi * Complex.I * mixedInner K a b) *
    shiftedLatticeTheta S (mixedDual K L) b (-a) y⁻¹ * hI

/-- Parity-weighted shifted Poisson summation: multiplying by `realParityWeight S y` absorbs the
factor `∏_{w ∈ S} y_w⁻¹` into `realParityWeight S y⁻¹`, leaving only `N(y)^(-1/2)`. -/
theorem realParityWeight_mul_shiftedLatticeTheta_inv
    (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    (a b : mixedSpace K) (y : realSpace K) (hy : ∀ w, 0 < y w) :
    (realParityWeight S y : ℂ) * shiftedLatticeTheta S L a b y =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ S.card *
        (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * mixedInner K a b) *
        ((realParityWeight S y⁻¹ : ℂ) *
          shiftedLatticeTheta S (mixedDual K L) (-b) a y⁻¹) := by
  rw [shiftedLatticeTheta_inv S L a b y hy, ← realParityWeight_mul_prod_inv S hy]
  ring

/-! ### Unit-scaling equivariance and compatibility with `traceToEuclidean` -/

/-- **Unit-scaling equivariance of `shiftedLatticeTheta`**: if `u : (𝓞 K)ˣ` preserves `L`,
fixes `a` modulo `L`, and preserves the additive character `v ↦ exp (2πi ⟨b, v⟩)` on `L`, then
scaling the archimedean parameter by `unitScale u` pulls out the product of real embeddings of `u`
at `S` and the phase `exp (-2πi ⟨b, u • a - a⟩)`. -/
theorem shiftedLatticeTheta_unitScale (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) (a b : mixedSpace K) (u : (𝓞 K)ˣ)
    (hL : ∀ v : mixedSpace K, u • v ∈ L ↔ v ∈ L)
    (ha : u • a - a ∈ L)
    (hb : ∀ v ∈ L, ∃ n : ℤ, mixedInner K b (u • v - v) = n)
    (y : realSpace K) :
    shiftedLatticeTheta S L a b (unitScale u y) =
      (∏ w ∈ S, (embedding_of_isReal w.property (u : K) : ℂ))⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * mixedInner K b (u • a - a)) *
        shiftedLatticeTheta S L a b y := by
  have huK : (u : K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (Units.ne_zero u)
  have hu_ne : (∏ w ∈ S, (embedding_of_isReal w.property (u : K) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ Complex.ofReal_ne_zero.mpr
      ((map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr huK)
  let d : L := ⟨u • a - a, ha⟩
  have hL_inv : ∀ v : mixedSpace K, v ∈ L → u⁻¹ • v ∈ L := fun v hv ↦ by
    rw [← hL, smul_inv_smul]; exact hv
  let e : L ≃ L :=
    { toFun := fun v ↦ ⟨u • (v : mixedSpace K) + (d : mixedSpace K),
        L.add_mem ((hL v).mpr v.property) d.property⟩
      invFun := fun v ↦ ⟨u⁻¹ • ((v : mixedSpace K) - (d : mixedSpace K)),
        hL_inv _ (L.sub_mem v.property d.property)⟩
      left_inv := fun v ↦ Subtype.ext (by
        change u⁻¹ • (u • (v : mixedSpace K) + (d : mixedSpace K) - (d : mixedSpace K)) = _
        rw [add_sub_cancel_right, inv_smul_smul])
      right_inv := fun v ↦ Subtype.ext (by
        change u • (u⁻¹ • ((v : mixedSpace K) - (d : mixedSpace K))) + (d : mixedSpace K) = _
        rw [smul_inv_smul, sub_add_cancel]) }
  rw [shiftedLatticeTheta_def, shiftedLatticeTheta_def]
  conv_rhs => rw [← e.tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  have hshift : (e v : mixedSpace K) + a = u • ((v : mixedSpace K) + a) := by
    change u • (v : mixedSpace K) + (u • a - a) + a = u • ((v : mixedSpace K) + a)
    rw [add_assoc, sub_add_cancel, unitSMul_smul, unitSMul_smul, unitSMul_smul, mul_add]
  have hgauss : archGaussianOdd S (unitScale u y) ((v : mixedSpace K) + a) =
      (∏ w ∈ S, (embedding_of_isReal w.property (u : K) : ℂ))⁻¹ *
        archGaussianOdd S y ((e v : mixedSpace K) + a) := by
    rw [hshift, archGaussianOdd_unit_smul, inv_mul_cancel_left₀ hu_ne]
  have hchar : Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) =
      Complex.exp (-2 * Real.pi * Complex.I * mixedInner K b (u • a - a)) *
        Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (e v : mixedSpace K)) := by
    obtain ⟨n, hn⟩ := hb (v : mixedSpace K) v.property
    have hinner1 : mixedInner K b (u • (v : mixedSpace K)) =
        mixedInner K b (v : mixedSpace K) + (n : ℝ) := by
      have hsub : mixedInner K b (u • (v : mixedSpace K)) - mixedInner K b (v : mixedSpace K) =
          (n : ℝ) := by
        rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, ← map_sub, mixedInnerBilin_apply]
        exact hn
      linarith
    have hinner2 : mixedInner K b (e v : mixedSpace K) =
        mixedInner K b (u • (v : mixedSpace K)) + mixedInner K b (u • a - a) := by
      change mixedInner K b (u • (v : mixedSpace K) + (u • a - a)) = _
      rw [← mixedInnerBilin_apply, map_add, mixedInnerBilin_apply, mixedInnerBilin_apply]
    rw [← Complex.exp_add, hinner2, hinner1]
    have hexp_eq :
        -2 * (Real.pi : ℂ) * Complex.I * (mixedInner K b (u • a - a) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((mixedInner K b (v : mixedSpace K) + (n : ℝ) + mixedInner K b (u • a - a) : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (mixedInner K b (v : mixedSpace K) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by
      push_cast; ring
    rw [hexp_eq, Complex.exp_add, exp_two_pi_I_intCast, mul_one]
  rw [hgauss, hchar]; ring

/-- **Parity-weighted unit-scaling equivariance**: under `unitScale u`, the parity-weighted
shifted theta series transforms by `∏ w ∈ S, Real.sign (w(u))` and the dual phase. -/
theorem realParityWeight_mul_shiftedLatticeTheta_unitScale
    (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) (a b : mixedSpace K) (u : (𝓞 K)ˣ)
    (hL : ∀ v : mixedSpace K, u • v ∈ L ↔ v ∈ L)
    (ha : u • a - a ∈ L)
    (hb : ∀ v ∈ L, ∃ n : ℤ, mixedInner K b (u • v - v) = n)
    (y : realSpace K) :
    (realParityWeight S (unitScale u y) : ℂ) * shiftedLatticeTheta S L a b (unitScale u y) =
      (∏ w ∈ S, (Real.sign (embedding_of_isReal w.property (u : K)) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * mixedInner K b (u • a - a)) *
        ((realParityWeight S y : ℂ) * shiftedLatticeTheta S L a b y) := by
  have huK : (u : K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (Units.ne_zero u)
  rw [realParityWeight_unitScale, Complex.ofReal_mul, Complex.ofReal_prod,
    shiftedLatticeTheta_unitScale S L a b u hL ha hb y]
  have hsign : (∏ w ∈ S, (w.val (u : K) : ℂ)) *
      (∏ w ∈ S, (embedding_of_isReal w.property (u : K) : ℂ))⁻¹ =
        ∏ w ∈ S, (Real.sign (embedding_of_isReal w.property (u : K)) : ℂ) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hr : embedding_of_isReal w.property (u : K) ≠ 0 :=
      (map_ne_zero_iff _ (embedding_of_isReal w.property).injective).mpr huK
    rw [← norm_embedding_of_isReal w.property (u : K), Real.norm_eq_abs, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, abs_mul_inv_eq_sign hr]
  linear_combination Complex.exp (-2 * Real.pi * Complex.I * mixedInner K b (u • a - a)) *
    ((realParityWeight S y : ℂ) * shiftedLatticeTheta S L a b y) * hsign

private theorem mixedInner_traceToEuclidean_right (x y : mixedSpace K) :
    mixedInner K x (traceToEuclidean K y) = mixedInner K (traceToEuclidean K x) y := by
  simp only [mixedInner_def, traceToEuclidean_apply_isReal, traceToEuclidean_apply_isComplex]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, map_ofNat, Complex.conj_conj, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Moving a lattice and shift by `traceToEuclidean K` multiplies the archimedean parameter by
`(mult w ^ 2)_w` and moves `traceToEuclidean K` onto the dual twist `b`. -/
theorem shiftedLatticeTheta_map_traceToEuclidean
    (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) (a b : mixedSpace K) (y : realSpace K) :
    shiftedLatticeTheta S (L.map ((traceToEuclidean K).toLinearMap.restrictScalars ℤ))
        (traceToEuclidean K a) b y =
      shiftedLatticeTheta S L a (traceToEuclidean K b) ((fun w ↦ (mult w : ℝ) ^ 2) * y) := by
  let e := Submodule.equivMapOfInjective ((traceToEuclidean K).toLinearMap.restrictScalars ℤ)
    (traceToEuclidean K).injective L
  rw [shiftedLatticeTheta_def, shiftedLatticeTheta_def, ← e.toEquiv.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have he : (e v : mixedSpace K) = traceToEuclidean K (v : mixedSpace K) :=
    Submodule.coe_equivMapOfInjective_apply _ _ _ v
  rw [LinearEquiv.coe_toEquiv, he, ← map_add, mixedInner_traceToEuclidean_right]
  congr 1
  rw [archGaussianOdd_apply, archGaussianOdd_apply, realParityPoly_traceToEuclidean]
  congr 1
  simp only [archGaussian_apply, normAtPlace_traceToEuclidean, Pi.mul_apply]
  congr 4 with w; ring

/-! ### Continuity on positive parameters -/

/-- The shifted, twisted, odd-parity lattice theta series is continuous at every positive
archimedean parameter. -/
theorem continuousAt_shiftedLatticeTheta (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) {y₀ : realSpace K} (hy₀ : ∀ w, 0 < y₀ w) :
    ContinuousAt (shiftedLatticeTheta S L a b) y₀ := by
  obtain ⟨w₀, -, hw₀⟩ := Finset.exists_min_image Finset.univ y₀ Finset.univ_nonempty
  set δ := y₀ w₀ / 2
  have hδ : 0 < δ := half_pos (hy₀ w₀)
  have hU : IsOpen {y : realSpace K | ∀ w, δ < y w} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w ↦ isOpen_lt continuous_const (continuous_apply w)
  have hy₀U : y₀ ∈ {y : realSpace K | ∀ w, δ < y w} := fun w ↦
    (half_lt_self (hy₀ w₀)).trans_le (hw₀ w (Finset.mem_univ w))
  have hcont : ContinuousOn (shiftedLatticeTheta S L a b) {y : realSpace K | ∀ w, δ < y w} := by
    refine continuousOn_tsum
      (fun v ↦ (continuous_const.mul (continuous_archGaussianOdd S _)).continuousOn)
      (summable_norm_archGaussianOdd S L a (fun _ ↦ δ) fun _ ↦ hδ) fun v y hy ↦ ?_
    have hphase :
        ‖Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, hphase, one_mul]
    exact norm_archGaussianOdd_le S (fun w ↦ (hy w).le) ((v : mixedSpace K) + a)
  exact hcont.continuousAt (hU.mem_nhds hy₀U)

/-- The parity-weighted shifted theta series is continuous at every positive parameter. -/
theorem continuousAt_realParityWeight_mul_shiftedLatticeTheta
    (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) {y₀ : realSpace K} (hy₀ : ∀ w, 0 < y₀ w) :
    ContinuousAt (fun y ↦ (realParityWeight S y : ℂ) * shiftedLatticeTheta S L a b y) y₀ :=
  (Complex.continuous_ofReal.comp (continuous_realParityWeight S)).continuousAt.mul
    (continuousAt_shiftedLatticeTheta S L a b hy₀)

/-! ### Uniform stretched-exponential decay -/

private theorem exists_pos_le_mixedInner_add (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a : mixedSpace K) :
    ∃ δ > 0, ∀ v : L, (v : mixedSpace K) + a ≠ 0 →
      δ ≤ mixedInner K ((v : mixedSpace K) + a) ((v : mixedSpace K) + a) := by
  have hL : Tendsto ((↑) : L → mixedSpace K) cofinite (cocompact (mixedSpace K)) :=
    L.toAddSubgroup.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr ‹_›)
  have ht : Tendsto (fun v : L ↦ (v : mixedSpace K) + a) cofinite (cocompact (mixedSpace K)) :=
    (Homeomorph.addRight a).isClosedEmbedding.tendsto_cocompact.comp hL
  have hmem : (Metric.closedBall (0 : mixedSpace K) 1)ᶜ ∈ cocompact (mixedSpace K) :=
    Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, Subset.rfl⟩
  have hfin : ((fun v : L ↦ (v : mixedSpace K) + a) ⁻¹'
      Metric.closedBall (0 : mixedSpace K) 1).Finite := by
    simpa [mem_cofinite, Set.preimage_compl] using ht hmem
  let F : Finset L := hfin.toFinset.filter fun v ↦ (v : mixedSpace K) + a ≠ 0
  have hbig (v : L) (hnot : (v : mixedSpace K) + a ∉ Metric.closedBall (0 : mixedSpace K) 1) :
      1 ≤ mixedInner K ((v : mixedSpace K) + a) ((v : mixedSpace K) + a) := by
    have hgt : 1 < ‖(v : mixedSpace K) + a‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
    exact (show (1 : ℝ) ≤ ‖(v : mixedSpace K) + a‖ ^ 2 by nlinarith).trans
      (norm_sq_le_mixedInner_self K _)
  by_cases hF : F.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ :=
      Finset.exists_min_image F (fun v ↦ mixedInner K ((v : mixedSpace K) + a)
        ((v : mixedSpace K) + a)) hF
    refine ⟨min 1 (mixedInner K ((v₀ : mixedSpace K) + a) ((v₀ : mixedSpace K) + a)),
      lt_min zero_lt_one (mixedInner_self_pos K (Finset.mem_filter.mp hv₀).2), fun v hv ↦ ?_⟩
    by_cases hball : (v : mixedSpace K) + a ∈ Metric.closedBall (0 : mixedSpace K) 1
    · exact (min_le_right _ _).trans
        (hmin v (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hball, hv⟩))
    · exact (min_le_left _ _).trans (hbig v hball)
  · refine ⟨1, zero_lt_one, fun v hv ↦ hbig v fun hball ↦
      hF ⟨v, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hball, hv⟩⟩⟩

private theorem norm_archGaussianOdd_le_exp_mul (S : Finset {w : InfinitePlace K // w.IsReal})
    {x : mixedSpace K} {δ t₀ t : ℝ} (hδ : δ ≤ mixedInner K x x) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    {y : realSpace K} (hy : ∀ w, t ≤ y w) :
    ‖archGaussianOdd S y x‖ ≤ Real.exp (-(Real.pi * δ / 2) * t) *
      ‖archGaussianOdd S (fun _ ↦ t₀ / 2) x‖ := by
  have hQ : 0 ≤ mixedInner K x x := mixedInner_self_nonneg K x
  have hsum : t * mixedInner K x x ≤ ∑ w, y w * normAtPlace w x ^ 2 := by
    rw [mixedInner_self_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hy w) (sq_nonneg _)
  have hsplit : δ / 2 * t + t₀ / 2 * mixedInner K x x ≤ t * mixedInner K x x := by
    nlinarith
  have hg : ‖archGaussian y x‖ ≤ Real.exp (-(Real.pi * δ / 2) * t) *
      ‖archGaussian (fun _ ↦ t₀ / 2) x‖ := by
    simp only [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum, ← mixedInner_self_eq_sum]
    nlinarith [Real.pi_pos]
  simp only [archGaussianOdd_apply, norm_mul]
  calc ‖realParityPoly S x‖ * ‖archGaussian y x‖
      ≤ ‖realParityPoly S x‖ *
          (Real.exp (-(Real.pi * δ / 2) * t) * ‖archGaussian (fun _ ↦ t₀ / 2) x‖) :=
        mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ = Real.exp (-(Real.pi * δ / 2) * t) *
          (‖realParityPoly S x‖ * ‖archGaussian (fun _ ↦ t₀ / 2) x‖) := by ring

/-- Exponential decay of `shiftedLatticeTheta S L a b y - shiftedLatticeThetaConst S L a b`
whenever every archimedean parameter is at least `t ≥ t₀ > 0`. -/
theorem exists_norm_shiftedLatticeTheta_sub_le (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ c > 0, ∃ C ≥ 0, ∀ t : ℝ, t₀ ≤ t → ∀ y : realSpace K, (∀ w, t ≤ y w) →
      ‖shiftedLatticeTheta S L a b y - shiftedLatticeThetaConst S L a b‖ ≤
        C * Real.exp (-c * t) := by
  obtain ⟨δ, hδ, hL⟩ := exists_pos_le_mixedInner_add L a
  let maj : {v : L // (v : mixedSpace K) + a ≠ 0} → ℝ := fun v ↦
    ‖archGaussianOdd S (fun _ ↦ t₀ / 2) ((v.val : mixedSpace K) + a)‖
  have hmaj : Summable maj :=
    (summable_norm_archGaussianOdd S L a (fun _ ↦ t₀ / 2) (fun _ ↦ half_pos ht₀)).subtype _
  refine ⟨Real.pi * δ / 2, by positivity, ∑' v, maj v, tsum_nonneg (fun _ ↦ norm_nonneg _),
    fun t ht y hy ↦ ?_⟩
  rw [shiftedLatticeTheta_sub_const S L a b y (fun w ↦ ht₀.trans_le (ht.trans (hy w)))]
  calc ‖∑' v : {v : L // (v : mixedSpace K) + a ≠ 0},
          Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K)) *
            archGaussianOdd S y ((v : mixedSpace K) + a)‖
      ≤ ∑' v, Real.exp (-(Real.pi * δ / 2) * t) * maj v := by
        refine tsum_of_norm_bounded (hmaj.mul_left _).hasSum fun v ↦ ?_
        have hphase :
            ‖Complex.exp (2 * Real.pi * Complex.I * mixedInner K b (v : mixedSpace K))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [norm_mul, hphase, one_mul]
        exact norm_archGaussianOdd_le_exp_mul S (hL v.val v.property) ht₀ ht hy
    _ = (∑' v, maj v) * Real.exp (-(Real.pi * δ / 2) * t) := by rw [tsum_mul_left, mul_comm]

/-- **Uniform stretched-exponential decay** of `shiftedLatticeTheta - shiftedLatticeThetaConst`
along `surfaceScale x u` for `x` in any bounded `D ⊆ normOneSurface K` and all `u ≥ u₀ > 0`. -/
theorem exists_norm_shiftedLatticeTheta_surfaceScale_sub_le
    (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) {D : Set (realSpace K)}
    (hD : Bornology.IsBounded D) (hDS : D ⊆ normOneSurface K)
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∃ c > 0, ∃ C ≥ 0, ∀ u : ℝ, u₀ ≤ u → ∀ x ∈ D,
      ‖shiftedLatticeTheta S L a b (surfaceScale x u) - shiftedLatticeThetaConst S L a b‖ ≤
        C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨m, hm, hmx⟩ := exists_pos_le_of_isBounded_normOneSurface hD hDS
  have hn : 0 < (Module.finrank ℚ K : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
  set t₀ : ℝ := m * u₀ ^ (Module.finrank ℚ K : ℝ)⁻¹
  have ht₀ : 0 < t₀ := mul_pos hm (Real.rpow_pos_of_pos hu₀ _)
  obtain ⟨c, hc, C, hC, htheta⟩ := exists_norm_shiftedLatticeTheta_sub_le S L a b ht₀
  refine ⟨c * m, mul_pos hc hm, C, hC, fun u hu x hx ↦ ?_⟩
  have hle : t₀ ≤ m * u ^ (Module.finrank ℚ K : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu₀.le hu hn.le) hm.le
  have h := htheta (m * u ^ (Module.finrank ℚ K : ℝ)⁻¹) hle (surfaceScale x u) fun w ↦ by
    rw [surfaceScale_apply]
    simpa only [one_div] using
      mul_le_mul_of_nonneg_right (hmx x hx w)
        (Real.rpow_nonneg (hu₀.le.trans hu) (Module.finrank ℚ K : ℝ)⁻¹)
  simpa only [neg_mul, mul_assoc] using h

/-- Rapid decay `O(u^r)` for every real `r` of `shiftedLatticeTheta - shiftedLatticeThetaConst`
along any trajectory in a bounded subset of `normOneSurface K`. -/
theorem isBigO_shiftedLatticeTheta_surfaceScale_sub_rpow
    (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) {D : Set (realSpace K)}
    (hD : Bornology.IsBounded D) (hDS : D ⊆ normOneSurface K)
    {x : ℝ → realSpace K} (hx : ∀ᶠ u in atTop, x u ∈ D) (r : ℝ) :
    (fun u ↦ shiftedLatticeTheta S L a b (surfaceScale (x u) u) -
        shiftedLatticeThetaConst S L a b) =O[atTop] (fun u ↦ u ^ r) := by
  obtain ⟨c, hc, C, _, h⟩ :=
    exists_norm_shiftedLatticeTheta_surfaceScale_sub_le S L a b hD hDS zero_lt_one
  apply TauCeti.isBigO_rpow_of_isBigO_exp_neg hc
    (inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))))
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ), hx] with u hu hxu
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h u hu (x u) hxu

/-- Rapid decay `O(u^r)` for every real `r` of the parity-weighted shifted theta series minus its
constant term along any trajectory in a bounded subset of `normOneSurface K`. -/
theorem isBigO_realParityWeight_mul_shiftedLatticeTheta_surfaceScale_sub_rpow
    (S : Finset {w : InfinitePlace K // w.IsReal})
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (a b : mixedSpace K) {D : Set (realSpace K)}
    (hD : Bornology.IsBounded D) (hDS : D ⊆ normOneSurface K)
    {x : ℝ → realSpace K} (hx : ∀ᶠ u in atTop, x u ∈ D) (r : ℝ) :
    (fun u ↦ (realParityWeight S (surfaceScale (x u) u) : ℂ) *
        (shiftedLatticeTheta S L a b (surfaceScale (x u) u) -
          shiftedLatticeThetaConst S L a b)) =O[atTop] (fun u ↦ u ^ r) := by
  obtain ⟨B, _, hB⟩ := exists_forall_mem_Icc_of_isBounded hD
  set α : ℝ := (S.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ))
  obtain ⟨C, hC⟩ :=
    (isBigO_shiftedLatticeTheta_surfaceScale_sub_rpow S L a b hD hDS hx (r - α)).bound
  refine Asymptotics.IsBigO.of_bound ((√B) ^ S.card * C) ?_
  filter_upwards [hC, hx, eventually_gt_atTop (0 : ℝ)] with u hCu hxu hu
  have hWx : realParityWeight S (x u) ≤ (√B) ^ S.card := by
    rw [realParityWeight_def, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
      fun w _ ↦ Real.sqrt_le_sqrt (hB (x u) hxu (hDS hxu) w.val).2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (realParityWeight_nonneg _ _),
    realParityWeight_surfaceScale S (x u) hu.le]
  have hrpow : u ^ α * ‖u ^ (r - α)‖ = ‖u ^ r‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _),
      abs_of_pos (Real.rpow_pos_of_pos hu _), ← Real.rpow_add hu, add_sub_cancel]
  calc realParityWeight S (x u) * u ^ α *
        ‖shiftedLatticeTheta S L a b (surfaceScale (x u) u) - shiftedLatticeThetaConst S L a b‖
      ≤ (√B) ^ S.card * u ^ α * (C * ‖u ^ (r - α)‖) := by gcongr
    _ = (√B) ^ S.card * C * ‖u ^ r‖ := by rw [← hrpow]; ring

/-! ### Mellin–Gamma integral of the odd-parity archimedean Gaussian -/

private theorem re_placeExponent_pos {m k : ℕ} (hm : m ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    0 < (((m : ℂ) * s + (k : ℂ)) / 2).re := by
  have hre : (((m : ℂ) * s + (k : ℂ)) / 2).re = ((m : ℝ) * s.re + (k : ℝ)) / 2 := by simp
  rw [hre]
  linarith [mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) hs, Nat.cast_nonneg (α := ℝ) k]

private theorem integrable_cpow_shift_mul_exp_neg_multHaar {a : ℝ} (ha : 0 < a) {m k : ℕ}
    (hm : m ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable
      (fun t : ℝ ↦ (t : ℂ) ^ (((m : ℂ) * s + (k : ℂ)) / 2) *
        (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ)) multHaar := by
  simpa only [smul_eq_mul] using integrable_multHaar_cpow_smul_iff.mpr
    (mellinConvergent_exp_neg_mul (by positivity) (re_placeExponent_pos hm hs))

private theorem integral_cpow_shift_mul_exp_neg_multHaar {a : ℝ} (ha : 0 < a) {m k : ℕ}
    (hm : m ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ t, (t : ℂ) ^ (((m : ℂ) * s + (k : ℂ)) / 2) *
        (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ) ∂multHaar =
      Gammaℝ ((m : ℂ) * s + (k : ℂ)) * (a : ℂ) ^ (-((m : ℂ) * s + (k : ℂ))) := by
  have hc : 0 < Real.pi * a ^ 2 := by positivity
  have hpow : ((Real.pi * a ^ 2 : ℝ) : ℂ) ^ (-(((m : ℂ) * s + (k : ℂ)) / 2)) =
      (Real.pi : ℂ) ^ (-((m : ℂ) * s + (k : ℂ)) / 2) *
        (a : ℂ) ^ (-((m : ℂ) * s + (k : ℂ))) := by
    rw [ofReal_mul, ofReal_mul_cpow Real.pi_pos.le, ofReal_pow, ofReal_pow_cpow ha.le]
    congr 2 <;> ring
  have h := integral_multHaar_cpow_smul
    (fun t : ℝ ↦ (Real.exp (-(Real.pi * a ^ 2 * t)) : ℂ)) (((m : ℂ) * s + (k : ℂ)) / 2)
  simp only [smul_eq_mul, mellin, ofReal_exp, ofReal_neg, ofReal_mul (Real.pi * a ^ 2)] at h ⊢
  rw [h, integral_cpow_mul_exp_neg_mul_Ioi (re_placeExponent_pos hm hs) hc, one_div,
    inv_cpow_ofReal_nonneg hc.le, ← cpow_neg, hpow, Gammaℝ_def]
  ring

private def parityShift (S : Finset {w : InfinitePlace K // w.IsReal}) (w : InfinitePlace K) : ℕ :=
  if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then 1 else 0 else 0

private def parityCoord (S : Finset {w : InfinitePlace K // w.IsReal})
    (x : mixedSpace K) (w : InfinitePlace K) : ℂ :=
  if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then (x.1 ⟨w, hw⟩ : ℂ) else 1 else 1

private theorem prod_parityCoord (S : Finset {w : InfinitePlace K // w.IsReal})
    (x : mixedSpace K) :
    ∏ w : InfinitePlace K, parityCoord S x w = realParityPoly S x := by
  rw [prod_eq_prod_mul_prod, realParityPoly_def]
  have hC : ∏ w : {w : InfinitePlace K // w.IsComplex}, parityCoord S x w.val = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      simp [parityCoord, not_isReal_iff_isComplex.mpr w.property]
  rw [hC, mul_one]
  have hR : ∏ w : {w : InfinitePlace K // w.IsReal}, parityCoord S x w.val =
      ∏ w : {w : InfinitePlace K // w.IsReal}, if w ∈ S then (x.1 w : ℂ) else 1 :=
    Finset.prod_congr rfl fun w _ ↦ by simp [parityCoord, w.property]
  rw [hR, Finset.prod_ite_mem, Finset.univ_inter]

private theorem ofReal_prod_pow_mult_cpow' {b : InfinitePlace K → ℝ} (hb : ∀ w, 0 ≤ b w)
    (z : ℂ) : ((∏ w, b w ^ mult w : ℝ) : ℂ) ^ z = ∏ w, (b w : ℂ) ^ ((mult w : ℂ) * z) := by
  rw [ofReal_prod_cpow _ fun w _ ↦ pow_nonneg (hb w) _]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [ofReal_pow, ofReal_pow_cpow (hb w)]

private theorem realParityWeight_mul_archGaussianOdd_mul_archNorm_cpow_eq_prod
    (S : Finset {w : InfinitePlace K // w.IsReal}) {y : realSpace K} (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) (s : ℂ) :
    (realParityWeight S y : ℂ) * archGaussianOdd S y x * (archNorm y : ℂ) ^ (s / 2) =
      ∏ w : InfinitePlace K,
        parityCoord S x w *
          ((y w : ℂ) ^ (((mult w : ℂ) * s + (parityShift S w : ℂ)) / 2) *
            (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ)) := by
  have hW : (realParityWeight S y : ℂ) =
      ∏ w : InfinitePlace K, (y w : ℂ) ^ ((parityShift S w : ℂ) / 2) := by
    rw [prod_eq_prod_mul_prod, realParityWeight_def, Complex.ofReal_prod]
    have hC : ∏ w : {w : InfinitePlace K // w.IsComplex},
        (y w.val : ℂ) ^ ((parityShift S w.val : ℂ) / 2) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by
        simp [parityShift, not_isReal_iff_isComplex.mpr w.property]
    rw [hC, mul_one]
    have hR : ∏ w : {w : InfinitePlace K // w.IsReal},
        (y w.val : ℂ) ^ ((parityShift S w.val : ℂ) / 2) =
        ∏ w : {w : InfinitePlace K // w.IsReal}, if w ∈ S then (√(y w.val) : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      simp only [parityShift, w.property, dite_eq_left]
      split_ifs
      · rw [Nat.cast_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (hy w.val).le]; norm_num
      · simp
    rw [hR, Finset.prod_ite_mem, Finset.univ_inter]
  rw [archGaussianOdd_apply, ← prod_parityCoord S x, archGaussian_apply, archNorm_apply,
    ofReal_prod_pow_mult_cpow' (fun w ↦ (hy w).le), hW, Finset.mul_sum, Real.exp_sum,
    Complex.ofReal_prod]
  simp only [Finset.prod_mul_distrib]
  have hpow : (∏ w : InfinitePlace K, (y w : ℂ) ^ ((parityShift S w : ℂ) / 2)) *
      (∏ w : InfinitePlace K, (y w : ℂ) ^ ((mult w : ℂ) * (s / 2))) =
      ∏ w : InfinitePlace K, (y w : ℂ) ^ (((mult w : ℂ) * s + (parityShift S w : ℂ)) / 2) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hy w).ne')]; congr 1; ring
  have hexp : ∏ w : InfinitePlace K,
      (Real.exp (-Real.pi * (y w * normAtPlace w x ^ 2)) : ℂ) =
      ∏ w : InfinitePlace K, (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ) :=
    Finset.prod_congr rfl fun w _ ↦ by congr 2; ring
  rw [hexp, ← hpow]; ring

/-- Integrability of the parity-weighted odd archimedean Gaussian against `N(y)^(s/2)` for the
multiplicative Haar measure `archHaar K`, whenever `mixedEmbedding.norm x ≠ 0` and `0 < s.re`. -/
theorem integrable_archGaussianOdd_mul_archNorm_cpow
    (S : Finset {w : InfinitePlace K // w.IsReal}) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable
      (fun y ↦ (realParityWeight S y : ℂ) * archGaussianOdd S y x * (archNorm y : ℂ) ^ (s / 2))
      (archHaar K) := by
  have ha : ∀ w, 0 < normAtPlace w x := fun w ↦
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  have hint := Integrable.fintype_prod (μ := fun _ : InfinitePlace K ↦ multHaar)
    fun w ↦ (integrable_cpow_shift_mul_exp_neg_multHaar (ha w)
      (k := parityShift S w) (mult_ne_zero (w := w)) hs).const_mul (parityCoord S x w)
  rw [← archHaar_def] at hint
  refine hint.congr ?_
  filter_upwards [ae_archHaar_pos] with y hy
  exact (realParityWeight_mul_archGaussianOdd_mul_archNorm_cpow_eq_prod S hy x s).symm

/-- **Mellin–Gamma integral of the odd-parity archimedean Gaussian**:
for `mixedEmbedding.norm x ≠ 0` and `0 < s.re`,
`∫ (realParityWeight S y) * archGaussianOdd S y x * N(y)^(s/2) dy/y`
`= (∏_{w ∈ S} sign(x_w)) * Γ_ℝ(s)^(r₁ - |S|) * Γ_ℝ(s + 1)^|S| * Γ_ℝ(2s)^r₂ * |N(x)|^(-s)`. -/
theorem integral_archGaussianOdd_mul_archNorm_cpow
    (S : Finset {w : InfinitePlace K // w.IsReal}) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ y, (realParityWeight S y : ℂ) * archGaussianOdd S y x * (archNorm y : ℂ) ^ (s / 2)
        ∂archHaar K =
      (∏ w ∈ S, (Real.sign (x.1 w) : ℂ)) *
        Gammaℝ s ^ (nrRealPlaces K - S.card) *
        Gammaℝ (s + 1) ^ S.card *
        Gammaℝ (2 * s) ^ nrComplexPlaces K *
        (mixedEmbedding.norm x : ℂ) ^ (-s) := by
  have ha : ∀ w, 0 < normAtPlace w x := fun w ↦
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  have h1 : ∫ y, (realParityWeight S y : ℂ) * archGaussianOdd S y x * (archNorm y : ℂ) ^ (s / 2)
      ∂archHaar K =
      ∏ w : InfinitePlace K,
        parityCoord S x w *
          (Gammaℝ ((mult w : ℂ) * s + (parityShift S w : ℂ)) *
            (normAtPlace w x : ℂ) ^ (-((mult w : ℂ) * s + (parityShift S w : ℂ)))) := by
    calc ∫ y, (realParityWeight S y : ℂ) * archGaussianOdd S y x * (archNorm y : ℂ) ^ (s / 2)
            ∂archHaar K
        = ∫ y, ∏ w : InfinitePlace K,
            parityCoord S x w *
              ((y w : ℂ) ^ (((mult w : ℂ) * s + (parityShift S w : ℂ)) / 2) *
                (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * y w)) : ℂ)) ∂archHaar K := by
          refine integral_congr_ae ?_
          filter_upwards [ae_archHaar_pos] with y hy
          exact realParityWeight_mul_archGaussianOdd_mul_archNorm_cpow_eq_prod S hy x s
      _ = ∏ w : InfinitePlace K, ∫ t,
            parityCoord S x w *
              ((t : ℂ) ^ (((mult w : ℂ) * s + (parityShift S w : ℂ)) / 2) *
                (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * t)) : ℂ)) ∂multHaar := by
          rw [archHaar_def]
          exact integral_fintype_prod_eq_prod (μ := fun _ : InfinitePlace K ↦ multHaar)
            fun w (t : ℝ) ↦ parityCoord S x w *
              ((t : ℂ) ^ (((mult w : ℂ) * s + (parityShift S w : ℂ)) / 2) *
                (Real.exp (-(Real.pi * normAtPlace w x ^ 2 * t)) : ℂ))
      _ = _ := Finset.prod_congr rfl fun w _ ↦ by
          rw [integral_const_mul,
            integral_cpow_shift_mul_exp_neg_multHaar (ha w) (mult_ne_zero (w := w)) hs]
  rw [h1]
  have hfactor (w : InfinitePlace K) :
      parityCoord S x w *
        (Gammaℝ ((mult w : ℂ) * s + (parityShift S w : ℂ)) *
          (normAtPlace w x : ℂ) ^ (-((mult w : ℂ) * s + (parityShift S w : ℂ)))) =
      (if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then (Real.sign (x.1 ⟨w, hw⟩) : ℂ) else 1 else 1) *
        Gammaℝ ((mult w : ℂ) * s + (parityShift S w : ℂ)) *
        (normAtPlace w x : ℂ) ^ ((mult w : ℂ) * -s) := by
    by_cases hw : w.IsReal
    · by_cases hmem : (⟨w, hw⟩ : {w : InfinitePlace K // w.IsReal}) ∈ S
      · have hps : parityShift S w = 1 := by simp [parityShift, hw, hmem]
        have hpc : parityCoord S x w = (x.1 ⟨w, hw⟩ : ℂ) := by simp [parityCoord, hw, hmem]
        have ha_eq : normAtPlace w x = |x.1 ⟨w, hw⟩| := by
          rw [normAtPlace_apply_of_isReal hw, Real.norm_eq_abs]
        have hxne : x.1 ⟨w, hw⟩ ≠ 0 := fun hz ↦ (ha w).ne' (by rw [ha_eq, hz, abs_zero])
        have hcpow : (normAtPlace w x : ℂ) ^ (-((1 : ℂ) * s + (1 : ℂ))) =
            ((|x.1 ⟨w, hw⟩| : ℝ) : ℂ)⁻¹ * (normAtPlace w x : ℂ) ^ ((1 : ℂ) * -s) := by
          rw [show -((1 : ℂ) * s + 1) = (-1 : ℂ) + (1 : ℂ) * -s by ring,
            Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ha w).ne'),
            Complex.cpow_neg_one, ha_eq]
        have hsign : (x.1 ⟨w, hw⟩ : ℂ) * ((|x.1 ⟨w, hw⟩| : ℝ) : ℂ)⁻¹ =
            (Real.sign (x.1 ⟨w, hw⟩) : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_abs_inv_eq_sign hxne]
        rw [hpc, hps, mult_isReal ⟨w, hw⟩, dite_eq_left hw, ite_eq_left hmem, Nat.cast_one, hcpow]
        linear_combination Gammaℝ ((1 : ℂ) * s + 1) * (normAtPlace w x : ℂ) ^ ((1 : ℂ) * -s) * hsign
      · simp only [parityCoord, parityShift, dite_eq_left hw, ite_eq_right hmem, Nat.cast_zero,
          add_zero, one_mul]
        congr 2; ring
    · simp only [parityCoord, parityShift, dite_eq_right hw, Nat.cast_zero, add_zero, one_mul]
      congr 2; ring
  simp_rw [hfactor, Finset.prod_mul_distrib]
  have hsignProd : (∏ w : InfinitePlace K,
      if hw : w.IsReal then if ⟨w, hw⟩ ∈ S then (Real.sign (x.1 ⟨w, hw⟩) : ℂ) else 1 else 1) =
      ∏ w ∈ S, (Real.sign (x.1 w) : ℂ) := by
    rw [prod_eq_prod_mul_prod]
    have hC : ∏ w : {w : InfinitePlace K // w.IsComplex},
        (if hw : w.val.IsReal then if ⟨w.val, hw⟩ ∈ S then (Real.sign (x.1 ⟨w.val, hw⟩) : ℂ) else 1
          else 1) = 1 :=
      Finset.prod_eq_one fun w _ ↦ dite_eq_right (not_isReal_iff_isComplex.mpr w.property)
    rw [hC, mul_one]
    have hR : ∏ w : {w : InfinitePlace K // w.IsReal},
        (if hw : w.val.IsReal then if ⟨w.val, hw⟩ ∈ S then (Real.sign (x.1 ⟨w.val, hw⟩) : ℂ) else 1
          else 1) =
        ∏ w : {w : InfinitePlace K // w.IsReal},
          if w ∈ S then (Real.sign (x.1 w) : ℂ) else 1 :=
      Finset.prod_congr rfl fun w _ ↦ dite_eq_left w.property
    rw [hR, Finset.prod_ite_mem, Finset.univ_inter]
  have hGammaProd : (∏ w : InfinitePlace K,
      Gammaℝ ((mult w : ℂ) * s + (parityShift S w : ℂ))) =
      Gammaℝ s ^ (nrRealPlaces K - S.card) *
        Gammaℝ (s + 1) ^ S.card *
        Gammaℝ (2 * s) ^ nrComplexPlaces K := by
    rw [prod_eq_prod_mul_prod]
    have hC : ∏ w : {w : InfinitePlace K // w.IsComplex},
        Gammaℝ ((mult w.val : ℂ) * s + (parityShift S w.val : ℂ)) =
        Gammaℝ (2 * s) ^ nrComplexPlaces K := by
      have hconst (w : {w : InfinitePlace K // w.IsComplex}) :
          Gammaℝ ((mult w.val : ℂ) * s + (parityShift S w.val : ℂ)) = Gammaℝ (2 * s) := by
        simp [mult_isComplex w, parityShift, not_isReal_iff_isComplex.mpr w.property]
      simp_rw [hconst, Finset.prod_const, Finset.card_univ]
    have hR : ∏ w : {w : InfinitePlace K // w.IsReal},
        Gammaℝ ((mult w.val : ℂ) * s + (parityShift S w.val : ℂ)) =
        Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card := by
      have hite (w : {w : InfinitePlace K // w.IsReal}) :
          Gammaℝ ((mult w.val : ℂ) * s + (parityShift S w.val : ℂ)) =
            if w ∈ S then Gammaℝ (s + 1) else Gammaℝ s := by
        simp only [mult_isReal w, parityShift, w.property, dite_eq_left, Nat.cast_one, one_mul]
        split_ifs <;> simp
      simp_rw [hite, Finset.prod_ite, Finset.prod_const]
      have h1 : (Finset.univ.filter (· ∈ S)).card = S.card := by simp
      have h2 : (Finset.univ.filter (· ∉ S)).card = nrRealPlaces K - S.card := by
        rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, nrRealPlaces]
      rw [h1, h2, mul_comm]
    rw [hR, hC]
  have hnormProd : (∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ ((mult w : ℂ) * -s)) =
      (mixedEmbedding.norm x : ℂ) ^ (-s) := by
    rw [mixedEmbedding.norm_apply, ofReal_prod_pow_mult_cpow' fun w ↦ (ha w).le]
  rw [hsignProd, hGammaProd, hnormProd]
  ring

/-- The same Mellin–Gamma integral written with Deligne's `Gammaℂ s` at the complex places,
using `Gammaℝ (2 * s) = 2 ^ (s - 1) * Gammaℂ s`. -/
theorem integral_archGaussianOdd_mul_archNorm_cpow_eq_Gammaℂ
    (S : Finset {w : InfinitePlace K // w.IsReal}) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ y, (realParityWeight S y : ℂ) * archGaussianOdd S y x * (archNorm y : ℂ) ^ (s / 2)
        ∂archHaar K =
      (∏ w ∈ S, (Real.sign (x.1 w) : ℂ)) *
        (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * (s - 1)) *
        (Gammaℝ s ^ (nrRealPlaces K - S.card) *
          Gammaℝ (s + 1) ^ S.card *
          Gammaℂ s ^ nrComplexPlaces K) *
        (mixedEmbedding.norm x : ℂ) ^ (-s) := by
  have hGamma2 : Gammaℝ (2 * s) = (2 : ℂ) ^ (s - 1) * Gammaℂ s := by
    rw [Gammaℝ_def, Gammaℂ_def]
    have h2pi : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      simpa using ofReal_mul_cpow (a := (2 : ℝ)) two_pos.le (Real.pi : ℂ) (-s)
    have hpow2 : (2 : ℂ) ^ (s - 1) * (2 : ℂ) * (2 : ℂ) ^ (-s) = 1 := by
      have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
      calc (2 : ℂ) ^ (s - 1) * (2 : ℂ) * (2 : ℂ) ^ (-s)
          = (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-s) := by rw [Complex.cpow_one]
        _ = (2 : ℂ) ^ (s - 1 + 1 + -s) := by
            rw [← Complex.cpow_add _ _ h2ne, ← Complex.cpow_add _ _ h2ne]
        _ = 1 := by simp
    rw [show -(2 * s) / 2 = -s by ring, show 2 * s / 2 = s by ring, h2pi]
    linear_combination -((Real.pi : ℂ) ^ (-s) * Gamma s) * hpow2
  rw [integral_archGaussianOdd_mul_archNorm_cpow S hx hs, hGamma2, mul_pow, ← Complex.cpow_nat_mul]
  ring

end TauCeti.LFunctions
