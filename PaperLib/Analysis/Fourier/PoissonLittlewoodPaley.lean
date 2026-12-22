/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LittlewoodPaley.Kernel
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Poisson–Littlewood–Paley Decomposition, `H^s` Plancherel Equivalence, and Spatial Decay

This module develops the one-dimensional **Poisson–Littlewood–Paley decomposition** on `ℝ`,
combining `TauCeti`'s inhomogeneous Littlewood–Paley partition
(`ContDiffBump.inhomogeneousLittlewoodPaley`, `ContDiffBump.inhomogeneousLittlewoodPaleySchwartz`,
`TemperedDistribution.littlewoodPaleyBlockLp`) and `L²` Fourier multipliers
(`MeasureTheory.Lp.fourierMultiplierCLM`) with `TauCeti`'s upper half-plane Poisson kernel
(`TauCeti.upperHalfPlanePoissonKernel`) and Mathlib's Bessel potential Sobolev spaces
(`BesselPotentialSpace ℝ ℂ s 2`).

## Main declarations

* `Fourier.fourier_upperHalfPlanePoissonKernel`:
  Fourier transform of `TauCeti.upperHalfPlanePoissonKernel z` (`0 < Im z`):
  `𝓕 P(z, ·)(ξ) = exp (-2π i (Re z) ξ) * exp (-2π (Im z) |ξ|)`.
* `Fourier.poissonSymbol`, `Fourier.poissonConv`, `Fourier.norm_poissonConv_le`,
  `Fourier.poissonConv_comp_poissonConv`, `Fourier.poissonConv_ae_eq_integral`:
  `L²` Poisson multiplier, contraction bound, semigroup law `P_{η₁} ∘ P_{η₂} = P_{η₁ + η₂}`,
  and a.e. convolution integral representation against `TauCeti.upperHalfPlanePoissonKernel`.
* `Fourier.poissonLPSymbol`, `Fourier.poissonLPBlock`, `Fourier.poissonConv_poissonLPBlock`,
  `Fourier.tendsto_sum_poissonConv_poissonLPBlock`:
  Poisson-unsmoothed dyadic blocks `g_j`, exact factorization
  `P_{2^{-j}} * g_j(f) = Δ_j f` onto `TemperedDistribution.littlewoodPaleyBlockLp ℂ φ 2 j`,
  and `L²` reconstruction `∑_{j ≤ N} P_{2^{-j}} * g_j(f) → f`.
* `Fourier.poissonLPPartialSum`, `Fourier.inclusionLp_poissonLPPartialSum`,
  `Fourier.mem_realSobolevSubmodule_poissonLPPartialSum`, `Fourier.tendsto_poissonLPPartialSum`,
  `Fourier.exists_norm_sq_besselPotential_equiv_poissonLP`:
  `H^{s,2}` partial sums, `L²` and real-Sobolev consistency, `H^{s,2}` norm convergence
  `poissonLPPartialSum φ n u → u` for every `s : ℝ`, and two-sided `H^{s,2}` Plancherel norm
  equivalence (`s ≥ 0`) in terms of
  `∑' j : ℕ, 2 ^ (2 * s * j) * ‖poissonLPBlock φ j (u.inclusionLp hs)‖ ^ 2`.
* `Fourier.poissonLPSchwartzSymbolSucc`, `Fourier.poissonLPKernel`,
  `Fourier.poissonLPKernel_apply_eq_rescale`, `Fourier.poissonLPBlock_succ_ae_eq_integral`,
  `Fourier.exists_norm_lpKernel_conv_le`, `Fourier.exists_norm_poissonLPKernel_conv_le`:
  Schwartz convolution kernels for Poisson-unsmoothed blocks, exact dyadic rescaling, and
  arbitrary real-order (`M ≥ 0`) off-support spatial decay for functions vanishing a.e. outside
  `[-R, R]`.

## References

* Diana Al Zareef, Ahmad El Hajj, Hassan Ibrahim, Antoine Zurek, *Convergence of a semi-explicit
  scheme for a one dimensional periodic nonlocal eikonal equation modeling dislocation
  dynamics*, arXiv:2501.18428 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped BesselPotentialSpace BigOperators ContDiff Convolution ENNReal FourierTransform
  InnerProductSpace NNReal Real SchwartzMap Topology

namespace Fourier

private lemma l2_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 (volume : Measure ℝ)) : ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-! ### 1. Upper Half-Plane Poisson Kernel Fourier Transform and `L²` Semigroup -/

section PoissonKernel

/-- The Fourier transform of the upper half-plane Poisson kernel `x ↦ P(z, x)` (`0 < Im z`)
under Mathlib's convention `𝓕 f ξ = ∫ x, exp (-2π i x ξ) f x` is
`exp (-2π i (Re z) ξ) * exp (-2π (Im z) |ξ|)`. -/
theorem fourier_upperHalfPlanePoissonKernel {z : ℂ} (hz : 0 < z.im) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (upperHalfPlanePoissonKernel z x : ℂ)) ξ =
      Complex.exp (-(2 * (π : ℂ) * (ξ : ℂ) * (z.re : ℂ) * Complex.I)) *
        (Real.exp (-(2 * π * z.im * |ξ|)) : ℂ) := by
  have hγ : z.im.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hz).ne'
  have hcf := TauCeti.Probability.charFun_cauchyMeasure z.re z.im.toNNReal (-(2 * π * ξ))
  rw [MeasureTheory.charFun_apply_real,
    TauCeti.Probability.integral_cauchyMeasure_eq z.re hγ] at hcf
  have habs : z.im * |-(2 * π * ξ)| = 2 * π * z.im * |ξ| := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; ring
  rw [Real.fourier_eq']
  calc ∫ x : ℝ, Complex.exp (↑(-2 * π * (inner ℝ x ξ : ℝ)) * Complex.I) •
          (upperHalfPlanePoissonKernel z x : ℂ)
      = ∫ x : ℝ, cauchyPDFReal z.re z.im.toNNReal x •
          Complex.exp (((-(2 * π * ξ) : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [upperHalfPlanePoissonKernel_eq_cauchyPDFReal hz.le x, smul_eq_mul, Complex.real_smul,
          mul_comm]
        congr 2
        push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
    _ = Complex.exp (((-(2 * π * ξ) : ℝ) : ℂ) * (z.re : ℂ) * Complex.I -
          ((z.im.toNNReal : ℝ) : ℂ) * ((|-(2 * π * ξ)| : ℝ) : ℂ)) := hcf
    _ = Complex.exp (-(2 * (π : ℂ) * (ξ : ℂ) * (z.re : ℂ) * Complex.I)) *
          (Real.exp (-(2 * π * z.im * |ξ|)) : ℂ) := by
        rw [Real.coe_toNNReal _ hz.le, ← Complex.ofReal_mul z.im, habs, sub_eq_add_neg,
          Complex.exp_add, Complex.ofReal_exp]
        congr 1 <;> congr 1 <;> push_cast <;> ring

private lemma memLp_poissonSymbol_fun (η : ℝ) :
    MemLp (fun ξ : ℝ ↦ (Real.exp (-(2 * π * max 0 η * |ξ|)) : ℂ)) ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg))).aestronglyMeasurable
    1 (.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have hnn : 0 ≤ max 0 η := le_max_left _ _
  linarith [show (0 : ℝ) ≤ 2 * π * max 0 η * |ξ| by positivity]

/-- The bounded Fourier symbol `ξ ↦ exp (-2π η |ξ|)` (for `η ≥ 0`; clamped at `0` for `η < 0`)
of the Poisson kernel `P_η` as an element of `L^∞(ℝ, ℂ)`. -/
def poissonSymbol (η : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_poissonSymbol_fun η).toLp _

/-- Almost-everywhere evaluation of `poissonSymbol η` for `0 ≤ η`. -/
theorem poissonSymbol_ae {η : ℝ} (hη : 0 ≤ η) :
    poissonSymbol η =ᵐ[volume] fun ξ : ℝ ↦ (Real.exp (-(2 * π * η * |ξ|)) : ℂ) := by
  unfold poissonSymbol
  filter_upwards [(memLp_poissonSymbol_fun η).coeFn_toLp] with ξ hξ
  rw [hξ, max_eq_right hη]

/-- The `L²` Poisson convolution operator `f ↦ P_η * f`, defined as the `L²` Fourier multiplier
with symbol `ξ ↦ exp (-2π η |ξ|)`. -/
@[expose] def poissonConv (η : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ (poissonSymbol η)

/-- Definitional unfolding of `Fourier.poissonConv`. -/
theorem poissonConv_def (η : ℝ) :
    poissonConv η = Lp.fourierMultiplierCLM ℂ (poissonSymbol η) := rfl

/-- Semigroup property of the `L²` Poisson operators: `P_{η₁} ∘ P_{η₂} = P_{η₁ + η₂}` for
`η₁, η₂ ≥ 0`. -/
theorem poissonConv_comp_poissonConv {η₁ η₂ : ℝ} (h₁ : 0 ≤ η₁) (h₂ : 0 ≤ η₂) :
    (poissonConv η₁).comp (poissonConv η₂) = poissonConv (η₁ + η₂) := by
  rw [poissonConv_def, poissonConv_def, poissonConv_def,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (poissonSymbol η₁) (poissonSymbol η₂),
    poissonSymbol_ae h₁, poissonSymbol_ae h₂, poissonSymbol_ae (add_nonneg h₁ h₂)]
    with ξ hm h1 h2 h12
  rw [hm]
  change (poissonSymbol η₁ : ℝ → ℂ) ξ • (poissonSymbol η₂ : ℝ → ℂ) ξ = _
  rw [h1, h2, h12, smul_eq_mul, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring

/-- The Poisson operator `P_η` is a contraction on `L²(ℝ, ℂ)` for `η ≥ 0`. -/
theorem norm_poissonConv_le {η : ℝ} (hη : 0 ≤ η) : ‖poissonConv η‖ ≤ 1 := by
  rw [poissonConv_def]
  refine (Lp.norm_fourierMultiplierCLM_le (E := ℝ) (F := ℂ) (poissonSymbol η)).trans ?_
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [poissonSymbol_ae hη] with ξ hξ
  rw [hξ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  linarith [show (0 : ℝ) ≤ 2 * π * η * |ξ| by positivity]

private lemma upperHalfPlanePoissonKernel_add_mul_I_le {η : ℝ} (hη : 0 < η) (x t : ℝ) :
    upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) t ≤ (π * η)⁻¹ := by
  rw [upperHalfPlanePoissonKernel_add_mul_I_eq]
  calc η / (π * ((t - x) ^ 2 + η ^ 2)) ≤ η / (π * η ^ 2) :=
        div_le_div_of_nonneg_left hη.le (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (t - x)]) Real.pi_pos.le)
    _ = (π * η)⁻¹ := by field_simp [Real.pi_ne_zero, hη.ne']

private lemma memLp_two_of_integrable_of_bound {g : ℝ → ℂ} {M : ℝ}
    (hint : Integrable g volume) (hbd : ∀ x : ℝ, ‖g x‖ ≤ M) :
    MemLp g 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  refine (hint.norm.const_mul M).mono' (hint.aestronglyMeasurable.norm.pow 2)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

/-- On `L²(ℝ, ℂ)`, `poissonConv η f` agrees almost everywhere with the concrete convolution integral
`x ↦ ∫ y, upperHalfPlanePoissonKernel (x + η * I) y * f y`. -/
theorem poissonConv_ae_eq_integral {η : ℝ} (hη : 0 < η) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonConv η f =ᵐ[volume] fun x : ℝ ↦
      ∫ y : ℝ, (upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y : ℂ) * f y := by
  have hK1 : Integrable (fun t : ℝ ↦ (upperHalfPlanePoissonKernel ((η : ℂ) * Complex.I) t : ℂ))
      volume :=
    (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel ((η : ℂ) * Complex.I)).ofReal
  have hKx : ∀ x : ℝ,
      MemLp (fun y : ℝ ↦ (upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y : ℂ))
        2 volume := fun x ↦
    Complex.memLp_upperHalfPlanePoissonKernel_ofReal_of_one_le _
  have hK_shift : ∀ x y : ℝ,
      upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y =
        upperHalfPlanePoissonKernel ((η : ℂ) * Complex.I) (x - y) := fun x y ↦ by
    have h1 := upperHalfPlanePoissonKernel_add_mul_I_eq x η y
    have h2 := upperHalfPlanePoissonKernel_add_mul_I_eq 0 η (x - y)
    simp only [Complex.ofReal_zero, zero_add, sub_zero] at h2
    rw [h1, h2, show (y - x) ^ 2 = (x - y) ^ 2 by ring]
  have hschwartz : ∀ u : 𝓢(ℝ, ℂ),
      poissonConv η (u.toLp 2) =ᵐ[volume] fun x : ℝ ↦
        ∫ y : ℝ, (upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y : ℂ) * u y :=
    fun u ↦ by
      set conv_u : ℝ → ℂ :=
        (fun t : ℝ ↦ (upperHalfPlanePoissonKernel ((η : ℂ) * Complex.I) t : ℂ)) ⋆[
          ContinuousLinearMap.mul ℂ ℂ] (u : ℝ → ℂ)
      have hconv_eq : ∀ x : ℝ, conv_u x =
          ∫ y : ℝ, (upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y : ℂ) * u y :=
        fun x ↦ by
          change ∫ t : ℝ, (upperHalfPlanePoissonKernel ((η : ℂ) * Complex.I) t : ℂ) * u (x - t) = _
          have hsub := MeasureTheory.integral_sub_left_eq_self
            (fun y : ℝ ↦ (upperHalfPlanePoissonKernel ((η : ℂ) * Complex.I) (x - y) : ℂ) * u y)
            (volume : Measure ℝ) x
          simp only [sub_sub_cancel] at hsub
          rw [hsub]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [hK_shift x y]
      have hconv_int : Integrable conv_u volume :=
        hK1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) u.integrable
      have hconv_F : ∀ ξ : ℝ, 𝓕 conv_u ξ =
          (Real.exp (-(2 * π * η * |ξ|)) : ℂ) * 𝓕 (u : ℝ → ℂ) ξ := fun ξ ↦ by
        dsimp only [conv_u]
        rw [Real.fourier_mul_convolution_eq hK1 u.integrable ξ,
          fourier_upperHalfPlanePoissonKernel (z := (η : ℂ) * Complex.I) (by simpa using hη) ξ]
        simp
      have hconv_mem2 : MemLp conv_u 2 volume := by
        refine memLp_two_of_integrable_of_bound (M := (π * η)⁻¹ * ∫ y : ℝ, ‖u y‖) hconv_int
          fun x ↦ ?_
        rw [hconv_eq x]
        calc ‖∫ y : ℝ, (upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y : ℂ) * u y‖
            ≤ ∫ y : ℝ,
                ‖(upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y : ℂ) * u y‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y : ℝ, (π * η)⁻¹ * ‖u y‖ :=
              integral_mono ((hKx x).integrable_mul (u.memLp 2 (by norm_num) volume)).norm
                (u.integrable.norm.const_mul _) fun y ↦ by
                  rw [norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (upperHalfPlanePoissonKernel_nonneg
                      (by simpa using hη.le) y)]
                  exact mul_le_mul_of_nonneg_right
                    (upperHalfPlanePoissonKernel_add_mul_I_le hη x y) (norm_nonneg _)
          _ = (π * η)⁻¹ * ∫ y : ℝ, ‖u y‖ := integral_const_mul _ _
      have hLp_eq : poissonConv η (u.toLp 2) = hconv_mem2.toLp conv_u := by
        apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
        change 𝓕 (poissonConv η (u.toLp 2)) = 𝓕 (hconv_mem2.toLp conv_u)
        rw [poissonConv_def, Lp.fourier_fourierMultiplierCLM]
        apply Lp.ext
        have hFu : (𝓕 (u.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 (u : ℝ → ℂ) := by
          simpa [SchwartzMap.toLp] using
            u.integrable.coeFn_fourier_toLp (u.memLp 2 (by norm_num) volume)
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (poissonSymbol η) (𝓕 (u.toLp 2)),
          poissonSymbol_ae hη.le, hconv_int.coeFn_fourier_toLp hconv_mem2, hFu]
          with ξ hsmul hsym h1 h2
        rw [hsmul]
        change (poissonSymbol η : ℝ → ℂ) ξ • (𝓕 (u.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
        rw [hsym, h1, h2, hconv_F ξ, smul_eq_mul]
      filter_upwards [hLp_eq ▸ hconv_mem2.coeFn_toLp] with x hx
      rw [hx, hconv_eq x]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝓢(ℝ, ℂ), Tendsto (fun n ↦ (u n).toLp 2) atTop (𝓝 f) := by
    have := (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).closure_range ▸ Set.mem_univ f
    obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.1 this
    choose u hu using hv
    exact ⟨u, by convert hvf using 2 with n; exact hu n⟩
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((poissonConv η).continuous.tendsto f).comp hu)).exists_seq_tendsto_ae
  have hsch : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ,
      poissonConv η ((u n).toLp 2) x =
        ∫ y : ℝ, (upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y : ℂ) *
          ((u n).toLp 2 : ℝ → ℂ) y :=
    ae_all_iff.2 fun n ↦ by
      filter_upwards [hschwartz (u n)] with x hx
      rw [hx]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (u n) (p := 2) (by norm_num)] with y hy; rw [hy]
  filter_upwards [hae, hsch] with x hx hxs
  refine tendsto_nhds_unique hx ?_
  have hpair : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      (ContinuousLinearMap.lsmul ℂ ℂ).lpPairing volume 2 2 ((hKx x).toLp _) g =
        ∫ y : ℝ, (upperHalfPlanePoissonKernel ((x : ℂ) + (η : ℂ) * Complex.I) y : ℂ) * g y :=
    fun g ↦ by
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(hKx x).coeFn_toLp] with y hy
      rw [ContinuousLinearMap.lsmul_apply, hy, smul_eq_mul]
  simp only [Function.comp_apply, hxs, ← hpair]
  exact ((((ContinuousLinearMap.lsmul ℂ ℂ).lpPairing volume 2 2
    ((hKx x).toLp _)).continuous.tendsto f).comp hu).comp hns.tendsto_atTop

end PoissonKernel

/-! ### 2. Poisson-Unsmoothed Littlewood–Paley Blocks -/

section PoissonLPBlocks

variable (φ : ContDiffBump (0 : ℝ))

private lemma littlewoodPaleyBlockLp_two_eq_fourierMultiplierCLM (j : ℕ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    TemperedDistribution.littlewoodPaleyBlockLp ℂ φ 2 j f =
      Lp.fourierMultiplierCLM ℂ ((φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞) f := by
  refine Lp.ext
    (TemperedDistribution.littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM φ j ?_ EventuallyEq.rfl)
  filter_upwards [(φ.inhomogeneousLittlewoodPaleySchwartz j).coeFn_toLp (p := ∞)
    ENNReal.top_ne_zero] with ξ hξ
  rw [hξ, φ.inhomogeneousLittlewoodPaleySchwartz_apply]

private lemma poissonLPSymbolFun_bound (j : ℕ) (ξ : ℝ) :
    ‖((Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)‖ ≤
      Real.exp (2 * π * φ.rOut) := by
  by_cases hξ : 2 ^ j * φ.rOut ≤ |ξ|
  · have hzero : φ.inhomogeneousLittlewoodPaley j ξ = 0 :=
      φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by simpa [Real.norm_eq_abs] using hξ)
    rw [hzero, mul_zero, Complex.ofReal_zero, norm_zero]; exact Real.exp_nonneg _
  · push Not at hξ
    have hexp : Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) ≤ Real.exp (2 * π * φ.rOut) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : ((2 : ℝ) ^ j)⁻¹ * |ξ| ≤ φ.rOut := by
        rw [inv_mul_le_iff₀ (by positivity)]; linarith
      nlinarith [Real.pi_pos]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _)
      (φ.abs_inhomogeneousLittlewoodPaley_le_one j ξ)).trans hexp

private lemma memLp_poissonLPSymbol (j : ℕ) :
    MemLp (fun ξ : ℝ ↦ ((Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ)) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (φ.contDiff_inhomogeneousLittlewoodPaley j (n := 0)).continuous)).aestronglyMeasurable
    (Real.exp (2 * π * φ.rOut)) (.of_forall (poissonLPSymbolFun_bound φ j))

/-- The `j`-th Poisson-unsmoothed Littlewood–Paley symbol
`σ_j(ξ) = exp (2π · 2^{-j} |ξ|) · ψ_j(ξ)` as an element of `L^∞(ℝ, ℂ)`. -/
def poissonLPSymbol (j : ℕ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_poissonLPSymbol φ j).toLp _

/-- Almost-everywhere evaluation of `Fourier.poissonLPSymbol`. -/
theorem poissonLPSymbol_ae (j : ℕ) :
    poissonLPSymbol φ j =ᵐ[volume] fun ξ : ℝ ↦
      ((Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ) :=
  (memLp_poissonLPSymbol φ j).coeFn_toLp

/-- The `j`-th Poisson-unsmoothed dyadic block `g_j = T_{σ_j}` on `L²(ℝ, ℂ)`. -/
@[expose] def poissonLPBlock (j : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.fourierMultiplierCLM ℂ (poissonLPSymbol φ j)

/-- Definitional unfolding of `Fourier.poissonLPBlock`. -/
theorem poissonLPBlock_def (j : ℕ) :
    poissonLPBlock φ j = Lp.fourierMultiplierCLM ℂ (poissonLPSymbol φ j) := rfl

/-- Exact Poisson factorization of every dyadic Littlewood–Paley block:
`P_{2^{-j}} * g_j(f) = Δ_j f`. -/
theorem poissonConv_poissonLPBlock (j : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j f) =
      TemperedDistribution.littlewoodPaleyBlockLp ℂ φ 2 j f := by
  rw [littlewoodPaleyBlockLp_two_eq_fourierMultiplierCLM]
  change ((poissonConv ((2 : ℝ) ^ j)⁻¹).comp (poissonLPBlock φ j)) f = _
  congr 1
  rw [poissonConv_def, poissonLPBlock_def,
    Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (poissonSymbol ((2 : ℝ) ^ j)⁻¹) (poissonLPSymbol φ j),
    poissonSymbol_ae (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹),
    poissonLPSymbol_ae φ j,
    (φ.inhomogeneousLittlewoodPaleySchwartz j).coeFn_toLp (p := ∞) ENNReal.top_ne_zero]
    with ξ hm hP hσ hψ
  rw [hm]
  change (poissonSymbol ((2 : ℝ) ^ j)⁻¹ : ℝ → ℂ) ξ • (poissonLPSymbol φ j : ℝ → ℂ) ξ = _
  rw [hP, hσ, hψ, φ.inhomogeneousLittlewoodPaleySchwartz_apply, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- `L²` reconstruction of any `f ∈ L²(ℝ, ℂ)` as the limit of partial sums of its
Poisson-convolved dyadic blocks:
`∑_{j ≤ N} P_{2^{-j}} * g_j(f) → f` in `L²(ℝ, ℂ)`. -/
theorem tendsto_sum_poissonConv_poissonLPBlock (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1),
        poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j f))
      atTop (𝓝 f) := by
  simp_rw [poissonConv_poissonLPBlock, littlewoodPaleyBlockLp_two_eq_fourierMultiplierCLM]
  have hcoe : ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1),
      (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞ : Lp ℂ ∞ (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ ↦ ((φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℝ) : ℂ) := fun N ↦ by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (N + 1)) fun j ↦
        (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞,
      ae_all_iff.2 fun j ↦ (φ.inhomogeneousLittlewoodPaleySchwartz j).coeFn_toLp (p := ∞)
        ENNReal.top_ne_zero (volume : Measure ℝ)] with ξ h₁ h₂
    rw [h₁]
    simp only [h₂, φ.inhomogeneousLittlewoodPaleySchwartz_apply, ← Complex.ofReal_sum,
      φ.sum_inhomogeneousLittlewoodPaley_range]
  set oneLp : Lp ℂ ∞ (volume : Measure ℝ) := (memLp_top_const (1 : ℂ)).toLp _
  have honeLp : oneLp =ᵐ[volume] fun _ : ℝ ↦ (1 : ℂ) := (memLp_top_const (1 : ℂ)).coeFn_toLp
  have h1 : Lp.fourierMultiplierCLM ℂ oneLp f = f := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) honeLp]; simp
  have h := Lp.tendsto_fourierMultiplierCLM_apply (F := ℂ) (l := atTop) (C := 1)
    (m := fun N ↦ ∑ j ∈ Finset.range (N + 1), (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞)
    (m₀ := oneLp) (Eventually.of_forall fun N ↦ ?_) ?_ f
  · simpa only [Lp.fourierMultiplierCLM_sum, sum_apply, h1] using h
  · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [hcoe N] with ξ hξ
    rw [hξ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one
  · filter_upwards [ae_all_iff.2 hcoe, honeLp] with ξ h₁ h₂
    simp only [h₁, h₂]
    have hsum := (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, φ.sum_inhomogeneousLittlewoodPaley_range] at hsum
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hsum

end PoissonLPBlocks

/-! ### 3. Two-Sided `H^s` Plancherel Equivalence and `H^s` Reconstruction -/

section SobolevEquivalence

variable (φ : ContDiffBump (0 : ℝ))

private lemma norm_sq_poissonLPBlock_eq_integral (j : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖poissonLPBlock φ j f‖ ^ 2 =
      ∫ ξ : ℝ, (Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) *
          φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 *
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq, poissonLPBlock_def, Lp.fourier_fourierMultiplierCLM,
    l2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (poissonLPSymbol φ j) (𝓕 f),
    poissonLPSymbol_ae φ j] with ξ h1 h2
  rw [h1]
  change ‖(poissonLPSymbol φ j : ℝ → ℂ) ξ • (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 = _
  rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma sum_lpSymbol_ae (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞ :
        Lp ℂ ∞ (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (n + 1)) fun j ↦
      (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞,
    ae_all_iff.2 fun j ↦ (φ.inhomogeneousLittlewoodPaleySchwartz j).coeFn_toLp (p := ∞)
      ENNReal.top_ne_zero (volume : Measure ℝ)] with ξ h₁ h₂
  rw [h₁]
  simp only [h₂, φ.inhomogeneousLittlewoodPaleySchwartz_apply, ← Complex.ofReal_sum,
    φ.sum_inhomogeneousLittlewoodPaley_range]

private lemma fourier_sum_poissonConv_poissonLPBlock_ae (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j f)) :
        Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) *
        (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  simp_rw [poissonConv_poissonLPBlock, littlewoodPaleyBlockLp_two_eq_fourierMultiplierCLM]
  have hsum : (∑ j ∈ Finset.range (n + 1),
      Lp.fourierMultiplierCLM ℂ ((φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞) f) =
      Lp.fourierMultiplierCLM ℂ
        (∑ j ∈ Finset.range (n + 1), (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞) f := by
    rw [Lp.fourierMultiplierCLM_sum, sum_apply]
  rw [hsum, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      (∑ j ∈ Finset.range (n + 1), (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞) (𝓕 f),
    sum_lpSymbol_ae φ n] with ξ h1 h2
  rw [h1]
  change ((∑ j ∈ Finset.range (n + 1), (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞ :
      Lp ℂ ∞ (volume : Measure ℝ)) : ℝ → ℂ) ξ •
    (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
  rw [h2, smul_eq_mul]

private lemma complex_sum_poissonConv_poissonLPBlock_eq_compLp (n : ℕ)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    let vC : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp v
    let sC : Lp ℂ 2 (volume : Measure ℝ) :=
      ∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j vC)
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp sC) = sC := by
  intro vC sC
  set m : 𝓢(ℝ, ℂ) :=
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero (pow_ne_zero n (two_ne_zero' ℝ)))).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ n)⁻¹)))
  have hm_apply : ∀ ξ : ℝ, m ξ = ((φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun _ _
  have hm_sym : ∑ j ∈ Finset.range (n + 1),
      (φ.inhomogeneousLittlewoodPaleySchwartz j).toLp ∞ = m.toLp ∞ := by
    apply Lp.ext
    filter_upwards [sum_lpSymbol_ae φ n, m.coeFn_toLp (p := ∞) ENNReal.top_ne_zero] with ξ h1 h2
    rw [h1, h2, hm_apply]
  have hsC_eq : sC = Lp.fourierMultiplierCLM ℂ (m.toLp ∞) vC := by
    dsimp only [sC]
    simp_rw [poissonConv_poissonLPBlock, littlewoodPaleyBlockLp_two_eq_fourierMultiplierCLM]
    rw [← sum_apply, ← Lp.fourierMultiplierCLM_sum, hm_sym]
  have hK_real : ∀ t : ℝ, (𝓕⁻ m : 𝓢(ℝ, ℂ)) t = (((𝓕⁻ m : 𝓢(ℝ, ℂ)) t).re : ℂ) := fun t ↦ by
    rw [SchwartzMap.fourierInv_coe]
    refine fourierInv_eq_re_of_map_neg_eq_conj (m : ℝ → ℂ) (fun ξ ↦ ?_) t
    rw [hm_apply, hm_apply, smul_neg, φ.neg, Complex.conj_ofReal]
  have hsC_conv : sC =ᵐ[volume]
      fun x : ℝ ↦ ((∫ y : ℝ, ((𝓕⁻ m : 𝓢(ℝ, ℂ)) (x - y)).re * v y : ℝ) : ℂ) := by
    rw [hsC_eq]
    filter_upwards [m.coeFn_fourierMultiplierCLM_toLp vC] with x hx
    rw [hx]
    trans ∫ y : ℝ, ((((𝓕⁻ m : 𝓢(ℝ, ℂ)) (x - y)).re * v y : ℝ) : ℂ)
    · refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with y hy
      rw [smul_eq_mul, hK_real (x - y), hy, Complex.ofRealCLM_apply, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    · exact integral_ofReal (f := fun y : ℝ ↦ ((𝓕⁻ m : 𝓢(ℝ, ℂ)) (x - y)).re * v y)
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp sC),
    Complex.reCLM.coeFn_compLp sC, hsC_conv] with x h1 h2 h3
  rw [h1, h2, h3, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re]

/-- The `n`-th partial sum `∑_{j = 0}^n P_{2^{-j}} * g_j(u)` of the Poisson–Littlewood–Paley
decomposition of `u : H^{s, 2}(ℝ, ℂ)`, realized directly as an element of `H^{s, 2}(ℝ, ℂ)` for any
smoothness order `s : ℝ`. -/
def poissonLPPartialSum {s : ℝ} (n : ℕ) (u : H^{s, 2}(ℝ, ℂ)) : H^{s, 2}(ℝ, ℂ) :=
  BesselPotentialSpace.ofLp s
    (∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j u.toLp))

/-- For `s ≥ 0`, the `L²` inclusion of `poissonLPPartialSum φ n u` agrees with the `L²` partial sum
`∑_{j = 0}^n P_{2^{-j}} * g_j(u.inclusionLp hs)`. -/
@[simp] theorem inclusionLp_poissonLPPartialSum {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (u : H^{s, 2}(ℝ, ℂ)) :
    BesselPotentialSpace.inclusionLp hs (poissonLPPartialSum φ n u) =
      ∑ j ∈ Finset.range (n + 1),
        poissonConv ((2 : ℝ) ^ j)⁻¹
          (poissonLPBlock φ j (BesselPotentialSpace.inclusionLp hs u)) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  apply Lp.ext
  have h1 := BesselPotentialSpace.coeFn_fourier_toLp_inclusion hs (poissonLPPartialSum φ n u)
  have hto : (poissonLPPartialSum φ n u).toLp =
      ∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j u.toLp) :=
    BesselPotentialSpace.toLp_ofLp _
  rw [BesselPotentialSpace.toLp_inclusion hs, hto] at h1
  have h3 := BesselPotentialSpace.coeFn_fourier_toLp_inclusion hs u
  rw [BesselPotentialSpace.toLp_inclusion hs] at h3
  filter_upwards [h1, fourier_sum_poissonConv_poissonLPBlock_ae φ n u.toLp, h3,
    fourier_sum_poissonConv_poissonLPBlock_ae φ n (BesselPotentialSpace.inclusionLp hs u)]
    with ξ h1' h2' h3' h4'
  change (𝓕 (BesselPotentialSpace.inclusionLp hs (poissonLPPartialSum φ n u)) :
      Lp ℂ 2 (volume : Measure ℝ)) ξ =
    (𝓕 (∑ j ∈ Finset.range (n + 1), poissonConv ((2 : ℝ) ^ j)⁻¹
      (poissonLPBlock φ j (BesselPotentialSpace.inclusionLp hs u))) :
      Lp ℂ 2 (volume : Measure ℝ)) ξ
  rw [h1', h2', h4', h3', smul_eq_mul, smul_eq_mul]
  ring

/-- For `s ≥ 0`, the Poisson–Littlewood–Paley partial sums preserve `TauCeti`'s real Sobolev
submodule `TemperedDistribution.realSobolevSubmodule ℝ s 2`. -/
theorem mem_realSobolevSubmodule_poissonLPPartialSum {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    {v : Lp ℝ 2 (volume : Measure ℝ)}
    (hv : v ∈ TemperedDistribution.realSobolevSubmodule ℝ s 2) :
    Complex.reCLM.compLp
      (∑ j ∈ Finset.range (n + 1),
        poissonConv ((2 : ℝ) ^ j)⁻¹ (poissonLPBlock φ j (Complex.ofRealCLM.compLp v))) ∈
      TemperedDistribution.realSobolevSubmodule ℝ s 2 := by
  rw [TemperedDistribution.mem_realSobolevSubmodule] at hv ⊢
  rw [complex_sum_poissonConv_poissonLPBlock_eq_compLp φ n v]
  have hinc : BesselPotentialSpace.inclusionLp hs hv.toBesselPotentialSpace =
      Complex.ofRealCLM.compLp v := by
    rw [← BesselPotentialSpace.toLp_inclusion hs]
    exact BesselPotentialSpace.toLp_inclusion_toBesselPotentialSpace hs hv rfl
  rw [← hinc, ← inclusionLp_poissonLPPartialSum φ hs n hv.toBesselPotentialSpace]
  exact BesselPotentialSpace.memSobolev_inclusionLp hs _

private lemma besselPotential_norm_sq_eq_fourier_integral {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s, 2}(ℝ, ℂ)) :
    let F2 : ℝ → ℝ := fun ξ ↦ ‖(𝓕 (BesselPotentialSpace.inclusionLp hs u) :
      Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2
    Integrable (fun ξ : ℝ ↦ (1 + |ξ| ^ 2) ^ s * F2 ξ) volume ∧
      ‖u‖ ^ 2 = ∫ ξ : ℝ, (1 + |ξ| ^ 2) ^ s * F2 ξ := by
  intro F2
  have htoLp_int : Integrable (fun ξ : ℝ ↦
      ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2) volume :=
    (Lp.memLp (𝓕 u.toLp)).norm.integrable_sq
  have hF_inc := BesselPotentialSpace.coeFn_fourier_toLp_inclusion hs u
  rw [BesselPotentialSpace.toLp_inclusion hs] at hF_inc
  have hae : (fun ξ : ℝ ↦ ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ (1 + |ξ| ^ 2) ^ s * F2 ξ := by
    filter_upwards [hF_inc] with ξ hξ
    have hpos : (0 : ℝ) < 1 + |ξ| ^ 2 := by positivity
    have hnorm : F2 ξ = (1 + |ξ| ^ 2) ^ (-s) *
        ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 := by
      dsimp only [F2]
      rw [hξ, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs, mul_pow,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le, Nat.cast_ofNat]
      congr 2; ring
    rw [hnorm, ← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
  refine ⟨htoLp_int.congr hae, ?_⟩
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq u, l2_norm_sq_eq_integral]
  exact integral_congr_ae hae

/-- **`H^{s, 2}` norm convergence of Poisson–Littlewood–Paley partial sums.**
For any smooth bump `φ : ContDiffBump (0 : ℝ)`, smoothness order `s : ℝ`, and `u : H^{s, 2}(ℝ, ℂ)`,
the partial sums `poissonLPPartialSum φ n u` converge to `u` in the `H^{s, 2}(ℝ, ℂ)` norm topology
as `n → ∞`. -/
theorem tendsto_poissonLPPartialSum {s : ℝ} (u : H^{s, 2}(ℝ, ℂ)) :
    Tendsto (fun n : ℕ ↦ poissonLPPartialSum φ n u) atTop (𝓝 u) := by
  have hconv := ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ s 2).symm.continuous.tendsto u.toLp).comp
    (tendsto_sum_poissonConv_poissonLPBlock φ u.toLp)
  have hsymm : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      (BesselPotentialSpace.toLpₗᵢ ℝ ℂ s 2).symm f = BesselPotentialSpace.ofLp s f := fun f ↦
    BesselPotentialSpace.ext (by
      rw [BesselPotentialSpace.toLpₗᵢ_symm_apply, BesselPotentialSpace.toDistr_ofLp])
  simpa only [Function.comp_def, hsymm, BesselPotentialSpace.ofLp_toLp, poissonLPPartialSum] using
    hconv

/-- **Two-sided `H^{s, 2}` Plancherel equivalence for the Poisson–Littlewood–Paley decomposition.**
For any smooth bump `φ : ContDiffBump (0 : ℝ)` and smoothness order `s ≥ 0`, there exist constants
`0 < c ≤ C` depending only on `φ` and `s` such that for every `u : H^{s, 2}(ℝ, ℂ)`, writing
`uL2 = BesselPotentialSpace.inclusionLp hs u`, the dyadic weighted `L²` series
`∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * ‖poissonLPBlock φ j uL2‖ ^ 2` is summable and satisfies
`c * ‖u‖ ^ 2 ≤ ∑' j : ℕ, (2 : ℝ) ^ (2 * s * j) * ‖poissonLPBlock φ j uL2‖ ^ 2 ≤ C * ‖u‖ ^ 2`. -/
theorem exists_norm_sq_besselPotential_equiv_poissonLP {s : ℝ} (hs : 0 ≤ s) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ u : H^{s, 2}(ℝ, ℂ),
      let uC : Lp ℂ 2 (volume : Measure ℝ) := BesselPotentialSpace.inclusionLp hs u
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖poissonLPBlock φ j uC‖ ^ 2) ∧
        c * ‖u‖ ^ 2 ≤ ∑' j : ℕ, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖poissonLPBlock φ j uC‖ ^ 2 ∧
        ∑' j : ℕ, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖poissonLPBlock φ j uC‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  let ψ := φ.inhomogeneousLittlewoodPaley
  let dw : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (2 * s * (j : ℝ))
  have hdw_nn : ∀ j : ℕ, 0 ≤ dw j := fun _ ↦ by dsimp only [dw]; positivity
  obtain ⟨L, hL_disj⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    subst hL0
    have h00 := hL_disj 0 0 le_rfl 0
    simp [φ.inhomogeneousLittlewoodPaley_zero,
      φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)] at h00
  set Emax : ℝ := Real.exp (2 * π * φ.rOut)
  let σ : ℕ → ℝ → ℝ := fun j ξ ↦ Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) * ψ j ξ
  have hσ_sq : ∀ (j : ℕ) (ξ : ℝ), σ j ξ ^ 2 ≤ Emax ^ 2 := fun j ξ ↦ by
    have hb := poissonLPSymbolFun_bound φ j ξ
    rw [Complex.norm_real, Real.norm_eq_abs] at hb
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hfinite_nz : ∀ ξ : ℝ, ∃ t : Finset ℕ, t.card ≤ L ∧ (∀ j ∉ t, ψ j ξ = 0) := by
    intro ξ
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ≥ N, ψ j ξ = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (|ξ| / φ.rIn + 1)
      refine ⟨N + 1, fun j hj ↦ ?_⟩
      cases j with
      | zero => omega
      | succ k =>
        apply φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        rw [Real.norm_eq_abs]
        have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have hNle : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
        exact ((div_lt_iff₀ φ.rIn_pos).mp (by linarith : |ξ| / φ.rIn < (2 : ℝ) ^ k)).le
    set t : Finset ℕ := (Finset.range N).filter fun j ↦ ψ j ξ ≠ 0
    refine ⟨t, ?_, fun j hj ↦ ?_⟩
    · rcases t.eq_empty_or_nonempty with hte | htn
      · simp [hte]
      · have hsub : t ⊆ Finset.Ico (t.min' htn) (t.min' htn + L) := fun j hj ↦ by
          refine Finset.mem_Ico.2 ⟨t.min'_le j hj, lt_of_not_ge fun hjL ↦ ?_⟩
          exact mul_ne_zero (Finset.mem_filter.1 (t.min'_mem htn)).2
            (Finset.mem_filter.1 hj).2 (hL_disj _ _ hjL ξ)
        exact (Finset.card_le_card hsub).trans (by simp)
    · by_cases hjN : j < N
      · by_contra hne; exact hj (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjN, hne⟩)
      · exact hN j (Nat.not_lt.mp hjN)
  set C_upper_wt : ℝ := max 1 ((2 / φ.rIn) ^ (2 * s))
  set C_lower_wt : ℝ := (1 + φ.rOut ^ 2) ^ s
  let W : ℝ → ℝ := fun ξ ↦ (1 + |ξ| ^ 2) ^ s
  have hW_nn : ∀ ξ : ℝ, 0 ≤ W ξ := fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hCl : (1 : ℝ) ≤ C_lower_wt :=
    Real.one_le_rpow (by linarith [sq_nonneg φ.rOut]) hs
  have hCu : (1 : ℝ) ≤ C_upper_wt := le_max_left _ _
  have hwt_upper : ∀ (j : ℕ) (ξ : ℝ), ψ j ξ ≠ 0 → dw j ≤ C_upper_wt * W ξ := by
    intro j ξ hne
    rcases j with _ | k
    · dsimp only [dw]; simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
      have h2 : (1 : ℝ) ≤ W ξ := Real.one_le_rpow (by linarith [sq_nonneg |ξ|]) hs
      nlinarith
    · have hgt : (2 : ℝ) ^ k * φ.rIn < |ξ| := by
        by_contra hle; push Not at hle
        exact hne (φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
          (by simpa [Real.norm_eq_abs] using hle))
      have hpow : (2 : ℝ) ^ (k + 1 : ℕ) ≤ (2 / φ.rIn) * |ξ| := by
        have h2 : (2 : ℝ) ^ k ≤ |ξ| / φ.rIn := (le_div_iff₀ φ.rIn_pos).2 hgt.le
        calc (2 : ℝ) ^ (k + 1 : ℕ) = 2 * (2 : ℝ) ^ k := by ring
          _ ≤ 2 * (|ξ| / φ.rIn) := by gcongr
          _ = (2 / φ.rIn) * |ξ| := by ring
      have hsq : ((2 : ℝ) ^ (k + 1 : ℕ)) ^ 2 ≤ (2 / φ.rIn) ^ 2 * (1 + |ξ| ^ 2) := by
        calc ((2 : ℝ) ^ (k + 1 : ℕ)) ^ 2 ≤ ((2 / φ.rIn) * |ξ|) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hpow 2
          _ = (2 / φ.rIn) ^ 2 * |ξ| ^ 2 := by ring
          _ ≤ (2 / φ.rIn) ^ 2 * (1 + |ξ| ^ 2) := by gcongr; linarith
      dsimp only [dw, W]
      have hdw_eq : (2 : ℝ) ^ (2 * s * ((k + 1 : ℕ) : ℝ)) = (((2 : ℝ) ^ (k + 1 : ℕ)) ^ 2) ^ s := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (k + 1 : ℕ)) 2, ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; ring
      rw [hdw_eq]
      calc (((2 : ℝ) ^ (k + 1 : ℕ)) ^ 2) ^ s
          ≤ ((2 / φ.rIn) ^ 2 * (1 + |ξ| ^ 2)) ^ s :=
            Real.rpow_le_rpow (by positivity) hsq hs
        _ = ((2 / φ.rIn) ^ 2) ^ s * (1 + |ξ| ^ 2) ^ s :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (2 / φ.rIn) ^ (2 * s) * (1 + |ξ| ^ 2) ^ s := by
            rw [← Real.rpow_natCast (2 / φ.rIn) 2,
              ← Real.rpow_mul (div_nonneg zero_le_two φ.rIn_pos.le), Nat.cast_ofNat]
        _ ≤ C_upper_wt * (1 + |ξ| ^ 2) ^ s :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) s)
  have hwt_lower : ∀ (j : ℕ) (ξ : ℝ), ψ j ξ ≠ 0 → W ξ ≤ C_lower_wt * dw j := by
    intro j ξ hne
    have hlt : |ξ| < (2 : ℝ) ^ j * φ.rOut := by
      by_contra hge; push Not at hge
      exact hne (φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
        (by simpa [Real.norm_eq_abs] using hge))
    have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
    have hsq : 1 + |ξ| ^ 2 ≤ (1 + φ.rOut ^ 2) * ((2 : ℝ) ^ j) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith
      have h2 : |ξ| ^ 2 ≤ ((2 : ℝ) ^ j * φ.rOut) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg ξ) hlt.le 2
      nlinarith
    have hdw_eq : (((2 : ℝ) ^ j) ^ 2) ^ s = dw j := by
      dsimp only [dw]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    calc W ξ = (1 + |ξ| ^ 2) ^ s := rfl
      _ ≤ ((1 + φ.rOut ^ 2) * ((2 : ℝ) ^ j) ^ 2) ^ s :=
          Real.rpow_le_rpow (by positivity) hsq hs
      _ = C_lower_wt * (((2 : ℝ) ^ j) ^ 2) ^ s :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = C_lower_wt * dw j := by rw [hdw_eq]
  set c : ℝ := ((L : ℝ) * C_lower_wt)⁻¹
  set C : ℝ := (L : ℝ) * Emax ^ 2 * C_upper_wt
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hE1 : (1 : ℝ) ≤ Emax := Real.one_le_exp (mul_nonneg (by positivity) φ.rOut_pos.le)
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos (by linarith) (by linarith))
  have hc_le_C : c ≤ C := by
    have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hEsq : (1 : ℝ) ≤ Emax ^ 2 := by nlinarith
    have hLE : (1 : ℝ) ≤ (L : ℝ) * Emax ^ 2 := by nlinarith
    exact hc1.trans (by dsimp only [C]; nlinarith)
  refine ⟨c, C, hc_pos, hc_le_C, fun u ↦ ?_⟩
  intro uC
  let F2 : ℝ → ℝ := fun ξ ↦ ‖(𝓕 uC : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2
  have hF2_nn : ∀ ξ : ℝ, 0 ≤ F2 ξ := fun _ ↦ sq_nonneg _
  have hint2 : Integrable F2 volume := (Lp.memLp (𝓕 uC)).norm.integrable_sq
  obtain ⟨hint_full, hnorm_u_sq⟩ := besselPotential_norm_sq_eq_fourier_integral hs u
  set a : ℕ → ℝ := fun j ↦ dw j * ‖poissonLPBlock φ j uC‖ ^ 2
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ mul_nonneg (hdw_nn j) (sq_nonneg _)
  have hterm_eq : ∀ j : ℕ, a j = ∫ ξ : ℝ, dw j * σ j ξ ^ 2 * F2 ξ := fun j ↦ by
    dsimp only [a, σ, ψ, F2]
    rw [norm_sq_poissonLPBlock_eq_integral φ j uC, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hterm_int : ∀ j : ℕ, Integrable (fun ξ : ℝ ↦ dw j * σ j ξ ^ 2 * F2 ξ) volume := fun j ↦ by
    refine (hint2.const_mul (dw j * Emax ^ 2)).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · have hcont : Continuous (fun ξ : ℝ ↦ dw j * σ j ξ ^ 2) :=
        continuous_const.mul (((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
          (φ.contDiff_inhomogeneousLittlewoodPaley j (n := 0)).continuous).pow 2)
      exact hcont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (𝓕 uC)).norm.pow 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hdw_nn j) (sq_nonneg _)) (hF2_nn ξ))]
      have h1 := hσ_sq j ξ; have h2 := hF2_nn ξ; have h3 := hdw_nn j
      gcongr
  have hsum_le : ∀ S : Finset ℕ, ∑ j ∈ S, a j ≤ C * ‖u‖ ^ 2 := by
    intro S
    simp_rw [hterm_eq]
    rw [← integral_finsetSum S fun j _ ↦ hterm_int j, hnorm_u_sq, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum S fun j _ ↦ hterm_int j)
      (hint_full.const_mul C) fun ξ ↦ ?_
    obtain ⟨t, ht_card, ht_zero⟩ := hfinite_nz ξ
    have hfilter : ∑ j ∈ S, dw j * σ j ξ ^ 2 * F2 ξ = ∑ j ∈ S ∩ t, dw j * σ j ξ ^ 2 * F2 ξ := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun j hjS hjnt ↦ ?_
      simp [σ, ht_zero j fun h ↦ hjnt (Finset.mem_inter.2 ⟨hjS, h⟩)]
    rw [hfilter]
    have hCnn : 0 ≤ C_upper_wt := zero_le_one.trans hCu
    have hWξ : 0 ≤ W ξ := hW_nn ξ
    have hFξ : 0 ≤ F2 ξ := hF2_nn ξ
    calc ∑ j ∈ S ∩ t, dw j * σ j ξ ^ 2 * F2 ξ
        ≤ ∑ _j ∈ S ∩ t, Emax ^ 2 * C_upper_wt * W ξ * F2 ξ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hψ0 : ψ j ξ = 0
          · simp only [σ, hψ0, mul_zero, zero_pow two_ne_zero, zero_mul]; positivity
          · have hmul : dw j * σ j ξ ^ 2 ≤ Emax ^ 2 * C_upper_wt * W ξ := by
              calc dw j * σ j ξ ^ 2 ≤ (C_upper_wt * W ξ) * Emax ^ 2 :=
                    mul_le_mul (hwt_upper j ξ hψ0) (hσ_sq j ξ) (sq_nonneg _) (by positivity)
                _ = Emax ^ 2 * C_upper_wt * W ξ := by ring
            exact mul_le_mul_of_nonneg_right hmul hFξ
      _ = ((S ∩ t).card : ℝ) * (Emax ^ 2 * C_upper_wt * W ξ * F2 ξ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (Emax ^ 2 * C_upper_wt * W ξ * F2 ξ) := by
          have hcard : ((S ∩ t).card : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans ht_card
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C * (W ξ * F2 ξ) := by dsimp only [C]; ring
  have hsumb : Summable a := summable_of_sum_le ha_nonneg hsum_le
  have htsum_upper : ∑' j : ℕ, a j ≤ C * ‖u‖ ^ 2 := hsumb.tsum_le_of_sum_le hsum_le
  have htsum_lower : c * ‖u‖ ^ 2 ≤ ∑' j : ℕ, a j := by
    have hpt_lower : ∀ ξ : ℝ, c * (W ξ * F2 ξ) ≤ ∑' j : ℕ, dw j * σ j ξ ^ 2 * F2 ξ := by
      intro ξ
      obtain ⟨t, ht_card, ht_zero⟩ := hfinite_nz ξ
      rw [tsum_eq_sum (s := t) fun j hj ↦ by simp [σ, ht_zero j hj]]
      have hsum_one : ∑ j ∈ t, ψ j ξ = 1 := by
        rw [← (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tsum_eq]
        exact (tsum_eq_sum fun j hj ↦ ht_zero j hj).symm
      have hcs : (1 : ℝ) ≤ (L : ℝ) * ∑ j ∈ t, ψ j ξ ^ 2 := by
        have h1 := sq_sum_le_card_mul_sum_sq (s := t) (f := fun j ↦ ψ j ξ)
        rw [hsum_one, one_pow] at h1
        have hcard : (t.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast ht_card
        exact h1.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hsum_wt : c * W ξ ≤ ∑ j ∈ t, dw j * σ j ξ ^ 2 := by
        have hstep : W ξ * ∑ j ∈ t, ψ j ξ ^ 2 ≤ C_lower_wt * ∑ j ∈ t, dw j * σ j ξ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hψ0 : ψ j ξ = 0
          · simp [σ, hψ0]
          · have hexp1 : (1 : ℝ) ≤ Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) :=
              Real.one_le_exp (by positivity)
            have hexp_sq : (1 : ℝ) ≤ Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) ^ 2 := by nlinarith
            calc W ξ * ψ j ξ ^ 2
                ≤ (C_lower_wt * dw j) * ψ j ξ ^ 2 :=
                  mul_le_mul_of_nonneg_right (hwt_lower j ξ hψ0) (sq_nonneg _)
              _ ≤ (C_lower_wt * dw j) *
                    (Real.exp (2 * π * ((2 : ℝ) ^ j)⁻¹ * |ξ|) ^ 2 * ψ j ξ ^ 2) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hexp_sq)
                    (mul_nonneg (by linarith) (hdw_nn j))
              _ = C_lower_wt * (dw j * σ j ξ ^ 2) := by dsimp only [σ]; ring
        have h2 : W ξ ≤ (L : ℝ) * C_lower_wt * ∑ j ∈ t, dw j * σ j ξ ^ 2 := by
          calc W ξ = W ξ * 1 := (mul_one _).symm
            _ ≤ W ξ * ((L : ℝ) * ∑ j ∈ t, ψ j ξ ^ 2) := mul_le_mul_of_nonneg_left hcs (hW_nn ξ)
            _ = (L : ℝ) * (W ξ * ∑ j ∈ t, ψ j ξ ^ 2) := by ring
            _ ≤ (L : ℝ) * (C_lower_wt * ∑ j ∈ t, dw j * σ j ξ ^ 2) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = (L : ℝ) * C_lower_wt * ∑ j ∈ t, dw j * σ j ξ ^ 2 := by ring
        dsimp only [c]
        rwa [inv_mul_le_iff₀ (mul_pos (by linarith) (by linarith))]
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsum_wt (hF2_nn ξ)
    have henn : ENNReal.ofReal (c * ‖u‖ ^ 2) ≤ ENNReal.ofReal (∑' j : ℕ, a j) := by
      rw [hnorm_u_sq, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hint_full.const_mul c)
          (.of_forall fun ξ ↦ mul_nonneg hc_pos.le (mul_nonneg (hW_nn ξ) (hF2_nn ξ))),
        ENNReal.ofReal_tsum_of_nonneg ha_nonneg hsumb]
      calc ∫⁻ ξ : ℝ, ENNReal.ofReal (c * (W ξ * F2 ξ))
          ≤ ∫⁻ ξ : ℝ, ∑' j : ℕ, ENNReal.ofReal (dw j * σ j ξ ^ 2 * F2 ξ) := by
            refine lintegral_mono fun ξ ↦ ?_
            obtain ⟨t, _, ht_zero⟩ := hfinite_nz ξ
            have hsumb_ξ : Summable (fun j : ℕ ↦ dw j * σ j ξ ^ 2 * F2 ξ) :=
              summable_of_ne_finset_zero (s := t) fun j hj ↦ by simp [σ, ht_zero j hj]
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun j ↦ mul_nonneg (mul_nonneg (hdw_nn j) (sq_nonneg _)) (hF2_nn ξ)) hsumb_ξ]
            exact ENNReal.ofReal_le_ofReal (hpt_lower ξ)
        _ = ∑' j : ℕ, ∫⁻ ξ : ℝ, ENNReal.ofReal (dw j * σ j ξ ^ 2 * F2 ξ) :=
            lintegral_tsum fun j ↦ (hterm_int j).aemeasurable.ennreal_ofReal
        _ = ∑' j : ℕ, ENNReal.ofReal (a j) := by
            congr 1; ext j
            rw [hterm_eq j, ← ofReal_integral_eq_lintegral_ofReal (hterm_int j)
              (.of_forall fun ξ ↦ mul_nonneg (mul_nonneg (hdw_nn j) (sq_nonneg _)) (hF2_nn ξ))]
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg ha_nonneg)).mp henn
  exact ⟨hsumb, htsum_lower, htsum_upper⟩

end SobolevEquivalence

/-! ### 4. Arbitrary-Order Off-Support Spatial Decay -/

section SpatialDecay

variable (φ : ContDiffBump (0 : ℝ))

private lemma contDiff_poissonLPSymbol_succ (k : ℕ) :
    ContDiff ℝ ∞ (fun ξ : ℝ ↦
      ((Real.exp (2 * π * ((2 : ℝ) ^ (k + 1))⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley (k + 1) ξ : ℝ) : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp ?_
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : |ξ| < (2 : ℝ) ^ k * φ.rIn
  · have hzero : (fun y : ℝ ↦
        Real.exp (2 * π * ((2 : ℝ) ^ (k + 1))⁻¹ * |y|) *
          φ.inhomogeneousLittlewoodPaley (k + 1) y) =ᶠ[𝓝 ξ] 0 := by
      have hopen : IsOpen {y : ℝ | |y| < (2 : ℝ) ^ k * φ.rIn} :=
        isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hξ] with y hy
      simp [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        (by simpa [Real.norm_eq_abs] using hy.le)]
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · push Not at hξ
    have hne : ξ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hξ
      linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) φ.rIn_pos]
    have habs_cd : ContDiffAt ℝ ∞ (fun y : ℝ ↦ |y|) ξ := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · refine contDiffAt_id.neg.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hneg] with y hy
        exact abs_of_neg hy
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt' (0 : ℝ)).mem_nhds hpos] with y hy
        exact abs_of_pos hy
    exact ((Real.contDiff_exp.contDiffAt.comp ξ (contDiffAt_const.mul habs_cd)).mul
      (φ.contDiff_inhomogeneousLittlewoodPaley (k + 1)).contDiffAt)

private lemma hasCompactSupport_poissonLPSymbol_succ (k : ℕ) :
    HasCompactSupport (fun ξ : ℝ ↦
      ((Real.exp (2 * π * ((2 : ℝ) ^ (k + 1))⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley (k + 1) ξ : ℝ) : ℂ)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) ((2 : ℝ) ^ (k + 1) * φ.rOut))
    fun ξ hξ ↦ ?_
  have hge : (2 : ℝ) ^ (k + 1) * φ.rOut ≤ ‖ξ‖ :=
    (not_le.1 (by simpa [mem_closedBall_zero_iff] using hξ)).le
  simp [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hge]

/-- For `j = k + 1 ≥ 1`, the Poisson-unsmoothed symbol
`σ_{k+1}(ξ) = exp (2π · 2^{-(k+1)} |ξ|) · ψ_{k+1}(ξ)` vanishes in a neighborhood of `0`, so it is
smooth and compactly supported, hence a Schwartz function. -/
def poissonLPSchwartzSymbolSucc (k : ℕ) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_poissonLPSymbol_succ φ k).toSchwartzMap
    (contDiff_poissonLPSymbol_succ φ k)

/-- Pointwise evaluation of `Fourier.poissonLPSchwartzSymbolSucc`. -/
@[simp] theorem poissonLPSchwartzSymbolSucc_apply (k : ℕ) (ξ : ℝ) :
    poissonLPSchwartzSymbolSucc φ k ξ =
      ((Real.exp (2 * π * ((2 : ℝ) ^ (k + 1))⁻¹ * |ξ|) *
        φ.inhomogeneousLittlewoodPaley (k + 1) ξ : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- The smooth Schwartz kernel `K^{\mathrm{P}}_{k+1} = 𝓕⁻ σ_{k+1}` of the `(k + 1)`-st
Poisson-unsmoothed dyadic block `g_{k+1}`. -/
@[expose] def poissonLPKernel (k : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (poissonLPSchwartzSymbolSucc φ k)

/-- Definitional unfolding of `Fourier.poissonLPKernel`. -/
theorem poissonLPKernel_def (k : ℕ) :
    poissonLPKernel φ k = 𝓕⁻ (poissonLPSchwartzSymbolSucc φ k) := rfl

private lemma fourierInv_dyadic_rescale (g₀ g : 𝓢(ℝ, ℂ)) (k : ℕ)
    (hsub : ∀ ξ : ℝ, g ξ = g₀ (((2 : ℝ) ^ k)⁻¹ * ξ)) (x : ℝ) :
    (𝓕⁻ g : 𝓢(ℝ, ℂ)) x = ((2 : ℝ) ^ k : ℂ) * (𝓕⁻ g₀ : 𝓢(ℝ, ℂ)) ((2 : ℝ) ^ k * x) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq', Real.fourierInv_eq']
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp_rw [hsub]
  have hchg := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (↑(2 * π * inner ℝ u ((2 : ℝ) ^ k * x)) * Complex.I) • g₀ u)
    (((2 : ℝ) ^ k)⁻¹)
  simp only [inv_inv, abs_of_pos h2k] at hchg
  rw [← Complex.ofReal_pow, ← Complex.real_smul, ← hchg]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp [h2k.ne']

/-- Exact dyadic rescaling of `poissonLPKernel k`: `K^P_{k+1}(x) = 2^k · K^P_1(2^k x)`. -/
theorem poissonLPKernel_apply_eq_rescale (k : ℕ) (x : ℝ) :
    poissonLPKernel φ k x = ((2 : ℝ) ^ k : ℂ) * poissonLPKernel φ 0 ((2 : ℝ) ^ k * x) :=
  fourierInv_dyadic_rescale (poissonLPSchwartzSymbolSucc φ 0)
    (poissonLPSchwartzSymbolSucc φ k) k (fun ξ ↦ by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [poissonLPSchwartzSymbolSucc_apply, poissonLPSchwartzSymbolSucc_apply,
        φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply, smul_eq_mul]
      congr 3
      rw [abs_mul, abs_inv, abs_of_pos h2k]
      have hpow : ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ 1)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
        rw [pow_succ, mul_inv, mul_comm, pow_one]
      rw [hpow]
      ring) x

/-- On `L²(ℝ, ℂ)`, `poissonLPBlock φ (k + 1) f` agrees a.e. with convolution against
`poissonLPKernel φ k`. -/
theorem poissonLPBlock_succ_ae_eq_integral (k : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    poissonLPBlock φ (k + 1) f =ᵐ[volume]
      fun x : ℝ ↦ ∫ y : ℝ, poissonLPKernel φ k (x - y) * f y := by
  have hsym : poissonLPSymbol φ (k + 1) = (poissonLPSchwartzSymbolSucc φ k).toLp ∞ := by
    apply Lp.ext
    filter_upwards [poissonLPSymbol_ae φ (k + 1),
      (poissonLPSchwartzSymbolSucc φ k).coeFn_toLp (p := ∞) ENNReal.top_ne_zero] with ξ h1 h2
    rw [h1, h2, poissonLPSchwartzSymbolSucc_apply]
  rw [poissonLPBlock_def, hsym]
  simpa only [poissonLPKernel_def, smul_eq_mul] using
    (poissonLPSchwartzSymbolSucc φ k).coeFn_fourierMultiplierCLM_toLp f

private lemma exists_schwartz_rescaled_conv_decay (K₀ : 𝓢(ℝ, ℂ)) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {R : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ y ∂(volume : Measure ℝ), R < |y| → f y = 0) →
      ∀ x : ℝ, R < |x| →
        ‖∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖ ≤
          C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * (|x| - R)) ^ M)) * ‖f‖ := by
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := K₀.decay 0 0
  obtain ⟨B₁, _, hB₁⟩ := K₀.decay 1 0
  obtain ⟨BM, _, hBM⟩ := K₀.decay M 0
  obtain ⟨BM1, _, hBM1⟩ := K₀.decay (M + 1) 0
  set B : ℝ := max (max B₀ B₁) (max BM BM1)
  have hB_pos : 0 < B := lt_of_lt_of_le (lt_of_lt_of_le hB₀_pos (le_max_left _ _)) (le_max_left _ _)
  have hK0_bd : ∀ u : ℝ,
      (1 + |u|) * (1 + (2 * |u|) ^ M) * ‖K₀ u‖ ≤ 4 * (2 : ℝ) ^ M * B := fun u ↦ by
    have h0 : ‖K₀ u‖ ≤ B := le_trans
      (by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hB₀ u)
      ((le_max_left _ _).trans (le_max_left _ _))
    have h1 : |u| * ‖K₀ u‖ ≤ B := le_trans
      (by simpa only [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB₁ u)
      ((le_max_right _ _).trans (le_max_left _ _))
    have hM : |u| ^ M * ‖K₀ u‖ ≤ B := le_trans
      (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hBM u)
      ((le_max_left _ _).trans (le_max_right _ _))
    have hM1 : |u| ^ (M + 1) * ‖K₀ u‖ ≤ B := le_trans
      (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hBM1 u)
      ((le_max_right _ _).trans (le_max_right _ _))
    have hexp : (1 + |u|) * (1 + (2 * |u|) ^ M) * ‖K₀ u‖ =
        ‖K₀ u‖ + |u| * ‖K₀ u‖ + (2 : ℝ) ^ M * (|u| ^ M * ‖K₀ u‖) +
          (2 : ℝ) ^ M * (|u| ^ (M + 1) * ‖K₀ u‖) := by rw [mul_pow, pow_succ]; ring
    have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ one_le_two
    rw [hexp]; nlinarith [h0, h1, hM, hM1, h2M, hB_pos]
  have hinv_le : ∀ u : ℝ, ((1 + |u|)⁻¹) ^ 2 ≤ (1 + u ^ 2)⁻¹ := fun u ↦ by
    rw [inv_pow]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [abs_nonneg u, show (1 + |u|) ^ 2 = 1 + 2 * |u| + u ^ 2 by rw [add_sq, sq_abs]; ring]
  have hint0 : Integrable (fun u : ℝ ↦ ((1 + |u|)⁻¹) ^ 2) volume :=
    integrable_inv_one_add_sq.mono'
      ((((continuous_const.add continuous_abs).inv₀
        fun u ↦ (add_pos_of_pos_of_nonneg zero_lt_one
          (abs_nonneg u)).ne').pow 2).aestronglyMeasurable)
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hinv_le u)
  have hL2_inv : ∫ u : ℝ, ((1 + |u|)⁻¹) ^ 2 ≤ π :=
    (integral_mono hint0 integrable_inv_one_add_sq hinv_le).trans_eq integral_univ_inv_one_add_sq
  set C : ℝ := 4 * (2 : ℝ) ^ M * B * Real.sqrt π
  refine ⟨C, by positivity, fun k R f hsupp x hx ↦ ?_⟩
  set d : ℝ := |x| - R
  have hd_pos : 0 < d := by linarith
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
  have hdist : ∀ y : ℝ, |y| ≤ R → d ≤ |x - y| := fun y hy ↦ by
    have htri : |x| ≤ |x - y| + |y| := by simpa only [sub_add_cancel] using abs_add_le (x - y) y
    linarith
  set g : ℝ → ℝ := fun y ↦ (1 + (2 : ℝ) ^ k * |x - y|)⁻¹
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id).abs)).inv₀
      fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h2k.le (abs_nonneg _))).ne'
  have hg_sq_int : Integrable (fun y : ℝ ↦ g y ^ 2) volume :=
    ((hint0.comp_mul_left' h2k.ne').comp_sub_left x).congr
      (.of_forall fun y ↦ by dsimp only [g]; rw [abs_mul, abs_of_pos h2k])
  have hg_sq_le : ∫ y : ℝ, g y ^ 2 ≤ ((2 : ℝ) ^ k)⁻¹ * π := by
    have hsub_eq : ∫ y : ℝ, g y ^ 2 = ∫ t : ℝ, ((1 + |(2 : ℝ) ^ k * t|)⁻¹) ^ 2 := by
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun t : ℝ ↦ ((1 + |(2 : ℝ) ^ k * t|)⁻¹) ^ 2) (volume : Measure ℝ) x]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [g]; rw [abs_mul, abs_of_pos h2k])
    rw [hsub_eq, Measure.integral_comp_mul_left (fun u : ℝ ↦ ((1 + |u|)⁻¹) ^ 2) ((2 : ℝ) ^ k),
      abs_of_pos (inv_pos.mpr h2k), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hL2_inv (by positivity)
  have hg_mem2 : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).2 hg_sq_int
  have hnorm_g : ‖hg_mem2.toLp g‖ ≤ Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [l2_norm_sq_eq_integral]
    refine (integral_congr_ae ?_).trans_le hg_sq_le
    filter_upwards [hg_mem2.coeFn_toLp] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs]
  set K_const : ℝ := 4 * (2 : ℝ) ^ M * B * ((2 : ℝ) ^ k / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M))
  have hae_bound : ∀ᵐ y ∂(volume : Measure ℝ),
      ‖(((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖ ≤ K_const * (g y * ‖f y‖) := by
    filter_upwards [hsupp] with y hy
    by_cases hyR : R < |y|
    · rw [hy hyR]; simp
    · push Not at hyR
      set u : ℝ := (2 : ℝ) ^ k * (x - y)
      have hu_abs : |u| = (2 : ℝ) ^ k * |x - y| := by dsimp only [u]; rw [abs_mul, abs_of_pos h2k]
      have h2u_ge : (2 : ℝ) ^ (k + 1) * d ≤ 2 * |u| := by
        rw [hu_abs, pow_succ]; nlinarith [hdist y hyR, h2k]
      have hden_le : 1 + ((2 : ℝ) ^ (k + 1) * d) ^ M ≤ 1 + (2 * |u|) ^ M := by gcongr
      have hK_le2 : ‖K₀ u‖ ≤ (4 * (2 : ℝ) ^ M * B / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) * g y := by
        calc ‖K₀ u‖ ≤ 4 * (2 : ℝ) ^ M * B / ((1 + |u|) * (1 + (2 * |u|) ^ M)) := by
              rw [le_div_iff₀ (by positivity)]; linarith [hK0_bd u]
          _ ≤ 4 * (2 : ℝ) ^ M * B / ((1 + |u|) * (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hden_le (by positivity))
          _ = (4 * (2 : ℝ) ^ M * B / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) * g y := by
              dsimp only [g]; rw [hu_abs, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
      calc (2 : ℝ) ^ k * ‖K₀ u‖ * ‖f y‖
          ≤ (2 : ℝ) ^ k *
              ((4 * (2 : ℝ) ^ M * B / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) * g y) * ‖f y‖ := by
            gcongr
        _ = K_const * (g y * ‖f y‖) := by dsimp only [K_const]; ring
  have hcs_int : ∫ y : ℝ, g y * ‖f y‖ ≤ Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) * ‖f‖ := by
    have h1 : ∫ y : ℝ, g y * ‖f y‖ =
        ⟪hg_mem2.toLp g, (Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem2.coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_f : ‖(Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)‖ = ‖f‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with y hy
      rw [hy, Real.norm_of_nonneg (norm_nonneg _)]
    have hinner := h1.trans_le ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    rw [hnorm_f] at hinner
    exact hinner.trans (mul_le_mul_of_nonneg_right hnorm_g (norm_nonneg f))
  have hint_lhs : Integrable (fun y : ℝ ↦
      (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y) volume := by
    have h1 : MemLp (fun t : ℝ ↦ K₀ ((2 : ℝ) ^ k * t)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm
        (K₀.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).2
        (((K₀.memLp 2 (by norm_num) volume).norm.integrable_sq).comp_mul_left' h2k.ne')
    exact ((h1.comp_measurePreserving (volume.measurePreserving_sub_left x)).const_mul
      ((2 : ℝ) ^ k : ℂ)).integrable_mul (Lp.memLp f)
  calc ‖∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖
      ≤ ∫ y : ℝ, ‖(((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, K_const * (g y * ‖f y‖) :=
        integral_mono_ae hint_lhs.norm ((hg_mem2.integrable_mul (Lp.memLp f).norm).const_mul _)
          hae_bound
    _ = K_const * ∫ y : ℝ, g y * ‖f y‖ := integral_const_mul _ _
    _ ≤ K_const * (Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hcs_int (by positivity)
    _ ≤ C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) * ‖f‖ := by
        have hsqrt_le : Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) ≤ Real.sqrt π :=
          Real.sqrt_le_sqrt (by nlinarith [inv_le_one_of_one_le₀ h2k_ge, Real.pi_pos])
        have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; nlinarith
        dsimp only [K_const, C]
        have h1 : 4 * (2 : ℝ) ^ M * B * ((2 : ℝ) ^ k / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) *
            (Real.sqrt (((2 : ℝ) ^ k)⁻¹ * π) * ‖f‖) ≤
            4 * (2 : ℝ) ^ M * B * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * d) ^ M)) *
              (Real.sqrt π * ‖f‖) := by gcongr
        linarith

private lemma one_add_rpow_le_two_mul_one_add_pow_ceil {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) :
    1 + t ^ M ≤ 2 * (1 + t ^ ⌈M⌉₊) := by
  by_cases ht1 : t ≤ 1
  · have hle1 : t ^ M ≤ 1 := Real.rpow_le_one ht ht1 hM
    have hnn : 0 ≤ t ^ ⌈M⌉₊ := pow_nonneg ht _
    linarith
  · push Not at ht1
    have hle : t ^ M ≤ t ^ ⌈M⌉₊ := by
      rw [← Real.rpow_natCast t ⌈M⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil M)
    have hnn : 0 ≤ t ^ ⌈M⌉₊ := pow_nonneg ht _
    linarith

private lemma exists_schwartz_rescaled_conv_decay_rpow (K₀ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {R : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ y ∂(volume : Measure ℝ), R < |y| → f y = 0) →
      ∀ x : ℝ, R < |x| →
        ‖∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖ ≤
          C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * (|x| - R)) ^ M)) * ‖f‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_schwartz_rescaled_conv_decay K₀ ⌈M⌉₊
  refine ⟨2 * C₀, by positivity, fun k R f hsupp x hx ↦ ?_⟩
  set t : ℝ := (2 : ℝ) ^ (k + 1) * (|x| - R)
  have ht : 0 < t := mul_pos (by positivity) (sub_pos.mpr hx)
  have hden := one_add_rpow_le_two_mul_one_add_pow_ceil hM ht.le
  have hfrac : (2 : ℝ) ^ (k + 1) / (1 + t ^ ⌈M⌉₊) ≤
      2 * ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) := by
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) * (1 + t ^ M) := by
          field_simp [(by positivity : (0 : ℝ) < 1 + t ^ M).ne']
      _ ≤ ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) * (2 * (1 + t ^ ⌈M⌉₊)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = 2 * ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) * (1 + t ^ ⌈M⌉₊) := by ring
  calc ‖∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * K₀ ((2 : ℝ) ^ k * (x - y))) * f y‖
      ≤ C₀ * ((2 : ℝ) ^ (k + 1) / (1 + t ^ ⌈M⌉₊)) * ‖f‖ := hbd k f hsupp x hx
    _ ≤ C₀ * (2 * ((2 : ℝ) ^ (k + 1) / (1 + t ^ M))) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hC₀.le) (norm_nonneg f)
    _ = (2 * C₀) * ((2 : ℝ) ^ (k + 1) / (1 + t ^ M)) * ‖f‖ := by ring

/-- **Arbitrary-order off-support spatial decay of Littlewood–Paley blocks.**
For any smooth bump `φ : ContDiffBump (0 : ℝ)` and real decay order `0 ≤ M`, there exists `C > 0`
(depending only on `φ` and `M`) such that for every `k : ℕ`, `R : ℝ`, `f ∈ L²(ℝ, ℂ)` vanishing
a.e. outside `[-R, R]`, and `x : ℝ` with `R < |x|`,
`‖∫ y, (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz (k + 1))) (x - y) * f y‖ ≤
  C * (2^{k+1} / (1 + (2^{k+1} * (|x| - R))^M)) * ‖f‖`. -/
theorem exists_norm_lpKernel_conv_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {R : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ y ∂(volume : Measure ℝ), R < |y| → f y = 0) →
      ∀ x : ℝ, R < |x| →
        ‖∫ y : ℝ, (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz (k + 1)) : 𝓢(ℝ, ℂ)) (x - y) *
            f y‖ ≤
          C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * (|x| - R)) ^ M)) * ‖f‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_schwartz_rescaled_conv_decay_rpow
    (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz 1) : 𝓢(ℝ, ℂ)) hM
  refine ⟨C, hC, fun k R f hsupp x hx ↦ ?_⟩
  have hcongr : (∫ y : ℝ,
      (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz (k + 1)) : 𝓢(ℝ, ℂ)) (x - y) * f y) =
      ∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) *
        (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz 1) : 𝓢(ℝ, ℂ)) ((2 : ℝ) ^ k * (x - y))) *
        f y := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have h1 := congrFun (φ.coe_fourierInv_inhomogeneousLittlewoodPaleySchwartz (k + 1)) (x - y)
    have h2 := congrFun (φ.coe_fourierInv_inhomogeneousLittlewoodPaleySchwartz 1)
      ((2 : ℝ) ^ k * (x - y))
    rw [h1, φ.fourierInv_inhomogeneousLittlewoodPaley_succ_apply k (x - y), smul_eq_mul, ← h2]
    simp [Module.finrank_self, Complex.real_smul]
  rw [hcongr]
  exact hbd k f hsupp x hx

/-- **Arbitrary-order off-support spatial decay of Poisson-unsmoothed Littlewood–Paley blocks.**
For any smooth bump `φ : ContDiffBump (0 : ℝ)` and real decay order `0 ≤ M`, there exists `C > 0`
(depending only on `φ` and `M`) such that for every `k : ℕ`, `R : ℝ`, `f ∈ L²(ℝ, ℂ)` vanishing
a.e. outside `[-R, R]`, and `x : ℝ` with `R < |x|`,
`‖∫ y, poissonLPKernel φ k (x - y) * f y‖ ≤ C * (2^{k+1} / (1 + (2^{k+1} * (|x| - R))^M)) * ‖f‖`. -/
theorem exists_norm_poissonLPKernel_conv_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) {R : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)),
      (∀ᵐ y ∂(volume : Measure ℝ), R < |y| → f y = 0) →
      ∀ x : ℝ, R < |x| →
        ‖∫ y : ℝ, poissonLPKernel φ k (x - y) * f y‖ ≤
          C * ((2 : ℝ) ^ (k + 1) / (1 + ((2 : ℝ) ^ (k + 1) * (|x| - R)) ^ M)) * ‖f‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_schwartz_rescaled_conv_decay_rpow (poissonLPKernel φ 0) hM
  refine ⟨C, hC, fun k R f hsupp x hx ↦ ?_⟩
  have hcongr : (∫ y : ℝ, poissonLPKernel φ k (x - y) * f y) =
      ∫ y : ℝ, (((2 : ℝ) ^ k : ℂ) * poissonLPKernel φ 0 ((2 : ℝ) ^ k * (x - y))) * f y :=
    integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [poissonLPKernel_apply_eq_rescale])
  rw [hcongr]
  exact hbd k f hsupp x hx

end SpatialDecay

end Fourier
