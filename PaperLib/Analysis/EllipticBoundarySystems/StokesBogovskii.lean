/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesCausal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.RieszTransform.Basic
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Half-Space Bogovskii Right Inverse for Tangential Difference Quotients

Constructs an explicit causal Fourier-multiplier Bogovskii right inverse on the upper half-space
`H = normalHalfSpace 0 ⊆ WithLp 2 (ℝ × E)` for tangential difference quotients
`D_τ^h p = lpTangentialDiffQuot τ h p`.

The key symbols on `(τ₀, ξ') ∈ WithLp 2 (ℝ × E)` are
- `m_n(τ₀, ξ') = ((exp(2πi h ⟪τ, ξ'⟫) - 1) / h) / (2πi τ₀ + 2π ‖ξ'‖)`,
- `m_i(τ₀, ξ') = (-i ⟪ξ', b_i⟫ / ‖ξ'‖) * m_n(τ₀, ξ')`,

whose normal factor `(2πi τ₀ + 2π ‖ξ'‖)⁻¹` is causal by
`fourierMultiplierCLM_re_vanishes_off_normalHalfSpace`. Extending `p` by zero to the lower
half-space therefore produces a whole-space `H¹` vector field vanishing a.e. on `{t < 0}`, which
restricts to `W1p0 volume H 2` with divergence equal to `D_τ^h p` and sharp `L²`/`H¹` norm bounds.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace FourierTransform Real
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap FourierTransform

namespace TauCeti.PDE

section HalfSpaceBogovskii

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def bogDenom (ξ : WithLp 2 (ℝ × E)) : ℂ :=
  2 * (π : ℂ) * Complex.I * (ξ.fst : ℂ) + 2 * (π : ℂ) * (‖ξ.snd‖ : ℂ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_bogDenom_sq (ξ : WithLp 2 (ℝ × E)) :
    ‖bogDenom ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
  have hre : (bogDenom ξ).re = 2 * π * ‖ξ.snd‖ := by simp [bogDenom]
  have him : (bogDenom ξ).im = 2 * π * ξ.fst := by simp [bogDenom]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hnorm : ‖ξ‖ ^ 2 = ξ.fst ^ 2 + ‖ξ.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [hnorm]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_bogDenom (ξ : WithLp 2 (ℝ × E)) :
    ‖bogDenom ξ‖ = 2 * π * ‖ξ‖ := by
  have h1 := norm_bogDenom_sq ξ
  have h2 : ‖bogDenom ξ‖ ^ 2 = (2 * π * ‖ξ‖) ^ 2 := by rw [h1]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma bogDenom_ne_zero {ξ : WithLp 2 (ℝ × E)} (hξ : ξ ≠ 0) : bogDenom ξ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_bogDenom]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (norm_ne_zero_iff.2 hξ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma two_pi_norm_snd_le_norm_bogDenom (ξ : WithLp 2 (ℝ × E)) :
    2 * π * ‖ξ.snd‖ ≤ ‖bogDenom ξ‖ := by
  rw [norm_bogDenom]
  have h : ‖ξ.snd‖ ≤ ‖ξ‖ := by
    have hsq : ‖ξ.snd‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖ξ.fst‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact mul_le_mul_of_nonneg_left h (by positivity)

private def bogSymN (τ : E) (h : ℝ) (ξ : WithLp 2 (ℝ × E)) : ℂ :=
  ((Complex.exp (2 * (π : ℂ) * Complex.I * ((h * ⟪τ, ξ.snd⟫_ℝ : ℝ) : ℂ)) - 1) / (h : ℂ)) /
    bogDenom ξ

private lemma measurable_bogSymN (τ : E) (h : ℝ) : Measurable (bogSymN τ h) := by
  unfold bogSymN bogDenom
  have hsnd : Measurable (fun ξ : WithLp 2 (ℝ × E) => ξ.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd.measurable
  have hfst : Measurable (fun ξ : WithLp 2 (ℝ × E) => ξ.fst) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst.measurable
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_bogSymN_le (τ : E) (h : ℝ) (ξ : WithLp 2 (ℝ × E)) :
    ‖bogSymN τ h ξ‖ ≤ ‖τ‖ := by
  unfold bogSymN
  by_cases h0 : ξ.snd = 0
  · simp [h0, norm_nonneg τ]
  · rcases eq_or_ne h 0 with rfl | hh
    · simp [norm_nonneg τ]
    · have hθ : ‖Complex.exp (2 * (π : ℂ) * Complex.I * ((h * ⟪τ, ξ.snd⟫_ℝ : ℝ) : ℂ)) - 1‖ ≤
          2 * π * |h| * ‖τ‖ * ‖ξ.snd‖ := by
        have heq : 2 * (π : ℂ) * Complex.I * ((h * ⟪τ, ξ.snd⟫_ℝ : ℝ) : ℂ) =
            Complex.I * ((2 * π * (h * ⟪τ, ξ.snd⟫_ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq]
        calc ‖Complex.exp (Complex.I * ((2 * π * (h * ⟪τ, ξ.snd⟫_ℝ) : ℝ) : ℂ)) - 1‖
            ≤ ‖2 * π * (h * ⟪τ, ξ.snd⟫_ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
          _ = 2 * π * |h| * |⟪τ, ξ.snd⟫_ℝ| := by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
                abs_of_pos Real.pi_pos]
              ring
          _ ≤ 2 * π * |h| * (‖τ‖ * ‖ξ.snd‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm τ ξ.snd) (by positivity)
          _ = 2 * π * |h| * ‖τ‖ * ‖ξ.snd‖ := by ring
      have hden_pos : 0 < 2 * π * ‖ξ.snd‖ :=
        mul_pos (by positivity) (norm_pos_iff.2 h0)
      have hden_le : 2 * π * ‖ξ.snd‖ ≤ ‖bogDenom ξ‖ := two_pi_norm_snd_le_norm_bogDenom ξ
      have hb_pos : 0 < ‖bogDenom ξ‖ := hden_pos.trans_le hden_le
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs]
      calc ‖Complex.exp _ - 1‖ / |h| / ‖bogDenom ξ‖
          ≤ (2 * π * |h| * ‖τ‖ * ‖ξ.snd‖) / |h| / (2 * π * ‖ξ.snd‖) := by gcongr
        _ = ‖τ‖ := by
            have habs : |h| ≠ 0 := abs_ne_zero.2 hh
            have hns : ‖ξ.snd‖ ≠ 0 := norm_ne_zero_iff.2 h0
            have hpi : (2 * π) ≠ 0 := by positivity
            field_simp

private def bogGradSymN (w : WithLp 2 (ℝ × E)) (ξ : WithLp 2 (ℝ × E)) : ℂ :=
  (2 * (π : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) / bogDenom ξ

private lemma measurable_bogGradSymN (w : WithLp 2 (ℝ × E)) : Measurable (bogGradSymN w) := by
  unfold bogGradSymN bogDenom
  have hsnd : Measurable (fun ξ : WithLp 2 (ℝ × E) => ξ.snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd.measurable
  have hfst : Measurable (fun ξ : WithLp 2 (ℝ × E) => ξ.fst) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst.measurable
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_bogGradSymN_le (w ξ : WithLp 2 (ℝ × E)) :
    ‖bogGradSymN w ξ‖ ≤ ‖w‖ := by
  unfold bogGradSymN
  by_cases h0 : ξ = 0
  · simp [h0, norm_nonneg w]
  · rw [norm_div, norm_bogDenom]
    have hnum : ‖2 * (π : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)‖ = 2 * π * |⟪ξ, w⟫_ℝ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hnum]
    have hpos : 0 < 2 * π * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 h0)
    rw [div_le_iff₀ hpos]
    calc 2 * π * |⟪ξ, w⟫_ℝ|
        ≤ 2 * π * (‖ξ‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ w) (by positivity)
      _ = ‖w‖ * (2 * π * ‖ξ‖) := by ring

private lemma norm_ofRealCLM_compLpL (f : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))) :
    ‖Complex.ofRealCLM.compLpL 2 volume f‖ = ‖f‖ := by
  have hsq : ‖Complex.ofRealCLM.compLpL 2 volume f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (μ := volume) f] with x hx
    rw [hx]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private def bogMkGrad {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (d₀ : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (d' : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))) :
    Lp (WithLp 2 (ℝ × E)) 2 (volume : Measure (WithLp 2 (ℝ × E))) :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 (1, (0 : E)))).compLpL 2 volume d₀ +
    ∑ i : ι, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (WithLp.toLp 2 ((0 : ℝ), b i))).compLpL 2 volume (d' i)

private lemma bogMkGrad_ae {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (d₀ : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (d' : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))) :
    (bogMkGrad b d₀ d' : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume]
      fun x => d₀ x • WithLp.toLp 2 (1, (0 : E)) +
        ∑ i : ι, d' i x • WithLp.toLp 2 ((0 : ℝ), b i) := by
  unfold bogMkGrad
  let termT : ι → Lp (WithLp 2 (ℝ × E)) 2 (volume : Measure (WithLp 2 (ℝ × E))) := fun i =>
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (WithLp.toLp 2 ((0 : ℝ), b i))).compLpL 2 volume (d' i)
  have hsum : ((∑ i : ι, termT i : Lp (WithLp 2 (ℝ × E)) 2 volume) :
      WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume]
      fun x => ∑ i : ι, d' i x • WithLp.toLp 2 ((0 : ℝ), b i) := by
    have h1 := Lp.coeFn_finsetSum (Finset.univ : Finset ι) termT
    have h2 : ∀ᵐ x ∂volume, ∀ i ∈ (Finset.univ : Finset ι),
        (termT i : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) x =
          d' i x • WithLp.toLp 2 ((0 : ℝ), b i) :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ =>
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (WithLp.toLp 2 ((0 : ℝ), b i))).coeFn_compLpL (μ := volume) (d' i)).mono fun x hx => by
            simpa [termT] using hx
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => hx2 i hi
  filter_upwards [Lp.coeFn_add
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (WithLp.toLp 2 ((1 : ℝ), (0 : E)))).compLpL 2 volume d₀)
      (∑ i : ι, termT i),
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ((1 : ℝ), (0 : E)))).coeFn_compLpL
      (μ := volume) d₀, hsum] with x hadd h0 hs
  change (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (WithLp.toLp 2 ((1 : ℝ), (0 : E)))).compLpL 2 volume d₀ +
      ∑ i : ι, termT i : Lp (WithLp 2 (ℝ × E)) 2 volume) :
      WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) x = _
  rw [hadd, Pi.add_apply, h0, hs]
  simp

private lemma bogMkGrad_norm_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (d₀ : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (d' : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))) :
    ‖bogMkGrad b d₀ d'‖ ^ 2 = ‖d₀‖ ^ 2 + ∑ i : ι, ‖d' i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hpt : ∀ᵐ x ∂volume,
      ⟪bogMkGrad b d₀ d' x, bogMkGrad b d₀ d' x⟫_ℝ = (d₀ x) ^ 2 + ∑ i : ι, (d' i x) ^ 2 := by
    filter_upwards [bogMkGrad_ae b d₀ d'] with x hx
    rw [hx, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
    let pfst : WithLp 2 (ℝ × E) →ₗ[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ E).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
    let psnd : WithLp 2 (ℝ × E) →ₗ[ℝ] E :=
      (ContinuousLinearMap.snd ℝ ℝ E).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
    have hfst : (d₀ x • WithLp.toLp 2 ((1 : ℝ), (0 : E)) +
        ∑ i : ι, d' i x • WithLp.toLp 2 ((0 : ℝ), b i)).fst = d₀ x := by
      change pfst (d₀ x • WithLp.toLp 2 ((1 : ℝ), (0 : E)) +
        ∑ i : ι, d' i x • WithLp.toLp 2 ((0 : ℝ), b i)) = d₀ x
      rw [map_add, map_sum]
      simp [pfst]
    have hsnd : (d₀ x • WithLp.toLp 2 ((1 : ℝ), (0 : E)) +
        ∑ i : ι, d' i x • WithLp.toLp 2 ((0 : ℝ), b i)).snd = ∑ i : ι, d' i x • b i := by
      change psnd (d₀ x • WithLp.toLp 2 ((1 : ℝ), (0 : E)) +
        ∑ i : ι, d' i x • WithLp.toLp 2 ((0 : ℝ), b i)) = ∑ i : ι, d' i x • b i
      rw [map_add, map_sum]
      simp [psnd]
    rw [hfst, hsnd, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    classical
    have hterm : ∀ j, ⟪d' j x • b j, d' i x • b i⟫_ℝ =
        if j = i then (d' i x) ^ 2 else 0 := fun j => by
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal j i]
      split_ifs with hji
      · subst hji; simp [sq]
      · simp
    simp [hterm]
  rw [integral_congr_ae hpt, integral_add (Lp.memLp d₀).integrable_sq
      (integrable_finsetSum _ fun i _ => (Lp.memLp (d' i)).integrable_sq),
    integral_finsetSum _ fun i _ => (Lp.memLp (d' i)).integrable_sq]
  have hsq : ∀ f : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))), ∫ x, (f x) ^ 2 = ‖f‖ ^ 2 :=
    fun f => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [sq]
  simp [hsq]

private lemma bogMkGrad_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (d₀ : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (d' : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (w : WithLp 2 (ℝ × E)) :
    ∀ᵐ x ∂volume, ⟪bogMkGrad b d₀ d' x, w⟫_ℝ = d₀ x * w.fst + ∑ i, d' i x * ⟪b i, w.snd⟫_ℝ := by
  filter_upwards [bogMkGrad_ae b d₀ d'] with x hx
  rw [hx, inner_add_left, inner_smul_left, sum_inner]
  have he0w : ⟪WithLp.toLp 2 (1, (0 : E)), w⟫_ℝ = w.fst := by
    rw [WithLp.prod_inner_apply]; simp
  have heTw : ∀ i, ⟪d' i x • WithLp.toLp 2 ((0 : ℝ), b i), w⟫_ℝ = d' i x * ⟪b i, w.snd⟫_ℝ :=
    fun i => by rw [inner_smul_left, WithLp.prod_inner_apply]; simp
  simp [he0w, heTw]

private lemma bogGrad_expand {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (r : WithLp 2 (ℝ × E) → ℂ)
    (g : WithLp 2 (ℝ × E) → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (hg : ∀ w, (g w : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] fun ξ => r ξ * bogGradSymN w ξ)
    (qC : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (w : WithLp 2 (ℝ × E)) :
    ∀ᵐ x ∂volume,
      (Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (g w) qC)) x =
        w.fst * (Complex.reCLM.compLpL 2 volume
          (Lp.fourierMultiplierCLM ℂ (g (WithLp.toLp 2 (1, (0 : E)))) qC)) x +
        ∑ j : ι, ⟪b j, w.snd⟫_ℝ * (Complex.reCLM.compLpL 2 volume
          (Lp.fourierMultiplierCLM ℂ (g (WithLp.toLp 2 ((0 : ℝ), b j))) qC)) x := by
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
  let eT : ι → WithLp 2 (ℝ × E) := fun j => WithLp.toLp 2 ((0 : ℝ), b j)
  let d : WithLp 2 (ℝ × E) → Lp ℝ 2 volume := fun u =>
    Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (g u) qC)
  have hg_eq : g w = (w.fst : ℂ) • g e₀ + ∑ j, (⟪b j, w.snd⟫_ℝ : ℂ) • g (eT j) := by
    apply Lp.ext
    have hsum := Lp.coeFn_finsetSum (Finset.univ : Finset ι)
      (fun j => (⟪b j, w.snd⟫_ℝ : ℂ) • g (eT j))
    have hterms : ∀ᵐ ξ ∂volume, ∀ j ∈ (Finset.univ : Finset ι),
        (((⟪b j, w.snd⟫_ℝ : ℂ) • g (eT j) : Lp ℂ ∞ volume) : WithLp 2 (ℝ × E) → ℂ) ξ =
          (⟪b j, w.snd⟫_ℝ : ℂ) * (r ξ * bogGradSymN (eT j) ξ) :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun j _ => by
        filter_upwards [Lp.coeFn_smul (⟪b j, w.snd⟫_ℝ : ℂ) (g (eT j)), hg (eT j)] with ξ h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [hg w,
      Lp.coeFn_add ((w.fst : ℂ) • g e₀) (∑ j : ι, (⟪b j, w.snd⟫_ℝ : ℂ) • g (eT j)),
      Lp.coeFn_smul (w.fst : ℂ) (g e₀), hg e₀, hsum, hterms] with ξ h1 hadd hsm0 h0 hs ht
    rw [h1, hadd]
    change r ξ * bogGradSymN w ξ =
      ((w.fst : ℂ) • g e₀ : Lp ℂ ∞ volume) ξ +
      (∑ j : ι, (⟪b j, w.snd⟫_ℝ : ℂ) • g (eT j) : Lp ℂ ∞ volume) ξ
    rw [hsm0, Pi.smul_apply, h0, hs, Finset.sum_apply, Finset.sum_congr rfl fun j hj => ht j hj]
    unfold bogGradSymN
    have hinner : ⟪ξ, w⟫_ℝ = w.fst * ⟪ξ, e₀⟫_ℝ + ∑ j, ⟪b j, w.snd⟫_ℝ * ⟪ξ, eT j⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      have hbe : ∑ j, ⟪b j, w.snd⟫_ℝ * ⟪ξ.snd, b j⟫_ℝ = ⟪ξ.snd, w.snd⟫_ℝ := by
        have := b.sum_inner_mul_inner ξ.snd w.snd
        simpa [mul_comm] using this
      simp only [WithLp.prod_inner_apply, e₀, eT, RCLike.inner_apply, conj_trivial]
      simp [mul_comm, ← hbe]
    simp only [smul_eq_mul, ← mul_assoc]
    rw [hinner]
    push_cast
    simp only [add_div, Finset.sum_div, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hd_eq : d w = w.fst • d e₀ + ∑ j, ⟪b j, w.snd⟫_ℝ • d (eT j) := by
    simp only [d, hg_eq, Lp.fourierMultiplierCLM_add, Lp.fourierMultiplierCLM_sum,
      Lp.fourierMultiplierCLM_smul, add_apply, sum_apply, smul_apply, map_add, map_sum]
    congr 1
    · have hc : (w.fst : ℂ) • Lp.fourierMultiplierCLM ℂ (g e₀) qC =
          w.fst • Lp.fourierMultiplierCLM ℂ (g e₀) qC := (Complex.coe_smul _ _).symm
      rw [hc, map_smul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hc : (⟪b j, w.snd⟫_ℝ : ℂ) • Lp.fourierMultiplierCLM ℂ (g (eT j)) qC =
          ⟪b j, w.snd⟫_ℝ • Lp.fourierMultiplierCLM ℂ (g (eT j)) qC := (Complex.coe_smul _ _).symm
      rw [hc, map_smul]
  have hsum := Lp.coeFn_finsetSum (Finset.univ : Finset ι) (fun j => ⟪b j, w.snd⟫_ℝ • d (eT j))
  have hterms : ∀ᵐ x ∂volume, ∀ j ∈ (Finset.univ : Finset ι),
      ((⟪b j, w.snd⟫_ℝ • d (eT j) : Lp ℝ 2 volume) : WithLp 2 (ℝ × E) → ℝ) x =
        ⟪b j, w.snd⟫_ℝ * d (eT j) x :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun j _ =>
      (Lp.coeFn_smul ⟪b j, w.snd⟫_ℝ (d (eT j))).mono fun x hx => by
        rw [hx, Pi.smul_apply, smul_eq_mul]
  change ∀ᵐ x ∂volume, d w x = w.fst * d e₀ x + ∑ j, ⟪b j, w.snd⟫_ℝ * d (eT j) x
  rw [hd_eq]
  filter_upwards [Lp.coeFn_add (w.fst • d e₀) (∑ j, ⟪b j, w.snd⟫_ℝ • d (eT j)),
    Lp.coeFn_smul w.fst (d e₀), hsum, hterms] with x hadd hsm0 hs ht
  rw [hadd]
  change (w.fst • d e₀ : Lp ℝ 2 volume) x +
      (∑ j, ⟪b j, w.snd⟫_ℝ • d (eT j) : Lp ℝ 2 volume) x = _
  rw [hsm0, Pi.smul_apply, smul_eq_mul, hs, Finset.sum_apply,
    Finset.sum_congr rfl fun j hj => ht j hj]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma bogRiesz_sum_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (ξ' : E) :
    ∑ i : ι, ‖rieszSymbol (b i) ξ'‖ ^ 2 ≤ 1 := by
  rcases eq_or_ne ξ' 0 with rfl | hξ'
  · simp
  · have hsq : ∑ i : ι, ⟪ξ', b i⟫_ℝ ^ 2 = ‖ξ'‖ ^ 2 := by
      have h := b.sum_inner_mul_inner ξ' ξ'
      rw [real_inner_self_eq_norm_sq] at h
      simpa only [real_inner_comm (b _), ← sq] using h
    have hterm : ∀ i : ι, ‖rieszSymbol (b i) ξ'‖ ^ 2 = ⟪ξ', b i⟫_ℝ ^ 2 / ‖ξ'‖ ^ 2 := fun i => by
      rw [rieszSymbol_apply, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, div_pow]
    simp_rw [hterm, ← Finset.sum_div, hsq]
    rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ'))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma bogGradSym_sum_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ξ : WithLp 2 (ℝ × E)) :
    ‖bogGradSymN (WithLp.toLp 2 (1, (0 : E))) ξ‖ ^ 2 +
      ∑ j : ι, ‖bogGradSymN (WithLp.toLp 2 ((0 : ℝ), b j)) ξ‖ ^ 2 ≤ 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [bogGradSymN]
  · have hterm : ∀ w : WithLp 2 (ℝ × E),
        ‖bogGradSymN w ξ‖ ^ 2 = (2 * π) ^ 2 * ⟪ξ, w⟫_ℝ ^ 2 / ((2 * π) ^ 2 * ‖ξ‖ ^ 2) :=
      fun w => by
        rw [bogGradSymN, norm_div, div_pow, norm_bogDenom_sq]
        have hnum : ‖2 * (π : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)‖ ^ 2 =
            (2 * π) ^ 2 * ⟪ξ, w⟫_ℝ ^ 2 := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one, abs_of_pos Real.pi_pos, mul_pow, sq_abs]
        rw [hnum]
    simp_rw [hterm, ← Finset.sum_div, ← add_div, ← Finset.mul_sum, ← mul_add]
    have hinner0 : ⟪ξ, WithLp.toLp 2 (1, (0 : E))⟫_ℝ = ξ.fst := by
      rw [WithLp.prod_inner_apply]; simp
    have hinnerT : ∀ j, ⟪ξ, WithLp.toLp 2 ((0 : ℝ), b j)⟫_ℝ = ⟪ξ.snd, b j⟫_ℝ := fun j => by
      rw [WithLp.prod_inner_apply]; simp
    have hpyth : ξ.fst ^ 2 + ∑ j : ι, ⟪ξ.snd, b j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
      have hsq : ∑ j : ι, ⟪ξ.snd, b j⟫_ℝ ^ 2 = ‖ξ.snd‖ ^ 2 := by
        have h := b.sum_inner_mul_inner ξ.snd ξ.snd
        rw [real_inner_self_eq_norm_sq] at h
        simpa only [real_inner_comm (b _), ← sq] using h
      rw [hsq, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    rw [hinner0]
    simp_rw [hinnerT]
    rw [hpyth, div_self (mul_ne_zero (by positivity) (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma bogDiv_sym_pointwise {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {ξ : WithLp 2 (ℝ × E)} (hsnd : ξ.snd ≠ 0) :
    bogGradSymN (WithLp.toLp 2 (1, (0 : E))) ξ +
      ∑ i : ι, rieszSymbol (b i) ξ.snd * bogGradSymN (WithLp.toLp 2 ((0 : ℝ), b i)) ξ = 1 := by
  have hξ0 : ξ ≠ 0 := fun h => hsnd (by simp [h])
  have hinner0 : ⟪ξ, WithLp.toLp 2 (1, (0 : E))⟫_ℝ = ξ.fst := by
    rw [WithLp.prod_inner_apply]; simp
  have hinnerT : ∀ i, ⟪ξ, WithLp.toLp 2 ((0 : ℝ), b i)⟫_ℝ = ⟪ξ.snd, b i⟫_ℝ := fun i => by
    rw [WithLp.prod_inner_apply]; simp
  have hsumR : ∑ i : ι,
      rieszSymbol (b i) ξ.snd * (2 * (π : ℂ) * Complex.I * (⟪ξ.snd, b i⟫_ℝ : ℂ)) =
      2 * (π : ℂ) * (‖ξ.snd‖ : ℂ) := by
    have hsq : ∑ i : ι, ⟪ξ.snd, b i⟫_ℝ ^ 2 = ‖ξ.snd‖ ^ 2 := by
      have h := b.sum_inner_mul_inner ξ.snd ξ.snd
      rw [real_inner_self_eq_norm_sq] at h
      simpa only [real_inner_comm (b _), ← sq] using h
    have hns : (‖ξ.snd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hsnd)
    calc ∑ i : ι, rieszSymbol (b i) ξ.snd * (2 * (π : ℂ) * Complex.I * (⟪ξ.snd, b i⟫_ℝ : ℂ))
        = ∑ i : ι, (2 * (π : ℂ) / (‖ξ.snd‖ : ℂ)) * ((⟪ξ.snd, b i⟫_ℝ : ℂ) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [rieszSymbol_apply]
          push_cast
          have hII : -Complex.I * Complex.I = 1 := by simp
          calc -Complex.I * ((⟪ξ.snd, b i⟫_ℝ : ℂ) / (‖ξ.snd‖ : ℂ)) *
                (2 * (π : ℂ) * Complex.I * (⟪ξ.snd, b i⟫_ℝ : ℂ))
              = (-Complex.I * Complex.I) * (2 * (π : ℂ) / (‖ξ.snd‖ : ℂ)) *
                ((⟪ξ.snd, b i⟫_ℝ : ℂ) ^ 2) := by ring
            _ = (2 * (π : ℂ) / (‖ξ.snd‖ : ℂ)) * ((⟪ξ.snd, b i⟫_ℝ : ℂ) ^ 2) := by
                rw [hII, one_mul]
      _ = (2 * (π : ℂ) / (‖ξ.snd‖ : ℂ)) * ∑ i : ι, ((⟪ξ.snd, b i⟫_ℝ : ℂ) ^ 2) := by
          rw [Finset.mul_sum]
      _ = (2 * (π : ℂ) / (‖ξ.snd‖ : ℂ)) * ((‖ξ.snd‖ : ℂ) ^ 2) := by
          congr 1; exact_mod_cast hsq
      _ = 2 * (π : ℂ) * (‖ξ.snd‖ : ℂ) := by field_simp
  simp only [bogGradSymN, hinner0, hinnerT, ← mul_div_assoc, ← Finset.sum_div, ← add_div, hsumR]
  exact div_self (bogDenom_ne_zero hξ0)

private lemma bogMkW1p {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (m : Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (g : WithLp 2 (ℝ × E) → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (r : WithLp 2 (ℝ × E) → ℂ)
    (hg : ∀ w, (g w : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] fun ξ => r ξ * bogGradSymN w ξ)
    (pC qC : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (hrel : ∀ w, ∀ᵐ ξ ∂volume,
      (2 * (π : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) * (m ξ * (𝓕 pC : Lp ℂ 2 volume) ξ) =
        g w ξ * (𝓕 qC : Lp ℂ 2 volume) ξ) :
    HasWeakFDerivOn (volume : Measure (WithLp 2 (ℝ × E))) ⊤
      (Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ m pC))
      (fun x => innerSL ℝ (bogMkGrad b
        (Complex.reCLM.compLpL 2 volume
          (Lp.fourierMultiplierCLM ℂ (g (WithLp.toLp 2 (1, (0 : E)))) qC))
        (fun j => Complex.reCLM.compLpL 2 volume
          (Lp.fourierMultiplierCLM ℂ (g (WithLp.toLp 2 ((0 : ℝ), b j))) qC)) x)) := by
  refine hasWeakFDerivOn_iff.2 fun w => ?_
  refine (weakLineDeriv_re_fourierMultiplierCLM m (g w) pC qC w (hrel w)).congr_ae_deriv ?_
  rw [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [bogGrad_expand b r g hg qC w,
    bogMkGrad_inner b
      (Complex.reCLM.compLpL 2 volume
        (Lp.fourierMultiplierCLM ℂ (g (WithLp.toLp 2 (1, (0 : E)))) qC))
      (fun j => Complex.reCLM.compLpL 2 volume
        (Lp.fourierMultiplierCLM ℂ (g (WithLp.toLp 2 ((0 : ℝ), b j))) qC)) w] with x h1 h2
  simp only [innerSL_apply_apply]
  rw [h1, h2]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def bogExt0 :
    Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (id : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
    ⟨measurable_id, by simp⟩).comp
    (extendByZeroLpₗᵢ ℝ volume
      (normalHalfSpace (E := E) 0).isOpen.measurableSet.nullMeasurableSet (subset_univ _))

private lemma bogExt0_ae
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    (bogExt0 p : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator p := by
  have hmp : MeasurePreserving (id : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      volume (volume.restrict univ) := ⟨measurable_id, by simp⟩
  have hnull : NullMeasurableSet
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) volume :=
    (normalHalfSpace (E := E) 0).isOpen.measurableSet.nullMeasurableSet
  have h1 : (bogExt0 p : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume]
      (extendByZeroLpₗᵢ ℝ volume hnull (subset_univ _) p : WithLp 2 (ℝ × E) → ℝ) :=
    Lp.coeFn_compMeasurePreserving (extendByZeroLpₗᵢ ℝ volume hnull (subset_univ _) p) hmp
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
    (coeFn_extendByZeroLpₗᵢ ℝ hnull (subset_univ _) p)
  exact h1.trans h2

private lemma bog_exists_zero
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (τ : E) {h : ℝ} (hh : h = 0)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∃ (φ₀ : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
      (φ' : ι → W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      (∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        ⟪WithLp.toLp 2 (1, (0 : E)),
            W1p.gradient (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2) x⟫_ℝ +
          ∑ i, ⟪WithLp.toLp 2 ((0 : ℝ), b i),
            W1p.gradient (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2) x⟫_ℝ =
          lpTangentialDiffQuot τ h p x) ∧
      ‖W1p.value (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 +
        ∑ i, ‖W1p.value (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 ≤
        2 * ‖τ‖ ^ 2 * ‖p‖ ^ 2 ∧
      ‖W1p.gradient (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 +
        ∑ i, ‖W1p.gradient (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 ≤
        2 * ‖lpTangentialDiffQuot τ h p‖ ^ 2 := by
  have hcoe0 : ((0 : W1p0 (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2) :
      W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) = 0 := rfl
  have hval0 : W1p.value (0 : W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2) = 0 := map_zero _
  have hgrad0 : W1p.gradient (0 : W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2) = 0 := map_zero _
  refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
  · dsimp only
    rw [hh, lpTangentialDiffQuot_zero_step, hcoe0, hgrad0]
    filter_upwards [Lp.coeFn_zero (WithLp 2 (ℝ × E)) 2
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))),
      Lp.coeFn_zero ℝ 2
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))] with x hg hz
    simp only [hg, hz, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, add_zero]
  · dsimp only
    rw [hcoe0, hval0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero]
    positivity
  · dsimp only
    rw [hcoe0, hgrad0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero]
    positivity

private lemma bog_fourier_diffQuot (τ : E) {h : ℝ} (hh : h ≠ 0)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    (𝓕 (Complex.ofRealCLM.compLpL 2 volume (bogExt0 (lpTangentialDiffQuot τ h p))) :
        Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ => ((Complex.exp (2 * (π : ℂ) * Complex.I * ((h * ⟪τ, ξ.snd⟫_ℝ : ℝ) : ℂ)) - 1) /
        (h : ℂ)) * (𝓕 (Complex.ofRealCLM.compLpL 2 volume (bogExt0 p)) : Lp ℂ 2 volume) ξ := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let p₀ : Lp ℝ 2 volume := bogExt0 p
  let qH := lpTangentialDiffQuot τ h p
  let q₀ : Lp ℝ 2 volume := bogExt0 qH
  let pC : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume p₀
  let qC : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume q₀
  have hp₀_ae : (p₀ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] (H : Set (WithLp 2 (ℝ × E))).indicator p :=
    bogExt0_ae p
  have hq₀_ae : (q₀ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] (H : Set (WithLp 2 (ℝ × E))).indicator qH :=
    bogExt0_ae qH
  let v : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), h • τ)
  have hmpv := measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E))) v
  have hqC_shift : qC = ((h : ℂ)⁻¹) •
      (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + v) hmpv pC - pC) := by
    apply Lp.ext
    have hdq_ae : ∀ᵐ x ∂volume, x ∈ (H : Set (WithLp 2 (ℝ × E))) →
        qH x = h⁻¹ * (p (x + v) - p x) := by
      rw [← ae_restrict_iff' H.isOpen.measurableSet]
      exact coeFn_lpTangentialDiffQuot_ae τ h p
    have hcomp_ae : ((Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + v) hmpv pC : Lp ℂ 2 volume) :
        WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] fun x => pC (x + v) :=
      Lp.coeFn_compMeasurePreserving pC hmpv
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (μ := volume) q₀,
      hq₀_ae, Lp.coeFn_smul ((h : ℂ)⁻¹)
        (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + v) hmpv pC - pC),
      Lp.coeFn_sub (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + v) hmpv pC) pC,
      hcomp_ae,
      hmpv.quasiMeasurePreserving.ae_eq_comp (Complex.ofRealCLM.coeFn_compLpL (μ := volume) p₀),
      hmpv.quasiMeasurePreserving.ae_eq_comp hp₀_ae,
      Complex.ofRealCLM.coeFn_compLpL (μ := volume) p₀, hp₀_ae, hdq_ae] with
      x hq1 hq2 hsm hsub hcomp hpv1 hpv2 hp1 hp2 hdq
    have hv_mem : x + v ∈ (H : Set (WithLp 2 (ℝ × E))) ↔ x ∈ (H : Set (WithLp 2 (ℝ × E))) := by
      rw [SetLike.mem_coe, SetLike.mem_coe, mem_normalHalfSpace, mem_normalHalfSpace]
      simp [v]
    simp only [Function.comp_apply] at hpv1 hpv2
    dsimp only [pC, qC] at hq1 hcomp hp1 ⊢
    rw [hq1, hq2, hsm, Pi.smul_apply, hsub, Pi.sub_apply, hcomp, hpv1, hpv2, hp1, hp2]
    by_cases hxH : x ∈ (H : Set (WithLp 2 (ℝ × E)))
    · simp only [indicator_of_mem hxH, indicator_of_mem (hv_mem.2 hxH), hdq hxH, smul_eq_mul,
        Complex.ofRealCLM_apply]
      push_cast
      ring
    · simp only [indicator_of_notMem hxH, indicator_of_notMem (mt hv_mem.1 hxH), map_zero,
        sub_self, smul_zero]
  have h1 : 𝓕 qC = ((h : ℂ)⁻¹) •
      (𝓕 (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + v) hmpv pC) - 𝓕 pC) := by
    change Lp.fourierTransformₗᵢ _ _ qC = _
    rw [hqC_shift, map_smul, map_sub]
    rfl
  change (𝓕 qC : Lp ℂ 2 volume) =ᵐ[volume] _
  rw [h1]
  filter_upwards [Lp.coeFn_smul ((h : ℂ)⁻¹)
      (𝓕 (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + v) hmpv pC) - 𝓕 pC),
    Lp.coeFn_sub (𝓕 (Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + v) hmpv pC)) (𝓕 pC),
    fourier_translate_lp v pC] with ξ hsm hsub htr
  rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, htr]
  have hinner : ⟪v, ξ⟫_ℝ = h * ⟪τ, ξ.snd⟫_ℝ := by
    rw [WithLp.prod_inner_apply]; simp [v, real_inner_smul_left]
  rw [hinner]
  simp only [smul_eq_mul]
  have _ := hh
  ring

private lemma bog_sym_val_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (τ : E) (h : ℝ)
    (mN : Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (mT : ι → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (hmN : (mN : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] bogSymN τ h)
    (hmT : ∀ i : ι, (mT i : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
      fun ξ => rieszSymbol (b i) ξ.snd * bogSymN τ h ξ)
    (pC : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E)))) :
    ‖Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ mN pC)‖ ^ 2 +
      ∑ i : ι, ‖Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (mT i) pC)‖ ^ 2 ≤
      2 * ‖τ‖ ^ 2 * ‖pC‖ ^ 2 := by
  let mAll : Unit ⊕ ι → Lp ℂ ∞ volume := Sum.elim (fun _ => mN) mT
  have hsum_val := sum_norm_sq_fourierMultiplierCLM_le mAll pC (2 * ‖τ‖ ^ 2) ‖τ‖
    (fun k => by
      cases k with
      | inl _ => exact hmN.mono fun ξ hξ => hξ ▸ norm_bogSymN_le τ h ξ
      | inr i =>
        exact (hmT i).mono fun ξ hξ => by
          change ‖mT i ξ‖ ≤ ‖τ‖
          rw [hξ, norm_mul]
          calc ‖rieszSymbol (b i) ξ.snd‖ * ‖bogSymN τ h ξ‖
              ≤ ‖b i‖ * ‖τ‖ := mul_le_mul (norm_rieszSymbol_le _ _) (norm_bogSymN_le _ _ _)
                (norm_nonneg _) (norm_nonneg _)
            _ = ‖τ‖ := by rw [b.orthonormal.1 i, one_mul])
    (by
      have hT_ae : ∀ᵐ ξ ∂volume, ∀ i ∈ (Finset.univ : Finset ι),
          (mT i : WithLp 2 (ℝ × E) → ℂ) ξ = rieszSymbol (b i) ξ.snd * bogSymN τ h ξ :=
        (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ => hmT i
      filter_upwards [hmN, hT_ae] with ξ h0 hT
      rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      change ‖mN ξ‖ ^ 2 + ∑ i : ι, ‖mT i ξ‖ ^ 2 ≤ 2 * ‖τ‖ ^ 2
      rw [h0]
      have hsumT : ∑ i : ι, ‖mT i ξ‖ ^ 2 =
          (∑ i : ι, ‖rieszSymbol (b i) ξ.snd‖ ^ 2) * ‖bogSymN τ h ξ‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hT i hi, norm_mul, mul_pow]
      rw [hsumT]
      have h1 : ‖bogSymN τ h ξ‖ ^ 2 ≤ ‖τ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_bogSymN_le τ h ξ) 2
      have h2 : (∑ i : ι, ‖rieszSymbol (b i) ξ.snd‖ ^ 2) * ‖bogSymN τ h ξ‖ ^ 2 ≤ 1 * ‖τ‖ ^ 2 :=
        mul_le_mul (bogRiesz_sum_sq b ξ.snd) h1 (sq_nonneg _) zero_le_one
      linarith)
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hsum_val
  calc ‖Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ mN pC)‖ ^ 2 +
        ∑ i : ι, ‖Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (mT i) pC)‖ ^ 2
      ≤ ‖Lp.fourierMultiplierCLM ℂ mN pC‖ ^ 2 +
          ∑ i : ι, ‖Lp.fourierMultiplierCLM ℂ (mT i) pC‖ ^ 2 :=
        add_le_add (norm_sq_re_compLpL_le _)
          (Finset.sum_le_sum fun i _ => norm_sq_re_compLpL_le _)
    _ ≤ 2 * ‖τ‖ ^ 2 * ‖pC‖ ^ 2 := hsum_val

private lemma bog_sym_grad_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (gN : WithLp 2 (ℝ × E) → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (gT : ι → WithLp 2 (ℝ × E) → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (hgN : ∀ w, (gN w : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] bogGradSymN w)
    (hgT : ∀ i w, (gT i w : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
      fun ξ => rieszSymbol (b i) ξ.snd * bogGradSymN w ξ)
    (qC : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E)))) :
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
    let eT : ι → WithLp 2 (ℝ × E) := fun i => WithLp.toLp 2 ((0 : ℝ), b i)
    let dN : WithLp 2 (ℝ × E) → Lp ℝ 2 volume := fun w =>
      Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (gN w) qC)
    let dT : ι → WithLp 2 (ℝ × E) → Lp ℝ 2 volume := fun i w =>
      Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (gT i w) qC)
    ‖bogMkGrad b (dN e₀) (fun j => dN (eT j))‖ ^ 2 +
      ∑ i : ι, ‖bogMkGrad b (dT i e₀) (fun j => dT i (eT j))‖ ^ 2 ≤ 2 * ‖qC‖ ^ 2 := by
  intro e₀ eT dN dT
  let eAll : Unit ⊕ ι → WithLp 2 (ℝ × E) := Sum.elim (fun _ => e₀) eT
  have heAll_norm : ∀ k : Unit ⊕ ι, ‖eAll k‖ = 1 := fun k => by
    cases k with
    | inl _ => simp [eAll, e₀]
    | inr j =>
      change ‖WithLp.toLp 2 ((0 : ℝ), b j)‖ = 1
      have hsq : ‖WithLp.toLp 2 ((0 : ℝ), b j)‖ ^ 2 = 1 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [b.orthonormal.1 j]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hsum_gN := sum_norm_sq_fourierMultiplierCLM_le (fun k => gN (eAll k)) qC 1 1
    (fun k => (hgN (eAll k)).mono fun ξ hξ => by
      rw [hξ]; exact (norm_bogGradSymN_le _ _).trans (heAll_norm k).le)
    (by
      have hT_ae : ∀ᵐ ξ ∂volume, ∀ j ∈ (Finset.univ : Finset ι),
          (gN (eT j) : WithLp 2 (ℝ × E) → ℂ) ξ = bogGradSymN (eT j) ξ :=
        (ae_ball_iff (Finset.countable_toSet _)).2 fun j _ => hgN (eT j)
      filter_upwards [hgN e₀, hT_ae] with ξ h0 hT
      rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      change ‖gN e₀ ξ‖ ^ 2 + ∑ j : ι, ‖gN (eT j) ξ‖ ^ 2 ≤ 1
      rw [h0, Finset.sum_congr rfl fun j hj => by rw [hT j hj]]
      exact bogGradSym_sum_sq b ξ)
  have hsum_gT := sum_norm_sq_fourierMultiplierCLM_le
    (fun p : ι × (Unit ⊕ ι) => gT p.1 (eAll p.2)) qC 1 1
    (fun p => (hgT p.1 (eAll p.2)).mono fun ξ hξ => by
      rw [hξ, norm_mul]
      calc ‖rieszSymbol (b p.1) ξ.snd‖ * ‖bogGradSymN (eAll p.2) ξ‖
          ≤ ‖b p.1‖ * ‖eAll p.2‖ := mul_le_mul (norm_rieszSymbol_le _ _)
            (norm_bogGradSymN_le _ _) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := by rw [b.orthonormal.1 p.1, heAll_norm p.2, mul_one])
    (by
      have hT_ae : ∀ᵐ ξ ∂volume, ∀ p ∈ (Finset.univ : Finset (ι × (Unit ⊕ ι))),
          (gT p.1 (eAll p.2) : WithLp 2 (ℝ × E) → ℂ) ξ =
            rieszSymbol (b p.1) ξ.snd * bogGradSymN (eAll p.2) ξ :=
        (ae_ball_iff (Finset.countable_toSet _)).2 fun p _ => hgT p.1 (eAll p.2)
      filter_upwards [hT_ae] with ξ hT
      rw [Fintype.sum_prod_type]
      calc ∑ i : ι, ∑ k : Unit ⊕ ι, ‖gT i (eAll k) ξ‖ ^ 2
          = ∑ i : ι, ‖rieszSymbol (b i) ξ.snd‖ ^ 2 *
              (‖bogGradSymN e₀ ξ‖ ^ 2 + ∑ j : ι, ‖bogGradSymN (eT j) ξ‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
            have h0 : (gT i e₀ : WithLp 2 (ℝ × E) → ℂ) ξ =
                rieszSymbol (b i) ξ.snd * bogGradSymN e₀ ξ :=
              hT (i, Sum.inl ()) (Finset.mem_univ _)
            have h1 : ∀ j : ι, ‖gT i (eT j) ξ‖ ^ 2 =
                ‖rieszSymbol (b i) ξ.snd‖ ^ 2 * ‖bogGradSymN (eT j) ξ‖ ^ 2 := fun j => by
              have hj : (gT i (eT j) : WithLp 2 (ℝ × E) → ℂ) ξ =
                  rieszSymbol (b i) ξ.snd * bogGradSymN (eT j) ξ :=
                hT (i, Sum.inr j) (Finset.mem_univ _)
              rw [hj, norm_mul, mul_pow]
            change ‖gT i e₀ ξ‖ ^ 2 + ∑ j : ι, ‖gT i (eT j) ξ‖ ^ 2 = _
            rw [h0, norm_mul, mul_pow, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum,
              ← mul_add]
        _ ≤ ∑ i : ι, ‖rieszSymbol (b i) ξ.snd‖ ^ 2 * 1 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (bogGradSym_sum_sq b ξ) (sq_nonneg _)
        _ = ∑ i : ι, ‖rieszSymbol (b i) ξ.snd‖ ^ 2 := by simp
        _ ≤ 1 := bogRiesz_sum_sq b ξ.snd)
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, one_mul] at hsum_gN
  rw [Fintype.sum_prod_type, one_mul] at hsum_gT
  have hgradN_le : ‖bogMkGrad b (dN e₀) (fun j => dN (eT j))‖ ^ 2 ≤ ‖qC‖ ^ 2 := by
    rw [bogMkGrad_norm_sq]
    calc ‖dN e₀‖ ^ 2 + ∑ j : ι, ‖dN (eT j)‖ ^ 2
        ≤ ‖Lp.fourierMultiplierCLM ℂ (gN e₀) qC‖ ^ 2 +
            ∑ j : ι, ‖Lp.fourierMultiplierCLM ℂ (gN (eT j)) qC‖ ^ 2 :=
          add_le_add (norm_sq_re_compLpL_le _)
            (Finset.sum_le_sum fun j _ => norm_sq_re_compLpL_le _)
      _ ≤ ‖qC‖ ^ 2 := hsum_gN
  have hgradT_le : ∑ i : ι, ‖bogMkGrad b (dT i e₀) (fun j => dT i (eT j))‖ ^ 2 ≤ ‖qC‖ ^ 2 := by
    calc ∑ i : ι, ‖bogMkGrad b (dT i e₀) (fun j => dT i (eT j))‖ ^ 2
        = ∑ i : ι, (‖dT i e₀‖ ^ 2 + ∑ j : ι, ‖dT i (eT j)‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ => bogMkGrad_norm_sq _ _ _
      _ ≤ ∑ i : ι, (‖Lp.fourierMultiplierCLM ℂ (gT i e₀) qC‖ ^ 2 +
            ∑ j : ι, ‖Lp.fourierMultiplierCLM ℂ (gT i (eT j)) qC‖ ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            add_le_add (norm_sq_re_compLpL_le _)
              (Finset.sum_le_sum fun j _ => norm_sq_re_compLpL_le _)
      _ = ∑ i : ι, ∑ k : Unit ⊕ ι, ‖Lp.fourierMultiplierCLM ℂ (gT i (eAll k)) qC‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => by
            rw [Fintype.sum_sum_type]
            simp [eAll]
      _ ≤ ‖qC‖ ^ 2 := hsum_gT
  linarith

private lemma bog_div_lp_eq [Nontrivial E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (gN : WithLp 2 (ℝ × E) → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (gT : ι → WithLp 2 (ℝ × E) → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (hgN : ∀ w, (gN w : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] bogGradSymN w)
    (hgT : ∀ i w, (gT i w : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
      fun ξ => rieszSymbol (b i) ξ.snd * bogGradSymN w ξ)
    (q₀ : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))) :
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
    let eT : ι → WithLp 2 (ℝ × E) := fun i => WithLp.toLp 2 ((0 : ℝ), b i)
    let qC : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume q₀
    Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (gN e₀) qC) +
      ∑ i : ι, Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (gT i (eT i)) qC) =
      q₀ := by
  intro e₀ eT qC
  have hone : MemLp (fun _ : WithLp 2 (ℝ × E) => (1 : ℂ)) ∞ volume := memLp_top_const (1 : ℂ)
  have hdiv_sym : gN e₀ + ∑ i : ι, gT i (eT i) = hone.toLp _ := by
    apply Lp.ext
    have hsum := Lp.coeFn_finsetSum (Finset.univ : Finset ι) (fun i => gT i (eT i))
    have hterms : ∀ᵐ ξ ∂volume, ∀ i ∈ (Finset.univ : Finset ι),
        (gT i (eT i) : WithLp 2 (ℝ × E) → ℂ) ξ =
          rieszSymbol (b i) ξ.snd * bogGradSymN (eT i) ξ :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ => hgT i (eT i)
    filter_upwards [Lp.coeFn_add (gN e₀) (∑ i : ι, gT i (eT i)), hgN e₀, hsum, hterms,
      hone.coeFn_toLp, ae_snd_ne_zero] with ξ hadd h0 hs ht h1 hsnd
    rw [hadd, Pi.add_apply, h1]
    change (gN e₀ : WithLp 2 (ℝ × E) → ℂ) ξ + (∑ i, gT i (eT i) : Lp ℂ ∞ volume) ξ = 1
    rw [h0, hs, Finset.sum_apply, Finset.sum_congr rfl fun i hi => ht i hi]
    exact bogDiv_sym_pointwise b hsnd
  have h1 : Lp.fourierMultiplierCLM ℂ (gN e₀) qC +
      ∑ i : ι, Lp.fourierMultiplierCLM ℂ (gT i (eT i)) qC = qC := by
    rw [← sum_apply, ← Lp.fourierMultiplierCLM_sum,
      ← add_apply, ← Lp.fourierMultiplierCLM_add, hdiv_sym,
      Lp.fourierMultiplierCLM_of_ae_eq_const hone.coeFn_toLp]
    simp
  have h2 := congrArg (Complex.reCLM.compLpL 2 volume) h1
  rw [map_add, map_sum] at h2
  have hre_qC : Complex.reCLM.compLpL 2 volume qC = q₀ := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (μ := volume) qC,
      Complex.ofRealCLM.coeFn_compLpL (μ := volume) q₀] with x hx1 hx2
    dsimp only [qC] at hx1 ⊢
    rw [hx1, hx2]
    simp
  exact h2.trans hre_qC

private lemma bog_div_ae_of_mk {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (dN0 : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (dN' : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (dT0 : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (dT' : ι → ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (qH : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (hdiv_lp : dN0 + ∑ i : ι, dT' i i = bogExt0 qH)
    (φ₀ : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (φ' : ι → W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hg0 : (W1p.gradient (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2) :
        WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume.restrict
          (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (bogMkGrad b dN0 dN' : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)))
    (hgT : ∀ i : ι, (W1p.gradient (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2) :
        WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume.restrict
          (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (bogMkGrad b (dT0 i) (dT' i) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))) :
    ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ⟪WithLp.toLp 2 (1, (0 : E)),
          W1p.gradient (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2) x⟫_ℝ +
        ∑ i, ⟪WithLp.toLp 2 ((0 : ℝ), b i),
          W1p.gradient (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2) x⟫_ℝ =
        qH x := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
  let eT : ι → WithLp 2 (ℝ × E) := fun i => WithLp.toLp 2 ((0 : ℝ), b i)
  have hsum_dT := Lp.coeFn_finsetSum (Finset.univ : Finset ι) (fun i => dT' i i)
  have hgT_all : ∀ᵐ x ∂μH, ∀ i ∈ (Finset.univ : Finset ι),
      W1p.gradient (φ' i : W1p volume H 2) x = bogMkGrad b (dT0 i) (dT' i) x :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ => hgT i
  have hmkT_inner : ∀ᵐ x ∂μH, ∀ i ∈ (Finset.univ : Finset ι),
      ⟪bogMkGrad b (dT0 i) (dT' i) x, eT i⟫_ℝ = dT' i i x :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ =>
      ae_restrict_of_ae ((bogMkGrad_inner b (dT0 i) (dT' i) (eT i)).mono fun x hx => by
        rw [hx]
        have heT0 : (eT i).fst = 0 := rfl
        classical
        have heTj : ∀ j, ⟪b j, (eT i).snd⟫_ℝ = if j = i then 1 else 0 := fun j =>
          orthonormal_iff_ite.1 b.orthonormal j i
        simp [heT0, heTj])
  have hmkN_inner : ∀ᵐ x ∂μH, ⟪bogMkGrad b dN0 dN' x, e₀⟫_ℝ = dN0 x :=
    ae_restrict_of_ae ((bogMkGrad_inner b dN0 dN' e₀).mono fun x hx => by
      rw [hx]; simp [e₀])
  have hdiv_ae : ((dN0 + ∑ i : ι, dT' i i : Lp ℝ 2 volume) :
      WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH] qH := by
    rw [hdiv_lp]
    filter_upwards [ae_restrict_of_ae (bogExt0_ae qH), ae_restrict_mem H.isOpen.measurableSet]
      with x hx hm
    rw [hx, indicator_of_mem hm]
  filter_upwards [hg0, hgT_all, hmkN_inner, hmkT_inner,
    ae_restrict_of_ae (Lp.coeFn_add dN0 (∑ i : ι, dT' i i)),
    ae_restrict_of_ae hsum_dT, hdiv_ae] with x hr0 hrT hin0 hinT hadd hs hdiv
  have h0 : ⟪e₀, W1p.gradient (φ₀ : W1p volume H 2) x⟫_ℝ = dN0 x := by
    rw [hr0, real_inner_comm, hin0]
  have hT : ∑ i : ι, ⟪eT i, W1p.gradient (φ' i : W1p volume H 2) x⟫_ℝ =
      ∑ i : ι, dT' i i x :=
    Finset.sum_congr rfl fun i hi => by
      rw [hrT i hi, real_inner_comm, hinT i hi]
  rw [h0, hT]
  have hadd' : ((dN0 + ∑ i : ι, dT' i i : Lp ℝ 2 volume) : WithLp 2 (ℝ × E) → ℝ) x =
      dN0 x + ((∑ i : ι, dT' i i : Lp ℝ 2 volume) : WithLp 2 (ℝ × E) → ℝ) x := hadd
  rw [hs, Finset.sum_apply] at hadd'
  exact hadd'.symm.trans hdiv

private lemma bog_exists_w1p0_of_weak
    (u : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (g : Lp (WithLp 2 (ℝ × E)) 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (hw : HasWeakFDerivOn volume ⊤ u (fun x => innerSL ℝ (g x)))
    (hoff : ∀ᵐ x ∂volume, x ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) → u x = 0) :
    ∃ φ : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2,
      (W1p.gradient (φ : W1p volume (normalHalfSpace (E := E) 0) 2) :
        WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume.restrict
          (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))] g ∧
      ‖W1p.value (φ : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ≤ ‖u‖ ∧
      ‖W1p.gradient (φ : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ≤ ‖g‖ := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  have hu_mem : MemLp (u : WithLp 2 (ℝ × E) → ℝ) 2
      (volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact Lp.memLp u
  have hD_mem : MemLp (fun x => innerSL ℝ (g x)) 2
      (volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (Lp.memLp g).of_le
      ((innerSL ℝ (E := WithLp 2 (ℝ × E))).continuous.comp_aestronglyMeasurable
        (Lp.memLp g).aestronglyMeasurable)
      (.of_forall fun x => by rw [innerSL_apply_norm])
  obtain ⟨Φ, hΦv_top, hΦg_top⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_mem hD_mem hw
  have hΦv : (W1p.value Φ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] u := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hΦv_top
  have hΦg : (W1p.gradient Φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume] g := by
    have h1 : (W1p.gradient Φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume]
        fun x => (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm (innerSL ℝ (g x)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hΦg_top
    exact h1.mono fun x hx => hx.trans (by
      apply (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).injective
      ext y
      simp [InnerProductSpace.toDual_apply_apply])
  have hΦ_off : ∀ᵐ x ∂volume, x ∉ (H : Set (WithLp 2 (ℝ × E))) → W1p.value Φ x = 0 := by
    filter_upwards [hoff, hΦv] with x h1 h2 hnot
    rw [h2]
    exact h1 hnot
  let φ : W1p0 volume H 2 :=
    ⟨W1p.restrictL (le_top : H ≤ ⊤) Φ,
      W1p.restrictL_mem_w1p0Submodule_normalHalfSpace ENNReal.ofNat_ne_top 0 Φ hΦ_off⟩
  have hφv : (W1p.value (φ : W1p volume H 2) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH] u :=
    (W1p.value_restrictL_ae (le_top : H ≤ ⊤) Φ).trans (ae_restrict_of_ae hΦv)
  have hφg : (W1p.gradient (φ : W1p volume H 2) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH] g :=
    (W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) Φ).trans (ae_restrict_of_ae hΦg)
  refine ⟨φ, hφg, ?_, ?_⟩
  · rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
    rw [eLpNorm_congr_ae hφv]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
    rw [eLpNorm_congr_ae hφg]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

private lemma bog_exists_symbols {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (τ : E) (h : ℝ) :
    ∃ (mN : Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
      (mT : ι → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
      (gN : WithLp 2 (ℝ × E) → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
      (gT : ι → WithLp 2 (ℝ × E) → Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E)))),
      (mN : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] bogSymN τ h ∧
      (∀ i, (mT i : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
        fun ξ => rieszSymbol (b i) ξ.snd * bogSymN τ h ξ) ∧
      (∀ w, (gN w : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] bogGradSymN w) ∧
      (∀ i w, (gT i w : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
        fun ξ => rieszSymbol (b i) ξ.snd * bogGradSymN w ξ) := by
  have hmN : MemLp (bogSymN τ h) ∞ volume :=
    memLp_top_of_bound (measurable_bogSymN τ h).aestronglyMeasurable ‖τ‖
      (.of_forall (norm_bogSymN_le τ h))
  have hmT : ∀ i : ι, MemLp (fun ξ : WithLp 2 (ℝ × E) =>
      rieszSymbol (b i) ξ.snd * bogSymN τ h ξ) ∞ volume := fun i =>
    memLp_top_of_bound
      (((measurable_rieszSymbol (b i)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd.measurable).mul
        (measurable_bogSymN τ h)).aestronglyMeasurable
      ‖τ‖
      (.of_forall fun ξ => by
        rw [norm_mul]
        calc ‖rieszSymbol (b i) ξ.snd‖ * ‖bogSymN τ h ξ‖
            ≤ ‖b i‖ * ‖τ‖ := mul_le_mul (norm_rieszSymbol_le _ _) (norm_bogSymN_le _ _ _)
              (norm_nonneg _) (norm_nonneg _)
          _ = ‖τ‖ := by rw [b.orthonormal.1 i, one_mul])
  have hgN : ∀ w : WithLp 2 (ℝ × E), MemLp (bogGradSymN w) ∞ volume := fun w =>
    memLp_top_of_bound (measurable_bogGradSymN w).aestronglyMeasurable ‖w‖
      (.of_forall (norm_bogGradSymN_le w))
  have hgT : ∀ (i : ι) (w : WithLp 2 (ℝ × E)), MemLp (fun ξ : WithLp 2 (ℝ × E) =>
      rieszSymbol (b i) ξ.snd * bogGradSymN w ξ) ∞ volume := fun i w =>
    memLp_top_of_bound
      (((measurable_rieszSymbol (b i)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd.measurable).mul
        (measurable_bogGradSymN w)).aestronglyMeasurable
      ‖w‖
      (.of_forall fun ξ => by
        rw [norm_mul]
        calc ‖rieszSymbol (b i) ξ.snd‖ * ‖bogGradSymN w ξ‖
            ≤ ‖b i‖ * ‖w‖ := mul_le_mul (norm_rieszSymbol_le _ _) (norm_bogGradSymN_le _ _)
              (norm_nonneg _) (norm_nonneg _)
          _ = ‖w‖ := by rw [b.orthonormal.1 i, one_mul])
  exact ⟨hmN.toLp _, fun i => (hmT i).toLp _, fun w => (hgN w).toLp _, fun i w => (hgT i w).toLp _,
    hmN.coeFn_toLp, fun i => (hmT i).coeFn_toLp, fun w => (hgN w).coeFn_toLp,
    fun i w => (hgT i w).coeFn_toLp⟩

private structure BogWeakData {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (τ : E) (h : ℝ)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) where
  uN : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))
  uT : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))
  dN0 : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))
  dN' : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))
  dT0 : ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))
  dT' : ι → ι → Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E)))
  hwN : HasWeakFDerivOn volume ⊤ uN (fun x => innerSL ℝ (bogMkGrad b dN0 dN' x))
  hwT : ∀ i, HasWeakFDerivOn volume ⊤ (uT i) (fun x => innerSL ℝ (bogMkGrad b (dT0 i) (dT' i) x))
  hoffN : ∀ᵐ x ∂volume, x ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) → uN x = 0
  hoffT : ∀ i, ∀ᵐ x ∂volume,
    x ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) → uT i x = 0
  hdiv : dN0 + ∑ i : ι, dT' i i = bogExt0 (lpTangentialDiffQuot τ h p)
  hval_bd : ‖uN‖ ^ 2 + ∑ i : ι, ‖uT i‖ ^ 2 ≤ 2 * ‖τ‖ ^ 2 * ‖p‖ ^ 2
  hgrad_bd : ‖bogMkGrad b dN0 dN'‖ ^ 2 + ∑ i : ι, ‖bogMkGrad b (dT0 i) (dT' i)‖ ^ 2 ≤
    2 * ‖lpTangentialDiffQuot τ h p‖ ^ 2

private lemma bog_exists_weak_data [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (τ : E) {h : ℝ} (hh : h ≠ 0)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    Nonempty (BogWeakData b τ h p) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
  let eT : ι → WithLp 2 (ℝ × E) := fun i => WithLp.toLp 2 ((0 : ℝ), b i)
  let p₀ : Lp ℝ 2 volume := bogExt0 p
  let q₀ : Lp ℝ 2 volume := bogExt0 (lpTangentialDiffQuot τ h p)
  have hp₀_off : ∀ᵐ x ∂volume, x ∉ (H : Set (WithLp 2 (ℝ × E))) → p₀ x = 0 :=
    (bogExt0_ae p).mono fun x hx hnot => hx.trans (indicator_of_notMem hnot _)
  let pC : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume p₀
  let qC : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume q₀
  have hpC_norm : ‖pC‖ = ‖p‖ := (norm_ofRealCLM_compLpL p₀).trans (bogExt0.norm_map p)
  have hqC_norm : ‖qC‖ = ‖lpTangentialDiffQuot τ h p‖ :=
    (norm_ofRealCLM_compLpL q₀).trans (bogExt0.norm_map _)
  have hfqC := bog_fourier_diffQuot τ hh p
  obtain ⟨mN, mT, gN, gT, hmN, hmT, hgN, hgT⟩ := bog_exists_symbols b τ h
  let uN : Lp ℝ 2 volume := Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ mN pC)
  let uT : ι → Lp ℝ 2 volume := fun i =>
    Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (mT i) pC)
  let dN : WithLp 2 (ℝ × E) → Lp ℝ 2 volume := fun w =>
    Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (gN w) qC)
  let dT : ι → WithLp 2 (ℝ × E) → Lp ℝ 2 volume := fun i w =>
    Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ (gT i w) qC)
  exact ⟨{
      uN := uN
      uT := uT
      dN0 := dN e₀
      dN' := fun j => dN (eT j)
      dT0 := fun i => dT i e₀
      dT' := fun i j => dT i (eT j)
      hwN := bogMkW1p b mN gN (fun _ => 1)
        (fun w => (hgN w).mono fun ξ hξ => by dsimp only; rw [one_mul]; exact hξ) pC qC
        fun w => by
          filter_upwards [hmN, hgN w, hfqC] with ξ hm hg hq
          dsimp only [pC, qC]
          rw [hm, hg, hq, bogSymN, bogGradSymN]
          ring
      hwT := fun i => bogMkW1p b (mT i) (gT i) (fun ξ => rieszSymbol (b i) ξ.snd)
        (hgT i) pC qC fun w => by
        filter_upwards [hmT i, hgT i w, hfqC] with ξ hm hg hq
        dsimp only [pC, qC]
        rw [hm, hg, hq, bogSymN, bogGradSymN]
        ring
      hoffN := fourierMultiplierCLM_re_vanishes_off_normalHalfSpace mN
        (fun ξ' => (Complex.exp (2 * (π : ℂ) * Complex.I * ((h * ⟪τ, ξ'⟫_ℝ : ℝ) : ℂ)) - 1) /
          (h : ℂ))
        (hmN.mono fun ξ hξ _ => by simp only [hξ, bogSymN, bogDenom, div_eq_inv_mul])
        p₀ hp₀_off
      hoffT := fun i => fourierMultiplierCLM_re_vanishes_off_normalHalfSpace (mT i)
        (fun ξ' => rieszSymbol (b i) ξ' *
          ((Complex.exp (2 * (π : ℂ) * Complex.I * ((h * ⟪τ, ξ'⟫_ℝ : ℝ) : ℂ)) - 1) / (h : ℂ)))
        ((hmT i).mono fun ξ hξ _ => by simp only [hξ, bogSymN, bogDenom]; ring)
        p₀ hp₀_off
      hdiv := bog_div_lp_eq b gN gT hgN hgT q₀
      hval_bd := (bog_sym_val_bound b τ h mN mT hmN hmT pC).trans_eq (by rw [hpC_norm])
      hgrad_bd := (bog_sym_grad_bound b gN gT hgN hgT qC).trans_eq (by rw [hqC_norm]) }⟩

private lemma bog_of_weakData
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (τ : E) (h : ℝ)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (D : BogWeakData b τ h p) :
    ∃ (φ₀ : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
      (φ' : ι → W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      (∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        ⟪WithLp.toLp 2 (1, (0 : E)),
            W1p.gradient (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2) x⟫_ℝ +
          ∑ i, ⟪WithLp.toLp 2 ((0 : ℝ), b i),
            W1p.gradient (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2) x⟫_ℝ =
          lpTangentialDiffQuot τ h p x) ∧
      ‖W1p.value (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 +
        ∑ i, ‖W1p.value (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 ≤
        2 * ‖τ‖ ^ 2 * ‖p‖ ^ 2 ∧
      ‖W1p.gradient (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 +
        ∑ i, ‖W1p.gradient (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 ≤
        2 * ‖lpTangentialDiffQuot τ h p‖ ^ 2 :=
  let hφ₀ := bog_exists_w1p0_of_weak D.uN (bogMkGrad b D.dN0 D.dN') D.hwN D.hoffN
  let hφ' := fun i : ι =>
    bog_exists_w1p0_of_weak (D.uT i) (bogMkGrad b (D.dT0 i) (D.dT' i)) (D.hwT i) (D.hoffT i)
  ⟨hφ₀.choose, fun i => (hφ' i).choose,
    bog_div_ae_of_mk b D.dN0 D.dN' D.dT0 D.dT' (lpTangentialDiffQuot τ h p) D.hdiv
      hφ₀.choose (fun i => (hφ' i).choose) hφ₀.choose_spec.1 (fun i => (hφ' i).choose_spec.1),
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hφ₀.choose_spec.2.1 2)
      (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hφ' i).choose_spec.2.1 2)).trans D.hval_bd,
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hφ₀.choose_spec.2.2 2)
      (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hφ' i).choose_spec.2.2 2)).trans D.hgrad_bd⟩

/-- **Half-space Bogovskii right inverse for tangential difference quotients**:
on `H = normalHalfSpace 0 ⊆ WithLp 2 (ℝ × E)` with `[Nontrivial E]` and an orthonormal basis
`b : OrthonormalBasis ι ℝ E`, for every tangential direction `τ : E`, step `h : ℝ`, and
`p : Lp ℝ 2 (volume.restrict H)`, there exist `φ₀ : W1p0 volume H 2` and
`φ' : ι → W1p0 volume H 2` such that:
1. `∂_t φ₀ + ∑ i, ∂_{b i} (φ' i) = lpTangentialDiffQuot τ h p` a.e. on `H`,
2. `‖value φ₀‖² + ∑ i, ‖value (φ' i)‖² ≤ 2 ‖τ‖² ‖p‖²`,
3. `‖∇ φ₀‖² + ∑ i, ‖∇ (φ' i)‖² ≤ 2 ‖lpTangentialDiffQuot τ h p‖²`. -/
theorem exists_halfSpace_bogovskii_differenceQuotient [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (τ : E) (h : ℝ)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∃ (φ₀ : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
      (φ' : ι → W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      (∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        ⟪WithLp.toLp 2 (1, (0 : E)),
            W1p.gradient (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2) x⟫_ℝ +
          ∑ i, ⟪WithLp.toLp 2 ((0 : ℝ), b i),
            W1p.gradient (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2) x⟫_ℝ =
          lpTangentialDiffQuot τ h p x) ∧
      ‖W1p.value (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 +
        ∑ i, ‖W1p.value (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 ≤
        2 * ‖τ‖ ^ 2 * ‖p‖ ^ 2 ∧
      ‖W1p.gradient (φ₀ : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 +
        ∑ i, ‖W1p.gradient (φ' i : W1p volume (normalHalfSpace (E := E) 0) 2)‖ ^ 2 ≤
        2 * ‖lpTangentialDiffQuot τ h p‖ ^ 2 :=
  if hh : h = 0 then
    bog_exists_zero b τ hh p
  else
    (bog_exists_weak_data b τ hh p).elim (bog_of_weakData b τ h p)

end HalfSpaceBogovskii

end TauCeti.PDE
