/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.NashSobolevOps
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Translations, Real Distributions, Smooth Representatives, and Günther's Identity

This module provides the second half of the Bessel-potential Sobolev infrastructure for the
Nash–Günther smooth isometric embedding theorem:

* **Translations & difference quotients** (`translateH`, `diffQuotH`): Fourier-multiplier
  translations on `H^s(E, ℂ)`, their `L²` pointwise formulas, sharp derivative comparison
  `‖diffQuotH s τ e u‖ ≤ ‖lineDerivH (s + 1) e u‖`, product rules, and Fatou regularity
  (`memSobolev_lineDerivOp_of_diffQuotH_bounded`).
* **Real distributions** (`conjDistr`, `IsRealDistr`): closedness in `H^s(E, ℂ)` (`s ≥ 0`) and
  preservation under `∂_m`, `Δ`, `J^{-2}`, real multipliers, and Sobolev multiplication `mulH`.
* **Classical `C^∞` representative extraction** (`exists_contDiff_real_of_memSobolev_all`):
  extracts a real `C^∞` function from a real distribution lying in `H^k` for all `k : ℕ`, with
  exact agreement of first and second classical and distributional derivatives.
* **Simplified Günther quadratic PDE identity** (`guntherPhi`, `guntherR`, `gunther_pde_identity`):
  the exact decomposition `∂_i φ_j(v) + ∂_j φ_i(v) + R_{ij}(v) = ∑ a, (∂_i v_a)(∂_j v_a)` with
  `φ_j(v), R_{ij}(v) ∈ H^s` gaining two derivatives via `J^{-2}`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Filter Topology Real TemperedDistribution
open scoped FourierTransform TemperedDistribution SchwartzMap BesselPotentialSpace
  Laplacian LineDeriv ENNReal ContDiff

section TranslationsAndDiffQuots

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem toLp_toTemperedDistribution_zero' (u : H^{0}(E, ℂ)) :
    ((u.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.toDistr := by
  simp

private theorem toLpZeroH_eq_inclusion_toLp {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    toLpZeroH hs u = (BesselPotentialSpace.inclusion hs u).toLp := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    toDistr_toLpZeroH, toLp_toTemperedDistribution_zero', BesselPotentialSpace.toDistr_inclusion]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_besselWeight' (r : ℝ) :
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

private theorem fourierMultiplierCLM_comm {g₁ g₂ : E → ℂ} (hg₁ : g₁.HasTemperateGrowth)
    (hg₂ : g₂.HasTemperateGrowth) (T : 𝓢'(E, ℂ)) :
    fourierMultiplierCLM ℂ g₁ (fourierMultiplierCLM ℂ g₂ T) =
      fourierMultiplierCLM ℂ g₂ (fourierMultiplierCLM ℂ g₁ T) := by
  rw [fourierMultiplierCLM_apply, fourierMultiplierCLM_apply,
    fourierMultiplierCLM_apply, fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq,
    smulLeftCLM_smulLeftCLM_apply hg₂ hg₁, smulLeftCLM_smulLeftCLM_apply hg₁ hg₂, mul_comm]

/-- Fourier symbol `ξ ↦ exp (2πi ⟨ξ, h⟩)` for spatial translation `x ↦ x + h`. -/
def translateSymbol (h ξ : E) : ℂ :=
  Complex.exp (((2 * π * inner ℝ ξ h : ℝ) : ℂ) * Complex.I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasTemperateGrowth_translateSymbol (h : E) :
    (translateSymbol h).HasTemperateGrowth := by
  change (fun ξ : E ↦ Complex.exp (((2 * π * inner ℝ ξ h : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    (by fun_prop : (fun ξ : E ↦ 2 * π * inner ℝ ξ h).HasTemperateGrowth)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_translateSymbol (h ξ : E) : ‖translateSymbol h ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Translation operator on tempered distributions `(τ_h T)(x) = T(x + h)`. -/
def translateDist (h : E) : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  fourierMultiplierCLM ℂ (translateSymbol h)

/-- Spatial translation `u ↦ u(· + h)` as a bounded operator on `H^s(E, ℂ)`. -/
def translateH (s : ℝ) (h : E) : H^{s}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) :=
  fourierMultH s (hasTemperateGrowth_translateSymbol h) zero_le_one
    (fun ξ ↦ (norm_translateSymbol h ξ).le)

@[simp]
theorem toDistr_translateH (s : ℝ) (h : E) (u : H^{s}(E, ℂ)) :
    (translateH s h u).toDistr = translateDist h u.toDistr := by
  unfold translateH translateDist
  exact toDistr_fourierMultH _ _ _ _ _

theorem norm_translateH_le (s : ℝ) (h : E) (u : H^{s}(E, ℂ)) :
    ‖translateH s h u‖ ≤ ‖u‖ := by
  unfold translateH
  simpa using norm_fourierMultH_le s (hasTemperateGrowth_translateSymbol h) zero_le_one
    (fun ξ ↦ (norm_translateSymbol h ξ).le) u

private theorem lineDerivOp_eq_fourierMult_ofReal (m : E) (T : 𝓢'(E, ℂ)) :
    ∂_{m} T = (2 * π * Complex.I) •
      fourierMultiplierCLM ℂ (fun ξ : E ↦ ((inner ℝ ξ m : ℝ) : ℂ)) T := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM]

private theorem translateDist_lineDerivOp (h m : E) (T : 𝓢'(E, ℂ)) :
    ∂_{m} (translateDist h T) = translateDist h (∂_{m} T) := by
  rw [lineDerivOp_eq_fourierMult_ofReal, lineDerivOp_eq_fourierMult_ofReal, translateDist,
    map_smul]
  congr 1
  exact fourierMultiplierCLM_comm (by fun_prop) (hasTemperateGrowth_translateSymbol h) T

/-- On `H^0(E, ℂ) = L²(E, ℂ)`, `translateH 0 h` acts pointwise a.e. by `x ↦ u(x + h)`. -/
theorem translateH_zero_toLp_ae (h : E) (u : H^{0}(E, ℂ)) :
    ((translateH 0 h u).toLp : E → ℂ) =ᵐ[volume] fun x ↦ u.toLp (x + h) := by
  have hmp : MeasurePreserving (· + h) (volume : Measure E) volume :=
    measurePreserving_add_right volume h
  let Th : Lp ℂ 2 (volume : Measure E) := Lp.compMeasurePreserving (· + h) hmp u.toLp
  have hEq : (translateH 0 h u).toLp = Th := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toLp_toTemperedDistribution_zero', toDistr_translateH, translateDist]
    ext φ
    rw [fourierMultiplierCLM_apply, TemperedDistribution.fourierInv_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply,
      ← toLp_toTemperedDistribution_zero' u, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    have hψ : ∀ x : E,
        (𝓕 (SchwartzMap.smulLeftCLM ℂ (translateSymbol h) (𝓕⁻ φ))) x = φ (x - h) := by
      intro x
      have hinv_eq : (𝓕 (𝓕⁻ φ) : 𝓢(E, ℂ)) = φ := FourierTransform.fourier_fourierInv_eq φ
      have hinv := congrArg (fun f : 𝓢(E, ℂ) ↦ f (x - h)) hinv_eq
      rw [← hinv, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
        Real.fourier_eq', Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_translateSymbol h)]
      simp only [translateSymbol, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [← add_mul, ← Complex.ofReal_add]
      congr 2
      rw [inner_sub_right]; ring
    have h1 : ∫ x, (𝓕 (SchwartzMap.smulLeftCLM ℂ (translateSymbol h) (𝓕⁻ φ))) x • u.toLp x =
        ∫ x, φ (x - h) • u.toLp x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hψ x])
    rw [h1, ← integral_add_right_eq_self (fun x ↦ φ (x - h) • u.toLp x) h]
    refine integral_congr_ae ((Lp.coeFn_compMeasurePreserving u.toLp hmp).mono fun y hy ↦ ?_)
    simp only [Th, add_sub_cancel_right, Function.comp_apply] at hy ⊢
    rw [hy]
  rw [hEq]
  exact Lp.coeFn_compMeasurePreserving u.toLp hmp

/-- On `H^s(E, ℂ)` with `s ≥ 0`, `translateH s h` shifts `toLpZeroH` by `+ h` a.e. -/
theorem translateH_toLpZeroH_ae {s : ℝ} (hs : 0 ≤ s) (h : E) (u : H^{s}(E, ℂ)) :
    (toLpZeroH hs (translateH s h u) : E → ℂ) =ᵐ[volume] fun x ↦ toLpZeroH hs u (x + h) := by
  have hinc : BesselPotentialSpace.inclusion hs (translateH s h u) =
      translateH 0 h (BesselPotentialSpace.inclusion hs u) :=
    BesselPotentialSpace.ext (by simp)
  rw [toLpZeroH_eq_inclusion_toLp hs, toLpZeroH_eq_inclusion_toLp hs, hinc]
  exact translateH_zero_toLp_ae h (BesselPotentialSpace.inclusion hs u)

theorem translateH_inclusion {s t : ℝ} (hst : t ≤ s) (h : E) (u : H^{s}(E, ℂ)) :
    BesselPotentialSpace.inclusion hst (translateH s h u) =
      translateH t h (BesselPotentialSpace.inclusion hst u) :=
  BesselPotentialSpace.ext (by simp)

theorem translateH_lineDerivH (s : ℝ) (h m : E) (u : H^{s}(E, ℂ)) :
    lineDerivH s m (translateH s h u) = translateH (s - 1) h (lineDerivH s m u) :=
  BesselPotentialSpace.ext (by simp [translateDist_lineDerivOp])

theorem translateH_besselNegTwoH (s : ℝ) (h : E) (u : H^{s}(E, ℂ)) :
    besselNegTwoH s (translateH s h u) = translateH (s + 2) h (besselNegTwoH s u) := by
  refine BesselPotentialSpace.ext ?_
  simp only [toDistr_besselNegTwoH, toDistr_translateH, translateDist, besselPotential]
  exact fourierMultiplierCLM_comm (hasTemperateGrowth_besselWeight' (-2 / 2))
    (hasTemperateGrowth_translateSymbol h) u.toDistr

theorem translateH_rieszSecondH (s : ℝ) (h m₁ m₂ : E) (u : H^{s}(E, ℂ)) :
    rieszSecondH s m₁ m₂ (translateH s h u) = translateH s h (rieszSecondH s m₁ m₂ u) := by
  refine BesselPotentialSpace.ext ?_
  simp only [toDistr_rieszSecondH, toDistr_translateH]
  rw [← toDistr_translateH s h, ← toDistr_besselNegTwoH s, translateH_besselNegTwoH,
    toDistr_translateH, toDistr_besselNegTwoH, translateDist_lineDerivOp, translateDist_lineDerivOp]

theorem translateH_iterLineDerivH (k : ℕ) (s : ℝ) (h : E) (m : Fin k → E) (u : H^{s}(E, ℂ)) :
    iterLineDerivH k s m (translateH s h u) = translateH (s - k) h (iterLineDerivH k s m u) := by
  refine BesselPotentialSpace.ext ?_
  simp only [toDistr_iterLineDerivH, toDistr_translateH]
  induction k with
  | zero => simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      ih (Fin.tail m), translateDist_lineDerivOp]

/-- Difference quotient operator `Δ_τ^e T = τ⁻¹ (T(· + τ e) - T)` on tempered distributions. -/
def diffQuotDist (τ : ℝ) (e : E) : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  ((τ⁻¹ : ℝ) : ℂ) • (translateDist (τ • e) - ContinuousLinearMap.id ℂ _)

/-- Difference quotient operator `Δ_τ^e u = τ⁻¹ (u(· + τ e) - u)` on `H^s(E, ℂ)`. -/
def diffQuotH (s τ : ℝ) (e : E) : H^{s}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) :=
  ((τ⁻¹ : ℝ) : ℂ) • (translateH s (τ • e) - ContinuousLinearMap.id ℂ _)

@[simp]
theorem toDistr_diffQuotH (s τ : ℝ) (e : E) (u : H^{s}(E, ℂ)) :
    (diffQuotH s τ e u).toDistr = diffQuotDist τ e u.toDistr := by
  simp [diffQuotH, diffQuotDist]

theorem diffQuotH_zero_toLp_ae (τ : ℝ) (e : E) (u : H^{0}(E, ℂ)) :
    ((diffQuotH 0 τ e u).toLp : E → ℂ) =ᵐ[volume]
      fun x ↦ ((τ⁻¹ : ℝ) : ℂ) * (u.toLp (x + τ • e) - u.toLp x) := by
  have h1 : (diffQuotH 0 τ e u).toLp =
      ((τ⁻¹ : ℝ) : ℂ) • ((translateH 0 (τ • e) u).toLp - u.toLp) := by
    simp only [← BesselPotentialSpace.toLpₗᵢ_apply, diffQuotH, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_smul, map_sub]
  rw [h1]
  filter_upwards [Lp.coeFn_smul ((τ⁻¹ : ℝ) : ℂ) ((translateH 0 (τ • e) u).toLp - u.toLp),
    Lp.coeFn_sub (translateH 0 (τ • e) u).toLp u.toLp,
    translateH_zero_toLp_ae (τ • e) u] with x hs hsub ht
  rw [hs, Pi.smul_apply, hsub, Pi.sub_apply, ht, smul_eq_mul]

theorem diffQuotH_toLpZeroH_ae {s : ℝ} (hs : 0 ≤ s) (τ : ℝ) (e : E) (u : H^{s}(E, ℂ)) :
    (toLpZeroH hs (diffQuotH s τ e u) : E → ℂ) =ᵐ[volume]
      fun x ↦ ((τ⁻¹ : ℝ) : ℂ) * (toLpZeroH hs u (x + τ • e) - toLpZeroH hs u x) := by
  have hinc : BesselPotentialSpace.inclusion hs (diffQuotH s τ e u) =
      diffQuotH 0 τ e (BesselPotentialSpace.inclusion hs u) :=
    BesselPotentialSpace.ext (by simp)
  rw [toLpZeroH_eq_inclusion_toLp hs, toLpZeroH_eq_inclusion_toLp hs, hinc]
  exact diffQuotH_zero_toLp_ae τ e (BesselPotentialSpace.inclusion hs u)

theorem diffQuotH_inclusion {s t : ℝ} (hst : t ≤ s) (τ : ℝ) (e : E) (u : H^{s}(E, ℂ)) :
    BesselPotentialSpace.inclusion hst (diffQuotH s τ e u) =
      diffQuotH t τ e (BesselPotentialSpace.inclusion hst u) :=
  BesselPotentialSpace.ext (by simp)

theorem diffQuotH_copy {s t : ℝ} (hst : s = t) (τ : ℝ) (e : E) (u : H^{s}(E, ℂ)) :
    (diffQuotH s τ e u).copy t hst = diffQuotH t τ e (u.copy t hst) :=
  BesselPotentialSpace.ext (by rw [BesselPotentialSpace.toDistr_copy _ hst]; simp [hst])

theorem diffQuotH_lineDerivH (s τ : ℝ) (e m : E) (u : H^{s}(E, ℂ)) :
    lineDerivH s m (diffQuotH s τ e u) = diffQuotH (s - 1) τ e (lineDerivH s m u) := by
  simp only [diffQuotH, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
    translateH_lineDerivH]

theorem diffQuotH_besselNegTwoH (s τ : ℝ) (e : E) (u : H^{s}(E, ℂ)) :
    besselNegTwoH s (diffQuotH s τ e u) = diffQuotH (s + 2) τ e (besselNegTwoH s u) := by
  simp only [diffQuotH, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
    translateH_besselNegTwoH]

theorem diffQuotH_rieszSecondH (s τ : ℝ) (e m₁ m₂ : E) (u : H^{s}(E, ℂ)) :
    rieszSecondH s m₁ m₂ (diffQuotH s τ e u) = diffQuotH s τ e (rieszSecondH s m₁ m₂ u) := by
  simp only [diffQuotH, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
    translateH_rieszSecondH]

theorem diffQuotH_iterLineDerivH (k : ℕ) (s τ : ℝ) (e : E) (m : Fin k → E) (u : H^{s}(E, ℂ)) :
    iterLineDerivH k s m (diffQuotH s τ e u) =
      diffQuotH (s - k) τ e (iterLineDerivH k s m u) := by
  simp only [diffQuotH, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
    translateH_iterLineDerivH]

/-- Elementary bound `‖exp (i x) - 1‖ ≤ |x|` for `x : ℝ`. -/
private theorem norm_exp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  rw [mul_comm (x : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (x / 2)| ≤ 2 * |x / 2| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := x / 2)) zero_le_two
    _ = |x| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; ring

private theorem fourier_diffQuotDist (τ : ℝ) (e : E) (T : 𝓢'(E, ℂ)) :
    𝓕 (diffQuotDist τ e T) =
      ((τ⁻¹ : ℝ) : ℂ) • (smulLeftCLM ℂ (translateSymbol (τ • e)) (𝓕 T) - 𝓕 T) := by
  rw [diffQuotDist, smul_apply, sub_apply, ContinuousLinearMap.id_apply, translateDist,
    FourierSMul.fourier_smul, sub_eq_add_neg, FourierAdd.fourier_add,
    show (-T : 𝓢'(E, ℂ)) = (-1 : ℂ) • T by simp, FourierSMul.fourier_smul,
    fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  simp [sub_eq_add_neg]

/-- **Sharp difference-quotient bound**: `‖Δ_τ^e u‖_{H^s} ≤ ‖∂_e u‖_{H^s}` uniformly in `τ : ℝ`. -/
theorem norm_diffQuotH_le_lineDerivH (s τ : ℝ) (e : E) (u : H^{s + 1}(E, ℂ)) :
    ‖diffQuotH s τ e (BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) u)‖ ≤
      ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1) (lineDerivH (s + 1) e u)‖ := by
  by_cases hτ : τ = 0
  · subst hτ
    simp [diffQuotH]
  have hws := hasTemperateGrowth_besselWeight' (E := E) (s / 2)
  have hws1 := hasTemperateGrowth_besselWeight' (E := E) ((s + 1) / 2)
  have hw0 := hasTemperateGrowth_besselWeight' (E := E) (-1 / 2 : ℝ)
  set g₁ : E → ℂ := fun ξ ↦ (((τ⁻¹ : ℝ) : ℂ) * (translateSymbol (τ • e) ξ - 1)) *
    (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
  set g₂ : E → ℂ := fun ξ ↦ (2 * π * Complex.I * ((inner ℝ ξ e : ℝ) : ℂ)) *
    (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
  have hg₁_tg : g₁.HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const _).mul
      ((hasTemperateGrowth_translateSymbol (τ • e)).sub
        (Function.HasTemperateGrowth.const _))).mul hw0
  have he_tg : (fun ξ : E ↦ ((inner ℝ ξ e : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hg₂_tg : g₂.HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const _).mul he_tg).mul hw0
  have hpt : ∀ ξ : E, ‖g₁ ξ‖ ≤ ‖g₂ ξ‖ := fun ξ ↦ by
    simp only [g₁, g₂, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [translateSymbol, inner_smul_right,
      show 2 * π * (τ * inner ℝ ξ e) = τ * (2 * π * inner ℝ ξ e) by ring]
    have h1 := norm_exp_ofReal_mul_I_sub_one_le (τ * (2 * π * inner ℝ ξ e))
    have h2 : ‖((τ⁻¹ : ℝ) : ℂ)‖ * ‖Complex.exp (((τ * (2 * π * inner ℝ ξ e) : ℝ) : ℂ) *
        Complex.I) - 1‖ ≤ 2 * π * |inner ℝ ξ e| := by
      calc ‖((τ⁻¹ : ℝ) : ℂ)‖ * _
          ≤ |τ|⁻¹ * |τ * (2 * π * inner ℝ ξ e)| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = |τ|⁻¹ * (|τ| * (2 * π * |inner ℝ ξ e|)) := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        _ = 2 * π * |inner ℝ ξ e| := by
            rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hτ), one_mul]
    refine h2.trans_eq ?_
    simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  have hg₂_bd : ∀ ξ : E, ‖g₂ ξ‖ ≤ 2 * π * ‖e‖ := fun ξ ↦ by
    simp only [g₂, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))]
    have hξ : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
      refine le_of_sq_le_sq ?_ zero_le_one
      have hpow : ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 = (1 + ‖ξ‖ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one]
      rw [mul_pow, hpow, mul_comm, inv_mul_le_iff₀ (by positivity)]
      linarith
    calc 2 * π * |inner ℝ ξ e| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)
        ≤ 2 * π * (‖ξ‖ * ‖e‖) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) := by
          gcongr; exact abs_real_inner_le_norm ξ e
      _ = 2 * π * ‖e‖ * (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
      _ ≤ 2 * π * ‖e‖ * 1 := by gcongr
      _ = 2 * π * ‖e‖ := mul_one _
  have hg₁_bd : ∀ ξ : E, ‖g₁ ξ‖ ≤ 2 * π * ‖e‖ := fun ξ ↦ (hpt ξ).trans (hg₂_bd ξ)
  obtain ⟨G₁, hG₁, hae₁, -⟩ := exists_smulLeftCLM_fourier_mul_eq hg₁_tg (by positivity) hg₁_bd u
  obtain ⟨G₂, hG₂, hae₂, -⟩ := exists_smulLeftCLM_fourier_mul_eq hg₂_tg (by positivity) hg₂_bd u
  have hpow : ∀ ξ : E, (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      (((1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ) =
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := fun ξ ↦ by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    congr 2; ring
  have hEq₁ : ‖diffQuotH s τ e (BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) u)‖ =
      ‖G₁‖ := by
    refine BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq ?_
    rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      smulLeftCLM_smulLeftCLM_apply hg₁_tg hws1] at hG₁
    rw [← hG₁, toDistr_diffQuotH, BesselPotentialSpace.toDistr_inclusion, fourier_diffQuotDist,
      map_smul, map_sub,
      smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_translateSymbol (τ • e)) hws]
    have hsym : g₁ * (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ)) =
        ((τ⁻¹ : ℝ) : ℂ) • (translateSymbol (τ • e) *
            (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) -
          fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by
      ext ξ
      simp only [g₁, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [mul_assoc, hpow ξ]; ring
    rw [hsym, smulLeftCLM_smul (((hasTemperateGrowth_translateSymbol (τ • e)).mul hws).sub hws),
      smulLeftCLM_sub ((hasTemperateGrowth_translateSymbol (τ • e)).mul hws) hws,
      smul_apply, sub_apply]
  have hEq₂ : ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)
      (lineDerivH (s + 1) e u)‖ = ‖G₂‖ := by
    refine BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq ?_
    rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      smulLeftCLM_smulLeftCLM_apply hg₂_tg hws1] at hG₂
    rw [← hG₂, BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH, fourier_lineDerivOp_eq,
      map_smul, smulLeftCLM_smulLeftCLM_apply he_tg hws]
    have hsym : g₂ * (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ)) =
        (2 * π * Complex.I) • ((fun ξ : E ↦ ((inner ℝ ξ e : ℝ) : ℂ)) *
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))) := by
      ext ξ
      simp only [g₂, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, hpow ξ]; ring
    rw [hsym, smulLeftCLM_smul (he_tg.mul hws), smul_apply]
  rw [hEq₁, hEq₂]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hae₁, hae₂] with ξ h1 h2
  rw [h1, h2, norm_mul (g₁ ξ), norm_mul (g₂ ξ)]
  exact mul_le_mul_of_nonneg_right (hpt ξ) (norm_nonneg _)

/-- Uniform `H^s` bound on difference quotients in terms of `‖u‖_{H^{s+1}}`. -/
theorem norm_diffQuotH_le (s τ : ℝ) (e : E) (u : H^{s + 1}(E, ℂ)) :
    ‖diffQuotH s τ e (BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) u)‖ ≤
      2 * π * ‖e‖ * ‖u‖ :=
  (norm_diffQuotH_le_lineDerivH s τ e u).trans
    ((BesselPotentialSpace.norm_inclusion_apply_le _ _).trans (norm_lineDerivH_le (s + 1) e u))

/-- Exact discrete Leibniz rule for `diffQuotH` on `mulLinfL2H`. -/
theorem diffQuotH_mulLinfL2H {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (τ : ℝ) (e : E)
    (u : H^{r}(E, ℂ)) (v : H^{0}(E, ℂ)) :
    diffQuotH 0 τ e (mulLinfL2H hr u v) =
      mulLinfL2H hr (translateH r (τ • e) u) (diffQuotH 0 τ e v) +
        mulLinfL2H hr (diffQuotH r τ e u) v := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext ?_)
  have hmp : MeasurePreserving (· + τ • e) (volume : Measure E) volume :=
    measurePreserving_add_right volume (τ • e)
  have hmul_shift : (fun x ↦ (mulLinfL2H hr u v).toLp (x + τ • e)) =ᵐ[volume]
      fun x ↦ toLpZeroH hr0 u (x + τ • e) * v.toLp (x + τ • e) :=
    hmp.quasiMeasurePreserving.ae_eq_comp (toLp_mulLinfL2H_ae hr u v)
  filter_upwards [diffQuotH_zero_toLp_ae τ e (mulLinfL2H hr u v),
    Lp.coeFn_add (mulLinfL2H hr (translateH r (τ • e) u) (diffQuotH 0 τ e v)).toLp
      (mulLinfL2H hr (diffQuotH r τ e u) v).toLp,
    toLp_mulLinfL2H_ae hr (translateH r (τ • e) u) (diffQuotH 0 τ e v),
    toLp_mulLinfL2H_ae hr (diffQuotH r τ e u) v,
    toLp_mulLinfL2H_ae hr u v, hmul_shift,
    translateH_toLpZeroH_ae hr0 (τ • e) u,
    diffQuotH_toLpZeroH_ae hr0 τ e u,
    diffQuotH_zero_toLp_ae τ e v] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [BesselPotentialSpace.toLpₗᵢ_apply, map_add, h1, h2, Pi.add_apply, h3, h4, h5, h6, h7,
    h8, h9]
  ring

/-- Sharp norm estimate for the difference quotient of `mulLinfL2H hr u v`. -/
theorem norm_diffQuotH_mulLinfL2H_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    {M : ℝ} (hM : 0 ≤ M) {u : H^{r}(E, ℂ)}
    (hu : ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : 0 ≤ r) u x‖ ≤ M)
    (τ : ℝ) (e : E) (v : H^{0}(E, ℂ)) :
    ‖diffQuotH 0 τ e (mulLinfL2H hr u v)‖ ≤
      M * ‖diffQuotH 0 τ e v‖ + ‖mulLinfL2H hr (diffQuotH r τ e u) v‖ := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [diffQuotH_mulLinfL2H hr τ e u v]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have hshift : ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH hr0 (translateH r (τ • e) u) x‖ ≤ M := by
    have hmp : MeasurePreserving (· + τ • e) (volume : Measure E) volume :=
      measurePreserving_add_right volume (τ • e)
    filter_upwards [translateH_toLpZeroH_ae hr0 (τ • e) u,
      hmp.quasiMeasurePreserving.tendsto_ae.eventually hu] with x hx hM'
    rw [hx]; exact hM'
  exact norm_mulLinfL2H_le_of_ae_le hr hM hshift (diffQuotH 0 τ e v)

/-- Sharp `H^0 = L²` norm bound for `Δ_τ^e (g · u)` when `‖g‖_∞ ≤ M₀` and `‖Dg‖_∞ ≤ M₁`. -/
theorem norm_diffQuotH_smulSmoothH_zero_le {g : E → ℂ} (hg : g.HasTemperateGrowth)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hg₀ : ∀ x, ‖g x‖ ≤ M₀) (hg₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁)
    (hbd₀ : ∀ j ≤ 0, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C)
    (τ : ℝ) (e : E) (u : H^{0}(E, ℂ)) :
    ‖diffQuotH 0 τ e
        ((smulSmoothH 0 hg hbd₀ (u.copy ((0 : ℕ) : ℝ) (by simp))).copy 0 (by simp))‖ ≤
      M₀ * ‖diffQuotH 0 τ e u‖ + M₁ * ‖e‖ * ‖u‖ := by
  by_cases hτ : τ = 0
  · subst hτ
    simp only [diffQuotH, inv_zero, Complex.ofReal_zero, zero_smul, zero_apply,
      norm_zero, mul_zero, zero_add]
    positivity
  set w : H^{0}(E, ℂ) :=
    (smulSmoothH 0 hg hbd₀ (u.copy ((0 : ℕ) : ℝ) (by simp))).copy 0 (by simp)
  have hmp : MeasurePreserving (· + τ • e) (volume : Measure E) volume :=
    measurePreserving_add_right volume (τ • e)
  have hw_ae : (w.toLp : E → ℂ) =ᵐ[volume] fun x ↦ g x * u.toLp x :=
    toLp_smulSmoothH_zero_ae hg hbd₀ u
  have hw_shift : (fun x ↦ w.toLp (x + τ • e)) =ᵐ[volume]
      fun x ↦ g (x + τ • e) * u.toLp (x + τ • e) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hw_ae
  have hg_lip : ∀ x : E, ‖((τ⁻¹ : ℝ) : ℂ) * (g (x + τ • e) - g x)‖ ≤ M₁ * ‖e‖ := fun x ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hg.1.differentiable (by simp)).differentiableAt)
      (fun y _ ↦ hg₁ y) (Set.mem_univ x) (Set.mem_univ (x + τ • e))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hmvt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    calc |τ|⁻¹ * ‖g (x + τ • e) - g x‖
        ≤ |τ|⁻¹ * (M₁ * (|τ| * ‖e‖)) := mul_le_mul_of_nonneg_left hmvt (by positivity)
      _ = (|τ|⁻¹ * |τ|) * (M₁ * ‖e‖) := by ring
      _ = M₁ * ‖e‖ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hτ), one_mul]
  let gs : E → ℂ := fun x ↦ g (x + τ • e)
  let gd : E → ℂ := fun x ↦ ((τ⁻¹ : ℝ) : ℂ) * (g (x + τ • e) - g x)
  have hgs : MemLp gs ⊤ (volume : Measure E) :=
    memLp_top_of_bound
      (hg.1.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      M₀ (ae_of_all _ fun x ↦ hg₀ _)
  have hgd : MemLp gd ⊤ (volume : Measure E) :=
    memLp_top_of_bound (continuous_const.mul
      ((hg.1.continuous.comp (continuous_id.add continuous_const)).sub
        hg.1.continuous)).aestronglyMeasurable (M₁ * ‖e‖) (ae_of_all _ hg_lip)
  let f₁ : Lp ℂ 2 (volume : Measure E) := hgs.toLp gs • (diffQuotH 0 τ e u).toLp
  let f₂ : Lp ℂ 2 (volume : Measure E) := hgd.toLp gd • u.toLp
  have hEq : (diffQuotH 0 τ e w).toLp = f₁ + f₂ := by
    refine Lp.ext ?_
    filter_upwards [diffQuotH_zero_toLp_ae τ e w, hw_ae, hw_shift, diffQuotH_zero_toLp_ae τ e u,
      Lp.coeFn_add f₁ f₂, Lp.coeFn_lpSMul (r := 2) (hgs.toLp gs) (diffQuotH 0 τ e u).toLp,
      Lp.coeFn_lpSMul (r := 2) (hgd.toLp gd) u.toLp, hgs.coeFn_toLp, hgd.coeFn_toLp] with
        x hdw hw hws hdu hadd hf1 hf2 hgsx hgdx
    rw [hdw, hw, hws, hadd, Pi.add_apply, hf1, hf2, Pi.smul_apply', Pi.smul_apply',
      smul_eq_mul, smul_eq_mul, hgsx, hgdx, hdu]
    simp only [gs, gd]; ring
  have hf₁_le : ‖f₁‖ ≤ M₀ * ‖diffQuotH 0 τ e u‖ := by
    have hle : ‖f₁‖ ≤ ‖(M₀ : ℂ) • (diffQuotH 0 τ e u).toLp‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (hgs.toLp gs) (diffQuotH 0 τ e u).toLp,
        hgs.coeFn_toLp, Lp.coeFn_smul (M₀ : ℂ) (diffQuotH 0 τ e u).toLp] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply', Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2, norm_mul (gs x),
        norm_mul (M₀ : ℂ), Complex.norm_real, Real.norm_of_nonneg hM₀]
      exact mul_le_mul_of_nonneg_right (hg₀ _) (norm_nonneg _)
    exact hle.trans_eq (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM₀, BesselPotentialSpace.norm_toLp_eq])
  have hf₂_le : ‖f₂‖ ≤ M₁ * ‖e‖ * ‖u‖ := by
    have hle : ‖f₂‖ ≤ ‖((M₁ * ‖e‖ : ℝ) : ℂ) • u.toLp‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (hgd.toLp gd) u.toLp,
        hgd.coeFn_toLp, Lp.coeFn_smul ((M₁ * ‖e‖ : ℝ) : ℂ) u.toLp] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply', Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2, norm_mul (gd x),
        norm_mul ((M₁ * ‖e‖ : ℝ) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hM₁ (norm_nonneg e))]
      exact mul_le_mul_of_nonneg_right (hg_lip x) (norm_nonneg _)
    exact hle.trans_eq (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hM₁ (norm_nonneg e)),
        BesselPotentialSpace.norm_toLp_eq])
  rw [← BesselPotentialSpace.norm_toLp_eq (diffQuotH 0 τ e w), hEq]
  exact (norm_add_le f₁ f₂).trans (add_le_add hf₁_le hf₂_le)

/-- **Fatou regularity theorem**: if difference quotients `Δ_τ^e u` are uniformly bounded in
`H^s(E, ℂ)` for `0 < |τ| ≤ 1`, then the distributional derivative `∂_e u` lies in `H^s(E, ℂ)`. -/
theorem memSobolev_lineDerivOp_of_diffQuotH_bounded (s : ℝ) (e : E) (u : H^{s}(E, ℂ))
    {B : ℝ} (hbd : ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ 1 → ‖diffQuotH s τ e u‖ ≤ B) :
    MemSobolev s 2 (∂_{e} u.toDistr) := by
  set G₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  have hws := hasTemperateGrowth_besselWeight' (E := E) (s / 2)
  have he_tg : (fun ξ : E ↦ ((inner ℝ ξ e : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hG₀ : smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) =
      G₀ := by
    rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, u.bessel_toDistr_eq_toLp,
      Lp.fourier_toTemperedDistribution_eq]
  let τseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let mseq : ℕ → E → ℂ := fun k ξ ↦ ((τseq k : ℝ)⁻¹ : ℂ) * (translateSymbol (τseq k • e) ξ - 1)
  have hτ_ne : ∀ k : ℕ, τseq k ≠ 0 := fun k ↦ inv_ne_zero (by positivity)
  have hτ_le : ∀ k : ℕ, |τseq k| ≤ 1 := fun k ↦ by
    rw [abs_of_pos (by positivity : (0 : ℝ) < τseq k)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hτ_tendsto : Tendsto τseq atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hτ_ne)
    change Tendsto ((fun r : ℝ ↦ r⁻¹) ∘ fun k : ℕ ↦ (k : ℝ) + 1) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlint_le : ∀ k : ℕ,
      ∫⁻ ξ : E, ‖mseq k ξ * G₀ ξ‖ₑ ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (B ^ 2) := by
    intro k
    have hm_tg : (mseq k).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).mul
        ((hasTemperateGrowth_translateSymbol (τseq k • e)).sub
          (Function.HasTemperateGrowth.const _))
    have hm_bd : ∀ ξ : E, ‖mseq k ξ‖ ≤ 2 * |τseq k|⁻¹ := fun ξ ↦ by
      dsimp only [mseq]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hsub : ‖translateSymbol (τseq k • e) ξ - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_translateSymbol, norm_one]; norm_num)
      linarith [mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ |τseq k|⁻¹)]
    obtain ⟨Gk, hGk, haek, -⟩ := exists_smulLeftCLM_fourier_mul_eq hm_tg (by positivity) hm_bd u
    have hnormk : ‖diffQuotH s (τseq k) e u‖ = ‖Gk‖ := by
      refine BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq ?_
      rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        smulLeftCLM_smulLeftCLM_apply hm_tg hws] at hGk
      rw [← hGk, toDistr_diffQuotH, fourier_diffQuotDist, map_smul, map_sub,
        smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_translateSymbol (τseq k • e)) hws]
      have hsym : mseq k * (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) =
          ((τseq k : ℝ)⁻¹ : ℂ) • (translateSymbol (τseq k • e) *
              (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) -
            fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by
        ext ξ
        simp only [mseq, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hsym,
        smulLeftCLM_smul (((hasTemperateGrowth_translateSymbol (τseq k • e)).mul hws).sub hws),
        smulLeftCLM_sub ((hasTemperateGrowth_translateSymbol (τseq k • e)).mul hws) hws,
        smul_apply, sub_apply, Complex.ofReal_inv]
    have hGk_le : ‖Gk‖ ≤ B := hnormk ▸ hbd (τseq k) (hτ_ne k) (hτ_le k)
    have hsq : ∫ ξ : E, ‖mseq k ξ * G₀ ξ‖ ^ 2 ≤ B ^ 2 := by
      have hint_eq : ∫ ξ : E, ‖mseq k ξ * G₀ ξ‖ ^ 2 = ∫ ξ : E, ‖Gk ξ‖ ^ 2 :=
        integral_congr_ae (haek.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])
      rw [hint_eq, ← norm_sq_Lp_two_eq_integral]
      exact pow_le_pow_left₀ (norm_nonneg _) hGk_le 2
    have hmem_sq : Integrable (fun ξ : E ↦ ‖mseq k ξ * G₀ ξ‖ ^ 2) :=
      ((Lp.memLp Gk).norm.integrable_sq).congr
        (haek.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])
    calc ∫⁻ ξ : E, ‖mseq k ξ * G₀ ξ‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ ξ : E, ENNReal.ofReal (‖mseq k ξ * G₀ ξ‖ ^ 2) ∂volume := by
          refine lintegral_congr fun ξ ↦ ?_
          rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ENNReal.ofReal (∫ ξ : E, ‖mseq k ξ * G₀ ξ‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hmem_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (B ^ 2) := ENNReal.ofReal_le_ofReal hsq
  let f : E → ℂ := fun ξ ↦ (2 * π * Complex.I * ((inner ℝ ξ e : ℝ) : ℂ)) * G₀ ξ
  have hpt_lim : ∀ ξ : E, Tendsto (fun k ↦ ‖mseq k ξ * G₀ ξ‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (‖f ξ‖ₑ ^ (2 : ℝ))) := by
    intro ξ
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (((2 * π * (t * inner ℝ ξ e) : ℝ) : ℂ) * Complex.I))
        (2 * π * Complex.I * ((inner ℝ ξ e : ℝ) : ℂ)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ((2 * π * (t * inner ℝ ξ e) : ℝ) : ℂ) * Complex.I)
          (((2 * π * inner ℝ ξ e : ℝ) : ℂ) * Complex.I) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have h2 := h1.mul_const (((2 * π * inner ℝ ξ e : ℝ) : ℂ) * Complex.I)
        simp only [one_mul] at h2
        convert h2 using 1
        ext t
        simp only [Complex.ofReal_mul]; ring
      have hexp := hlin.cexp
      simp only [zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hexp
      convert hexp using 1
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    have hslope := hderiv.tendsto_slope_zero.comp hτ_tendsto
    have hslope_eq : (fun k ↦ mseq k ξ) =
        (fun t : ℝ ↦ t⁻¹ • (Complex.exp (((2 * π * ((0 + t) * inner ℝ ξ e) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((2 * π * (0 * inner ℝ ξ e) : ℝ) : ℂ) * Complex.I))) ∘ τseq := by
      ext k
      simp only [Function.comp_apply, mseq, translateSymbol, inner_smul_right, zero_add, zero_mul,
        mul_zero, Complex.ofReal_zero, Complex.exp_zero, Complex.real_smul, Complex.ofReal_inv]
    rw [← hslope_eq] at hslope
    have hmul : Tendsto (fun k ↦ mseq k ξ * G₀ ξ) atTop (𝓝 (f ξ)) :=
      hslope.mul tendsto_const_nhds
    exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto).comp
      (continuous_eNorm.continuousAt.tendsto.comp hmul)
  have hfatou : ∫⁻ ξ : E, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (B ^ 2) := by
    have hmeas : ∀ k : ℕ, AEMeasurable (fun ξ : E ↦ ‖mseq k ξ * G₀ ξ‖ₑ ^ (2 : ℝ)) volume := by
      intro k
      have hm_cont : Continuous (mseq k) :=
        continuous_const.mul
          (((hasTemperateGrowth_translateSymbol (τseq k • e)).1.continuous).sub continuous_const)
      exact ((hm_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G₀)).eNorm).pow_const 2
    have hliminf_eq : (fun ξ : E ↦ ‖f ξ‖ₑ ^ (2 : ℝ)) =
        fun ξ : E ↦ liminf (fun k ↦ ‖mseq k ξ * G₀ ξ‖ₑ ^ (2 : ℝ)) atTop :=
      funext fun ξ ↦ ((hpt_lim ξ).liminf_eq).symm
    rw [hliminf_eq]
    exact (lintegral_liminf_le' hmeas).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hlint_le).frequently)
  have hf_meas : AEStronglyMeasurable f (volume : Measure E) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable G₀)
  have hf_memLp : MemLp f 2 (volume : Measure E) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hf_meas]
    simpa only [ENNReal.toReal_ofNat] using hfatou.trans_lt ENNReal.ofReal_lt_top
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  refine ⟨hf_memLp.toLp f, ?_⟩
  rw [fourier_lineDerivOp_eq, map_smul, smulLeftCLM_smulLeftCLM_apply he_tg hws,
    mul_comm (fun ξ : E ↦ ((inner ℝ ξ e : ℝ) : ℂ)),
    ← smulLeftCLM_smulLeftCLM_apply hws he_tg, hG₀]
  ext φ
  rw [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← integral_smul]
  refine integral_congr_ae (hf_memLp.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply he_tg]
  simp only [f, smul_eq_mul]; ring

end TranslationsAndDiffQuots

/-! ### Section 2: Real Tempered Distributions -/

section RealDistributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complex conjugation of a complex-valued tempered distribution:
`(conjDistr T) φ = conj (T (conj ∘ φ))`. -/
def conjDistr (T : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) where
  toFun φ := starRingEnd ℂ (T (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)))
  map_add' φ ψ := by simp [map_add]
  map_smul' c φ := by
    have h : (c • φ).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) =
        (starRingEnd ℂ c) • (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
      ext x
      simp [SchwartzMap.postcompCLM_apply]
    simp [h, map_mul]
  cont := Complex.conjCLE.continuous.comp
    (T.continuous.comp (SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous)

@[simp]
theorem conjDistr_apply (T : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    conjDistr T φ = starRingEnd ℂ (T (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))) := by
  unfold conjDistr; rfl

/-- A complex-valued tempered distribution is real if it is invariant under `conjDistr`. -/
def IsRealDistr (T : 𝓢'(E, ℂ)) : Prop := conjDistr T = T

theorem isRealDistr_zero : IsRealDistr (0 : 𝓢'(E, ℂ)) := by
  ext φ; simp

theorem IsRealDistr.add {S T : 𝓢'(E, ℂ)} (hS : IsRealDistr S) (hT : IsRealDistr T) :
    IsRealDistr (S + T) := by
  ext φ
  rw [conjDistr_apply, add_apply, map_add, ← conjDistr_apply, ← conjDistr_apply, hS, hT, add_apply]

theorem IsRealDistr.neg {T : 𝓢'(E, ℂ)} (hT : IsRealDistr T) : IsRealDistr (-T) := by
  ext φ
  rw [conjDistr_apply, neg_apply, map_neg, ← conjDistr_apply, hT, neg_apply]

theorem IsRealDistr.sub {S T : 𝓢'(E, ℂ)} (hS : IsRealDistr S) (hT : IsRealDistr T) :
    IsRealDistr (S - T) := by
  ext φ
  rw [conjDistr_apply, sub_apply, map_sub, ← conjDistr_apply, ← conjDistr_apply, hS, hT, sub_apply]

theorem IsRealDistr.ofReal_smul (c : ℝ) {T : 𝓢'(E, ℂ)} (hT : IsRealDistr T) :
    IsRealDistr ((c : ℂ) • T) := by
  ext φ
  rw [conjDistr_apply, smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
    ← conjDistr_apply, hT, smul_apply, smul_eq_mul]

theorem IsRealDistr.real_smul (c : ℝ) {T : 𝓢'(E, ℂ)} (hT : IsRealDistr T) :
    IsRealDistr (c • T) := by
  have h : (c • T : 𝓢'(E, ℂ)) = (c : ℂ) • T := by
    ext φ; simp [Complex.real_smul]
  rw [h]
  exact hT.ofReal_smul c

theorem isRealDistr_sum {ι : Type*} (s : Finset ι) {f : ι → 𝓢'(E, ℂ)}
    (hf : ∀ i ∈ s, IsRealDistr (f i)) : IsRealDistr (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsRealDistr (fun _ _ ha hb ↦ ha.add hb) isRealDistr_zero hf

theorem conjDistr_lineDerivOp (m : E) (T : 𝓢'(E, ℂ)) :
    conjDistr (∂_{m} T) = ∂_{m} (conjDistr T) := by
  ext φ
  simp only [conjDistr_apply, TemperedDistribution.lineDerivOp_apply_apply,
    SchwartzMap.lineDerivOp_postcompCLM, map_neg]

theorem IsRealDistr.lineDerivOp (m : E) {T : 𝓢'(E, ℂ)} (hT : IsRealDistr T) :
    IsRealDistr (∂_{m} T) := by
  rw [IsRealDistr, conjDistr_lineDerivOp, hT]

theorem IsRealDistr.smulLeftCLM_ofReal {g : E → ℝ} (hg : g.HasTemperateGrowth)
    {T : 𝓢'(E, ℂ)} (hT : IsRealDistr T) :
    IsRealDistr (smulLeftCLM ℂ (fun x ↦ (g x : ℂ)) T) := by
  have hgc : (fun x : E ↦ (g x : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hg
  ext φ
  rw [conjDistr_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  have hpost : (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (g x : ℂ)) φ).postcompCLM
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) =
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ (g x : ℂ))
        (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
    ext x
    simp [SchwartzMap.postcompCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hgc, map_mul]
  rw [← hpost]
  exact congrArg (fun S : 𝓢'(E, ℂ) ↦ S (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (g x : ℂ)) φ)) hT

variable [FiniteDimensional ℝ E]

theorem conjDistr_laplacian (T : 𝓢'(E, ℂ)) : conjDistr (Δ T) = Δ (conjDistr T) := by
  ext φ
  simp only [conjDistr_apply, TemperedDistribution.laplacian_apply_apply,
    SchwartzMap.laplacian_postcompCLM]

theorem IsRealDistr.laplacian {T : 𝓢'(E, ℂ)} (hT : IsRealDistr T) : IsRealDistr (Δ T) := by
  rw [IsRealDistr, conjDistr_laplacian, hT]

variable [MeasurableSpace E] [BorelSpace E]

theorem conjDistr_besselPotential_two (T : 𝓢'(E, ℂ)) :
    conjDistr (besselPotential E ℂ 2 T) = besselPotential E ℂ 2 (conjDistr T) := by
  ext φ
  rw [TemperedDistribution.besselPotential_two_eq_sub_laplacian,
    TemperedDistribution.besselPotential_two_eq_sub_laplacian,
    conjDistr_apply, sub_apply, smul_apply, Complex.real_smul, map_sub, map_mul,
    Complex.conj_ofReal, ← conjDistr_apply, ← conjDistr_apply, conjDistr_laplacian,
    sub_apply, smul_apply, Complex.real_smul]

theorem IsRealDistr.besselPotential_neg_two {T : 𝓢'(E, ℂ)} (hT : IsRealDistr T) :
    IsRealDistr (besselPotential E ℂ (-2) T) := by
  have h := congrArg (besselPotential E ℂ (-2))
    (conjDistr_besselPotential_two (besselPotential E ℂ (-2) T))
  rw [besselPotential_besselPotential_apply, show (-2 : ℝ) + 2 = 0 by norm_num,
    besselPotential_zero, ContinuousLinearMap.id_apply, besselPotential_besselPotential_apply,
    show (2 : ℝ) + -2 = 0 by norm_num, besselPotential_zero, ContinuousLinearMap.id_apply] at h
  rw [IsRealDistr, ← h, hT]

/-- Conjugation of an `L²` tempered distribution equals pointwise conjugation in `L²`. -/
theorem conjDistr_toTemperedDistribution (f : Lp ℂ 2 (volume : Measure E)) :
    conjDistr (f : 𝓢'(E, ℂ)) =
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  ext φ
  rw [conjDistr_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
    ← integral_conj]
  refine integral_congr_ae (((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp f).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]
  simp [SchwartzMap.postcompCLM_apply, smul_eq_mul]

/-- An `L²` function defines a real distribution iff its imaginary part vanishes a.e. -/
theorem isRealDistr_toTemperedDistribution_iff (f : Lp ℂ 2 (volume : Measure E)) :
    IsRealDistr (f : 𝓢'(E, ℂ)) ↔ ∀ᵐ x ∂(volume : Measure E), (f x).im = 0 := by
  rw [IsRealDistr, conjDistr_toTemperedDistribution]
  have hinj : (((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (f : 𝓢'(E, ℂ)) ↔ (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f = f :=
    ⟨fun h ↦ LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) h, fun h ↦ by rw [h]⟩
  rw [hinj, Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [h, (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp f] with x hx hc
    rw [hc, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hx
    exact Complex.conj_eq_iff_im.mp hx
  · intro h
    filter_upwards [h, (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp f] with x hx hc
    rw [hc, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    exact Complex.conj_eq_iff_im.mpr hx

/-- Realness is preserved by Sobolev multiplication `mulH`. -/
theorem IsRealDistr.mulH {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) {u v : H^{s}(E, ℂ)}
    (hu : IsRealDistr u.toDistr) (hv : IsRealDistr v.toDistr) :
    IsRealDistr (TauCeti.mulH hs u v).toDistr := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [← toDistr_toLpZeroH hs0 (TauCeti.mulH hs u v), isRealDistr_toTemperedDistribution_iff]
  rw [← toDistr_toLpZeroH hs0 u, isRealDistr_toTemperedDistribution_iff] at hu
  rw [← toDistr_toLpZeroH hs0 v, isRealDistr_toTemperedDistribution_iff] at hv
  filter_upwards [toLpZeroH_mulH_ae hs u v, hu, hv] with x hmul hiu hiv
  rw [hmul, Complex.mul_im, hiu, hiv]; ring

/-- For `s ≥ 0`, the real elements of `H^s(E, ℂ)` form a closed subset. -/
theorem isClosed_isRealDistr_H {s : ℝ} (hs : 0 ≤ s) :
    IsClosed {u : H^{s}(E, ℂ) | IsRealDistr u.toDistr} := by
  have hset : {u : H^{s}(E, ℂ) | IsRealDistr u.toDistr} =
      {u : H^{s}(E, ℂ) |
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) (toLpZeroH hs u) =
          toLpZeroH hs u} := by
    ext u
    change IsRealDistr u.toDistr ↔
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (toLpZeroH hs u) = toLpZeroH hs u
    rw [← toDistr_toLpZeroH hs u, IsRealDistr, conjDistr_toTemperedDistribution]
    exact ⟨fun h ↦ LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) h, fun h ↦ by rw [h]⟩
  rw [hset]
  have hfun : (toLpZeroH hs : H^{s}(E, ℂ) → Lp ℂ 2 (volume : Measure E)) =
      fun u ↦ (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2) (BesselPotentialSpace.inclusion hs u) :=
    funext fun u ↦ by rw [toLpZeroH_eq_inclusion_toLp hs, BesselPotentialSpace.toLpₗᵢ_apply]
  have htoLp : Continuous (toLpZeroH hs : H^{s}(E, ℂ) → Lp ℂ 2 (volume : Measure E)) := by
    rw [hfun]
    exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).continuous.comp
      (BesselPotentialSpace.inclusion hs).continuous
  exact isClosed_eq
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)).continuous.comp htoLp)
    htoLp

end RealDistributions

/-! ### Section 3: Classical `C^∞` Representative Extraction -/

section SmoothRepresentative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of any directional derivative of a Schwartz function vanishes. -/
private theorem integral_lineDerivOp_eq_zero (φ : 𝓢(E, ℂ)) (m : E) :
    ∫ x : E, ∂_{m} φ x = 0 := by
  have h0 : 𝓕 (∂_{m} φ) 0 = ∫ x : E, ∂_{m} φ x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']; simp
  rw [← h0, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp

/-- If `f` is `C^∞`, `g` is continuous, and `∂_m f = g` in the sense of tempered distributions
(via `L²` representatives), then `g x = fderiv ℝ f x m` everywhere. -/
theorem fderiv_eq_of_lineDerivOp_eq {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : Continuous g)
    {flp glp : Lp ℂ 2 (volume : Measure E)} (hflp : (flp : E → ℂ) =ᵐ[volume] f)
    (hglp : (glp : E → ℂ) =ᵐ[volume] g) (m : E)
    (hd : ∂_{m} (flp : 𝓢'(E, ℂ)) = (glp : 𝓢'(E, ℂ))) :
    ∀ x : E, g x = fderiv ℝ f x m := by
  have hint_zero : ∀ (φ : E → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x : E, φ x * (g x - fderiv ℝ f x m) = 0 := by
    intro φ hφ hφcs
    let φS : 𝓢(E, ℂ) := hφcs.toSchwartzMap hφ
    let ψS : 𝓢(E, ℂ) := (hφcs.mul_right (f' := f)).toSchwartzMap (hφ.mul hf)
    have h1 := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φS) hd
    rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply] at h1
    simp only [neg_apply, neg_smul, integral_neg] at h1
    have hflp_int : ∫ x : E, ∂_{m} φS x • flp x = ∫ x : E, fderiv ℝ φ x m * f x := by
      refine integral_congr_ae (hflp.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]; rfl
    have hglp_int : ∫ x : E, φS x • glp x = ∫ x : E, φ x * g x := by
      refine integral_congr_ae (hglp.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, smul_eq_mul]; rfl
    rw [hflp_int, hglp_int] at h1
    have hprod := integral_lineDerivOp_eq_zero ψS m
    have hprod_eq : ∀ x : E, ∂_{m} ψS x = fderiv ℝ φ x m * f x + φ x * fderiv ℝ f x m := by
      intro x
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      change fderiv ℝ (φ * f) x m = _
      have hfd := ((hφ.differentiable (by simp) x).hasFDerivAt.mul
        (hf.differentiable (by simp) x).hasFDerivAt).fderiv
      have hfdm := congrArg (fun L : E →L[ℝ] ℂ ↦ L m) hfd
      simp only [add_apply, smul_apply, smul_eq_mul] at hfdm
      rw [hfdm]; ring
    simp_rw [hprod_eq] at hprod
    have hcs1 : HasCompactSupport fun x : E ↦ fderiv ℝ φ x m * f x := by
      refine HasCompactSupport.of_support_subset_isCompact hφcs.isCompact fun x hx ↦ ?_
      have hfd_ne : fderiv ℝ φ x ≠ 0 := fun h0 ↦ hx (by simp [h0])
      exact tsupport_fderiv_subset ℝ (subset_tsupport _ hfd_ne)
    have hint1 : Integrable fun x : E ↦ fderiv ℝ φ x m * f x :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        hf.continuous).integrable_of_hasCompactSupport hcs1
    have hint2 : Integrable fun x : E ↦ φ x * fderiv ℝ f x m :=
      (hφ.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hφcs.mul_right
    have hint3 : Integrable fun x : E ↦ φ x * g x :=
      (hφ.continuous.mul hg).integrable_of_hasCompactSupport hφcs.mul_right
    rw [integral_add hint1 hint2] at hprod
    have hsub : ∫ x : E, φ x * (g x - fderiv ℝ f x m) =
        (∫ x : E, φ x * g x) - ∫ x : E, φ x * fderiv ℝ f x m := by
      simp_rw [mul_sub]; exact integral_sub hint3 hint2
    rw [hsub, ← h1]
    have hneg : -(∫ x : E, fderiv ℝ φ x m * f x) - ∫ x : E, φ x * fderiv ℝ f x m =
        -((∫ x : E, fderiv ℝ φ x m * f x) + ∫ x : E, φ x * fderiv ℝ f x m) := by ring
    rw [hneg, hprod, neg_zero]
  intro x₀
  by_contra hne
  let w : ℂ := g x₀ - fderiv ℝ f x₀ m
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  let h : E → ℝ := fun x ↦ (starRingEnd ℂ w * (g x - fderiv ℝ f x m)).re
  have hh_cont : Continuous h :=
    Complex.continuous_re.comp (continuous_const.mul
      (hg.sub ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hh_pos : 0 < h x₀ := by
    have hnorm : (starRingEnd ℂ w * w).re = ‖w‖ ^ 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [h, w, hnorm] using sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt (h x₀ / 2) (by linarith)
  let b : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : E → ℂ := fun x ↦ (b x : ℂ) * starRingEnd ℂ w
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const
  have hφ_cs : HasCompactSupport φ :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hzero := congrArg (RCLike.re (K := ℂ)) (hint_zero φ hφ_smooth hφ_cs)
  have hint_φ : Integrable fun x : E ↦ φ x * (g x - fderiv ℝ f x m) :=
    (hφ_smooth.continuous.mul
      (hg.sub ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)))
      |>.integrable_of_hasCompactSupport hφ_cs.mul_right
  rw [← integral_re hint_φ, map_zero] at hzero
  have hre_eq : (fun x : E ↦ RCLike.re (φ x * (g x - fderiv ℝ f x m))) = fun x ↦ b x * h x := by
    ext x; simp only [φ, h, mul_assoc, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  rw [hre_eq] at hzero
  have hbh_nonneg : ∀ x : E, 0 ≤ b x * h x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · have hd' : |h x - h x₀| < h x₀ / 2 := by
        simpa [Real.dist_eq] using hr (Metric.mem_ball.mp hx)
      exact mul_nonneg b.nonneg (by linarith [(abs_lt.mp hd').1])
    · have hbx : b x = 0 := by
        by_contra hne'
        have : x ∈ Function.support b := hne'
        rw [b.support_eq] at this; exact hx this
      rw [hbx, zero_mul]
  have hbh_ne : (fun x : E ↦ b x * h x) x₀ ≠ 0 := by
    dsimp only
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_mul]
    exact ne_of_gt hh_pos
  have hpos := (b.continuous.mul hh_cont).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := (volume : Measure E)) b.hasCompactSupport.mul_right hbh_nonneg hbh_ne
  exact ne_of_gt hpos hzero

/-- **Smooth real representative extraction**: a real `L²` distribution lying in `H^k(E, ℂ)` for
every `k : ℕ` is represented by a `C^∞` real function `f : E → ℝ` whose classical first and second
derivatives agree a.e. with the distributional derivatives. -/
theorem exists_contDiff_real_of_memSobolev_all (u : H^{0}(E, ℂ)) (hreal : IsRealDistr u.toDistr)
    (hall : ∀ k : ℕ, MemSobolev (k : ℝ) 2 u.toDistr) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      (u.toLp : E → ℂ) =ᵐ[volume] (fun x ↦ (f x : ℂ)) ∧
      (∀ (m : E) (du : H^{0}(E, ℂ)), du.toDistr = ∂_{m} u.toDistr →
        (du.toLp : E → ℂ) =ᵐ[volume] fun x ↦ (fderiv ℝ f x m : ℂ)) ∧
      (∀ (m₁ m₂ : E) (ddu : H^{0}(E, ℂ)), ddu.toDistr = ∂_{m₁} (∂_{m₂} u.toDistr) →
        (ddu.toLp : E → ℂ) =ᵐ[volume]
          fun x ↦ (fderiv ℝ (fun y ↦ fderiv ℝ f y m₂) x m₁ : ℂ)) := by
  have hu_mem : ∀ k : ℕ, MemSobolev (k : ℝ) 2 (u.toLp : 𝓢'(E, ℂ)) := fun k ↦ by
    rw [toLp_toTemperedDistribution_zero']; exact hall k
  obtain ⟨g₀, hg₀_cd, hg₀_ae⟩ :=
    (hu_mem (Module.finrank ℝ E + 1)).exists_contDiff_ae_eq (k := 0) (by push_cast; linarith)
  have hg₀_smooth : ContDiff ℝ ∞ g₀ := by
    rw [contDiff_infty]
    intro k
    obtain ⟨gk, hgk_cd, hgk_ae⟩ :=
      (hu_mem (Module.finrank ℝ E + k + 1)).exists_contDiff_ae_eq (k := k) (by push_cast; linarith)
    exact ((hg₀_cd.continuous.ae_eq_iff_eq volume hgk_cd.continuous).1
      (hg₀_ae.symm.trans hgk_ae)) ▸ hgk_cd
  let f : E → ℝ := fun x ↦ (g₀ x).re
  have hf_smooth : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hg₀_smooth
  have hg₀_im : ∀ x : E, (g₀ x).im = 0 := by
    have him_ae : (fun x : E ↦ (g₀ x).im) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      have hru : ∀ᵐ x ∂(volume : Measure E), (u.toLp x).im = 0 := by
        rw [← isRealDistr_toTemperedDistribution_iff, toLp_toTemperedDistribution_zero']
        exact hreal
      filter_upwards [hg₀_ae, hru] with x hx him; rw [← hx, him]
    exact congrFun (((Complex.continuous_im.comp hg₀_smooth.continuous).ae_eq_iff_eq volume
      continuous_const).1 him_ae)
  have hg₀_eq : g₀ = fun x ↦ (f x : ℂ) := by
    ext x
    exact Complex.ext rfl (by simp [hg₀_im x])
  have hu_ae : (u.toLp : E → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) := by
    simpa [hg₀_eq] using hg₀_ae
  have hfd_ofReal : ∀ (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (m x : E),
      fderiv ℝ (fun y ↦ (φ y : ℂ)) x m = (fderiv ℝ φ x m : ℂ) := fun φ hφ m x ↦ by
    have hcomp := fderiv_comp x Complex.ofRealCLM.differentiableAt (hφ.differentiable (by simp) x)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv,
      Complex.ofRealCLM_apply] using congrArg (fun L : E →L[ℝ] ℂ ↦ L m) hcomp
  have h1 : ∀ (m : E) (du : H^{0}(E, ℂ)), du.toDistr = ∂_{m} u.toDistr →
      (du.toLp : E → ℂ) =ᵐ[volume] fun x ↦ (fderiv ℝ f x m : ℂ) := by
    intro m du hdu
    have hmem : MemSobolev ((Module.finrank ℝ E + 1 : ℕ) : ℝ) 2 (du.toLp : 𝓢'(E, ℂ)) := by
      rw [toLp_toTemperedDistribution_zero', hdu]
      exact ((hall (Module.finrank ℝ E + 2)).lineDerivOp (m := m)).mono (by push_cast; linarith)
    obtain ⟨gd, hgd_cd, hgd_ae⟩ :=
      hmem.exists_contDiff_ae_eq (k := 0) (by push_cast; linarith)
    have hd_eq : ∂_{m} (u.toLp : 𝓢'(E, ℂ)) = (du.toLp : 𝓢'(E, ℂ)) := by
      rw [toLp_toTemperedDistribution_zero', toLp_toTemperedDistribution_zero', hdu]
    have hpt := fderiv_eq_of_lineDerivOp_eq (hg₀_eq ▸ hg₀_smooth) hgd_cd.continuous hu_ae hgd_ae m
      hd_eq
    exact hgd_ae.trans (ae_of_all _ fun x ↦ by rw [hpt x, hfd_ofReal f hf_smooth m x])
  refine ⟨f, hf_smooth, hu_ae, h1, ?_⟩
  intro m₁ m₂ ddu hddu
  let du : H^{0}(E, ℂ) :=
    (((hall 1).lineDerivOp (m := m₂)).mono (by norm_num)).toBesselPotentialSpace
  have hdu_distr : du.toDistr = ∂_{m₂} u.toDistr := MemSobolev.toBesselPotentialSpace_toDistr _
  have hdu_ae := h1 m₂ du hdu_distr
  have hddu_mem : MemSobolev ((Module.finrank ℝ E + 1 : ℕ) : ℝ) 2 (ddu.toLp : 𝓢'(E, ℂ)) := by
    rw [toLp_toTemperedDistribution_zero', hddu]
    exact (((hall (Module.finrank ℝ E + 3)).lineDerivOp (m := m₂)).lineDerivOp (m := m₁)).mono
      (by push_cast; linarith)
  obtain ⟨gdd, hgdd_cd, hgdd_ae⟩ :=
    hddu_mem.exists_contDiff_ae_eq (k := 0) (by push_cast; linarith)
  have hd2_eq : ∂_{m₁} (du.toLp : 𝓢'(E, ℂ)) = (ddu.toLp : 𝓢'(E, ℂ)) := by
    rw [toLp_toTemperedDistribution_zero', toLp_toTemperedDistribution_zero', hdu_distr, hddu]
  have hf_m₂_smooth : ContDiff ℝ ∞ fun y ↦ fderiv ℝ f y m₂ :=
    (hf_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hpt := fderiv_eq_of_lineDerivOp_eq (Complex.ofRealCLM.contDiff.comp hf_m₂_smooth)
    hgdd_cd.continuous hdu_ae hgdd_ae m₁ hd2_eq
  exact hgdd_ae.trans (ae_of_all _ fun x ↦ by
    dsimp only; rw [hpt x]
    change fderiv ℝ (fun y ↦ (fderiv ℝ f y m₂ : ℂ)) x m₁ = _
    exact hfd_ofReal _ hf_m₂_smooth m₁ x)

end SmoothRepresentative

/-! ### Section 4: Simplified Günther Quadratic PDE Identity -/

section GuntherIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem toDistr_sum_H {ι : Type*} {s : ℝ} (t : Finset ι) (f : ι → H^{s}(E, ℂ)) :
    (∑ i ∈ t, f i).toDistr = ∑ i ∈ t, (f i).toDistr := by
  induction t using Finset.cons_induction with
  | empty => simp [BesselPotentialSpace.toDistr_zero]
  | cons a t ha ih => simp [Finset.sum_cons, BesselPotentialSpace.toDistr_add, ih]

/-- First quadratic Günther operator `φ_j(v) := J^{-2} (- (2π)⁻² ∑_a (Δ v_a)(∂_j v_a))`. -/
@[expose] def guntherPhi {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) (j : Fin n) (v : Fin q → H^{s}(E, ℂ)) :
    H^{s}(E, ℂ) :=
  (besselNegTwoH (s - 2)
    ((-((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
      ∑ a : Fin q,
        mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
          (laplacianH s (v a))
          (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
            (lineDerivH s (b j) (v a))))).copy s (by ring)

/-- Second quadratic Günther operator
`R_{ij}(v) := J^{-2}(∑_a [(∂_i v_a)(∂_j v_a) + 2(2π)⁻²(Δ v_a)(∂_i ∂_j v_a)`
`- 2(2π)⁻² ∑_k (∂_k ∂_i v_a)(∂_k ∂_j v_a)])`. -/
@[expose] def guntherR {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) (i j : Fin n) (v : Fin q → H^{s}(E, ℂ)) :
    H^{s}(E, ℂ) :=
  (besselNegTwoH (s - 2)
    (∑ a : Fin q,
      (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
          (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b i) (v a)))
          (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b j) (v a)))
        + (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
          mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            (laplacianH s (v a))
            ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))
        - (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
          ∑ k : Fin n,
            mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))))
    ).copy s (by ring)

/-- Definitional equation for `guntherPhi`. -/
theorem guntherPhi_def {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) (j : Fin n) (v : Fin q → H^{s}(E, ℂ)) :
    guntherPhi b hs j v =
      (besselNegTwoH (s - 2)
        ((-((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
          ∑ a : Fin q,
            mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              (laplacianH s (v a))
              (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
                (lineDerivH s (b j) (v a))))).copy s (by ring) := rfl

/-- Definitional equation for `guntherR`. -/
theorem guntherR_def {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) (i j : Fin n) (v : Fin q → H^{s}(E, ℂ)) :
    guntherR b hs i j v =
      (besselNegTwoH (s - 2)
        (∑ a : Fin q,
          (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
                (lineDerivH s (b i) (v a)))
              (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
                (lineDerivH s (b j) (v a)))
            + (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
              mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
                (laplacianH s (v a))
                ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))
            - (((2 * ((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)) •
              ∑ k : Fin n,
                mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
                  ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring))
                  ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (v a))).copy (s - 2)
                    (by ring))))).copy s (by ring) := rfl

/-- Symmetry `R_{ij}(v) = R_{ji}(v)`. -/
theorem guntherR_symm {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) (i j : Fin n) (v : Fin q → H^{s}(E, ℂ)) :
    guntherR b hs i j v = guntherR b hs j i v := by
  unfold guntherR
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
      (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b i) (v a)))
      (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b j) (v a))) =
      mulH (by linarith)
      (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b j) (v a)))
      (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) (lineDerivH s (b i) (v a))) :=
    mulH_comm _ _ _
  have h2 : (lineDerivH (s - 1) (b i) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring) =
      (lineDerivH (s - 1) (b j) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring) := by
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring)]
    simp only [toDistr_lineDerivH]
    exact TemperedDistribution.lineDerivOp_comm (v a).toDistr (b i) (b j)
  have h3 : ∀ k : Fin n,
      mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
        ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring))
        ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring)) =
      mulH (by linarith)
        ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))
        ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring)) :=
    fun k ↦ mulH_comm _ _ _
  rw [h1, h2]
  simp_rw [h3]

/-- `guntherPhi` preserves realness of distributions. -/
theorem isRealDistr_guntherPhi {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) (j : Fin n) {v : Fin q → H^{s}(E, ℂ)}
    (hv : ∀ a, IsRealDistr (v a).toDistr) :
    IsRealDistr (guntherPhi b hs j v).toDistr := by
  unfold guntherPhi
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_besselNegTwoH]
  refine IsRealDistr.besselPotential_neg_two ?_
  rw [BesselPotentialSpace.toDistr_smul, ← Complex.ofReal_neg]
  refine IsRealDistr.ofReal_smul _ ?_
  rw [toDistr_sum_H]
  refine isRealDistr_sum _ fun a _ ↦ IsRealDistr.mulH _ ?_ ?_
  · rw [toDistr_laplacianH]; exact (hv a).laplacian
  · rw [BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH]
    exact (hv a).lineDerivOp (b j)

/-- `guntherR` preserves realness of distributions. -/
theorem isRealDistr_guntherR {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {s : ℝ}
    (hs : Module.finrank ℝ E + 4 < 2 * s) (i j : Fin n) {v : Fin q → H^{s}(E, ℂ)}
    (hv : ∀ a, IsRealDistr (v a).toDistr) :
    IsRealDistr (guntherR b hs i j v).toDistr := by
  unfold guntherR
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_besselNegTwoH]
  refine IsRealDistr.besselPotential_neg_two ?_
  rw [toDistr_sum_H]
  refine isRealDistr_sum _ fun a _ ↦ ?_
  rw [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
    BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul, toDistr_sum_H]
  refine IsRealDistr.sub (IsRealDistr.add ?_ (IsRealDistr.ofReal_smul _ ?_))
    (IsRealDistr.ofReal_smul _ (isRealDistr_sum _ fun k _ ↦ ?_))
  · refine IsRealDistr.mulH _ ?_ ?_
    · rw [BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH]
      exact (hv a).lineDerivOp (b i)
    · rw [BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH]
      exact (hv a).lineDerivOp (b j)
  · refine IsRealDistr.mulH _ ?_ ?_
    · rw [toDistr_laplacianH]; exact (hv a).laplacian
    · rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_lineDerivH, toDistr_lineDerivH]
      exact ((hv a).lineDerivOp (b j)).lineDerivOp (b i)
  · refine IsRealDistr.mulH _ ?_ ?_
    · rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_lineDerivH, toDistr_lineDerivH]
      exact ((hv a).lineDerivOp (b i)).lineDerivOp (b k)
    · rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_lineDerivH, toDistr_lineDerivH]
      exact ((hv a).lineDerivOp (b j)).lineDerivOp (b k)

/-- Helper: `mulH` respects `BesselPotentialSpace.copy` and `inclusion` on distributions. -/
private theorem toDistr_mulH_eq_of_toDistr_eq {r s : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (hs : Module.finrank ℝ E < 2 * s) {u₁ v₁ : H^{r}(E, ℂ)} {u₂ v₂ : H^{s}(E, ℂ)}
    (hu : u₁.toDistr = u₂.toDistr) (hv : v₁.toDistr = v₂.toDistr) :
    (mulH hr u₁ v₁).toDistr = (mulH hs u₂ v₂).toDistr := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [← toDistr_toLpZeroH hr0, ← toDistr_toLpZeroH hs0]
  congr 1
  refine Lp.ext ?_
  filter_upwards [toLpZeroH_mulH_ae hr u₁ v₁, toLpZeroH_mulH_ae hs u₂ v₂] with x h1 h2
  rw [h1, h2, toLpZeroH_eq_of_toDistr_eq hr0 hs0 hu, toLpZeroH_eq_of_toDistr_eq hr0 hs0 hv]

/-- Helper: `mulH` and `mulLinfL2H` coincide on distributions when the factors agree. -/
private theorem toDistr_mulH_eq_mulLinfL2H {r t : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (ht : Module.finrank ℝ E < 2 * t) (w : H^{r}(E, ℂ)) (z₁ : H^{r}(E, ℂ))
    (z₂ : H^{t}(E, ℂ)) (w₀ : H^{0}(E, ℂ)) (hz : z₁.toDistr = z₂.toDistr)
    (hw : w.toDistr = w₀.toDistr) :
    (mulH hr w z₁).toDistr = (mulLinfL2H ht z₂ w₀).toDistr := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have ht0 : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [← BesselPotentialSpace.toDistr_inclusion hr0]
  congr 1
  rw [mulH_comm, ← mulLinfL2H_inclusion_eq_mulH hr]
  refine (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext ?_)
  simp only [BesselPotentialSpace.toLpₗᵢ_apply]
  filter_upwards [toLp_mulLinfL2H_ae hr z₁ (BesselPotentialSpace.inclusion hr0 w),
    toLp_mulLinfL2H_ae ht z₂ w₀] with x hx hy
  have hw_lp : (BesselPotentialSpace.inclusion hr0 w).toLp = w₀.toLp := by
    have hw0 : toLpZeroH le_rfl w₀ = w₀.toLp := by
      rw [toLpZeroH_eq_inclusion_toLp]
      congr 1
      exact BesselPotentialSpace.ext (by simp)
    rw [← toLpZeroH_eq_inclusion_toLp hr0 w, ← hw0]
    exact toLpZeroH_eq_of_toDistr_eq hr0 le_rfl hw
  rw [hx, hy, toLpZeroH_eq_of_toDistr_eq hr0 ht0 hz, hw_lp]

/-- Helper Leibniz step for `∂_m (w · z)` with `w ∈ H^{s-2}` and `z ∈ H^{s-1}`. -/
private theorem gunther_leibniz_step {s : ℝ} (hs : Module.finrank ℝ E + 4 < 2 * s) (hs3 : 3 ≤ s)
    (m : E) (w : H^{s - 2}(E, ℂ)) (z : H^{s - 1}(E, ℂ)) :
    ∂_{m} (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) w
      (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) z)).toDistr =
    (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) w
      ((lineDerivH (s - 1) m z).copy (s - 2) (by ring))).toDistr +
    (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (s - 1)) z
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (lineDerivH 1 m (BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ s - 2) w)))
      ).toDistr := by
  have hs2_1 : (1 : ℝ) ≤ s - 2 := by linarith
  have h1 : (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2)) w
        (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) z)).toDistr =
      (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (s - 1)) z
        (BesselPotentialSpace.inclusion zero_le_one
          (BesselPotentialSpace.inclusion hs2_1 w))).toDistr :=
    toDistr_mulH_eq_mulLinfL2H _ _ w _ z _ (by simp) (by simp)
  rw [h1, lineDeriv_mulLinfL2H (by linarith : Module.finrank ℝ E + 2 < 2 * (s - 1)) m z
    (BesselPotentialSpace.inclusion hs2_1 w), BesselPotentialSpace.toDistr_add]
  congr 1
  exact (toDistr_mulH_eq_mulLinfL2H _ _ w _ (lineDerivH (s - 1) m z) _
    (BesselPotentialSpace.toDistr_copy _ (by ring)) (by simp)).symm

/-- Helper Laplacian of a product `Δ (ui · uj)` expanded via `gunther_leibniz_step`. -/
private theorem gunther_laplacian_prod_step {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {s : ℝ} (hs : Module.finrank ℝ E + 4 < 2 * s) (hs3 : 3 ≤ s)
    (ui uj : H^{s - 1}(E, ℂ)) :
    Δ (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1)) ui uj).toDistr =
      ∑ k : Fin n,
        (2 • (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            ((lineDerivH (s - 1) (b k) ui).copy (s - 2) (by ring))
            ((lineDerivH (s - 1) (b k) uj).copy (s - 2) (by ring))).toDistr +
          (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (s - 1)) uj
            (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
              (lineDerivH 1 (b k) (BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ s - 2)
                ((lineDerivH (s - 1) (b k) ui).copy (s - 2) (by ring)))))).toDistr +
          (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (s - 1)) ui
            (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
              (lineDerivH 1 (b k) (BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ s - 2)
                ((lineDerivH (s - 1) (b k) uj).copy (s - 2) (by ring)))))).toDistr) := by
  rw [TemperedDistribution.laplacian_eq_sum b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lineDeriv_mulH (by linarith : Module.finrank ℝ E + 2 < 2 * (s - 1)) (b k) ui uj,
    BesselPotentialSpace.toDistr_add, LineDeriv.lineDerivOp_add]
  have hcopy1 : (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1 - 1))
        (lineDerivH (s - 1) (b k) ui)
        (BesselPotentialSpace.inclusion (by linarith : s - 1 - 1 ≤ s - 1) uj)).toDistr =
      (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
        ((lineDerivH (s - 1) (b k) ui).copy (s - 2) (by ring))
        (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) uj)).toDistr :=
    toDistr_mulH_eq_of_toDistr_eq _ _
      (BesselPotentialSpace.toDistr_copy _ (by ring)).symm (by simp)
  have hcopy2 : (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1 - 1))
        (BesselPotentialSpace.inclusion (by linarith : s - 1 - 1 ≤ s - 1) ui)
        (lineDerivH (s - 1) (b k) uj)).toDistr =
      (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
        ((lineDerivH (s - 1) (b k) uj).copy (s - 2) (by ring))
        (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) ui)).toDistr := by
    rw [mulH_comm]
    exact toDistr_mulH_eq_of_toDistr_eq _ _
      (BesselPotentialSpace.toDistr_copy _ (by ring)).symm (by simp)
  rw [hcopy1, hcopy2, gunther_leibniz_step hs hs3 (b k) _ uj,
    gunther_leibniz_step hs hs3 (b k) _ ui,
    mulH_comm _ ((lineDerivH (s - 1) (b k) uj).copy (s - 2) (by ring)), two_smul]
  abel

/-- `mulLinfL2H` distributes over finite sums in its `H^0` argument. -/
private theorem mulLinfL2H_sum {ι : Type*} {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (z : H^{r}(E, ℂ)) (s : Finset ι) (f : ι → H^{0}(E, ℂ)) :
    ∑ k ∈ s, mulLinfL2H hr z (f k) = mulLinfL2H hr z (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext ?_)
    filter_upwards [toLp_mulLinfL2H_ae hr z 0, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx h0
    simp only [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLp_zero] at hx ⊢
    rw [hx, h0, Pi.zero_apply, mul_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    refine (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext ?_)
    filter_upwards [toLp_mulLinfL2H_ae hr z (f a), toLp_mulLinfL2H_ae hr z (∑ k ∈ s, f k),
      toLp_mulLinfL2H_ae hr z (f a + ∑ k ∈ s, f k),
      Lp.coeFn_add (mulLinfL2H hr z (f a)).toLp (mulLinfL2H hr z (∑ k ∈ s, f k)).toLp,
      Lp.coeFn_add (f a).toLp (∑ k ∈ s, f k).toLp] with x h1 h2 h12 ha1 ha2
    simp only [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLp_add] at h12 ⊢
    rw [ha1, Pi.add_apply, h1, h2, h12, ha2, Pi.add_apply, mul_add]

/-- Helper commuting third derivatives `∑_k ∂_k ∂_k ∂_p u = ∂_p Δ u` inside `mulLinfL2H`. -/
private theorem gunther_sum_comm_step {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {s : ℝ} (hs : Module.finrank ℝ E + 4 < 2 * s) (hs3 : 3 ≤ s)
    (u : H^{s}(E, ℂ)) (p : Fin n) (z : H^{s - 1}(E, ℂ)) :
    ∑ k : Fin n,
      (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (s - 1)) z
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
          (lineDerivH 1 (b k) (BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ s - 2)
            ((lineDerivH (s - 1) (b k) (lineDerivH s (b p) u)).copy (s - 2) (by ring)))))
        ).toDistr =
    (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (s - 1)) z
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (lineDerivH 1 (b p) (BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ s - 2)
          (laplacianH s u))))).toDistr := by
  rw [← toDistr_sum_H, mulLinfL2H_sum]
  congr 2
  refine BesselPotentialSpace.ext ?_
  simp only [toDistr_sum_H, BesselPotentialSpace.toDistr_inclusion,
    toDistr_lineDerivH, toDistr_laplacianH]
  rw [TemperedDistribution.laplacian_eq_sum b, LineDeriv.lineDerivOp_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_lineDerivH, toDistr_lineDerivH,
    TemperedDistribution.lineDerivOp_comm u.toDistr (b k) (b p),
    TemperedDistribution.lineDerivOp_comm (∂_{b k} u.toDistr) (b k) (b p)]

/-- **Exact Günther quadratic PDE identity**: for `2s > n + 4` and `s ≥ 3`,
`∂_i φ_j(v) + ∂_j φ_i(v) + R_{ij}(v) = ∑_a (∂_i v_a)(∂_j v_a)`. -/
theorem gunther_pde_identity {n q : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {s : ℝ} (hs : Module.finrank ℝ E + 4 < 2 * s) (hs3 : 3 ≤ s) (i j : Fin n)
    (v : Fin q → H^{s}(E, ℂ)) :
    ∂_{b i} (guntherPhi b hs j v).toDistr + ∂_{b j} (guntherPhi b hs i v).toDistr +
      (guntherR b hs i j v).toDistr =
      ∑ a : Fin q,
        (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1))
          (lineDerivH s (b i) (v a)) (lineDerivH s (b j) (v a))).toDistr := by
  have hbp_inj : ∀ S T : 𝓢'(E, ℂ),
      besselPotential E ℂ 2 S = besselPotential E ℂ 2 T → S = T := by
    intro S T h
    have h' := congrArg (besselPotential E ℂ (-2)) h
    simpa only [besselPotential_besselPotential_apply, show (2 : ℝ) + -2 = 0 by norm_num,
      besselPotential_zero, ContinuousLinearMap.id_apply] using h'
  have hcomm : ∀ (m : E) (T : 𝓢'(E, ℂ)),
      besselPotential E ℂ 2 (∂_{m} T) = ∂_{m} (besselPotential E ℂ 2 T) := fun m T ↦ by
    rw [besselPotential, lineDerivOp_eq_fourierMult_ofReal, lineDerivOp_eq_fourierMult_ofReal,
      map_smul]
    congr 1
    exact fourierMultiplierCLM_comm (hasTemperateGrowth_besselWeight' (2 / 2)) (by fun_prop) T
  refine hbp_inj _ _ ?_
  let c : ℂ := ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ)
  have hcancel : ∀ T : 𝓢'(E, ℂ), besselPotential E ℂ 2 (besselPotential E ℂ (-2) T) = T :=
    fun T ↦ by
      rw [besselPotential_besselPotential_apply, show (-2 : ℝ) + 2 = 0 by norm_num,
        besselPotential_zero, ContinuousLinearMap.id_apply]
  have hlhs : besselPotential E ℂ 2
      (∂_{b i} (guntherPhi b hs j v).toDistr + ∂_{b j} (guntherPhi b hs i v).toDistr +
        (guntherR b hs i j v).toDistr) =
      ∑ a : Fin q,
        ((mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b i) (v a)))
            (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
              (lineDerivH s (b j) (v a)))).toDistr
          + (-c) • ∂_{b i} (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              (laplacianH s (v a))
              (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
                (lineDerivH s (b j) (v a)))).toDistr
          + (-c) • ∂_{b j} (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              (laplacianH s (v a))
              (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)
                (lineDerivH s (b i) (v a)))).toDistr
          + (2 * c) • (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              (laplacianH s (v a))
              ((lineDerivH (s - 1) (b i) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))
              ).toDistr
          - (2 * c) • ∑ k : Fin n, (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b i) (v a))).copy (s - 2) (by ring))
              ((lineDerivH (s - 1) (b k) (lineDerivH s (b j) (v a))).copy (s - 2) (by ring))
              ).toDistr) := by
    unfold guntherPhi guntherR
    rw [map_add, map_add, hcomm, hcomm,
      BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring),
      toDistr_besselNegTwoH, toDistr_besselNegTwoH, toDistr_besselNegTwoH,
      hcancel, hcancel, hcancel,
      BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul,
      toDistr_sum_H, toDistr_sum_H, toDistr_sum_H,
      LineDeriv.lineDerivOp_smul, LineDeriv.lineDerivOp_smul,
      LineDeriv.lineDerivOp_sum, LineDeriv.lineDerivOp_sum,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_smul, toDistr_sum_H,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    change (-c) • _ + (-c) • _ + (_ + (2 * c) • _ - (2 * c) • _) = _
    abel
  have hrhs : besselPotential E ℂ 2
      (∑ a : Fin q,
        (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1))
          (lineDerivH s (b i) (v a)) (lineDerivH s (b j) (v a))).toDistr) =
      ∑ a : Fin q,
        ((mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1))
            (lineDerivH s (b i) (v a)) (lineDerivH s (b j) (v a))).toDistr
          - c • Δ (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1))
              (lineDerivH s (b i) (v a)) (lineDerivH s (b j) (v a))).toDistr) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TemperedDistribution.besselPotential_two_eq_sub_laplacian]
    ext φ; simp [c, Complex.real_smul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  set u : H^{s}(E, ℂ) := v a
  set ui : H^{s - 1}(E, ℂ) := lineDerivH s (b i) u
  set uj : H^{s - 1}(E, ℂ) := lineDerivH s (b j) u
  have hmul_inc : (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 2))
        (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) ui)
        (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1) uj)).toDistr =
      (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1)) ui uj).toDistr :=
    toDistr_mulH_eq_of_toDistr_eq _ _ (by simp) (by simp)
  have hphi_i := gunther_leibniz_step hs hs3 (b i) (laplacianH s u) uj
  have hphi_j := gunther_leibniz_step hs hs3 (b j) (laplacianH s u) ui
  have hcomm_ij : (lineDerivH (s - 1) (b j) ui).copy (s - 2) (by ring) =
      (lineDerivH (s - 1) (b i) uj).copy (s - 2) (by ring) := by
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring)]
    simp only [ui, uj, toDistr_lineDerivH]
    exact TemperedDistribution.lineDerivOp_comm u.toDistr (b j) (b i)
  rw [hcomm_ij] at hphi_j
  have hcomm1 := gunther_sum_comm_step b hs hs3 u i uj
  have hcomm2 := gunther_sum_comm_step b hs hs3 u j ui
  change ∑ k : Fin n,
      (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (s - 1)) uj
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
          (lineDerivH 1 (b k) (BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ s - 2)
            ((lineDerivH (s - 1) (b k) ui).copy (s - 2) (by ring)))))).toDistr = _ at hcomm1
  change ∑ k : Fin n,
      (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (s - 1)) ui
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
          (lineDerivH 1 (b k) (BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) ≤ s - 2)
            ((lineDerivH (s - 1) (b k) uj).copy (s - 2) (by ring)))))).toDistr = _ at hcomm2
  rw [hmul_inc, hphi_i, hphi_j, gunther_laplacian_prod_step b hs hs3 ui uj]
  simp only [Finset.sum_add_distrib, hcomm1, hcomm2]
  rw [← Finset.smul_sum, two_smul, two_mul c]
  simp only [smul_add, add_smul, neg_smul]
  abel

end GuntherIdentity

end TauCeti

end
