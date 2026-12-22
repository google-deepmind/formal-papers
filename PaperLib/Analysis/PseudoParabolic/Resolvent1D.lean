module

public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Helmholtz Resolvent and Pseudo-Parabolic Fourier Semigroups on `W^{k,2}(ℝ)`

This module constructs the Helmholtz resolvent `R_α = (1 - α ∂_x²)⁻¹`, the regularized derivative
resolvent `R_α ∂_x`, and the dispersive-dissipative pseudo-parabolic Fourier semigroup `S(t)`
associated with
`(1 - α ∂_x²) ∂_t φ - β ∂_x² φ + δ ∂_x³ φ + γ ∂_x⁴ φ = 0` (`α > 0`, `β ≥ 0`, `γ ≥ 0`, `δ ∈ ℝ`)
directly on `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k` using `TauCeti.wkpFourierMultiplier` and
the `2πξ` Fourier convention of `PaperLib.Analysis.PseudoParabolic.Sobolev1D`.

## Main declarations

* `TauCeti.wkpZeroEquivLp1D`: isometric equivalence `W^{0,2}(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)`.
* `TauCeti.helmholtzSymbol`, `TauCeti.helmholtzOp1D`, `TauCeti.helmholtzResolvent1D`,
  `TauCeti.helmholtzResolvent1DMap`, `TauCeti.helmholtzDerivResolvent1D`.
* `TauCeti.pseudoParabolicSymbol`, `TauCeti.pseudoParabolicSemigroupSymbol`,
  `TauCeti.pseudoParabolicSemigroup1D`: strongly continuous contraction semigroup on `W^{k,2}(ℝ)`.
* `TauCeti.pseudoParabolicGenerator0`, `TauCeti.pseudoParabolicDampingRemainder1D`,
  `TauCeti.pseudoParabolicSemigroup1D_eq_exp_add_remainder`: bounded generator and `e^{-(β/α)t}`
  damping decomposition when `γ = δ = 0`.
* `TauCeti.pseudoParabolicGenerator1D`, `TauCeti.hasDerivAt_lowerOrder_pseudoParabolicSemigroup1D`,
  `TauCeti.helmholtzOp1D_pseudoParabolicGenerator1D`: general generator and homogeneous PDE.
* `TauCeti.pseudoParabolicSemigroup1DSmooth`, `TauCeti.pseudoParabolicSemigroup1DDeriv`,
  `TauCeti.integral_norm_sq_pseudoParabolicSemigroup1DDeriv_le`: parabolic smoothing and
  homogeneous `L²_t` trace bound when `γ > 0` (the inhomogeneous Duhamel operator and regularity
  live in `PaperLib.Analysis.PseudoParabolic.Duhamel1D`).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform Real Topology

/-! ### 0. Shared Fourier / Plancherel Helpers and `W^{0,2}(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)` -/

/-- Canonical linear isometry equivalence `W^{0,2}(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)` casting `volume.restrict ⊤`
to `volume`. -/
def wkpZeroEquivLp1D :
    Wkp (volume : Measure ℝ) ⊤ 2 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  castLpₗᵢ (𝕜 := ℝ) (by simp : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume)

theorem wkpZeroEquivLp1D_apply (u : Wkp (volume : Measure ℝ) ⊤ 2 0) :
    wkpZeroEquivLp1D u = wkpValue1D 0 u := by
  rw [wkpValue1D_def, Wkp.value_zero]; rfl

private lemma wkpFourier1D_lowerOrder (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpFourier1D k (Wkp.lowerOrder k u) = wkpFourier1D (k + 1) u := by
  rw [wkpFourier1D_def, wkpFourier1D_def, wkpValue1D_lowerOrder]

private lemma norm_two_pi_I_mul (ξ : ℝ) :
    ‖2 * Real.pi * Complex.I * (ξ : ℂ)‖ = |2 * Real.pi * ξ| := by
  rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma wkp_eq_of_wkpFourier1D_ae_eq {k : ℕ} {u v : Wkp (volume : Measure ℝ) ⊤ 2 k}
    (h : (wkpFourier1D k u : ℝ → ℂ) =ᵐ[volume] wkpFourier1D k v) : u = v := by
  have hF : wkpFourier1D k u = wkpFourier1D k v := Lp.ext h
  rw [wkpFourier1D_def, wkpFourier1D_def] at hF
  have hcomp := (Lp.fourierTransformₗᵢ ℝ ℂ).injective hF
  refine wkpValue1D_injective k (Lp.ext ?_)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (wkpValue1D k u),
    Complex.ofRealCLM.coeFn_compLp (wkpValue1D k v),
    EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hcomp)] with x h1 h2 h3
  exact Complex.ofReal_injective (by simpa [h1, h2] using h3)

private lemma integrable_weight_norm_wkpFourier1D_sq {j k : ℕ} (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2) volume := by
  have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
    (Complex.ofRealCLM.compLp (wkpIterDeriv1D j k hjk u)))
  refine ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).congr ?_
  filter_upwards [fourier_wkpIterDeriv1D_ae j k hjk u] with ξ hξ
  rw [hξ, norm_mul, norm_pow, mul_pow, norm_two_pi_I_mul, ← pow_mul, mul_comm j 2, pow_mul,
    sq_abs, ← pow_mul]

private lemma norm_sq_wkp_eq_sum_integral_fourier (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1),
      ∫ ξ : ℝ, (2 * Real.pi * ξ) ^ (2 * j.val) * ‖wkpFourier1D k u ξ‖ ^ 2 := by
  rw [norm_sq_wkp_eq_sum_iterDeriv1D k u]
  exact Finset.sum_congr rfl fun j _ ↦
    norm_sq_wkpIterDeriv1D_eq_integral j.val k (Nat.lt_succ_iff.mp j.isLt) u

private lemma norm_le_of_wkpFourier1D_mul_ae {k : ℕ} {u v : Wkp (volume : Measure ℝ) ⊤ 2 k}
    {m : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hv : (wkpFourier1D k v : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * wkpFourier1D k u ξ)
    (hm : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ M) : ‖v‖ ≤ M * ‖u‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [norm_sq_wkp_eq_sum_integral_fourier k v, mul_pow, norm_sq_wkp_eq_sum_integral_fourier k u,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.isLt) v)
      ((integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.isLt) u).const_mul (M ^ 2)) ?_
    filter_upwards [hv, hm] with ξ hξ hbm
    rw [hξ, norm_mul, mul_pow ‖m ξ‖]
    have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by rw [pow_mul]; positivity
    have hmsq : ‖m ξ‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbm 2
    nlinarith [mul_le_mul_of_nonneg_left hmsq hpow, sq_nonneg ‖wkpFourier1D k u ξ‖]
  nlinarith [norm_nonneg v, mul_nonneg hM (norm_nonneg u)]

private lemma tendsto_sum_zero {ι α : Type*} {l : Filter ι} {s : Finset α} {f : α → ι → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) : Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_wkp_of_wkpFourier1D_mul_ae {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {k k' : ℕ} {u : Wkp (volume : Measure ℝ) ⊤ 2 k}
    {v : ι → Wkp (volume : Measure ℝ) ⊤ 2 k'} {v₀ : Wkp (volume : Measure ℝ) ⊤ 2 k'}
    {m : ι → ℝ → ℂ} {m₀ : ℝ → ℂ} {bound : ℝ → ℝ}
    (hv : ∀ i, (wkpFourier1D k' (v i) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ m i ξ * wkpFourier1D k u ξ)
    (hv₀ : (wkpFourier1D k' v₀ : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ m₀ ξ * wkpFourier1D k u ξ)
    (hbound_int : ∀ j : Fin (k' + 1),
      Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j.val) * bound ξ) volume)
    (hdom : ∀ᶠ i in l, ∀ᵐ ξ ∂volume, ‖m i ξ - m₀ ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2 ≤ bound ξ)
    (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun i ↦ m i ξ) l (𝓝 (m₀ ξ))) :
    Tendsto v l (𝓝 v₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiff_ae (i : ι) (j : Fin (k' + 1)) :
      (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j.val) * ‖wkpFourier1D k' (v i - v₀) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j.val) *
          (‖m i ξ - m₀ ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2) := by
    filter_upwards [Lp.coeFn_sub (wkpFourier1D k' (v i)) (wkpFourier1D k' v₀), hv i, hv₀]
      with ξ hsub h1 h2
    rw [map_sub, hsub, Pi.sub_apply, h1, h2, ← sub_mul, norm_mul, mul_pow ‖m i ξ - m₀ ξ‖]
  have hsq_lim : Tendsto (fun i ↦ ‖v i - v₀‖ ^ 2) l (𝓝 0) := by
    have heq : (fun i ↦ ‖v i - v₀‖ ^ 2) = fun i ↦ ∑ j : Fin (k' + 1), ∫ ξ : ℝ,
        (2 * Real.pi * ξ) ^ (2 * j.val) * (‖m i ξ - m₀ ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2) := by
      ext i
      rw [norm_sq_wkp_eq_sum_integral_fourier k' (v i - v₀)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (hdiff_ae i j)
    rw [heq]
    refine tendsto_sum_zero fun j _ ↦ ?_
    rw [show (0 : ℝ) = ∫ _ξ : ℝ, (0 : ℝ) by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ (2 * Real.pi * ξ) ^ (2 * j.val) * bound ξ)
      (.of_forall fun i ↦ (integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.isLt)
        (v i - v₀)).aestronglyMeasurable.congr (hdiff_ae i j)) ?_ (hbound_int j) ?_
    · filter_upwards [hdom] with i hi; filter_upwards [hi] with ξ hbi
      have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by rw [pow_mul]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hpow (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
      exact mul_le_mul_of_nonneg_left hbi hpow
    · filter_upwards [hlim] with ξ hξ
      have hsub : Tendsto (fun i ↦ ‖m i ξ - m₀ ξ‖ ^ 2) l (𝓝 0) := by
        simpa using ((hξ.sub (tendsto_const_nhds (x := m₀ ξ))).norm).pow 2
      simpa using tendsto_const_nhds.mul (hsub.mul tendsto_const_nhds)
  simpa [Function.comp_def] using
    ((Real.continuous_sqrt.tendsto 0).comp hsq_lim).congr fun i ↦ Real.sqrt_sq (norm_nonneg _)

/-! ### 1. Helmholtz Operator and Resolvents `R_α = (1 - α ∂_x²)⁻¹`, `R_α ∂_x` -/

/-- Fourier symbol `r_α(ξ) = (1 + α (2πξ)²)⁻¹` of the 1D Helmholtz resolvent `R_α`. -/
def helmholtzSymbol (α ξ : ℝ) : ℂ := ((1 + α * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹

theorem helmholtzSymbol_def (α ξ : ℝ) :
    helmholtzSymbol α ξ = ((1 + α * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ := by
  rfl

private lemma helmholtzSymbol_denom_pos {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    0 < 1 + α * (2 * Real.pi * ξ) ^ 2 := by positivity

private lemma aestronglyMeasurable_helmholtzSymbol {α : ℝ} (hα : 0 < α) :
    AEStronglyMeasurable (helmholtzSymbol α) volume :=
  Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop) fun ξ ↦ by
    exact_mod_cast (helmholtzSymbol_denom_pos hα ξ).ne')

private lemma helmholtzSymbol_sym (α : ℝ) :
    (fun ξ : ℝ ↦ helmholtzSymbol α (-ξ)) =ᵐ[volume] fun ξ : ℝ ↦ star (helmholtzSymbol α ξ) :=
  .of_forall fun ξ ↦ by
    simp only [helmholtzSymbol, mul_neg, neg_sq, Complex.star_def, map_inv₀, Complex.conj_ofReal]

private lemma norm_helmholtzSymbol_eq {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    ‖helmholtzSymbol α ξ‖ = (1 + α * (2 * Real.pi * ξ) ^ 2)⁻¹ := by
  rw [helmholtzSymbol, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (helmholtzSymbol_denom_pos hα ξ).le]

theorem norm_helmholtzSymbol_le_one {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    ‖helmholtzSymbol α ξ‖ ≤ 1 := by
  rw [norm_helmholtzSymbol_eq hα ξ]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (2 * Real.pi * ξ)])

private lemma one_add_sq_le_max_mul_helmholtz {α : ℝ} (hα : 0 < α) (x : ℝ) (hx : 0 ≤ x) :
    1 + x ≤ max 1 α⁻¹ * (1 + α * x) := by
  rcases le_total 1 α with h | h
  · rw [max_eq_left (inv_le_one_of_one_le₀ h), one_mul]; nlinarith
  · rw [max_eq_right (one_le_inv₀ hα |>.mpr h), show α⁻¹ * (1 + α * x) = α⁻¹ + x by field_simp]
    linarith [one_le_inv₀ hα |>.mpr h]

private lemma norm_helmholtzSymbol_le_order {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    ‖helmholtzSymbol α ξ‖ ≤ max 1 α⁻¹ * (1 + (2 * Real.pi * ξ) ^ 2) ^ ((-2 : ℤ) / (2 : ℝ)) := by
  rw [norm_helmholtzSymbol_eq hα ξ, show ((-2 : ℤ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
    ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (helmholtzSymbol_denom_pos hα ξ) (by positivity)]
  linarith [one_add_sq_le_max_mul_helmholtz hα ((2 * Real.pi * ξ) ^ 2) (sq_nonneg _)]

/-- The 1D Helmholtz differential operator `(1 - α ∂_x²) : W^{k+2,2}(ℝ) →L[ℝ] W^{k,2}(ℝ)`. -/
def helmholtzOp1D (α : ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
  (Wkp.lowerOrderL k).comp (Wkp.lowerOrderL (k + 1)) -
    α • ((wkpDeriv1D k).comp (wkpDeriv1D (k + 1)))

theorem helmholtzOp1D_apply (α : ℝ) (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    helmholtzOp1D α k u =
      Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) u) - α • wkpDeriv1D k (wkpDeriv1D (k + 1) u) := by
  simp only [helmholtzOp1D, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply]
  rw [Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]

/-- Fourier characterization: `𝓕((1 - α ∂_x²) u)(ξ) = (1 + α (2πξ)²) 𝓕u(ξ)` a.e. -/
theorem wkpFourier1D_helmholtzOp1D_ae (α : ℝ) (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    (wkpFourier1D k (helmholtzOp1D α k u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ ((1 + α * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * wkpFourier1D (k + 2) u ξ := by
  rw [helmholtzOp1D_apply, map_sub, map_smul, wkpFourier1D_lowerOrder, wkpFourier1D_lowerOrder]
  filter_upwards [Lp.coeFn_sub (wkpFourier1D (k + 2) u)
      (α • wkpFourier1D k (wkpDeriv1D k (wkpDeriv1D (k + 1) u))),
    Lp.coeFn_smul α (wkpFourier1D k (wkpDeriv1D k (wkpDeriv1D (k + 1) u))),
    wkpFourier1D_wkpDeriv1D_ae k _, wkpFourier1D_wkpDeriv1D_ae (k + 1) u] with ξ hsub hsm h1 h2
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, h1, h2, Complex.real_smul]; push_cast
  linear_combination
    -(α : ℂ) * (2 * (Real.pi : ℂ) * ξ) ^ 2 * wkpFourier1D (k + 2) u ξ * Complex.I_sq

section Helmholtz
variable (α : ℝ) (hα : 0 < α)

/-- The 1D Helmholtz resolvent `R_α = (1 - α ∂_x²)⁻¹ : W^{k,2}(ℝ) →L[ℝ] W^{k+2,2}(ℝ)`. -/
def helmholtzResolvent1D (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) :=
  wkpFourierMultiplier (k := k) (k' := k + 2) (d := -2) (by omega) (m := helmholtzSymbol α)
    (aestronglyMeasurable_helmholtzSymbol hα) (helmholtzSymbol_sym α)
    (le_trans zero_le_one (le_max_left _ _)) (.of_forall (norm_helmholtzSymbol_le_order hα))

theorem wkpFourier1D_helmholtzResolvent1D_ae (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D (k + 2) (helmholtzResolvent1D α hα k u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ helmholtzSymbol α ξ * wkpFourier1D k u ξ :=
  wkpFourier1D_wkpFourierMultiplier_ae ..

theorem opNorm_helmholtzResolvent1D_le (k : ℕ) :
    ‖helmholtzResolvent1D α hα k‖ ≤ max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k) := by
  have h := opNorm_wkpFourierMultiplier_le (k := k) (k' := k + 2) (d := -2) (by omega)
    (m := helmholtzSymbol α) (aestronglyMeasurable_helmholtzSymbol hα) (helmholtzSymbol_sym α)
    (le_trans zero_le_one (le_max_left _ _)) (.of_forall (norm_helmholtzSymbol_le_order hα))
  rwa [show ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 by push_cast; ring] at h

/-- Right-inverse identity: `(1 - α ∂_x²) (R_α u) = u` on `W^{k,2}(ℝ)`. -/
theorem helmholtzOp1D_helmholtzResolvent1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    helmholtzOp1D α k (helmholtzResolvent1D α hα k u) = u := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_helmholtzOp1D_ae α k _,
    wkpFourier1D_helmholtzResolvent1D_ae α hα k u] with ξ h1 h2
  rw [h1, h2, ← mul_assoc, helmholtzSymbol,
    mul_inv_cancel₀ (by exact_mod_cast (helmholtzSymbol_denom_pos hα ξ).ne'), one_mul]

/-- Left-inverse identity: `R_α ((1 - α ∂_x²) u) = u` on `W^{k+2,2}(ℝ)`. -/
theorem helmholtzResolvent1D_helmholtzOp1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    helmholtzResolvent1D α hα k (helmholtzOp1D α k u) = u := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_helmholtzResolvent1D_ae α hα k _,
    wkpFourier1D_helmholtzOp1D_ae α k u] with ξ h1 h2
  rw [h1, h2, ← mul_assoc, helmholtzSymbol,
    inv_mul_cancel₀ (by exact_mod_cast (helmholtzSymbol_denom_pos hα ξ).ne'), one_mul]

theorem wkpDeriv1D_helmholtzResolvent1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpDeriv1D (k + 2) (helmholtzResolvent1D α hα (k + 1) u) =
      helmholtzResolvent1D α hα k (wkpDeriv1D k u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_wkpDeriv1D_ae (k + 2) _,
    wkpFourier1D_helmholtzResolvent1D_ae α hα (k + 1) u,
    wkpFourier1D_helmholtzResolvent1D_ae α hα k _, wkpFourier1D_wkpDeriv1D_ae k u]
    with ξ h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring

theorem lowerOrder_helmholtzResolvent1D (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    Wkp.lowerOrder (k + 2) (helmholtzResolvent1D α hα (k + 1) u) =
      helmholtzResolvent1D α hα k (Wkp.lowerOrder k u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq; rw [wkpFourier1D_lowerOrder]
  filter_upwards [wkpFourier1D_helmholtzResolvent1D_ae α hα (k + 1) u,
    wkpFourier1D_helmholtzResolvent1D_ae α hα k _] with ξ h1 h2
  rw [h1, h2, wkpFourier1D_lowerOrder]

/-- The Helmholtz resolvent viewed as a contraction endomorphism `W^{k,2}(ℝ) →L[ℝ] W^{k,2}(ℝ)`. -/
def helmholtzResolvent1DMap (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
  (Wkp.lowerOrderL k).comp ((Wkp.lowerOrderL (k + 1)).comp (helmholtzResolvent1D α hα k))

@[simp]
theorem helmholtzResolvent1DMap_apply (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    helmholtzResolvent1DMap α hα k u =
      Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) (helmholtzResolvent1D α hα k u)) := by
  simp only [helmholtzResolvent1DMap, ContinuousLinearMap.comp_apply]
  rw [Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]

theorem wkpFourier1D_helmholtzResolvent1DMap_ae (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D k (helmholtzResolvent1DMap α hα k u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ helmholtzSymbol α ξ * wkpFourier1D k u ξ := by
  rw [helmholtzResolvent1DMap_apply, wkpFourier1D_lowerOrder, wkpFourier1D_lowerOrder]
  exact wkpFourier1D_helmholtzResolvent1D_ae α hα k u

/-- Contraction property of `R_α` on `W^{k,2}(ℝ)`: `‖R_α u‖ ≤ ‖u‖`. -/
theorem norm_helmholtzResolvent1DMap_le (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖helmholtzResolvent1DMap α hα k u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_wkpFourier1D_mul_ae zero_le_one
    (wkpFourier1D_helmholtzResolvent1DMap_ae α hα k u)
    (.of_forall (norm_helmholtzSymbol_le_one hα))

theorem opNorm_helmholtzResolvent1DMap_le (k : ℕ) : ‖helmholtzResolvent1DMap α hα k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using norm_helmholtzResolvent1DMap_le α hα k u

theorem wkpDeriv1D_helmholtzResolvent1DMap (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpDeriv1D k (helmholtzResolvent1DMap α hα (k + 1) u) =
      helmholtzResolvent1DMap α hα k (wkpDeriv1D k u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_wkpDeriv1D_ae k _,
    wkpFourier1D_helmholtzResolvent1DMap_ae α hα (k + 1) u,
    wkpFourier1D_helmholtzResolvent1DMap_ae α hα k _, wkpFourier1D_wkpDeriv1D_ae k u]
    with ξ h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring

theorem lowerOrder_helmholtzResolvent1DMap (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    Wkp.lowerOrder k (helmholtzResolvent1DMap α hα (k + 1) u) =
      helmholtzResolvent1DMap α hα k (Wkp.lowerOrder k u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq; rw [wkpFourier1D_lowerOrder]
  filter_upwards [wkpFourier1D_helmholtzResolvent1DMap_ae α hα (k + 1) u,
    wkpFourier1D_helmholtzResolvent1DMap_ae α hα k _] with ξ h1 h2
  rw [h1, h2, wkpFourier1D_lowerOrder]

/-- The regularized derivative resolvent `R_α ∂_x : W^{k,2}(ℝ) →L[ℝ] W^{k+1,2}(ℝ)` with symbol
`(2πiξ) / (1 + α (2πξ)²)`, gaining one spatial derivative. -/
def helmholtzDerivResolvent1D (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 (k + 1) :=
  (wkpDeriv1D (k + 1)).comp (helmholtzResolvent1D α hα k)

theorem helmholtzDerivResolvent1D_apply (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    helmholtzDerivResolvent1D α hα k u = wkpDeriv1D (k + 1) (helmholtzResolvent1D α hα k u) := by
  simp only [helmholtzDerivResolvent1D, ContinuousLinearMap.comp_apply]

theorem wkpFourier1D_helmholtzDerivResolvent1D_ae (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D (k + 1) (helmholtzDerivResolvent1D α hα k u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ ((2 * Real.pi * Complex.I * ξ) * helmholtzSymbol α ξ) * wkpFourier1D k u ξ := by
  rw [helmholtzDerivResolvent1D_apply]
  filter_upwards [wkpFourier1D_wkpDeriv1D_ae (k + 1) _,
    wkpFourier1D_helmholtzResolvent1D_ae α hα k u] with ξ h1 h2; rw [h1, h2]; ring

theorem opNorm_helmholtzDerivResolvent1D_le (k : ℕ) :
    ‖helmholtzDerivResolvent1D α hα k‖ ≤ max 1 α⁻¹ * Real.sqrt ((k + 3 : ℝ) * 2 ^ k) :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa using mul_le_mul (opNorm_wkpDeriv1D_le (k + 1)) (opNorm_helmholtzResolvent1D_le α hα k)
      (norm_nonneg _) zero_le_one)

/-- Compatibility on `W^{k+1,2}(ℝ)`: `R_α ∂_x g = R_α (∂_x g)` in `W^{k+2,2}(ℝ)`. -/
theorem helmholtzDerivResolvent1D_succ_eq (k : ℕ) (g : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    helmholtzDerivResolvent1D α hα (k + 1) g = helmholtzResolvent1D α hα k (wkpDeriv1D k g) :=
  wkpDeriv1D_helmholtzResolvent1D α hα k g

theorem lowerOrder_helmholtzDerivResolvent1D (k : ℕ) (g : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    Wkp.lowerOrder (k + 1) (helmholtzDerivResolvent1D α hα (k + 1) g) =
      helmholtzDerivResolvent1D α hα k (Wkp.lowerOrder k g) := by
  rw [helmholtzDerivResolvent1D_apply, lowerOrder_wkpDeriv1D, lowerOrder_helmholtzResolvent1D,
    helmholtzDerivResolvent1D_apply]

end Helmholtz

/-! ### 2. Pseudo-Parabolic Dispersion-Dissipation Semigroup `S(t)` -/

/-- Complex dispersion-dissipation symbol
`μ(ξ) = (β (2πξ)² + γ (2πξ)⁴ - i δ (2πξ)³) / (1 + α (2πξ)²)` of
`(1 - α ∂_x²) ∂_t φ - β ∂_x² φ + δ ∂_x³ φ + γ ∂_x⁴ φ = 0`. -/
def pseudoParabolicSymbol (α β γ δ ξ : ℝ) : ℂ :=
  (((β * (2 * Real.pi * ξ) ^ 2 + γ * (2 * Real.pi * ξ) ^ 4 : ℝ) : ℂ) -
    Complex.I * ((δ * (2 * Real.pi * ξ) ^ 3 : ℝ) : ℂ)) /
    ((1 + α * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)

theorem re_pseudoParabolicSymbol (α β γ δ ξ : ℝ) :
    (pseudoParabolicSymbol α β γ δ ξ).re =
      (β * (2 * Real.pi * ξ) ^ 2 + γ * (2 * Real.pi * ξ) ^ 4) /
        (1 + α * (2 * Real.pi * ξ) ^ 2) := by
  rw [pseudoParabolicSymbol, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring

theorem re_pseudoParabolicSymbol_nonneg {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (δ ξ : ℝ) : 0 ≤ (pseudoParabolicSymbol α β γ δ ξ).re := by
  rw [re_pseudoParabolicSymbol]; positivity

private lemma pseudoParabolicSymbol_sym (α β γ δ ξ : ℝ) :
    pseudoParabolicSymbol α β γ δ (-ξ) = star (pseudoParabolicSymbol α β γ δ ξ) := by
  simp only [pseudoParabolicSymbol, mul_neg, neg_sq, Complex.star_def, map_div₀, map_sub,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show (-(2 * Real.pi * ξ)) ^ 3 = -((2 * Real.pi * ξ) ^ 3) by ring,
    show (-(2 * Real.pi * ξ)) ^ 4 = (2 * Real.pi * ξ) ^ 4 by ring]; push_cast; ring

theorem continuous_pseudoParabolicSymbol {α : ℝ} (hα : 0 < α) (β γ δ : ℝ) :
    Continuous (pseudoParabolicSymbol α β γ δ) :=
  Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦ by
    exact_mod_cast (helmholtzSymbol_denom_pos hα ξ).ne'

/-- Multiplier symbol `exp (-max t 0 * μ(ξ))` of the pseudo-parabolic semigroup `S(t)`. -/
def pseudoParabolicSemigroupSymbol (α β γ δ t ξ : ℝ) : ℂ :=
  Complex.exp (-((max t 0 : ℝ) : ℂ) * pseudoParabolicSymbol α β γ δ ξ)

theorem continuous_pseudoParabolicSemigroupSymbol {α : ℝ} (hα : 0 < α) (β γ δ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ pseudoParabolicSemigroupSymbol α β γ δ p.1 p.2) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_fst.max continuous_const)).neg.mul
      ((continuous_pseudoParabolicSymbol hα β γ δ).comp continuous_snd))

theorem pseudoParabolicSemigroupSymbol_of_nonneg (α β γ δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    pseudoParabolicSemigroupSymbol α β γ δ t ξ =
      Complex.exp (-(t : ℂ) * pseudoParabolicSymbol α β γ δ ξ) := by
  simp [pseudoParabolicSemigroupSymbol, max_eq_left ht]

theorem norm_pseudoParabolicSemigroupSymbol (α β γ δ t ξ : ℝ) :
    ‖pseudoParabolicSemigroupSymbol α β γ δ t ξ‖ =
      Real.exp (-(max t 0) * (pseudoParabolicSymbol α β γ δ ξ).re) := by
  rw [pseudoParabolicSemigroupSymbol, Complex.norm_exp]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem norm_pseudoParabolicSemigroupSymbol_le_one {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (δ t ξ : ℝ) : ‖pseudoParabolicSemigroupSymbol α β γ δ t ξ‖ ≤ 1 := by
  rw [norm_pseudoParabolicSemigroupSymbol, Real.exp_le_one_iff]
  nlinarith [le_max_right t 0, re_pseudoParabolicSymbol_nonneg hα hβ hγ δ ξ]

private lemma aestronglyMeasurable_pseudoParabolicSemigroupSymbol {α : ℝ} (hα : 0 < α)
    (β γ δ t : ℝ) : AEStronglyMeasurable (pseudoParabolicSemigroupSymbol α β γ δ t) volume :=
  Continuous.aestronglyMeasurable (Complex.continuous_exp.comp
    (continuous_const.mul (continuous_pseudoParabolicSymbol hα β γ δ)))

private lemma continuous_pseudoParabolicSemigroupSymbol_time (α β γ δ ξ : ℝ) :
    Continuous fun t : ℝ ↦ pseudoParabolicSemigroupSymbol α β γ δ t ξ :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).neg.mul continuous_const)

private lemma pseudoParabolicSemigroupSymbol_sym (α β γ δ t : ℝ) :
    (fun ξ : ℝ ↦ pseudoParabolicSemigroupSymbol α β γ δ t (-ξ)) =ᵐ[volume]
      fun ξ : ℝ ↦ star (pseudoParabolicSemigroupSymbol α β γ δ t ξ) :=
  .of_forall fun ξ ↦ by
    simp only [pseudoParabolicSemigroupSymbol, pseudoParabolicSymbol_sym, Complex.star_def,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]

section Semigroup
variable (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 ≤ β) (γ : ℝ) (hγ : 0 ≤ γ) (δ : ℝ)

/-- The **pseudo-parabolic contraction Fourier semigroup** `S(t) : W^{k,2}(ℝ) →L[ℝ] W^{k,2}(ℝ)`
for `α > 0`, `β ≥ 0`, `γ ≥ 0`, `δ ∈ ℝ`, and `t ∈ ℝ` (clamped at `t ≥ 0` via `max t 0`). -/
def pseudoParabolicSemigroup1D (k : ℕ) (t : ℝ) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
  wkpFourierMultiplier (k := k) (k' := k) (d := 0) (by omega)
    (m := pseudoParabolicSemigroupSymbol α β γ δ t)
    (aestronglyMeasurable_pseudoParabolicSemigroupSymbol hα β γ δ t)
    (pseudoParabolicSemigroupSymbol_sym α β γ δ t) zero_le_one
    (.of_forall fun ξ ↦ by
      simpa using norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ δ t ξ)

theorem wkpFourier1D_pseudoParabolicSemigroup1D_ae (k : ℕ) (t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D k (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ pseudoParabolicSemigroupSymbol α β γ δ t ξ * wkpFourier1D k u ξ :=
  wkpFourier1D_wkpFourierMultiplier_ae ..

theorem wkpFourier1D_pseudoParabolicSemigroup1D_ae_of_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D k (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-(t : ℂ) * pseudoParabolicSymbol α β γ δ ξ) * wkpFourier1D k u ξ := by
  filter_upwards [wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ k t u] with ξ hξ
  rw [hξ, pseudoParabolicSemigroupSymbol_of_nonneg _ _ _ _ ht]

@[simp]
theorem pseudoParabolicSemigroup1D_zero (k : ℕ) :
    pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k 0 = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun u ↦ wkp_eq_of_wkpFourier1D_ae_eq ?_
  filter_upwards [wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ k 0 u] with ξ hξ
  simp [hξ, pseudoParabolicSemigroupSymbol]

theorem pseudoParabolicSemigroup1D_add (k : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k (t + s) =
      (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t).comp
        (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k s) := by
  refine ContinuousLinearMap.ext fun u ↦ wkp_eq_of_wkpFourier1D_ae_eq ?_
  filter_upwards [wkpFourier1D_pseudoParabolicSemigroup1D_ae_of_nonneg α hα β hβ γ hγ δ k
      (add_nonneg ht hs) u,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae_of_nonneg α hα β hβ γ hγ δ k ht _,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae_of_nonneg α hα β hβ γ hγ δ k hs u] with ξ h1 h2 h3
  rw [h1, ContinuousLinearMap.comp_apply, h2, h3, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Contraction bound for `TauCeti.pseudoParabolicSemigroup1D` on `W^{k,2}(ℝ)`: `‖S(t) u‖ ≤ ‖u‖`. -/
theorem norm_pseudoParabolicSemigroup1D_le (k : ℕ) (t : ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_wkpFourier1D_mul_ae zero_le_one
    (wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ k t u)
    (.of_forall (norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ δ t))

theorem opNorm_pseudoParabolicSemigroup1D_le (k : ℕ) (t : ℝ) :
    ‖pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using norm_pseudoParabolicSemigroup1D_le α hα β hβ γ hγ δ k t u

theorem wkpDeriv1D_pseudoParabolicSemigroup1D (k : ℕ) (t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpDeriv1D k (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 1) t u) =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t (wkpDeriv1D k u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_wkpDeriv1D_ae k _,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ (k + 1) t u,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ k t _,
    wkpFourier1D_wkpDeriv1D_ae k u] with ξ h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring

theorem lowerOrder_pseudoParabolicSemigroup1D (k : ℕ) (t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    Wkp.lowerOrder k (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 1) t u) =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t (Wkp.lowerOrder k u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq; rw [wkpFourier1D_lowerOrder]
  filter_upwards [wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ (k + 1) t u,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ k t _] with ξ h1 h2
  rw [h1, h2, wkpFourier1D_lowerOrder]

theorem helmholtzResolvent1D_pseudoParabolicSemigroup1D (k : ℕ) (t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    helmholtzResolvent1D α hα k (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t u) =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) t (helmholtzResolvent1D α hα k u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_helmholtzResolvent1D_ae α hα k _,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ k t u,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ (k + 2) t _,
    wkpFourier1D_helmholtzResolvent1D_ae α hα k u] with ξ h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring

theorem helmholtzResolvent1DMap_pseudoParabolicSemigroup1D (k : ℕ) (t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    helmholtzResolvent1DMap α hα k (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t u) =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t (helmholtzResolvent1DMap α hα k u) := by
  rw [helmholtzResolvent1DMap_apply, helmholtzResolvent1D_pseudoParabolicSemigroup1D,
    lowerOrder_pseudoParabolicSemigroup1D, lowerOrder_pseudoParabolicSemigroup1D,
    helmholtzResolvent1DMap_apply]

theorem helmholtzDerivResolvent1D_pseudoParabolicSemigroup1D (k : ℕ) (t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    helmholtzDerivResolvent1D α hα k (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t u) =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 1) t
        (helmholtzDerivResolvent1D α hα k u) := by
  rw [helmholtzDerivResolvent1D_apply, helmholtzResolvent1D_pseudoParabolicSemigroup1D,
    wkpDeriv1D_pseudoParabolicSemigroup1D, helmholtzDerivResolvent1D_apply]

/-- Strong continuity of `TauCeti.pseudoParabolicSemigroup1D` on all of `ℝ` (and `Set.Ici 0`). -/
theorem continuous_pseudoParabolicSemigroup1D_apply (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Continuous fun t : ℝ ↦ pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t u := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_wkp_of_wkpFourier1D_mul_ae (u := u)
    (m := fun t ↦ pseudoParabolicSemigroupSymbol α β γ δ t)
    (m₀ := pseudoParabolicSemigroupSymbol α β γ δ t₀)
    (bound := fun ξ ↦ 4 * ‖wkpFourier1D k u ξ‖ ^ 2)
    (fun t ↦ wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ k t u)
    (wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ k t₀ u)
    (fun j ↦ ((integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.isLt) u).const_mul 4
      ).congr (.of_forall fun ξ ↦ by ring))
    (.of_forall fun t ↦ .of_forall fun ξ ↦ by
      have h1 : ‖pseudoParabolicSemigroupSymbol α β γ δ t ξ -
          pseudoParabolicSemigroupSymbol α β γ δ t₀ ξ‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          linarith [norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ δ t ξ,
            norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ δ t₀ ξ])
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg ‖wkpFourier1D k u ξ‖])
    (.of_forall fun ξ ↦ (continuous_pseudoParabolicSemigroupSymbol_time α β γ δ ξ).tendsto t₀)

theorem continuousOn_pseudoParabolicSemigroup1D_apply (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ContinuousOn (fun t : ℝ ↦ pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k t u) (Set.Ici 0) :=
  (continuous_pseudoParabolicSemigroup1D_apply α hα β hβ γ hγ δ k u).continuousOn

end Semigroup

/-! ### 3. Time Differentiability, Generators, Homogeneous PDE, and Exponential Damping -/

private lemma hasDerivAt_cexp_neg_mul (z : ℂ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ) * z)) (-z * Complex.exp (-(r : ℂ) * z)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x : ℂ) * z) (-z) r := by
    simpa [Pi.neg_apply] using (Complex.ofRealCLM.hasDerivAt (x := r)).neg.mul_const z
  simpa [mul_comm] using h1.cexp

private lemma norm_exp_neg_mul_sub_le {z : ℂ} (hz : 0 ≤ z.re) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖Complex.exp (-(s : ℂ) * z) - Complex.exp (-(t : ℂ) * z)‖ ≤ ‖z‖ * |s - t| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Ici (0 : ℝ))
    (f := fun x : ℝ ↦ Complex.exp (-(x : ℂ) * z)) (C := ‖z‖)
    (fun r _ ↦ (hasDerivAt_cexp_neg_mul z r).differentiableAt)
    (fun r hr ↦ by
      rw [(hasDerivAt_cexp_neg_mul z r).deriv, norm_mul, norm_neg, Complex.norm_exp,
        show (-(r : ℂ) * z).re = -r * z.re by simp]
      have hexp : Real.exp (-r * z.re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp hr])
      nlinarith [norm_nonneg z])
    (convex_Ici 0) ht hs

private lemma norm_pseudoParabolicSymbol_le {α : ℝ} (hα : 0 < α) (β γ δ ξ : ℝ) :
    ‖pseudoParabolicSymbol α β γ δ ξ‖ ≤
      ((|β| + |δ| + |γ|) * max 1 α⁻¹) * (1 + (2 * Real.pi * ξ) ^ 2) := by
  set ω : ℝ := 2 * Real.pi * ξ
  have hd_pos : 0 < 1 + α * ω ^ 2 := helmholtzSymbol_denom_pos hα ξ
  rw [pseudoParabolicSymbol, norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le,
    div_le_iff₀ hd_pos]
  have hnum : ‖(((β * ω ^ 2 + γ * ω ^ 4 : ℝ) : ℂ) - Complex.I * ((δ * ω ^ 3 : ℝ) : ℂ))‖ ≤
      (|β| + |δ| + |γ|) * (1 + ω ^ 2) ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : |β * ω ^ 2 + γ * ω ^ 4| ≤ |β| * ω ^ 2 + |γ| * ω ^ 4 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ω),
        abs_of_nonneg (show 0 ≤ ω ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity)]
    have hle : |ω| ≤ 1 + ω ^ 2 := by nlinarith [sq_nonneg (|ω| - 1), sq_abs ω]
    have h2 : |δ| * |ω| ^ 3 ≤ |δ| * (1 + ω ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg ω, sq_nonneg ω, sq_abs ω]) (abs_nonneg δ)
    have hw2 : ω ^ 2 ≤ (1 + ω ^ 2) ^ 2 := by nlinarith [sq_nonneg ω]
    have hw4 : ω ^ 4 ≤ (1 + ω ^ 2) ^ 2 := by nlinarith [sq_nonneg ω]
    nlinarith [abs_nonneg β, abs_nonneg γ, abs_nonneg δ]
  have hden := one_add_sq_le_max_mul_helmholtz hα (ω ^ 2) (sq_nonneg ω)
  calc _ ≤ (|β| + |δ| + |γ|) * (1 + ω ^ 2) * (1 + ω ^ 2) := by nlinarith
    _ ≤ (|β| + |δ| + |γ|) * (1 + ω ^ 2) * (max 1 α⁻¹ * (1 + α * ω ^ 2)) := by gcongr
    _ = _ := by ring

section ZeroDisp
variable (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 ≤ β)

/-- Bounded generator `A₀ = -(β / α) (I - R_α)` on `W^{k,2}(ℝ)` when `γ = δ = 0`. -/
def pseudoParabolicGenerator0 (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
  -(β / α) • (ContinuousLinearMap.id ℝ _ - helmholtzResolvent1DMap α hα k)

@[simp]
theorem pseudoParabolicGenerator0_apply (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicGenerator0 α hα β k u = -(β / α) • (u - helmholtzResolvent1DMap α hα k u) := by
  simp only [pseudoParabolicGenerator0, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub,
    Pi.sub_apply, ContinuousLinearMap.id_apply]

theorem wkpFourier1D_pseudoParabolicGenerator0_ae (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D k (pseudoParabolicGenerator0 α hα β k u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ -pseudoParabolicSymbol α β 0 0 ξ * wkpFourier1D k u ξ := by
  rw [pseudoParabolicGenerator0_apply, map_smul, map_sub]
  filter_upwards [Lp.coeFn_smul (-(β / α)) (wkpFourier1D k u -
      wkpFourier1D k (helmholtzResolvent1DMap α hα k u)),
    Lp.coeFn_sub (wkpFourier1D k u) (wkpFourier1D k (helmholtzResolvent1DMap α hα k u)),
    wkpFourier1D_helmholtzResolvent1DMap_ae α hα k u] with ξ hsm hsub hR
  rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hR, Complex.real_smul]
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hd0 : ((1 + α * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (helmholtzSymbol_denom_pos hα ξ).ne'
  simp only [helmholtzSymbol, pseudoParabolicSymbol, zero_mul, add_zero, Complex.ofReal_zero,
    mul_zero, sub_zero]
  set d : ℂ := ((1 + α * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)
  have hd_eq : d = 1 + (α : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 := by simp [d]
  have hd1 : 1 + (α : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 ≠ 0 := hd_eq ▸ hd0
  have h1 : ((-(β / α) : ℝ) : ℂ) * (1 - d⁻¹) =
      -(((β * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) / d) := by
    rw [inv_eq_one_div, one_sub_div hd0, hd_eq]; push_cast; field_simp [hα0, hd1]; ring
  calc ((-(β / α) : ℝ) : ℂ) * (wkpFourier1D k u ξ - d⁻¹ * wkpFourier1D k u ξ)
      = ((-(β / α) : ℝ) : ℂ) * (1 - d⁻¹) * wkpFourier1D k u ξ := by ring
    _ = _ := by rw [h1]

theorem pseudoParabolicGenerator0_eq_helmholtzResolvent1DMap_deriv2 (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    pseudoParabolicGenerator0 α hα β k (Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) u)) =
      helmholtzResolvent1DMap α hα k (β • wkpDeriv1D k (wkpDeriv1D (k + 1) u)) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_pseudoParabolicGenerator0_ae α hα β k _,
    wkpFourier1D_helmholtzResolvent1DMap_ae α hα k _,
    Lp.coeFn_smul β (wkpFourier1D k (wkpDeriv1D k (wkpDeriv1D (k + 1) u))),
    wkpFourier1D_wkpDeriv1D_ae k _, wkpFourier1D_wkpDeriv1D_ae (k + 1) u] with ξ h1 h2 hsm hd1 hd2
  rw [h1, h2, map_smul, hsm, Pi.smul_apply, hd1, hd2, wkpFourier1D_lowerOrder,
    wkpFourier1D_lowerOrder, Complex.real_smul]
  simp only [pseudoParabolicSymbol, helmholtzSymbol, zero_mul, add_zero, Complex.ofReal_zero,
    mul_zero, sub_zero, div_eq_mul_inv]; push_cast
  linear_combination -(β : ℂ) * (2 * (Real.pi : ℂ) * ξ) ^ 2 *
    (1 + (α : ℂ) * (2 * (Real.pi : ℂ) * ξ) ^ 2)⁻¹ * wkpFourier1D (k + 2) u ξ * Complex.I_sq

end ZeroDisp

/-- General differential generator `A : W^{k+2,2}(ℝ) →L[ℝ] W^{k,2}(ℝ)` with symbol `-μ(ξ)`. -/
def pseudoParabolicGenerator1D (α : ℝ) (hα : 0 < α) (β γ δ : ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
  wkpFourierMultiplier (k := k + 2) (k' := k) (d := 2) (by omega)
    (m := fun ξ ↦ -pseudoParabolicSymbol α β γ δ ξ)
    (Continuous.aestronglyMeasurable (continuous_pseudoParabolicSymbol hα β γ δ).neg)
    (.of_forall fun ξ ↦ by simp [pseudoParabolicSymbol_sym])
    (by positivity : 0 ≤ (|β| + |δ| + |γ|) * max 1 α⁻¹)
    (.of_forall fun ξ ↦ by
      rw [norm_neg, show ((2 : ℤ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      exact norm_pseudoParabolicSymbol_le hα β γ δ ξ)

theorem wkpFourier1D_pseudoParabolicGenerator1D_ae (α : ℝ) (hα : 0 < α) (β γ δ : ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) :
    (wkpFourier1D k (pseudoParabolicGenerator1D α hα β γ δ k u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ -pseudoParabolicSymbol α β γ δ ξ * wkpFourier1D (k + 2) u ξ :=
  wkpFourier1D_wkpFourierMultiplier_ae ..

private lemma hasDerivWithinAt_semigroup_general {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (δ : ℝ) {k k' : ℕ} (u : Wkp (volume : Measure ℝ) ⊤ 2 k)
    (F : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k') (G : Wkp (volume : Measure ℝ) ⊤ 2 k')
    {t : ℝ} (ht : 0 ≤ t)
    (hF : ∀ s, (wkpFourier1D k' (F s) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ pseudoParabolicSemigroupSymbol α β γ δ s ξ * wkpFourier1D k u ξ)
    (hG : (wkpFourier1D k' G : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (-pseudoParabolicSymbol α β γ δ ξ *
        pseudoParabolicSemigroupSymbol α β γ δ t ξ) * wkpFourier1D k u ξ)
    (hdom_int : ∀ j : Fin (k' + 1),
      Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j.val) *
        (4 * ‖pseudoParabolicSymbol α β γ δ ξ‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2)) volume) :
    HasDerivWithinAt F G (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_ae (s : ℝ) : (wkpFourier1D k' (slope F t s) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (((s - t)⁻¹ : ℝ) • (pseudoParabolicSemigroupSymbol α β γ δ s ξ -
        pseudoParabolicSemigroupSymbol α β γ δ t ξ)) * wkpFourier1D k u ξ := by
    rw [slope_def_module, map_smul, map_sub]
    filter_upwards [Lp.coeFn_smul (s - t)⁻¹ (wkpFourier1D k' (F s) - wkpFourier1D k' (F t)),
      Lp.coeFn_sub (wkpFourier1D k' (F s)) (wkpFourier1D k' (F t)), hF s, hF t]
      with ξ hsm hsub hs1 ht1
    rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hs1, ht1, ← sub_mul, smul_mul_assoc]
  refine tendsto_wkp_of_wkpFourier1D_mul_ae hslope_ae hG hdom_int ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s ⟨hs0, hne⟩; filter_upwards with ξ
    have hdiff : ‖((s - t)⁻¹ : ℝ) • (pseudoParabolicSemigroupSymbol α β γ δ s ξ -
        pseudoParabolicSemigroupSymbol α β γ δ t ξ)‖ ≤ ‖pseudoParabolicSymbol α β γ δ ξ‖ := by
      rw [pseudoParabolicSemigroupSymbol_of_nonneg _ _ _ _ hs0,
        pseudoParabolicSemigroupSymbol_of_nonneg _ _ _ _ ht, norm_smul, Real.norm_eq_abs, abs_inv,
        inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
      linarith [norm_exp_neg_mul_sub_le (re_pseudoParabolicSymbol_nonneg hα hβ hγ δ ξ) hs0 ht]
    have hm0 : ‖-pseudoParabolicSymbol α β γ δ ξ *
        pseudoParabolicSemigroupSymbol α β γ δ t ξ‖ ≤ ‖pseudoParabolicSymbol α β γ δ ξ‖ := by
      rw [norm_mul, norm_neg]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ δ t ξ)
    have hsum := (norm_sub_le _ _).trans (add_le_add hdiff hm0)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsum 2, sq_nonneg ‖wkpFourier1D k u ξ‖]
  · filter_upwards with ξ
    have hdw : HasDerivWithinAt (fun x : ℝ ↦ pseudoParabolicSemigroupSymbol α β γ δ x ξ)
        (-pseudoParabolicSymbol α β γ δ ξ * pseudoParabolicSemigroupSymbol α β γ δ t ξ)
        (Set.Ici 0) t := by
      rw [pseudoParabolicSemigroupSymbol_of_nonneg _ _ _ _ ht]
      exact (hasDerivAt_cexp_neg_mul _ t).hasDerivWithinAt.congr
        (fun x hx ↦ pseudoParabolicSemigroupSymbol_of_nonneg α β γ δ hx ξ)
        (pseudoParabolicSemigroupSymbol_of_nonneg α β γ δ ht ξ)
    exact (hasDerivWithinAt_iff_tendsto_slope.mp hdw).congr fun s ↦ slope_def_module ..

section ZeroDispDeriv
variable (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 ≤ β)

/-- Time-differentiability on `[0, ∞)` of `t ↦ S(t) u` in `W^{k,2}(ℝ)` when `γ = δ = 0`. -/
theorem hasDerivWithinAt_pseudoParabolicSemigroup1D_zero_disp (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k s u)
      (pseudoParabolicGenerator0 α hα β k
        (pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k t u)) (Set.Ici 0) t := by
  refine hasDerivWithinAt_semigroup_general hα hβ le_rfl 0 u _ _ ht
    (fun s ↦ wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ 0 le_rfl 0 k s u)
    (by filter_upwards [wkpFourier1D_pseudoParabolicGenerator0_ae α hα β k _,
        wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ 0 le_rfl 0 k t u] with ξ h1 h2
        rw [h1, h2]; ring) fun j ↦ ?_
  have hbd (ξ : ℝ) : ‖pseudoParabolicSymbol α β 0 0 ξ‖ ≤ β / α := by
    have hd := helmholtzSymbol_denom_pos hα ξ
    have hnum : 0 ≤ β * (2 * Real.pi * ξ) ^ 2 := by positivity
    have heq : pseudoParabolicSymbol α β 0 0 ξ =
        ((β * (2 * Real.pi * ξ) ^ 2 / (1 + α * (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
      simp [pseudoParabolicSymbol]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum hd.le), div_le_div_iff₀ hd hα]
    nlinarith [sq_nonneg (2 * Real.pi * ξ)]
  refine ((integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.isLt) u).const_mul
    (4 * (β / α) ^ 2)).mono' (AEStronglyMeasurable.mul (by fun_prop)
      ((((continuous_pseudoParabolicSymbol hα β 0 0).norm.pow 2).const_mul 4
        ).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)))
    (.of_forall fun ξ ↦ ?_)
  have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by rw [pow_mul]; positivity
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd ξ) 2) hpow,
    sq_nonneg ‖wkpFourier1D k u ξ‖]

theorem hasDerivAt_pseudoParabolicSemigroup1D_zero_disp (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k s u)
      (pseudoParabolicGenerator0 α hα β k
        (pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k t u)) t :=
  (hasDerivWithinAt_pseudoParabolicSemigroup1D_zero_disp α hα β hβ k u ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- Smoothing remainder `K(t) u = (β / α) ∫₀ᵗ e^{-(β/α)(t - s)} R_α S(s) u ds ∈ W^{k+2,2}(ℝ)` in
the exponential damping decomposition when `γ = δ = 0`. -/
def pseudoParabolicDampingRemainder1D (k : ℕ) (t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) :=
  (β / α) • ∫ s in (0 : ℝ)..t,
    Real.exp (-(β / α) * (t - s)) •
      helmholtzResolvent1D α hα k (pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k s u)

/-- **Exponential `e^{-(β/α)t}` damping decomposition when `γ = δ = 0`**:
`S(t) u = e^{-(β/α) t} u + K(t) u`, where `K(t) u ∈ W^{k+2,2}(ℝ)` gains two derivatives. -/
theorem pseudoParabolicSemigroup1D_eq_exp_add_remainder (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k t u =
      Real.exp (-(β / α) * t) • u +
        Wkp.lowerOrder k (Wkp.lowerOrder (k + 1)
          (pseudoParabolicDampingRemainder1D α hα β hβ k t u)) := by
  let S := fun s ↦ pseudoParabolicSemigroup1D α hα β hβ 0 le_rfl 0 k s u
  have hS_cont : Continuous S :=
    continuous_pseudoParabolicSemigroup1D_apply α hα β hβ 0 le_rfl 0 k u
  let g := fun s ↦ Real.exp ((β / α) * s) • S s
  let g' := fun s ↦ (β / α) • (Real.exp ((β / α) * s) • helmholtzResolvent1DMap α hα k (S s))
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt g (g' s) s := fun s hs ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp ((β / α) * r))
        (Real.exp ((β / α) * s) * (β / α)) s := by
      simpa using ((hasDerivAt_id s).const_mul (β / α)).exp
    convert he.smul (hasDerivAt_pseudoParabolicSemigroup1D_zero_disp α hα β hβ k u hs.1) using 1
    simp only [g', pseudoParabolicGenerator0_apply, S]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, mul_neg, neg_smul, neg_smul,
      sub_neg_eq_add, mul_comm (Real.exp ((β / α) * s))]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g) ht
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hS_cont).continuousOn
    hg_deriv ((continuous_const.smul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).smul
      ((helmholtzResolvent1DMap α hα k).continuous.comp hS_cont))).intervalIntegrable 0 t)
  rw [show g 0 = u by simp [g, S]] at hftc
  have hpull : Wkp.lowerOrder k (Wkp.lowerOrder (k + 1)
      (pseudoParabolicDampingRemainder1D α hα β hβ k t u)) =
      Real.exp (-(β / α) * t) • ∫ s in (0 : ℝ)..t, g' s := by
    let L : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 k :=
      (Wkp.lowerOrderL k).comp (Wkp.lowerOrderL (k + 1))
    have hHint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(β / α) * (t - s)) •
        helmholtzResolvent1D α hα k (S s)) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
        ((helmholtzResolvent1D α hα k).continuous.comp hS_cont)).intervalIntegrable 0 t
    rw [← Wkp.lowerOrderL_apply, ← Wkp.lowerOrderL_apply, ← ContinuousLinearMap.comp_apply]
    change L (pseudoParabolicDampingRemainder1D α hα β hβ k t u) = _
    rw [pseudoParabolicDampingRemainder1D, map_smul, ← L.intervalIntegral_comp_comm hHint,
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (β / α) • L (Real.exp (-(β / α) * (t - s)) • helmholtzResolvent1D α hα k (S s)) = _
    have hL_eq : L (helmholtzResolvent1D α hα k (S s)) = helmholtzResolvent1DMap α hα k (S s) := by
      simp only [L, helmholtzResolvent1DMap_apply, ContinuousLinearMap.comp_apply]
      rw [Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
    rw [map_smul, hL_eq, smul_smul, smul_smul, smul_smul]; congr 1
    rw [mul_comm (Real.exp (-(β / α) * t)), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hpull, hftc, smul_sub, smul_smul, ← Real.exp_add,
    show -(β / α) * t + β / α * t = 0 by ring, Real.exp_zero, one_smul]; abel

end ZeroDispDeriv

/-- High-frequency exponential decay when `γ = δ = 0`. -/
theorem norm_pseudoParabolicSemigroupSymbol_zero_disp_le {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {ξ₀ t ξ : ℝ} (hξ₀ : 0 ≤ ξ₀) (ht : 0 ≤ t) (hξ : ξ₀ ≤ |ξ|) :
    ‖pseudoParabolicSemigroupSymbol α β 0 0 t ξ‖ ≤
      Real.exp (-(β * (2 * Real.pi * ξ₀) ^ 2 / (1 + α * (2 * Real.pi * ξ₀) ^ 2)) * t) := by
  rw [norm_pseudoParabolicSemigroupSymbol, max_eq_left ht, re_pseudoParabolicSymbol]
  simp only [zero_mul, add_zero]; refine Real.exp_le_exp.mpr ?_
  have hω : (2 * Real.pi * ξ₀) ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by
    have h1 : |2 * Real.pi * ξ₀| ≤ |2 * Real.pi * ξ| := by
      rw [abs_mul (2 * Real.pi), abs_mul (2 * Real.pi),
        abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_nonneg hξ₀]
      exact mul_le_mul_of_nonneg_left hξ (by positivity)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hmono : β * (2 * Real.pi * ξ₀) ^ 2 / (1 + α * (2 * Real.pi * ξ₀) ^ 2) ≤
      β * (2 * Real.pi * ξ) ^ 2 / (1 + α * (2 * Real.pi * ξ) ^ 2) := by
    rw [div_le_div_iff₀ (helmholtzSymbol_denom_pos hα ξ₀) (helmholtzSymbol_denom_pos hα ξ)]
    nlinarith
  nlinarith

/-- Time-differentiability on `[0, ∞)` of `t ↦ Wkp.lowerOrder (Wkp.lowerOrder (S(t) u))` in
`W^{k,2}(ℝ)` for every `u ∈ W^{k+2,2}(ℝ)` and general `γ ≥ 0, δ ∈ ℝ`. -/
theorem hasDerivWithinAt_lowerOrder_pseudoParabolicSemigroup1D (α : ℝ) (hα : 0 < α) (β : ℝ)
    (hβ : 0 ≤ β) (γ : ℝ) (hγ : 0 ≤ γ) (δ : ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ Wkp.lowerOrder k (Wkp.lowerOrder (k + 1)
        (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) s u)))
      (pseudoParabolicGenerator1D α hα β γ δ k
        (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) t u)) (Set.Ici 0) t := by
  refine hasDerivWithinAt_semigroup_general hα hβ hγ δ u _ _ ht
    (fun s ↦ by rw [wkpFourier1D_lowerOrder, wkpFourier1D_lowerOrder]
                exact wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ (k + 2) s u)
    (by filter_upwards [wkpFourier1D_pseudoParabolicGenerator1D_ae α hα β γ δ k _,
        wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ δ (k + 2) t u] with ξ h1 h2
        rw [h1, h2]; ring) fun j ↦ ?_
  set C : ℝ := (|β| + |δ| + |γ|) * max 1 α⁻¹
  refine (((integrable_weight_norm_wkpFourier1D_sq (j := j.val) (by omega) u).add
    (integrable_weight_norm_wkpFourier1D_sq (j := j.val + 2) (by omega) u)).const_mul
      (8 * C ^ 2)).mono' (AEStronglyMeasurable.mul (by fun_prop)
      ((((continuous_pseudoParabolicSymbol hα β γ δ).norm.pow 2).const_mul 4
        ).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)))
    (.of_forall fun ξ ↦ ?_)
  have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by rw [pow_mul]; positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hsym := pow_le_pow_left₀ (norm_nonneg _) (norm_pseudoParabolicSymbol_le hα β γ δ ξ) 2
  have hsq1 : (1 + (2 * Real.pi * ξ) ^ 2) ^ 2 ≤ 2 * (1 + (2 * Real.pi * ξ) ^ 4) := by
    nlinarith [sq_nonneg ((2 * Real.pi * ξ) ^ 2 - 1)]
  have h4 : (2 * Real.pi * ξ) ^ (2 * j.val) * (2 * Real.pi * ξ) ^ 4 =
      (2 * Real.pi * ξ) ^ (2 * (j.val + 2)) := by
    rw [← pow_add, show 2 * j.val + 4 = 2 * (j.val + 2) by omega]
  have hmul : 4 * ‖pseudoParabolicSymbol α β γ δ ξ‖ ^ 2 ≤
      8 * C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 4) := by
    nlinarith [show (C * (1 + (2 * Real.pi * ξ) ^ 2)) ^ 2 =
      C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 2) ^ 2 by ring, sq_nonneg C]
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hpow)
    (sq_nonneg ‖wkpFourier1D (k + 2) u ξ‖)
  dsimp only [Pi.add_apply]
  linarith [show (2 * Real.pi * ξ) ^ (2 * j.val) * (8 * C ^ 2 * (1 + (2 * Real.pi * ξ) ^ 4)) *
      ‖wkpFourier1D (k + 2) u ξ‖ ^ 2 = 8 * C ^ 2 * ((2 * Real.pi * ξ) ^ (2 * j.val) *
      ‖wkpFourier1D (k + 2) u ξ‖ ^ 2 + (2 * Real.pi * ξ) ^ (2 * (j.val + 2)) *
      ‖wkpFourier1D (k + 2) u ξ‖ ^ 2) by rw [← h4]; ring]

theorem hasDerivAt_lowerOrder_pseudoParabolicSemigroup1D (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 ≤ β)
    (γ : ℝ) (hγ : 0 ≤ γ) (δ : ℝ) (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 2)) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ Wkp.lowerOrder k (Wkp.lowerOrder (k + 1)
        (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) s u)))
      (pseudoParabolicGenerator1D α hα β γ δ k
        (pseudoParabolicSemigroup1D α hα β hβ γ hγ δ (k + 2) t u)) t :=
  (hasDerivWithinAt_lowerOrder_pseudoParabolicSemigroup1D α hα β hβ γ hγ δ k u ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- **Homogeneous PDE identity for the generator**: on `W^{k+4,2}(ℝ)`,
`(1 - α ∂_x²) (A u) = β ∂_x² u - δ ∂_x³ u - γ ∂_x⁴ u` in `W^{k,2}(ℝ)`. -/
theorem helmholtzOp1D_pseudoParabolicGenerator1D (α : ℝ) (hα : 0 < α) (β γ δ : ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 4)) :
    helmholtzOp1D α k (pseudoParabolicGenerator1D α hα β γ δ (k + 2) u) =
      β • wkpDeriv1D k (wkpDeriv1D (k + 1) (Wkp.lowerOrder (k + 2) (Wkp.lowerOrder (k + 3) u))) -
        δ • wkpDeriv1D k (wkpDeriv1D (k + 1) (wkpDeriv1D (k + 2) (Wkp.lowerOrder (k + 3) u))) -
        γ • wkpDeriv1D k (wkpDeriv1D (k + 1) (wkpDeriv1D (k + 2) (wkpDeriv1D (k + 3) u))) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  let d2 := wkpDeriv1D k (wkpDeriv1D (k + 1) (Wkp.lowerOrder (k + 2) (Wkp.lowerOrder (k + 3) u)))
  let d3 := wkpDeriv1D k (wkpDeriv1D (k + 1) (wkpDeriv1D (k + 2) (Wkp.lowerOrder (k + 3) u)))
  let d4 := wkpDeriv1D k (wkpDeriv1D (k + 1) (wkpDeriv1D (k + 2) (wkpDeriv1D (k + 3) u)))
  have hd2 : (wkpFourier1D k d2 : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I * ξ) ^ 2 * wkpFourier1D (k + 4) u ξ := by
    filter_upwards [wkpFourier1D_wkpDeriv1D_ae k _, wkpFourier1D_wkpDeriv1D_ae (k + 1) _]
      with ξ h1 h2; rw [h1, h2, wkpFourier1D_lowerOrder, wkpFourier1D_lowerOrder]; ring
  have hd3 : (wkpFourier1D k d3 : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I * ξ) ^ 3 * wkpFourier1D (k + 4) u ξ := by
    filter_upwards [wkpFourier1D_wkpDeriv1D_ae k _, wkpFourier1D_wkpDeriv1D_ae (k + 1) _,
      wkpFourier1D_wkpDeriv1D_ae (k + 2) _] with ξ h1 h2 h3
    rw [h1, h2, h3, wkpFourier1D_lowerOrder]; ring
  have hd4 : (wkpFourier1D k d4 : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I * ξ) ^ 4 * wkpFourier1D (k + 4) u ξ := by
    filter_upwards [wkpFourier1D_wkpDeriv1D_ae k _, wkpFourier1D_wkpDeriv1D_ae (k + 1) _,
      wkpFourier1D_wkpDeriv1D_ae (k + 2) _, wkpFourier1D_wkpDeriv1D_ae (k + 3) u]
      with ξ h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring
  rw [map_sub, map_sub, map_smul, map_smul, map_smul]
  filter_upwards [wkpFourier1D_helmholtzOp1D_ae α k _,
    wkpFourier1D_pseudoParabolicGenerator1D_ae α hα β γ δ (k + 2) u,
    Lp.coeFn_sub (β • wkpFourier1D k d2 - δ • wkpFourier1D k d3) (γ • wkpFourier1D k d4),
    Lp.coeFn_sub (β • wkpFourier1D k d2) (δ • wkpFourier1D k d3),
    Lp.coeFn_smul β (wkpFourier1D k d2), Lp.coeFn_smul δ (wkpFourier1D k d3),
    Lp.coeFn_smul γ (wkpFourier1D k d4), hd2, hd3, hd4]
    with ξ hH hG hs1 hs2 hm2 hm3 hm4 hf2 hf3 hf4
  rw [hH, hG, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hm2, hm3, hm4, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, hf2, hf3, hf4, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    pseudoParabolicSymbol, ← mul_assoc, mul_neg,
    mul_div_cancel₀ _ (by exact_mod_cast (helmholtzSymbol_denom_pos hα ξ).ne')]
  push_cast
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  linear_combination
    -((β : ℂ) * (2 * (Real.pi : ℂ) * ξ) ^ 2 * wkpFourier1D (k + 4) u ξ) * Complex.I_sq +
    ((δ : ℂ) * (2 * (Real.pi : ℂ) * ξ) ^ 3 * wkpFourier1D (k + 4) u ξ) * hI3 +
    ((γ : ℂ) * (2 * (Real.pi : ℂ) * ξ) ^ 4 * wkpFourier1D (k + 4) u ξ) * hI4

/-! ### 4. Parabolic Smoothing and Maximal `L²_t` Regularity for `γ > 0` -/

section Smoothing

variable (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ : 0 ≤ β) (γ : ℝ) (hγ : 0 < γ) (δ : ℝ)

private lemma re_pseudoParabolicSymbol_ge_of_one_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (δ ξ : ℝ) (hω : 1 ≤ (2 * Real.pi * ξ) ^ 2) :
    γ / (1 + α) * (2 * Real.pi * ξ) ^ 2 ≤ (pseudoParabolicSymbol α β γ δ ξ).re := by
  rw [re_pseudoParabolicSymbol, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (helmholtzSymbol_denom_pos hα ξ)]
  have h1 : 1 + α * (2 * Real.pi * ξ) ^ 2 ≤ (1 + α) * (2 * Real.pi * ξ) ^ 2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ γ * (2 * Real.pi * ξ) ^ 2)
  have h3 : (2 * Real.pi * ξ) ^ 4 = ((2 * Real.pi * ξ) ^ 2) ^ 2 := by ring
  have hβ_nn : 0 ≤ β * (2 * Real.pi * ξ) ^ 2 * (1 + α) := by positivity
  nlinarith [sq_nonneg (2 * Real.pi * ξ)]

private lemma pow_half_mul_exp_neg_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((m : ℝ) / 2) * Real.exp (-x) ≤ Real.sqrt (Nat.factorial m) := by
  have hpow : x ^ m ≤ (Nat.factorial m : ℝ) * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp x hx m
    rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), mul_comm] at h
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx,
    show (m : ℝ) / 2 * (2 : ℕ) =
        (m : ℝ) by push_cast; ring, Real.rpow_natCast, ← Real.exp_natCast_mul]
  have hexp : Real.exp ((2 : ℕ) * -x) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  calc x ^ m * Real.exp ((2 : ℕ) * -x)
      ≤ x ^ m * Real.exp (-x) := mul_le_mul_of_nonneg_left hexp (pow_nonneg hx m)
    _ ≤ (Nat.factorial m * Real.exp x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = Nat.factorial m := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma norm_pseudoParabolicSemigroupSymbol_smooth_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (δ : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    ‖pseudoParabolicSemigroupSymbol α β γ δ t ξ‖ ≤
      (2 ^ ((m : ℝ) / 2) * (1 + Real.sqrt (Nat.factorial m) *
          (γ / (1 + α)) ^ (-(m : ℝ) / 2) * t ^ (-(m : ℝ) / 2))) *
        (1 + (2 * Real.pi * ξ) ^ 2) ^ (((-(m : ℤ) : ℤ) : ℝ) / 2) := by
  set ω2 : ℝ := (2 * Real.pi * ξ) ^ 2; set c0 : ℝ := γ / (1 + α)
  have hc0 : 0 < c0 := by positivity
  have h1ω : 0 < 1 + ω2 := by positivity
  rw [show (1 + ω2) ^ (((-(m : ℤ) : ℤ) : ℝ) / 2) = ((1 + ω2) ^ ((m : ℝ) / 2))⁻¹ by
      rw [Int.cast_neg, Int.cast_natCast, neg_div, Real.rpow_neg h1ω.le],
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1ω _)]
  rcases le_or_gt ω2 1 with hle | hgt
  · have h1 := Real.rpow_le_rpow h1ω.le (show 1 + ω2 ≤ 2 by linarith)
      (by positivity : (0 : ℝ) ≤ m / 2)
    have h2 := norm_pseudoParabolicSemigroupSymbol_le_one hα hβ hγ.le δ t ξ
    have h3 : (1 : ℝ) ≤ 1 + Real.sqrt (Nat.factorial m) * c0 ^ (-(m : ℝ) / 2) *
        t ^ (-(m : ℝ) / 2) := le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul h2 h1 (by positivity) zero_le_one).trans
      (by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) h3)
  · have hω2_pos : 0 < ω2 := by linarith
    have hre := re_pseudoParabolicSymbol_ge_of_one_le hα hβ hγ δ ξ hgt.le
    have hexp : ‖pseudoParabolicSemigroupSymbol α β γ δ t ξ‖ ≤ Real.exp (-(c0 * t * ω2)) := by
      rw [norm_pseudoParabolicSemigroupSymbol, max_eq_left ht.le]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h1 : (1 + ω2) ^ ((m : ℝ) / 2) ≤ 2 ^ ((m : ℝ) / 2) * ω2 ^ ((m : ℝ) / 2) := by
      rw [← Real.mul_rpow zero_le_two hω2_pos.le]
      exact Real.rpow_le_rpow h1ω.le (by linarith) (by positivity)
    have hsplit : ω2 ^ ((m : ℝ) / 2) =
        c0 ^ (-(m : ℝ) / 2) * t ^ (-(m : ℝ) / 2) * (c0 * t * ω2) ^ ((m : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) hω2_pos.le, Real.mul_rpow hc0.le ht.le, neg_div,
        Real.rpow_neg hc0.le, Real.rpow_neg ht.le]
      field_simp [(Real.rpow_pos_of_pos hc0 _).ne', (Real.rpow_pos_of_pos ht _).ne']
    have hbd := pow_half_mul_exp_neg_le m (by positivity : 0 ≤ c0 * t * ω2)
    have hprod : Real.exp (-(c0 * t * ω2)) * ω2 ^ ((m : ℝ) / 2) ≤
        Real.sqrt (Nat.factorial m) * c0 ^ (-(m : ℝ) / 2) * t ^ (-(m : ℝ) / 2) := by
      rw [hsplit]
      have := mul_le_mul_of_nonneg_left hbd
        (by positivity : 0 ≤ c0 ^ (-(m : ℝ) / 2) * t ^ (-(m : ℝ) / 2))
      linarith
    calc ‖pseudoParabolicSemigroupSymbol α β γ δ t ξ‖ * (1 + ω2) ^ ((m : ℝ) / 2)
        ≤ Real.exp (-(c0 * t * ω2)) * (2 ^ ((m : ℝ) / 2) * ω2 ^ ((m : ℝ) / 2)) :=
          mul_le_mul hexp h1 (by positivity) (Real.exp_nonneg _)
      _ = 2 ^ ((m : ℝ) / 2) * (Real.exp (-(c0 * t * ω2)) * ω2 ^ ((m : ℝ) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Parabolic smoothing lift `S(t) : W^{k,2}(ℝ) →L[ℝ] W^{k+m,2}(ℝ)` for `γ > 0` and `t > 0`. -/
def pseudoParabolicSemigroup1DSmooth (k m : ℕ) (t : ℝ) (ht : 0 < t) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 (k + m) :=
  wkpFourierMultiplier (k := k) (k' := k + m) (d := -(m : ℤ)) (by omega)
    (m := pseudoParabolicSemigroupSymbol α β γ δ t)
    (aestronglyMeasurable_pseudoParabolicSemigroupSymbol hα β γ δ t)
    (pseudoParabolicSemigroupSymbol_sym α β γ δ t) (by positivity)
    (.of_forall (norm_pseudoParabolicSemigroupSymbol_smooth_le hα hβ hγ δ m ht))

theorem wkpFourier1D_pseudoParabolicSemigroup1DSmooth_ae (k m : ℕ) (t : ℝ) (ht : 0 < t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D (k + m) (pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k m t ht u) :
        ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ pseudoParabolicSemigroupSymbol α β γ δ t ξ * wkpFourier1D k u ξ :=
  wkpFourier1D_wkpFourierMultiplier_ae ..

theorem lowerOrder_pseudoParabolicSemigroup1DSmooth_one (k : ℕ) (t : ℝ) (ht : 0 < t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Wkp.lowerOrder k (pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k 1 t ht u) =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ k t u := by
  apply wkp_eq_of_wkpFourier1D_ae_eq; rw [wkpFourier1D_lowerOrder]
  filter_upwards [wkpFourier1D_pseudoParabolicSemigroup1DSmooth_ae α hα β hβ γ hγ δ k 1 t ht u,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ.le δ k t u] with ξ h1 h2; rw [h1, h2]

/-- Explicit parabolic smoothing operator-norm bound:
`‖S(t)‖_{W^{k,2} → W^{k+m,2}} ≤ C(α, γ, k, m) * (1 + t^{-m/2})` for all `t > 0`. -/
theorem exists_opNorm_pseudoParabolicSemigroup1DSmooth_le (k m : ℕ) :
    ∃ C > 0, ∀ (t : ℝ) (ht : 0 < t),
      ‖pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k m t ht‖ ≤
        C * (1 + t ^ (-(m : ℝ) / 2)) := by
  set c0 : ℝ := γ / (1 + α)
  set A : ℝ := max 1 (Real.sqrt (Nat.factorial m) * c0 ^ (-(m : ℝ) / 2))
  set C : ℝ := 2 ^ ((m : ℝ) / 2) * A * Real.sqrt ((k + m + 1 : ℝ) * 2 ^ k)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have h := opNorm_wkpFourierMultiplier_le (k := k) (k' := k + m) (d := -(m : ℤ)) (by omega)
    (m := pseudoParabolicSemigroupSymbol α β γ δ t)
    (aestronglyMeasurable_pseudoParabolicSemigroupSymbol hα β γ δ t)
    (pseudoParabolicSemigroupSymbol_sym α β γ δ t) (by positivity)
    (.of_forall (norm_pseudoParabolicSemigroupSymbol_smooth_le hα hβ hγ δ m ht))
  rw [show ((k + m : ℕ) : ℝ) + 1 = (k + m + 1 : ℝ) by push_cast; ring] at h
  have hfac : 1 + Real.sqrt (Nat.factorial m) * c0 ^ (-(m : ℝ) / 2) * t ^ (-(m : ℝ) / 2) ≤
      A * (1 + t ^ (-(m : ℝ) / 2)) := by
    nlinarith [le_max_left 1 (Real.sqrt (Nat.factorial m) * c0 ^ (-(m : ℝ) / 2)),
      le_max_right 1 (Real.sqrt (Nat.factorial m) * c0 ^ (-(m : ℝ) / 2)),
      Real.rpow_nonneg ht.le (-(m : ℝ) / 2)]
  exact h.trans (by
    calc 2 ^ ((m : ℝ) / 2) *
            (1 + Real.sqrt (Nat.factorial m) * c0 ^ (-(m : ℝ) / 2) * t ^ (-(m : ℝ) / 2)) *
          Real.sqrt ((k + m + 1 : ℝ) * 2 ^ k)
        ≤ 2 ^ ((m : ℝ) / 2) * (A * (1 + t ^ (-(m : ℝ) / 2))) *
          Real.sqrt ((k + m + 1 : ℝ) * 2 ^ k) := by gcongr
      _ = C * (1 + t ^ (-(m : ℝ) / 2)) := by ring)

theorem pseudoParabolicSemigroup1DSmooth_eq_comp (k m : ℕ) {t ε : ℝ} (hε : 0 < ε) (ht : ε ≤ t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k m t (lt_of_lt_of_le hε ht) u =
      pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ (k + m) (t - ε)
        (pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k m ε hε u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_pseudoParabolicSemigroup1DSmooth_ae α hα β hβ γ hγ δ k m t _ u,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae_of_nonneg α hα β hβ γ hγ.le δ (k + m)
      (sub_nonneg.mpr ht) _,
    wkpFourier1D_pseudoParabolicSemigroup1DSmooth_ae α hα β hβ γ hγ δ k m ε hε u] with ξ h1 h2 h3
  rw [h1, h2, h3, pseudoParabolicSemigroupSymbol_of_nonneg _ _ _ _ (lt_of_lt_of_le hε ht).le,
    pseudoParabolicSemigroupSymbol_of_nonneg _ _ _ _ hε.le, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem continuousOn_pseudoParabolicSemigroup1DSmooth (k m : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ContinuousOn (fun t : ℝ ↦
      if ht : 0 < t then pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k m t ht u else 0)
      (Set.Ioi 0) := by
  intro t₀ ht₀
  have hε : 0 < t₀ / 2 := half_pos ht₀
  have hc : Continuous fun t : ℝ ↦
      pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ (k + m) (t - t₀ / 2)
        (pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k m (t₀ / 2) hε u) :=
    (continuous_pseudoParabolicSemigroup1D_apply α hα β hβ γ hγ.le δ (k + m) _).comp
      (continuous_id.sub continuous_const)
  refine (hc.continuousWithinAt (s := Set.Ioi 0) (x := t₀)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht₀))] with t ht
    simp only [lt_trans hε ht, ↓reduceDIte]
    exact pseudoParabolicSemigroup1DSmooth_eq_comp α hα β hβ γ hγ δ k m hε (le_of_lt ht) u
  · simp only [Set.mem_Ioi.mp ht₀, ↓reduceDIte]
    exact pseudoParabolicSemigroup1DSmooth_eq_comp α hα β hβ γ hγ δ k m hε (by linarith) u

/-- Spatial derivative `∂_x (S(t) u) ∈ W^{k,2}(ℝ)` for `γ > 0` and `t > 0` (set to `0` for `t ≤ 0`),
obtained via one-derivative parabolic smoothing. -/
def pseudoParabolicSemigroup1DDeriv (k : ℕ) (t : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) : Wkp (volume : Measure ℝ) ⊤ 2 k :=
  if ht : 0 < t then
    wkpDeriv1D k (pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k 1 t ht u)
  else 0

theorem pseudoParabolicSemigroup1DDeriv_of_pos (k : ℕ) {t : ℝ} (ht : 0 < t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k t u =
      wkpDeriv1D k (pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k 1 t ht u) := by
  simp [pseudoParabolicSemigroup1DDeriv, ht]

theorem pseudoParabolicSemigroup1DDeriv_eq_wkpDeriv1D (k : ℕ) {t : ℝ} (ht : 0 < t)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k t (Wkp.lowerOrder k u) =
      wkpDeriv1D k (pseudoParabolicSemigroup1D α hα β hβ γ hγ.le δ (k + 1) t u) := by
  rw [pseudoParabolicSemigroup1DDeriv_of_pos α hα β hβ γ hγ δ k ht]
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_wkpDeriv1D_ae k _,
    wkpFourier1D_pseudoParabolicSemigroup1DSmooth_ae α hα β hβ γ hγ δ k 1 t ht _,
    wkpFourier1D_wkpDeriv1D_ae k _,
    wkpFourier1D_pseudoParabolicSemigroup1D_ae α hα β hβ γ hγ.le δ (k + 1) t u] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, wkpFourier1D_lowerOrder]

theorem continuousOn_pseudoParabolicSemigroup1DDeriv (k : ℕ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ContinuousOn (fun t : ℝ ↦ pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k t u)
      (Set.Ioi 0) :=
  ((wkpDeriv1D k).continuous.comp_continuousOn
    (continuousOn_pseudoParabolicSemigroup1DSmooth α hα β hβ γ hγ δ k 1 u)).congr
    fun t ht ↦ by simp [pseudoParabolicSemigroup1DDeriv, Set.mem_Ioi.mp ht]

private lemma integral_exp_decay_le (c T : ℝ) :
    ∫ t in (0 : ℝ)..T, c * Real.exp (-c * t) ≤ 1 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-c * s)) (c * Real.exp (-c * t)) t := fun t _ ↦ by
    convert ((hasDerivAt_id' t).const_mul (-c)).exp.neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ c * Real.exp (-c * x)).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero, sub_neg_eq_add]; linarith [Real.exp_pos (-c * T)]

private lemma integral_exp_neg_le_inv {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ t in a..b, Real.exp (-c * (t - a)) ≤ c⁻¹ := by
  have heq : ∫ t in a..b, Real.exp (-c * (t - a)) = ∫ r in (0 : ℝ)..(b - a), Real.exp (-c * r) := by
    simpa only [neg_mul, sub_self] using
      intervalIntegral.integral_comp_sub_right (fun r ↦ Real.exp (-c * r)) a (a := a) (b := b)
  rw [heq]
  have h1 := integral_exp_decay_le c (b - a)
  rw [intervalIntegral.integral_const_mul] at h1
  rw [inv_eq_one_div, le_div_iff₀' hc]; exact h1

/-- **Homogeneous `L²(0, T; W^{k+1,2})` trace bound when `γ > 0`**:
for every `T ≥ 0` and `u ∈ W^{k,2}(ℝ)`, `t ↦ ‖∂_x (S(t) u)‖_{W^{k,2}}²` is integrable on `0..T`
with `∫₀ᵀ ‖∂_x (S(t) u)‖_{W^{k,2}}² dt ≤ (T + (1 + α) / (2 γ)) ‖u‖_{W^{k,2}}²`. -/
theorem integral_norm_sq_pseudoParabolicSemigroup1DDeriv_le (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    IntervalIntegrable (fun t : ℝ ↦
        ‖pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k t u‖ ^ 2) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, ‖pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k t u‖ ^ 2 ≤
        (T + (1 + α) / (2 * γ)) * ‖u‖ ^ 2 := by
  set μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let Φ : Fin (k + 1) → ℝ × ℝ → ℝ := fun j p ↦
    (2 * Real.pi * p.2) ^ (2 * j.val) * ((2 * Real.pi * p.2) ^ 2 *
      Real.exp (-2 * p.1 * (pseudoParabolicSymbol α β γ δ p.2).re) * ‖wkpFourier1D k u p.2‖ ^ 2)
  have hslice (j : Fin (k + 1)) (ξ : ℝ) :
      Integrable (fun t : ℝ ↦ Φ j (t, ξ)) μT ∧ ∫ t : ℝ, Φ j (t, ξ) ∂μT ≤
        (T + (1 + α) / (2 * γ)) * ((2 * Real.pi * ξ) ^ (2 * j.val) * ‖wkpFourier1D k u ξ‖ ^ 2) := by
    refine ⟨(by dsimp only [Φ]; fun_prop : Continuous fun t ↦ Φ j (t, ξ)).continuousOn
      |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self, ?_⟩
    change ∫ t in Set.Ioc (0 : ℝ) T, Φ j (t, ξ) ≤ _
    rw [← intervalIntegral.integral_of_le hT, show ∫ t in (0 : ℝ)..T, Φ j (t, ξ) =
        (∫ t in (0 : ℝ)..T, (2 * Real.pi * ξ) ^ 2 *
          Real.exp (-2 * t * (pseudoParabolicSymbol α β γ δ ξ).re)) *
          ((2 * Real.pi * ξ) ^ (2 * j.val) * ‖wkpFourier1D k u ξ‖ ^ 2) by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [Φ]; ring]
    have hpow : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by rw [pow_mul]; positivity
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (2 * Real.pi * ξ) ^ 2 *
        Real.exp (-2 * t * (pseudoParabolicSymbol α β γ δ ξ).re)) volume 0 T :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T
    rcases le_or_gt ((2 * Real.pi * ξ) ^ 2) 1 with hle | hgt
    · refine (intervalIntegral.integral_mono_on hT hint1 (intervalIntegrable_const (c := (1 : ℝ)))
          fun t ht ↦ ?_).trans (by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
            linarith [show 0 ≤ (1 + α) / (2 * γ) by positivity])
      have hexp : Real.exp (-2 * t * (pseudoParabolicSymbol α β γ δ ξ).re) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (by nlinarith [ht.1, re_pseudoParabolicSymbol_nonneg hα hβ hγ.le δ ξ])
      nlinarith [sq_nonneg (2 * Real.pi * ξ)]
    · set c : ℝ := 2 * (γ / (1 + α)) * (2 * Real.pi * ξ) ^ 2
      have hre := re_pseudoParabolicSymbol_ge_of_one_le hα hβ hγ δ ξ hgt.le
      have h1 : ∫ t in (0 : ℝ)..T, (2 * Real.pi * ξ) ^ 2 *
            Real.exp (-2 * t * (pseudoParabolicSymbol α β γ δ ξ).re) ≤
          ((1 + α) / (2 * γ)) * ∫ t in (0 : ℝ)..T, c * Real.exp (-c * t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hT hint1
          ((by fun_prop : Continuous fun t : ℝ ↦
            (1 + α) / (2 * γ) * (c * Real.exp (-c * t))).intervalIntegrable 0 T) fun t ht ↦ ?_
        rw [← mul_assoc, show (1 + α) / (2 * γ) * c = (2 * Real.pi * ξ) ^ 2 by
          dsimp only [c]; field_simp [(by positivity : (1 + α) ≠ 0), hγ.ne']]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith [ht.1]))
          (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left (integral_exp_decay_le c T)
        (by positivity : 0 ≤ (1 + α) / (2 * γ))]
  have hmeas (j : Fin (k + 1)) : AEStronglyMeasurable (Φ j) (μT.prod volume) := by
    have hc : Continuous fun p : ℝ × ℝ ↦ (2 * Real.pi * p.2) ^ (2 * j.val) *
        ((2 * Real.pi * p.2) ^ 2 *
          Real.exp (-2 * p.1 * (pseudoParabolicSymbol α β γ δ p.2).re)) :=
      ((continuous_const.mul continuous_snd).pow _).mul
        (((continuous_const.mul continuous_snd).pow 2).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).mul
            (Complex.continuous_re.comp
              ((continuous_pseudoParabolicSymbol hα β γ δ).comp continuous_snd)))))
    exact (hc.aestronglyMeasurable.mul
      (((Lp.aestronglyMeasurable (wkpFourier1D k u)).norm.pow 2).comp_snd)).congr
      (.of_forall fun p ↦ by simp only [Pi.mul_apply, Pi.pow_apply, Φ]; ring)
  have hprod_int (j : Fin (k + 1)) : Integrable (Φ j) (μT.prod volume) := by
    rw [integrable_prod_iff' (hmeas j)]
    refine ⟨.of_forall fun ξ ↦ (hslice j ξ).1,
      ((integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.isLt) u).const_mul
        (T + (1 + α) / (2 * γ))).mono' ((hmeas j).norm.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
        (.of_forall fun ξ ↦ ?_)⟩
    have hΦ_nn (t : ℝ) : 0 ≤ Φ j (t, ξ) := by
      have : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j.val) := by rw [pow_mul]; positivity
      dsimp only [Φ]; positivity
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (.of_forall fun t ↦ Real.norm_of_nonneg (hΦ_nn t))]
    exact (hslice j ξ).2
  have hnorm_eq : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖pseudoParabolicSemigroup1DDeriv α hα β hβ γ hγ δ k t u‖ ^ 2 =
        ∑ j : Fin (k + 1), ∫ ξ : ℝ, Φ j (t, ξ) := fun t ht ↦ by
    rw [pseudoParabolicSemigroup1DDeriv_of_pos α hα β hβ γ hγ δ k ht.1,
      norm_sq_wkp_eq_sum_integral_fourier k _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
    filter_upwards [wkpFourier1D_wkpDeriv1D_ae k _,
      wkpFourier1D_pseudoParabolicSemigroup1DSmooth_ae α hα β hβ γ hγ δ k 1 t ht.1 u] with ξ h1 h2
    rw [h1, h2, norm_mul (2 * Real.pi * Complex.I * (ξ : ℂ)),
      norm_mul (pseudoParabolicSemigroupSymbol α β γ δ t ξ),
      mul_pow ‖2 * Real.pi * Complex.I * (ξ : ℂ)‖,
      mul_pow ‖pseudoParabolicSemigroupSymbol α β γ δ t ξ‖, norm_two_pi_I_mul, sq_abs,
      norm_pseudoParabolicSemigroupSymbol, max_eq_left ht.1.le, ← Real.exp_natCast_mul]
    rw [show (2 : ℕ) * (-t * (pseudoParabolicSymbol α β γ δ ξ).re) =
      -2 * t * (pseudoParabolicSymbol α β γ δ ξ).re by push_cast; ring]
    dsimp only [Φ]; ring
  have hsum_int : Integrable (fun t : ℝ ↦ ∑ j : Fin (k + 1), ∫ ξ : ℝ, Φ j (t, ξ)) μT :=
    integrable_finsetSum _ fun j _ ↦ (hprod_int j).integral_prod_left
  refine ⟨intervalIntegrable_iff_integrableOn_Ioc_of_le hT |>.mpr
    (hsum_int.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
      (.of_forall fun t ht ↦ (hnorm_eq t ht).symm))), ?_⟩
  rw [intervalIntegral.integral_of_le hT, setIntegral_congr_fun measurableSet_Ioc hnorm_eq,
    integral_finsetSum _ fun j _ ↦ (hprod_int j).integral_prod_left]
  calc ∑ j : Fin (k + 1), ∫ t : ℝ, (∫ ξ : ℝ, Φ j (t, ξ)) ∂μT
      = ∑ j : Fin (k + 1), ∫ ξ : ℝ, (∫ t : ℝ, Φ j (t, ξ) ∂μT) :=
        Finset.sum_congr rfl fun j _ ↦ integral_integral_swap (hprod_int j)
    _ ≤ ∑ j : Fin (k + 1), ∫ ξ : ℝ, (T + (1 + α) / (2 * γ)) *
          ((2 * Real.pi * ξ) ^ (2 * j.val) * ‖wkpFourier1D k u ξ‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ integral_mono_ae (hprod_int j).integral_prod_right
          ((integrable_weight_norm_wkpFourier1D_sq (Nat.lt_succ_iff.mp j.isLt) u).const_mul _)
          (.of_forall fun ξ ↦ (hslice j ξ).2)
    _ = (T + (1 + α) / (2 * γ)) * ‖u‖ ^ 2 := by
        simp_rw [integral_const_mul, ← Finset.mul_sum, ← norm_sq_wkp_eq_sum_integral_fourier k u]

end Smoothing

end TauCeti
