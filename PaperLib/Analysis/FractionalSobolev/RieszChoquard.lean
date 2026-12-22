module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz Potentials, Hardy–Littlewood–Sobolev Choquard Forms, and Nemytskii `L^r` Bounds

Let `E` be a finite-dimensional real normed space of dimension `N = Module.finrank ℝ E` equipped
with its Borel `σ`-algebra and an additive Haar measure `μ`, and let `0 < α < N`.

This module develops the Riesz potential operator, the symmetric Hardy–Littlewood–Sobolev (HLS)
Choquard bilinear form on `L^{2N / (N + α)}(E; ℝ)`, and the two-exponent Nemytskii `L^r`
estimates for superlinear primitives `F(t) = ∫ s in (0 : ℝ)..t, f s`, building directly on
`TauCeti.rieszPotential` and `TauCeti.exists_eLpNorm_rieszPotential_le`:

1. **Hardy–Littlewood–Sobolev conjugate exponent and Riesz normalization constant**:
   `TauCeti.hlsExp E α = ENNReal.ofReal (2N / (N + α))`, which satisfies `1 < hlsExp E α < 2` for
   `0 < α < N`, together with its Hölder conjugate `2N / (N - α)` and the classical Riesz
   normalization constant `TauCeti.rieszPotentialConst N α = Γ((N - α) / 2) / (Γ(α / 2) π^{N / 2}
   2^α)`.
2. **Bochner Riesz potential and symmetric Choquard pairing**:
   `TauCeti.rieszBochner μ α g x = ∫ y, ‖x - y‖ ^ (α - N) * g y ∂μ` and
   `TauCeti.choquardPairing μ α g h = ∫ x, g x * rieszBochner μ α h x ∂μ`, together with a.e.
   integrability, product-measure integrability, Fubini symmetry, bilinearity on
   `L^{2N / (N + α)}`, and the Hardy–Littlewood–Sobolev bilinear estimate
   `TauCeti.exists_hls_const`.
3. **Continuous symmetric bilinear form and smooth quadratic energy on `Lp`**:
   `TauCeti.choquardBilinCLM` on `Lp ℝ (hlsExp E α) μ` and `TauCeti.choquardQuad`, with explicit
   Fréchet derivative `TauCeti.hasFDerivAt_choquardQuad` and `C^∞` smoothness
   `TauCeti.contDiff_choquardQuad`.
4. **Domain-authentic witnesses**:
   exact evaluation `TauCeti.rieszConst_three_two` (`A_{3,2} = 1 / (4π)`) and strict positivity
   of `choquardBilinCLM` on the indicator of the unit ball in `ℝ`
   (`TauCeti.choquardBilinCLM_nontrivial`).
5. **Primitives from zero and two-exponent Nemytskii `L^r` estimates**:
   `TauCeti.primitiveFromZero`, fundamental theorem of calculus, evenness for odd `f`, and
   `L^r` bounds for `F ∘ u` and `(f ∘ u) * v` (`TauCeti.eLpNorm_primitiveFromZero_comp_le`,
   `TauCeti.memLp_primitiveFromZero_comp`, `TauCeti.eLpNorm_mul_comp_le`,
   `TauCeti.memLp_mul_comp`).

## Main declarations

* `TauCeti.hlsExp`, `TauCeti.hlsExp_def`, `TauCeti.one_lt_hlsExp`, `TauCeti.hlsExp_lt_two`,
  `TauCeti.hlsExp_ne_zero`, `TauCeti.hlsExp_ne_top`, `TauCeti.hlsExp_toReal`.
* `TauCeti.rieszPotentialConst`, `TauCeti.rieszPotentialConst_def`,
  `TauCeti.rieszPotentialConst_pos`,
  `TauCeti.rieszConst_three_two`.
* `TauCeti.rieszBochner`, `TauCeti.rieszBochner_def`, `TauCeti.rieszBochner_zero`,
  `TauCeti.rieszBochner_nonneg`, `TauCeti.rieszBochner_add`, `TauCeti.rieszBochner_smul`,
  `TauCeti.rieszBochner_congr_ae`.
* `TauCeti.choquardPairing`, `TauCeti.choquardPairing_def`, `TauCeti.choquardPairing_zero_left`,
  `TauCeti.choquardPairing_zero_right`, `TauCeti.choquardPairing_nonneg`,
  `TauCeti.choquardPairing_congr_ae`, `TauCeti.choquardPairing_smul_left`,
  `TauCeti.choquardPairing_smul_right`.
* `TauCeti.ae_integrable_rieszKernel_mul`, `TauCeti.integrable_prod_rieszKernel_mul`,
  `TauCeti.integrable_mul_rieszBochner`, `TauCeti.choquardPairing_symm`,
  `TauCeti.choquardPairing_add_left`, `TauCeti.choquardPairing_add_right`,
  `TauCeti.exists_hls_const`.
* `TauCeti.choquardBilinCLM`, `TauCeti.choquardBilinCLM_apply`, `TauCeti.choquardBilinCLM_symm`,
  `TauCeti.choquardBilinCLM_nonneg`, `TauCeti.choquardQuad`, `TauCeti.choquardQuad_def`,
  `TauCeti.hasFDerivAt_choquardQuad`, `TauCeti.contDiff_choquardQuad`.
* `TauCeti.choquardBilinCLM_indicator_ball_pos`, `TauCeti.choquardBilinCLM_nontrivial`.
* `TauCeti.primitiveFromZero`, `TauCeti.primitiveFromZero_def`, `TauCeti.primitiveFromZero_zero`,
  `TauCeti.hasDerivAt_primitiveFromZero`, `TauCeti.continuous_primitiveFromZero`,
  `TauCeti.primitiveFromZero_neg_of_odd`, `TauCeti.primitiveFromZero_sub_eq_integral`,
  `TauCeti.abs_primitiveFromZero_le`.
* `TauCeti.eLpNorm_primitiveFromZero_comp_le`, `TauCeti.memLp_primitiveFromZero_comp`,
  `TauCeti.eLpNorm_mul_comp_le`, `TauCeti.memLp_mul_comp`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

/-! ### 1. Hardy–Littlewood–Sobolev exponent and Riesz normalization constant -/

section ExponentsAndConstants

/-- The symmetric Hardy–Littlewood–Sobolev exponent `2 N / (N + α)` in `ℝ≥0∞`, where
`N = Module.finrank ℝ E`. For `0 < α < N`, it lies strictly in `(1, 2)` and its Hölder conjugate
`2 N / (N - α)` is the exact HLS target exponent for the Riesz potential of order `α`. -/
def hlsExp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α))

/-- Unfolded formula for `hlsExp`. -/
theorem hlsExp_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :
    hlsExp E α = ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α)) := by
  rfl

/-- The `ℝ≥0` version of `hlsExp E α`, matching `TauCeti.exists_eLpNorm_rieszPotential_le`. -/
private def hlsExpNN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) : ℝ≥0 :=
  (hlsExp E α).toNNReal

/-- The Hölder conjugate `2 N / (N - α)` in `ℝ≥0`. -/
private def hlsConjNN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α))

section HlsExpProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}

/-- For `0 < α < finrank ℝ E`, `hlsExp E α` is strictly greater than `1`. -/
theorem one_lt_hlsExp (hα₀ : 0 < α) (hαN : α < finrank ℝ E) : (1 : ℝ≥0∞) < hlsExp E α := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hden : 0 < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  rw [hlsExp_def, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) hden)).mpr ?_
  rw [one_lt_div hden]
  linarith

/-- For `0 < α < finrank ℝ E`, `hlsExp E α` is strictly less than `2`. -/
theorem hlsExp_lt_two (hα₀ : 0 < α) (hαN : α < finrank ℝ E) : hlsExp E α < 2 := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hden : 0 < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  rw [hlsExp_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr ?_
  rw [div_lt_iff₀ hden]
  linarith

/-- For `0 < α < finrank ℝ E`, `hlsExp E α ≠ 0`. -/
theorem hlsExp_ne_zero (hα₀ : 0 < α) (hαN : α < finrank ℝ E) : hlsExp E α ≠ 0 :=
  (zero_lt_one.trans (one_lt_hlsExp hα₀ hαN)).ne'

/-- For any `α`, `hlsExp E α ≠ ∞`. -/
theorem hlsExp_ne_top : hlsExp E α ≠ ∞ := by
  rw [hlsExp_def]
  exact ENNReal.ofReal_ne_top

/-- For `0 < α < finrank ℝ E`, `(hlsExp E α).toReal = 2 N / (N + α)`. -/
theorem hlsExp_toReal (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (hlsExp E α).toReal = 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  rw [hlsExp_def, ENNReal.toReal_ofReal (div_nonneg (by positivity) (by positivity))]

private lemma hlsExpNN_coe : ((hlsExpNN E α : ℝ≥0) : ℝ≥0∞) = hlsExp E α :=
  ENNReal.coe_toNNReal hlsExp_ne_top

private lemma hlsExpNN_val (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (hlsExpNN E α : ℝ) = 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + α) := by
  change (hlsExp E α).toReal = _
  exact hlsExp_toReal hα₀ hαN

private lemma one_lt_hlsExpNN (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (1 : ℝ≥0) < hlsExpNN E α := by
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_one, hlsExpNN_coe]
  exact one_lt_hlsExp hα₀ hαN

private lemma hlsConjNN_val (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (hlsConjNN E α : ℝ) = 2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hsub : 0 < (finrank ℝ E : ℝ) - α := sub_pos.mpr hαN
  exact Real.coe_toNNReal _ (div_nonneg (by positivity) hsub.le)

private lemma hlsConjNN_inv_eq (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    ((hlsConjNN E α : ℝ≥0) : ℝ)⁻¹ = ((hlsExpNN E α : ℝ≥0) : ℝ)⁻¹ - α / (finrank ℝ E : ℝ) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hadd : (0 : ℝ) < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  have hsub : (0 : ℝ) < (finrank ℝ E : ℝ) - α := sub_pos.mpr hαN
  rw [hlsConjNN_val hα₀ hαN, hlsExpNN_val hα₀ hαN]
  field_simp [hN.ne', hadd.ne', hsub.ne']
  ring

private lemma hls_holderConjugate (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    (hlsExpNN E α : ℝ).HolderConjugate (hlsConjNN E α : ℝ) := by
  have hN : (0 : ℝ) < finrank ℝ E := hα₀.trans hαN
  have hadd : (0 : ℝ) < (finrank ℝ E : ℝ) + α := add_pos hN hα₀
  have hsub : (0 : ℝ) < (finrank ℝ E : ℝ) - α := sub_pos.mpr hαN
  rw [Real.holderConjugate_iff]
  refine ⟨?_, ?_⟩
  · exact_mod_cast one_lt_hlsExpNN hα₀ hαN
  · rw [hlsExpNN_val hα₀ hαN, hlsConjNN_val hα₀ hαN]
    field_simp [hN.ne', hadd.ne', hsub.ne']
    ring

end HlsExpProps

/-- The classical Riesz potential normalization constant
`A_{N,α} = Γ((N - α) / 2) / (Γ(α / 2) * π ^ (N / 2) * 2 ^ α)`. -/
def rieszPotentialConst (N : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (((N : ℝ) - α) / 2) /
    (Real.Gamma (α / 2) * Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α)

/-- Unfolded formula for `rieszPotentialConst`. -/
theorem rieszPotentialConst_def (N : ℕ) (α : ℝ) :
    rieszPotentialConst N α =
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.Gamma (α / 2) * Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α) := by
  rfl

/-- For `0 < α < N`, the Riesz potential normalization constant `rieszPotentialConst N α` is
strictly
positive. -/
theorem rieszPotentialConst_pos {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < N) :
    0 < rieszPotentialConst N α := by
  rw [rieszPotentialConst_def]
  have hnum : 0 < Real.Gamma (((N : ℝ) - α) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (sub_pos.mpr hαN) zero_lt_two)
  have hgam : 0 < Real.Gamma (α / 2) :=
    Real.Gamma_pos_of_pos (div_pos hα₀ zero_lt_two)
  have hpi : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have htwo : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two _
  exact div_pos hnum (mul_pos (mul_pos hgam hpi) htwo)

/-- In dimension `N = 3` and order `α = 2` (the Newtonian/Coulomb potential),
`rieszPotentialConst 3 2 = 1 / (4 * π)`. -/
theorem rieszConst_three_two : rieszPotentialConst 3 2 = 1 / (4 * Real.pi) := by
  rw [rieszPotentialConst_def]
  have h1 : (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) / 2 = (1 : ℝ) + 1 / 2 := by norm_num
  rw [h1, h2, h3, Real.Gamma_one_half_eq, Real.Gamma_one, one_mul,
    Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [h22]
  field_simp [hsq, Real.pi_ne_zero]

end ExponentsAndConstants

/-! ### 2. Bochner Riesz potential and symmetric Choquard pairing -/

section RieszBochnerAndPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The unnormalized Bochner Riesz potential of order `α` of a real-valued function `g` with respect
to `μ`: `I_α g (x) = ∫ y, ‖x - y‖ ^ (α - N) * g y ∂μ`, where `N = finrank ℝ E`. -/
def rieszBochner (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ

/-- Unfolded formula for `rieszBochner`. -/
theorem rieszBochner_def (μ : Measure E) (α : ℝ) (g : E → ℝ) (x : E) :
    rieszBochner μ α g x = ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y ∂μ := by
  rfl

/-- The symmetric Choquard pairing of `g` and `h` against the Riesz kernel of order `α`:
`∫ x, g x * rieszBochner μ α h x ∂μ`. -/
def choquardPairing (μ : Measure E) (α : ℝ) (g h : E → ℝ) : ℝ :=
  ∫ x : E, g x * rieszBochner μ α h x ∂μ

/-- Unfolded formula for `choquardPairing`. -/
theorem choquardPairing_def (μ : Measure E) (α : ℝ) (g h : E → ℝ) :
    choquardPairing μ α g h = ∫ x : E, g x * rieszBochner μ α h x ∂μ := by
  rfl

section BasicAlgebraic

variable {μ : Measure E} {α : ℝ} {g g₁ g₂ h h₁ h₂ : E → ℝ} {x : E}

@[simp, grind =]
theorem rieszBochner_zero (μ : Measure E) (α : ℝ) (x : E) :
    rieszBochner μ α 0 x = 0 := by
  simp [rieszBochner_def]

/-- If `0 ≤ g` almost everywhere, then `0 ≤ rieszBochner μ α g x` for every `x`. -/
theorem rieszBochner_nonneg (hg : ∀ᵐ y ∂μ, 0 ≤ g y) (x : E) :
    0 ≤ rieszBochner μ α g x := by
  rw [rieszBochner_def]
  exact integral_nonneg_of_ae (hg.mono fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy)

/-- Additivity of `rieszBochner` at a point `x` under integrability of both summands. -/
theorem rieszBochner_add
    (h₁ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₁ y) μ)
    (h₂ : Integrable (fun y ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g₂ y) μ) :
    rieszBochner μ α (g₁ + g₂) x = rieszBochner μ α g₁ x + rieszBochner μ α g₂ x := by
  simp only [rieszBochner_def, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- Scalar homogeneity of `rieszBochner`. -/
@[simp, grind =]
theorem rieszBochner_smul (c : ℝ) (g : E → ℝ) (x : E) :
    rieszBochner μ α (c • g) x = c * rieszBochner μ α g x := by
  simp only [rieszBochner_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, integral_const_mul]

/-- Functions agreeing `μ`-almost everywhere have identical Bochner Riesz potentials. -/
theorem rieszBochner_congr_ae (h : g₁ =ᵐ[μ] g₂) (x : E) :
    rieszBochner μ α g₁ x = rieszBochner μ α g₂ x := by
  rw [rieszBochner_def, rieszBochner_def]
  exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

@[simp, grind =]
theorem choquardPairing_zero_left (μ : Measure E) (α : ℝ) (h : E → ℝ) :
    choquardPairing μ α 0 h = 0 := by
  simp [choquardPairing_def]

@[simp, grind =]
theorem choquardPairing_zero_right (μ : Measure E) (α : ℝ) (g : E → ℝ) :
    choquardPairing μ α g 0 = 0 := by
  simp [choquardPairing_def]

/-- If `0 ≤ g` and `0 ≤ h` almost everywhere, then `0 ≤ choquardPairing μ α g h`. -/
theorem choquardPairing_nonneg (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hh : ∀ᵐ y ∂μ, 0 ≤ h y) :
    0 ≤ choquardPairing μ α g h := by
  rw [choquardPairing_def]
  exact integral_nonneg_of_ae (hg.mono fun x hx ↦
    mul_nonneg hx (rieszBochner_nonneg hh x))

/-- `choquardPairing` respects `μ`-almost-everywhere equality in both arguments. -/
theorem choquardPairing_congr_ae (hg : g₁ =ᵐ[μ] g₂) (hh : h₁ =ᵐ[μ] h₂) :
    choquardPairing μ α g₁ h₁ = choquardPairing μ α g₂ h₂ := by
  rw [choquardPairing_def, choquardPairing_def]
  exact integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [hx, rieszBochner_congr_ae hh x])

/-- Left scalar homogeneity of `choquardPairing`. -/
@[simp, grind =]
theorem choquardPairing_smul_left (c : ℝ) (g h : E → ℝ) :
    choquardPairing μ α (c • g) h = c * choquardPairing μ α g h := by
  simp only [choquardPairing_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Right scalar homogeneity of `choquardPairing`. -/
@[simp, grind =]
theorem choquardPairing_smul_right (c : ℝ) (g h : E → ℝ) :
    choquardPairing μ α g (c • h) = c * choquardPairing μ α g h := by
  simp only [choquardPairing_def, rieszBochner_smul, mul_left_comm, integral_const_mul]

end BasicAlgebraic

/-! ### 3. Hardy–Littlewood–Sobolev integrability, symmetry, and bilinear estimate -/

section HLSEstimate

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {α : ℝ} {g g₁ g₂ h h₁ h₂ : E → ℝ}

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Pointwise extended-norm comparison between the real kernel product `‖x - y‖ ^ (α - N) * g y`
and the extended-real Riesz kernel `‖x - y‖ₑ ^ (α - N) * ‖g y‖ₑ`. -/
private lemma enorm_rieszKernel_mul_le (x y : E) :
    ‖‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y‖ₑ ≤
      ‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖g y‖ₑ := by
  rw [eNorm_mul]
  gcongr
  rw [← eNorm_norm (x - y)]
  rcases lt_or_ge (α - (finrank ℝ E : ℝ)) 0 with hγ | hγ
  · rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, eNorm_zero, ENNReal.zero_rpow_of_neg hγ]
      exact le_top
    · rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg hpos.le,
        ENNReal.ofReal_rpow_of_pos hpos]
  · exact (Real.eNorm_rpow_of_nonneg (norm_nonneg _) hγ).le

/-- The Riesz potential `rieszPotential μ α g` lies in `L^{2N/(N-α)}(μ)` whenever
`g ∈ L^{2N/(N+α)}(μ)` and `0 < α < finrank ℝ E`. -/
private lemma eLpNorm_rieszPotential_lt_top (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) :
    eLpNorm (rieszPotential μ α g) (hlsConjNN E α) μ < ∞ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ) μ hα₀
    (one_lt_hlsExpNN hα₀ hαN) (hlsConjNN_inv_eq hα₀ hαN)
  have hle := hC g
  rw [hlsExpNN_coe] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)

/-- Hölder bound pairing `‖g‖ₑ` against `rieszPotential μ α h`. -/
private lemma lintegral_enorm_mul_rieszPotential_le (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh : MemLp h (hlsExp E α) μ) :
    ∫⁻ x : E, ‖g x‖ₑ * rieszPotential μ α h x ∂μ ≤
      eLpNorm g (hlsExp E α) μ * eLpNorm (rieszPotential μ α h) (hlsConjNN E α) μ := by
  have hpq := hls_holderConjugate hα₀ hαN
  have hpot_meas : AEMeasurable (rieszPotential μ α h) μ :=
    aemeasurable_rieszPotential (α := α) hh.aestronglyMeasurable.eNorm
  have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    hg.aestronglyMeasurable.eNorm hpot_meas
  have h1 : (∫⁻ x, ‖g x‖ₑ ^ (hlsExpNN E α : ℝ) ∂μ) ^ (1 / (hlsExpNN E α : ℝ)) =
      eLpNorm g (hlsExp E α) μ := by
    rw [← hlsExpNN_coe, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by exact_mod_cast (zero_lt_one.trans (one_lt_hlsExpNN hα₀ hαN)).ne') ENNReal.coe_ne_top
      hg.aestronglyMeasurable]
    rfl
  have h2 : (∫⁻ x, rieszPotential μ α h x ^ (hlsConjNN E α : ℝ) ∂μ) ^
        (1 / (hlsConjNN E α : ℝ)) =
      eLpNorm (rieszPotential μ α h) (hlsConjNN E α) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by exact_mod_cast hpq.symm.pos.ne') ENNReal.coe_ne_top hpot_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self, ENNReal.coe_toReal]
  rwa [h1, h2] at hmul

/-- For `g ∈ L^{2N/(N+α)}(μ)` (`0 < α < N`), `rieszPotential μ α g x < ∞` for `μ`-a.e. `x`. -/
private lemma ae_rieszPotential_lt_top (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) :
    ∀ᵐ x ∂μ, rieszPotential μ α g x < ∞ := by
  have hlt := eLpNorm_rieszPotential_lt_top hα₀ hαN hg
  have hq0 : (hlsConjNN E α : ℝ≥0∞) ≠ 0 := by
    have hpos : (0 : ℝ) < hlsConjNN E α := (hls_holderConjugate hα₀ hαN).symm.pos
    exact_mod_cast hpos.ne'
  have hpot_meas : AEMeasurable (rieszPotential μ α g) μ :=
    aemeasurable_rieszPotential (α := α) hg.aestronglyMeasurable.eNorm
  have hlin_lt : ∫⁻ x, ‖rieszPotential μ α g x‖ₑ ^ ((hlsConjNN E α : ℝ≥0∞)).toReal ∂μ < ∞ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 ENNReal.coe_ne_top
      hpot_meas.aestronglyMeasurable).mp hlt
  have hae := ae_lt_top' (hpot_meas.pow_const _) hlin_lt.ne
  filter_upwards [hae] with x hx
  have hqpos : 0 < ((hlsConjNN E α : ℝ≥0∞)).toReal := (hls_holderConjugate hα₀ hαN).symm.pos
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hqpos] at hx
  exact hx.false

/-- For `g ∈ L^{2N/(N+α)}(μ)` (`0 < α < N`), the Riesz kernel product
`y ↦ ‖x - y‖ ^ (α - N) * g y` is Bochner integrable for `μ`-almost every `x`. -/
theorem ae_integrable_rieszKernel_mul (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) :
    ∀ᵐ x ∂μ, Integrable (fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * g y) μ := by
  filter_upwards [ae_rieszPotential_lt_top hα₀ hαN hg] with x hx
  have hk : Measurable fun y : E ↦ ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) := by fun_prop
  refine ⟨hk.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  rw [rieszPotential_def] at hx
  exact (lintegral_mono fun y ↦ enorm_rieszKernel_mul_le x y).trans_lt hx

/-- For `g, h ∈ L^{2N/(N+α)}(μ)` (`0 < α < N`), the joint Riesz kernel integrand
`(x, y) ↦ ‖x - y‖ ^ (α - N) * (g x * h y)` is integrable on `(E × E, μ.prod μ)`. -/
theorem integrable_prod_rieszKernel_mul (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh : MemLp h (hlsExp E α) μ) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g p.1 * h p.2))
      (μ.prod μ) := by
  have hk : Measurable fun p : E × E ↦ ‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g p.1 * h p.2)) (μ.prod μ) :=
    hk.aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_fst.mul hh.aestronglyMeasurable.comp_snd)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle_tonelli :
      ∫⁻ p : E × E, ‖‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g p.1 * h p.2)‖ₑ ∂(μ.prod μ) ≤
        ∫⁻ x : E, ‖g x‖ₑ * rieszPotential μ α h x ∂μ := by
    have hprod_meas : AEMeasurable
        (fun p : E × E ↦ ‖g p.1‖ₑ * (‖p.1 - p.2‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖h p.2‖ₑ))
        (μ.prod μ) := by
      have hk_e : Measurable fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ (α - (finrank ℝ E : ℝ)) := by
        fun_prop
      exact hg.aestronglyMeasurable.eNorm.comp_fst.mul
        (hk_e.aemeasurable.mul hh.aestronglyMeasurable.eNorm.comp_snd)
    calc ∫⁻ p : E × E, ‖‖p.1 - p.2‖ ^ (α - (finrank ℝ E : ℝ)) * (g p.1 * h p.2)‖ₑ ∂(μ.prod μ)
        ≤ ∫⁻ p : E × E, ‖g p.1‖ₑ * (‖p.1 - p.2‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖h p.2‖ₑ)
            ∂(μ.prod μ) := by
          refine lintegral_mono fun p ↦ ?_
          rw [mul_left_comm, eNorm_mul]
          exact mul_le_mul_right (enorm_rieszKernel_mul_le p.1 p.2) ‖g p.1‖ₑ
      _ = ∫⁻ x : E, ∫⁻ y : E, ‖g x‖ₑ * (‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) * ‖h y‖ₑ) ∂μ ∂μ :=
          lintegral_prod _ hprod_meas
      _ = ∫⁻ x : E, ‖g x‖ₑ * rieszPotential μ α h x ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [lintegral_const_mul' _ _ eNorm_ne_top, rieszPotential_def]
  exact (hle_tonelli.trans (lintegral_enorm_mul_rieszPotential_le hα₀ hαN hg hh)).trans_lt
    (ENNReal.mul_lt_top hg.eLpNorm_lt_top (eLpNorm_rieszPotential_lt_top hα₀ hαN hh))

/-- For `g, h ∈ L^{2N/(N+α)}(μ)` (`0 < α < N`), `x ↦ g x * rieszBochner μ α h x` is Bochner
integrable. -/
theorem integrable_mul_rieszBochner (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh : MemLp h (hlsExp E α) μ) :
    Integrable (fun x : E ↦ g x * rieszBochner μ α h x) μ := by
  have hprod := integrable_prod_rieszKernel_mul hα₀ hαN hg hh
  have hint := hprod.integral_prod_left
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [rieszBochner_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- Symmetry of `choquardPairing` on `L^{2N/(N+α)}(μ)` (`0 < α < N`), via Fubini's theorem and
`‖x - y‖ = ‖y - x‖`. -/
theorem choquardPairing_symm (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh : MemLp h (hlsExp E α) μ) :
    choquardPairing μ α g h = choquardPairing μ α h g := by
  have hprod := integrable_prod_rieszKernel_mul hα₀ hαN hg hh
  have h1 : choquardPairing μ α g h =
      ∫ x : E, ∫ y : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * (g x * h y) ∂μ ∂μ := by
    rw [choquardPairing_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [rieszBochner_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
  have h2 : choquardPairing μ α h g =
      ∫ y : E, ∫ x : E, ‖x - y‖ ^ (α - (finrank ℝ E : ℝ)) * (g x * h y) ∂μ ∂μ := by
    rw [choquardPairing_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [rieszBochner_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [norm_sub_rev x y]; ring)
  rw [h1, h2]
  exact integral_integral_swap hprod

/-- Left additivity of `choquardPairing` on `L^{2N/(N+α)}(μ)`. -/
theorem choquardPairing_add_left (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg₁ : MemLp g₁ (hlsExp E α) μ) (hg₂ : MemLp g₂ (hlsExp E α) μ)
    (hh : MemLp h (hlsExp E α) μ) :
    choquardPairing μ α (g₁ + g₂) h =
      choquardPairing μ α g₁ h + choquardPairing μ α g₂ h := by
  simp only [choquardPairing_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_rieszBochner hα₀ hαN hg₁ hh)
    (integrable_mul_rieszBochner hα₀ hαN hg₂ hh)

/-- Right additivity of `choquardPairing` on `L^{2N/(N+α)}(μ)`. -/
theorem choquardPairing_add_right (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (hg : MemLp g (hlsExp E α) μ) (hh₁ : MemLp h₁ (hlsExp E α) μ)
    (hh₂ : MemLp h₂ (hlsExp E α) μ) :
    choquardPairing μ α g (h₁ + h₂) =
      choquardPairing μ α g h₁ + choquardPairing μ α g h₂ := by
  rw [choquardPairing_symm hα₀ hαN hg (hh₁.add hh₂),
    choquardPairing_add_left hα₀ hαN hh₁ hh₂ hg,
    choquardPairing_symm hα₀ hαN hh₁ hg, choquardPairing_symm hα₀ hαN hh₂ hg]

/-- **Symmetric Hardy–Littlewood–Sobolev bilinear inequality**: for `0 < α < finrank ℝ E` and an
additive Haar measure `μ` on `E`, there exists a constant `C > 0` depending only on `μ` and `α`
such that for all `g, h ∈ L^{2N/(N+α)}(μ)`,
`|choquardPairing μ α g h| ≤ C * ‖g‖_{2N/(N+α)} * ‖h‖_{2N/(N+α)}`. -/
theorem exists_hls_const (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ g h : E → ℝ,
      MemLp g (hlsExp E α) μ → MemLp h (hlsExp E α) μ →
      |choquardPairing μ α g h| ≤
        C * (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ) μ hα₀
    (one_lt_hlsExpNN hα₀ hαN) (hlsConjNN_inv_eq hα₀ hαN)
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun g h hg hh ↦ ?_⟩
  have hbound_enn :
      ∫⁻ x : E, ‖g x * rieszBochner μ α h x‖ₑ ∂μ ≤
        (C₀ : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ * eLpNorm h (hlsExp E α) μ := by
    calc ∫⁻ x : E, ‖g x * rieszBochner μ α h x‖ₑ ∂μ
        ≤ ∫⁻ x : E, ‖g x‖ₑ * rieszPotential μ α h x ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          rw [eNorm_mul]
          gcongr
          simpa only [rieszBochner_def, smul_eq_mul] using
            enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ α h x
      _ ≤ eLpNorm g (hlsExp E α) μ * eLpNorm (rieszPotential μ α h) (hlsConjNN E α) μ :=
          lintegral_enorm_mul_rieszPotential_le hα₀ hαN hg hh
      _ ≤ eLpNorm g (hlsExp E α) μ * ((C₀ : ℝ≥0∞) * eLpNorm h (hlsExp E α) μ) := by
          have hC' := hC₀ h
          rw [hlsExpNN_coe] at hC'
          gcongr
      _ = (C₀ : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ * eLpNorm h (hlsExp E α) μ := by ring
  have hfin : (C₀ : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ * eLpNorm h (hlsExp E α) μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.eLpNorm_ne_top) hh.eLpNorm_ne_top
  have hreal :
      |choquardPairing μ α g h| ≤
        (C₀ : ℝ) * (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal := by
    calc |choquardPairing μ α g h|
        = ‖∫ x : E, g x * rieszBochner μ α h x ∂μ‖ := by
          rw [choquardPairing_def, Real.norm_eq_abs]
      _ ≤ ∫ x : E, ‖g x * rieszBochner μ α h x‖ ∂μ := norm_integral_le_integral_norm _
      _ = (∫⁻ x : E, ‖g x * rieszBochner μ α h x‖ₑ ∂μ).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
            (integrable_mul_rieszBochner hα₀ hαN hg hh).aestronglyMeasurable.norm]
          congr 1
          exact lintegral_congr fun x ↦ by rw [ofReal_norm]
      _ ≤ ((C₀ : ℝ≥0∞) * eLpNorm g (hlsExp E α) μ * eLpNorm h (hlsExp E α) μ).toReal :=
          ENNReal.toReal_mono hfin hbound_enn
      _ = (C₀ : ℝ) * (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal := by
          simp [ENNReal.toReal_mul]
  have hnonneg : 0 ≤ (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc |choquardPairing μ α g h|
      ≤ (C₀ : ℝ) * (eLpNorm g (hlsExp E α) μ).toReal * (eLpNorm h (hlsExp E α) μ).toReal := hreal
    _ ≤ ((C₀ : ℝ) + 1) * (eLpNorm g (hlsExp E α) μ).toReal *
          (eLpNorm h (hlsExp E α) μ).toReal := by
        nlinarith

end HLSEstimate

end RieszBochnerAndPairing

/-! ### 4. Continuous bilinear Choquard form and smooth quadratic energy on `Lp` -/

section ChoquardBilinCLM

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The symmetric Hardy–Littlewood–Sobolev bilinear form as a continuous bilinear map
`Lp ℝ (hlsExp E α) μ →L[ℝ] Lp ℝ (hlsExp E α) μ →L[ℝ] ℝ`. -/
def choquardBilinCLM {α : ℝ} [Fact (1 ≤ hlsExp E α)] (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    Lp ℝ (hlsExp E α) μ →L[ℝ] Lp ℝ (hlsExp E α) μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun g h : Lp ℝ (hlsExp E α) μ ↦ choquardPairing μ α g h)
      (fun g₁ g₂ h ↦ by
        have hadd := Lp.coeFn_add g₁ g₂
        rw [choquardPairing_congr_ae hadd .rfl]
        exact choquardPairing_add_left hα₀ hαN (Lp.memLp g₁) (Lp.memLp g₂) (Lp.memLp h))
      (fun c g h ↦ by
        have hsmul := Lp.coeFn_smul c g
        rw [choquardPairing_congr_ae hsmul .rfl, choquardPairing_smul_left, smul_eq_mul])
      (fun g h₁ h₂ ↦ by
        have hadd := Lp.coeFn_add h₁ h₂
        rw [choquardPairing_congr_ae .rfl hadd]
        exact choquardPairing_add_right hα₀ hαN (Lp.memLp g) (Lp.memLp h₁) (Lp.memLp h₂))
      (fun c g h ↦ by
        have hsmul := Lp.coeFn_smul c h
        rw [choquardPairing_congr_ae .rfl hsmul, choquardPairing_smul_right, smul_eq_mul]))
    (exists_hls_const μ hα₀ hαN).choose
    (fun g h ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs, Lp.norm_def, Lp.norm_def]
      exact (exists_hls_const μ hα₀ hαN).choose_spec.2 g h (Lp.memLp g) (Lp.memLp h))

/-- Evaluation of `choquardBilinCLM` equals `choquardPairing`. -/
@[simp, grind =]
theorem choquardBilinCLM_apply {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) (g h : Lp ℝ (hlsExp E α) μ) :
    choquardBilinCLM E μ hα₀ hαN g h = choquardPairing μ α g h := by
  rfl

/-- `choquardBilinCLM` is symmetric. -/
theorem choquardBilinCLM_symm {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) (g h : Lp ℝ (hlsExp E α) μ) :
    choquardBilinCLM E μ hα₀ hαN g h = choquardBilinCLM E μ hα₀ hαN h g :=
  choquardPairing_symm hα₀ hαN (Lp.memLp g) (Lp.memLp h)

/-- `choquardBilinCLM` is nonnegative on almost-everywhere nonnegative `Lp` functions. -/
theorem choquardBilinCLM_nonneg {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    {g h : Lp ℝ (hlsExp E α) μ} (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hh : ∀ᵐ y ∂μ, 0 ≤ h y) :
    0 ≤ choquardBilinCLM E μ hα₀ hαN g h :=
  choquardPairing_nonneg hg hh

/-- The quadratic Choquard energy `Q(g) = (1 / 2) * choquardBilinCLM E μ hα₀ hαN g g` on
`Lp ℝ (hlsExp E α) μ`. -/
def choquardQuad {α : ℝ} [Fact (1 ≤ hlsExp E α)] (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (g : Lp ℝ (hlsExp E α) μ) : ℝ :=
  (1 / 2 : ℝ) * choquardBilinCLM E μ hα₀ hαN g g

/-- Unfolded formula for `choquardQuad`. -/
theorem choquardQuad_def {α : ℝ} [Fact (1 ≤ hlsExp E α)] (hα₀ : 0 < α) (hαN : α < finrank ℝ E)
    (g : Lp ℝ (hlsExp E α) μ) :
    choquardQuad E μ hα₀ hαN g = (1 / 2 : ℝ) * choquardBilinCLM E μ hα₀ hαN g g := by
  rfl

/-- The Fréchet derivative of `choquardQuad` at `g` is `choquardBilinCLM E μ hα₀ hαN g`. -/
theorem hasFDerivAt_choquardQuad {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) (g : Lp ℝ (hlsExp E α) μ) :
    HasFDerivAt (choquardQuad E μ hα₀ hαN) (choquardBilinCLM E μ hα₀ hαN g) g := by
  let B := choquardBilinCLM E μ hα₀ hαN
  have hB : HasFDerivAt (fun u ↦ B u u) (B.flip g + B g) g := by
    have h := B.isBoundedBilinearMap.hasFDerivAt (g, g)
    have hc := HasFDerivAt.comp (f := fun u : Lp ℝ (hlsExp E α) μ ↦ (u, u)) g h
      ((hasFDerivAt_id g).prodMk (hasFDerivAt_id g))
    refine hc.congr_fderiv ?_
    ext v
    simp [IsBoundedBilinearMap.deriv, ContinuousLinearMap.flip_apply, add_comm]
  have hQ : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * B u u) ((1 / 2 : ℝ) • (B.flip g + B g)) g :=
    hB.const_mul (1 / 2 : ℝ)
  have hQ' : HasFDerivAt (choquardQuad E μ hα₀ hαN) ((1 / 2 : ℝ) • (B.flip g + B g)) g :=
    hQ.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  refine hQ'.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, B]
  rw [choquardBilinCLM_symm E μ hα₀ hαN v g]
  ring

/-- The quadratic Choquard energy `choquardQuad` is `C^∞` on `Lp ℝ (hlsExp E α) μ`. -/
theorem contDiff_choquardQuad {α : ℝ} [Fact (1 ≤ hlsExp E α)]
    (hα₀ : 0 < α) (hαN : α < finrank ℝ E) :
    ContDiff ℝ ⊤ (choquardQuad E μ hα₀ hαN) := by
  have hB : ContDiff ℝ ⊤ (fun u : Lp ℝ (hlsExp E α) μ ↦
      choquardBilinCLM E μ hα₀ hαN u u) :=
    (choquardBilinCLM E μ hα₀ hαN).isBoundedBilinearMap.contDiff.comp
      (contDiff_id.prodMk contDiff_id)
  exact contDiff_const.mul hB

end ChoquardBilinCLM

/-! ### 5. Domain-authentic nontriviality witnesses -/

section Witnesses

/-- On `(ℝ, volume)` with `α = 1 / 2`, the indicator of `ball 0 1` belongs to `L^{hlsExp ℝ (1/2)}`
and has strictly positive Choquard self-pairing. -/
theorem choquardBilinCLM_indicator_ball_pos :
    let hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
    let hαN : (1 / 2 : ℝ) < finrank ℝ ℝ := by norm_num
    have : Fact (1 ≤ hlsExp ℝ (1 / 2)) := ⟨(one_lt_hlsExp hα₀ hαN).le⟩
    let g : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    have hg : MemLp g (hlsExp ℝ (1 / 2)) volume :=
      memLp_indicator_const (hlsExp ℝ (1 / 2)) measurableSet_ball.nullMeasurableSet (1 : ℝ)
        (Or.inr measure_ball_lt_top.ne)
    0 < choquardBilinCLM ℝ volume hα₀ hαN (hg.toLp g) (hg.toLp g) := by
  intro hα₀ hαN _ g hg
  have hEq : choquardBilinCLM ℝ volume hα₀ hαN (hg.toLp g) (hg.toLp g) =
      choquardPairing volume (1 / 2) g g := by
    rw [choquardBilinCLM_apply]
    exact choquardPairing_congr_ae hg.coeFn_toLp hg.coeFn_toLp
  rw [hEq, choquardPairing_def]
  have hball_meas : (0 : ℝ≥0∞) < volume (ball (0 : ℝ) 1) := measure_ball_pos volume 0 one_pos
  have hball_fin : volume (ball (0 : ℝ) 1) < ∞ := measure_ball_lt_top
  have hlower : ∀ x ∈ ball (0 : ℝ) 1,
      (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (volume (ball (0 : ℝ) 1)).toReal ≤
        rieszBochner volume (1 / 2) g x := by
    intro x hx
    rw [rieszBochner_def]
    have hfun : (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - (finrank ℝ ℝ : ℝ)) * g y) =
        (ball (0 : ℝ) 1).indicator (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - 1)) := by
      ext y
      simp only [g, indicator, finrank_self, Nat.cast_one]
      split_ifs <;> simp
    rw [hfun, integral_indicator measurableSet_ball]
    have hint_ball : IntegrableOn (fun y : ℝ ↦ ‖x - y‖ ^ ((1 / 2 : ℝ) - 1)) (ball 0 1) volume := by
      have hsub : ball (0 : ℝ) 1 ⊆ ball x 2 := fun y hy ↦ by
        rw [mem_ball] at hx hy ⊢
        calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
          _ < 1 + 1 := add_lt_add hy (by rwa [dist_comm])
          _ = 2 := by norm_num
      have hi := TauCeti.integrableOn_norm_sub_rpow_ball (E := ℝ) (mu := volume)
        (s := (1 / 2 : ℝ) - 1) (by simp) x (R := 2)
      exact hi.mono_set hsub
    have hconst : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) - 1)) (ball 0 1) volume :=
      integrableOn_const hball_fin.ne
    calc (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (volume (ball (0 : ℝ) 1)).toReal
        = ∫ _ in ball (0 : ℝ) 1, (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      _ ≤ ∫ y in ball (0 : ℝ) 1, ‖x - y‖ ^ ((1 / 2 : ℝ) - 1) := by
          refine setIntegral_mono_ae_restrict hconst hint_ball ?_
          have hnull : volume ({x} : Set ℝ) = 0 := measure_singleton x
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull),
            ae_restrict_mem measurableSet_ball] with y hy_ne hy_ball
          have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hy_ne (h ▸ rfl)))
          have hle2 : ‖x - y‖ ≤ 2 := by
            rw [← dist_eq_norm]
            rw [mem_ball] at hx hy_ball
            calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
              _ ≤ 1 + 1 := add_le_add hx.le (by rw [dist_comm]; exact hy_ball.le)
              _ = 2 := by norm_num
          exact Real.rpow_le_rpow_of_nonpos hpos hle2 (by norm_num)
  set c : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (volume (ball (0 : ℝ) 1)).toReal
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (ENNReal.toReal_pos hball_meas.ne' hball_fin.ne)
  have hconst_int : Integrable ((ball (0 : ℝ) 1).indicator (fun _ : ℝ ↦ c)) volume :=
    (integrableOn_const hball_fin.ne).integrable_indicator measurableSet_ball
  have hint_prod := integrable_mul_rieszBochner hα₀ hαN hg hg
  have hpos_int : 0 < ∫ x : ℝ, (ball (0 : ℝ) 1).indicator (fun _ : ℝ ↦ c) x := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real_def]
    exact mul_pos (ENNReal.toReal_pos hball_meas.ne' hball_fin.ne) hc_pos
  refine hpos_int.trans_le (integral_mono hconst_int hint_prod fun x ↦ ?_)
  by_cases hx : x ∈ ball (0 : ℝ) 1
  · simp only [g, indicator_of_mem hx, one_mul]
    exact hlower x hx
  · simp [g, indicator_of_notMem hx]

/-- Non-vacuity witness: on `(ℝ, volume)` with `α = 1 / 2`, the bilinear form `choquardBilinCLM`
is nonzero (strictly positive on a unit-ball indicator). -/
theorem choquardBilinCLM_nontrivial :
    let hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
    let hαN : (1 / 2 : ℝ) < finrank ℝ ℝ := by norm_num
    have : Fact (1 ≤ hlsExp ℝ (1 / 2)) := ⟨(one_lt_hlsExp hα₀ hαN).le⟩
    ∃ g : Lp ℝ (hlsExp ℝ (1 / 2)) volume,
      0 < choquardBilinCLM ℝ volume hα₀ hαN g g := by
  intro hα₀ hαN _
  let g : ℝ → ℝ := (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hg : MemLp g (hlsExp ℝ (1 / 2)) volume :=
    memLp_indicator_const (hlsExp ℝ (1 / 2)) measurableSet_ball.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  exact ⟨hg.toLp g, choquardBilinCLM_indicator_ball_pos⟩

end Witnesses

/-! ### 5. Primitives from zero and two-exponent Nemytskii `L^r` estimates -/

section PrimitiveFromZero

/-- The primitive `F(t) = ∫ s in (0 : ℝ)..t, f s` vanishing at `0`. -/
def primitiveFromZero (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s

/-- Unfolded formula for `primitiveFromZero`. -/
theorem primitiveFromZero_def (f : ℝ → ℝ) (t : ℝ) :
    primitiveFromZero f t = ∫ s in (0 : ℝ)..t, f s := by
  rfl

@[simp, grind =]
theorem primitiveFromZero_zero (f : ℝ → ℝ) : primitiveFromZero f 0 = 0 := by
  simp [primitiveFromZero_def]

/-- Fundamental theorem of calculus for `primitiveFromZero`: if `f` is continuous, then
`primitiveFromZero f` has derivative `f t` at every `t : ℝ`. -/
theorem hasDerivAt_primitiveFromZero {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitiveFromZero f) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)

/-- If `f` is continuous, then `primitiveFromZero f` is continuous. -/
theorem continuous_primitiveFromZero {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (primitiveFromZero f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitiveFromZero hf t).continuousAt

/-- If `f` is odd (`∀ t, f (-t) = -f t`), then `primitiveFromZero f` is even. -/
theorem primitiveFromZero_neg_of_odd {f : ℝ → ℝ} (hodd : ∀ t : ℝ, f (-t) = -f t) (t : ℝ) :
    primitiveFromZero f (-t) = primitiveFromZero f t := by
  rw [primitiveFromZero_def, primitiveFromZero_def]
  have h1 : (∫ s in (0 : ℝ)..t, f (-s)) = ∫ s in (-t)..(0 : ℝ), f s := by
    simpa only [neg_zero] using
      intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := t)
  calc ∫ s in (0 : ℝ)..(-t), f s
      = -(∫ s in (-t)..(0 : ℝ), f s) := intervalIntegral.integral_symm (-t) 0
    _ = -(∫ s in (0 : ℝ)..t, f (-s)) := by rw [← h1]
    _ = -(∫ s in (0 : ℝ)..t, -f s) := by simp_rw [hodd]
    _ = ∫ s in (0 : ℝ)..t, f s := by rw [intervalIntegral.integral_neg, neg_neg]

/-- Fundamental theorem representation of increments along a segment:
`F(u + h) - F(u) = (∫ θ in (0 : ℝ)..1, f (u + θ * h)) * h`. -/
theorem primitiveFromZero_sub_eq_integral {f : ℝ → ℝ} (hf : Continuous f) (u h : ℝ) :
    primitiveFromZero f (u + h) - primitiveFromZero f u =
      (∫ θ in (0 : ℝ)..1, f (u + θ * h)) * h := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ primitiveFromZero f (u + τ * h)) (f (u + θ * h) * h) θ := by
    intro θ _
    have hlin : HasDerivAt (fun τ : ℝ ↦ u + τ * h) h θ := by
      simpa using ((hasDerivAt_id θ).mul_const h).const_add u
    exact (hasDerivAt_primitiveFromZero hf (u + θ * h)).comp θ hlin
  have hint : IntervalIntegrable (fun θ : ℝ ↦ f (u + θ * h) * h) volume 0 1 :=
    ((hf.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_mul_const]

/-- Pointwise growth bound for `primitiveFromZero f`: if `f` is continuous and
`|f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1))` with `1 < a` and `1 < b`, then
`|primitiveFromZero f t| ≤ C * (|t| ^ a + |t| ^ b)`. -/
theorem abs_primitiveFromZero_le {f : ℝ → ℝ} (hf : Continuous f) {C a b : ℝ}
    (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1))) (t : ℝ) :
    |primitiveFromZero f t| ≤ C * (|t| ^ a + |t| ^ b) := by
  have hrep := primitiveFromZero_sub_eq_integral hf 0 t
  simp only [zero_add, primitiveFromZero_zero, sub_zero] at hrep
  rw [hrep, abs_mul]
  have hint_le : |∫ θ in (0 : ℝ)..1, f (θ * t)| ≤ C * (|t| ^ (a - 1) + |t| ^ (b - 1)) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun θ : ℝ ↦ f (θ * t)) (C := C * (|t| ^ (a - 1) + |t| ^ (b - 1))) (fun θ hθ ↦ by
        rw [uIoc_of_le zero_le_one] at hθ
        rw [Real.norm_eq_abs]
        have hθt : |θ * t| ≤ |t| := by
          rw [abs_mul, abs_of_nonneg hθ.1.le]
          exact mul_le_of_le_one_left (abs_nonneg t) hθ.2
        refine (hbound (θ * t)).trans ?_
        gcongr)
    simpa [Real.norm_eq_abs] using hnorm
  have hmul_pow : ∀ {q : ℝ}, 1 < q → |t| ^ (q - 1) * |t| = |t| ^ q := fun {q} hq ↦ by
    rcases (abs_nonneg t).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  calc |∫ θ in (0 : ℝ)..1, f (θ * t)| * |t|
      ≤ C * (|t| ^ (a - 1) + |t| ^ (b - 1)) * |t| :=
        mul_le_mul_of_nonneg_right hint_le (abs_nonneg t)
    _ = C * (|t| ^ (a - 1) * |t| + |t| ^ (b - 1) * |t|) := by ring
    _ = C * (|t| ^ a + |t| ^ b) := by rw [hmul_pow ha, hmul_pow hb]

end PrimitiveFromZero

section NemytskiiLpBounds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Exact scaling `eLpNorm (|u| ^ q) r μ = (eLpNorm u (r * q) μ) ^ q` for `0 < r < ∞`, `0 < q`. -/
theorem eLpNorm_abs_rpow_eq {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr_top : r ≠ ∞) {q : ℝ} (hq : 0 < q)
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun x ↦ |u x| ^ q) r μ = (eLpNorm u (ENNReal.ofReal (r.toReal * q)) μ) ^ q := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr_top
  have h1 := eLpNorm_norm_rpow (μ := μ) (p := r) u hu hq
  simp only [Real.norm_eq_abs] at h1
  rw [h1]
  congr 1
  rw [ENNReal.ofReal_mul hrpos.le, ENNReal.ofReal_toReal hr_top]

/-- Hölder product estimate `eLpNorm ((|u| ^ (q - 1)) * v) r μ ≤ ‖u‖_{rq}^{q-1} * ‖v‖_{rq}`. -/
theorem eLpNorm_abs_rpow_sub_one_mul_le {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr_top : r ≠ ∞)
    {q : ℝ} (hq : 1 < q) {u v : α → ℝ}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x ↦ |u x| ^ (q - 1) * v x) r μ ≤
      eLpNorm u (ENNReal.ofReal (r.toReal * q)) μ ^ (q - 1) *
        eLpNorm v (ENNReal.ofReal (r.toReal * q)) μ := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr_top
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hqpos : 0 < q := by linarith
  set p₁ : ℝ≥0∞ := ENNReal.ofReal (r.toReal * q / (q - 1))
  set p₂ : ℝ≥0∞ := ENNReal.ofReal (r.toReal * q)
  have htriple : ENNReal.HolderTriple p₁ p₂ r := by
    refine ⟨?_⟩
    have hp₁_pos : 0 < r.toReal * q / (q - 1) := by positivity
    have hp₂_pos : 0 < r.toReal * q := by positivity
    rw [← ENNReal.ofReal_inv_of_pos hp₁_pos, ← ENNReal.ofReal_inv_of_pos hp₂_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp₁_pos.le) (inv_nonneg.mpr hp₂_pos.le)]
    conv_rhs => rw [← ENNReal.ofReal_toReal hr_top, ← ENNReal.ofReal_inv_of_pos hrpos]
    congr 1
    field_simp [hrpos.ne', hqpos.ne', hq1.ne']
    ring
  have hmeas_u : AEStronglyMeasurable (fun x ↦ |u x| ^ (q - 1)) μ :=
    (hu.norm.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
  have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := p₁) (q := p₂) (r := r)
    (· * ·) (1 : ℝ≥0) (by fun_prop) hmeas_u hv (.of_forall fun x ↦ by
      simp [norm_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  have hp₁_ne0 : p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hpow : eLpNorm (fun x ↦ |u x| ^ (q - 1)) p₁ μ = eLpNorm u p₂ μ ^ (q - 1) := by
    rw [eLpNorm_abs_rpow_eq hp₁_ne0 ENNReal.ofReal_ne_top hq1 hu]
    congr 1
    dsimp [p₁, p₂]
    rw [ENNReal.toReal_ofReal (by positivity)]
    congr 1
    field_simp [hq1.ne']
  simpa only [ENNReal.coe_one, one_mul, hpow] using hhold

/-- **Nemytskii `L^r` norm bound for `primitiveFromZero f ∘ u`**: under
`|f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1))` (`1 < a`, `1 < b`, `1 ≤ r < ∞`),
`eLpNorm (F ∘ u) r μ ≤ C * (‖u‖_{r a}^a + ‖u‖_{r b}^b)`. -/
theorem eLpNorm_primitiveFromZero_comp_le {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun x ↦ primitiveFromZero f (u x)) r μ ≤
      ENNReal.ofReal C *
        (eLpNorm u (ENNReal.ofReal (r.toReal * a)) μ ^ a +
          eLpNorm u (ENNReal.ofReal (r.toReal * b)) μ ^ b) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ primitiveFromZero f (u x)) μ :=
    (continuous_primitiveFromZero hf).comp_aestronglyMeasurable hu
  have hdom : ∀ x, ‖primitiveFromZero f (u x)‖ ≤ C * (|u x| ^ a + |u x| ^ b) := fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_primitiveFromZero_le hf hC ha hb hbound (u x)
  calc eLpNorm (fun x ↦ primitiveFromZero f (u x)) r μ
      ≤ eLpNorm (fun x ↦ C * (|u x| ^ a + |u x| ^ b)) r μ :=
        eLpNorm_mono_real hcomp_meas hdom
    _ = ENNReal.ofReal C * eLpNorm (fun x ↦ |u x| ^ a + |u x| ^ b) r μ := by
        rw [show (fun x ↦ C * (|u x| ^ a + |u x| ^ b)) = C • (fun x ↦ |u x| ^ a + |u x| ^ b)
          from rfl, eLpNorm_const_smul, Real.eNorm_of_nonneg hC]
    _ ≤ ENNReal.ofReal C *
          (eLpNorm (fun x ↦ |u x| ^ a) r μ + eLpNorm (fun x ↦ |u x| ^ b) r μ) := by
        gcongr; exact eLpNorm_add_le hr1
    _ = ENNReal.ofReal C *
          (eLpNorm u (ENNReal.ofReal (r.toReal * a)) μ ^ a +
            eLpNorm u (ENNReal.ofReal (r.toReal * b)) μ ^ b) := by
        rw [eLpNorm_abs_rpow_eq hr₀ hr_top (by linarith) hu,
          eLpNorm_abs_rpow_eq hr₀ hr_top (by linarith) hu]

/-- **`L^r` membership for `primitiveFromZero f ∘ u`**: if `u ∈ L^{ra}(μ) ∩ L^{rb}(μ)`, then
`primitiveFromZero f ∘ u ∈ L^r(μ)`. -/
theorem memLp_primitiveFromZero_comp {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u : α → ℝ}
    (huA : MemLp u (ENNReal.ofReal (r.toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal (r.toReal * b)) μ) :
    MemLp (fun x ↦ primitiveFromZero f (u x)) r μ := by
  refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr1).ne').mpr ?_
  refine (eLpNorm_primitiveFromZero_comp_le hf hr1 hr_top hC ha hb hbound
    huA.aestronglyMeasurable).trans_lt ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) huA.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) huB.eLpNorm_ne_top

/-- **Nemytskii `L^r` norm bound for `(f ∘ u) * v`**: under `|f s| ≤ C * (|s|^{a-1} + |s|^{b-1})`,
`eLpNorm ((f ∘ u) * v) r μ ≤ C * (‖u‖_{ra}^{a-1} ‖v‖_{ra} + ‖u‖_{rb}^{b-1} ‖v‖_{rb})`. -/
theorem eLpNorm_mul_comp_le {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u v : α → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x ↦ f (u x) * v x) r μ ≤
      ENNReal.ofReal C *
        (eLpNorm u (ENNReal.ofReal (r.toReal * a)) μ ^ (a - 1) *
            eLpNorm v (ENNReal.ofReal (r.toReal * a)) μ +
          eLpNorm u (ENNReal.ofReal (r.toReal * b)) μ ^ (b - 1) *
            eLpNorm v (ENNReal.ofReal (r.toReal * b)) μ) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hmeas_prod : AEStronglyMeasurable (fun x ↦ f (u x) * v x) μ :=
    (hf.comp_aestronglyMeasurable hu).mul hv
  have hdom : ∀ x, ‖f (u x) * v x‖ ≤ C * (|u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|) :=
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |f (u x)| * |v x|
          ≤ C * (|u x| ^ (a - 1) + |u x| ^ (b - 1)) * |v x| :=
            mul_le_mul_of_nonneg_right (hbound (u x)) (abs_nonneg _)
        _ = C * (|u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|) := by ring
  have hnorm_v : ∀ p, eLpNorm (fun x ↦ |v x|) p μ = eLpNorm v p μ := fun p ↦
    eLpNorm_congr_eNorm_ae hv.norm hv (.of_forall fun _ ↦ by simp)
  have hv_abs : AEStronglyMeasurable (fun x ↦ |v x|) μ := by
    simpa only [Real.norm_eq_abs] using hv.norm
  calc eLpNorm (fun x ↦ f (u x) * v x) r μ
      ≤ eLpNorm (fun x ↦ C * (|u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|)) r μ :=
        eLpNorm_mono_real hmeas_prod hdom
    _ = ENNReal.ofReal C *
          eLpNorm (fun x ↦ |u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|) r μ := by
        rw [show (fun x ↦ C * (|u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|)) =
          C • (fun x ↦ |u x| ^ (a - 1) * |v x| + |u x| ^ (b - 1) * |v x|) from rfl,
          eLpNorm_const_smul, Real.eNorm_of_nonneg hC]
    _ ≤ ENNReal.ofReal C *
          (eLpNorm (fun x ↦ |u x| ^ (a - 1) * |v x|) r μ +
            eLpNorm (fun x ↦ |u x| ^ (b - 1) * |v x|) r μ) := by
        gcongr; exact eLpNorm_add_le hr1
    _ ≤ ENNReal.ofReal C *
          (eLpNorm u (ENNReal.ofReal (r.toReal * a)) μ ^ (a - 1) *
              eLpNorm v (ENNReal.ofReal (r.toReal * a)) μ +
            eLpNorm u (ENNReal.ofReal (r.toReal * b)) μ ^ (b - 1) *
              eLpNorm v (ENNReal.ofReal (r.toReal * b)) μ) := by
        gcongr
        · simpa only [hnorm_v] using eLpNorm_abs_rpow_sub_one_mul_le hr₀ hr_top ha hu hv_abs
        · simpa only [hnorm_v] using eLpNorm_abs_rpow_sub_one_mul_le hr₀ hr_top hb hu hv_abs

/-- **`L^r` membership for `(f ∘ u) * v`**: if `u, v ∈ L^{ra}(μ) ∩ L^{rb}(μ)`, then
`(f ∘ u) * v ∈ L^r(μ)`. -/
theorem memLp_mul_comp {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 1 < a) (hb : 1 < b)
    (hbound : ∀ s : ℝ, |f s| ≤ C * (|s| ^ (a - 1) + |s| ^ (b - 1)))
    {u v : α → ℝ}
    (huA : MemLp u (ENNReal.ofReal (r.toReal * a)) μ)
    (huB : MemLp u (ENNReal.ofReal (r.toReal * b)) μ)
    (hvA : MemLp v (ENNReal.ofReal (r.toReal * a)) μ)
    (hvB : MemLp v (ENNReal.ofReal (r.toReal * b)) μ) :
    MemLp (fun x ↦ f (u x) * v x) r μ := by
  refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr1).ne').mpr ?_
  refine (eLpNorm_mul_comp_le hf hr1 hr_top hC ha hb hbound
    huA.aestronglyMeasurable hvA.aestronglyMeasurable).trans_lt ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) huA.eLpNorm_ne_top)
      hvA.eLpNorm_lt_top
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) huB.eLpNorm_ne_top)
      hvB.eLpNorm_lt_top

end NemytskiiLpBounds

end TauCeti
