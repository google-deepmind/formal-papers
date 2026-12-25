module

public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Variable Exponent Lebesgue Spaces $L^{p(\cdot)}(\mu)$ and Weighted Luxemburg Norms

For an arbitrary measure space `(α, μ)`, a measurable variable exponent `p : α → ℝ` with
`1 ≤ p x` `μ`-almost everywhere, and a seminormed group `F`, this module develops the modular
`varExpModular`, the Luxemburg seminorm `eVarExpNorm` / `varExpNorm`, weighted representations via
`μ.withDensity`, the norm–modular sandwich inequality for essential bounds `1 ≤ p⁻ ≤ p(x) ≤ p⁺`,
constant-exponent recovery `eVarExpNorm (fun _ ↦ q) = eLpNorm · q`, the intersection embedding
`L^{p⁻} ∩ L^{p⁺} ⊆ L^{p(·)}`, and Riesz–Fischer completeness of the Banach space `VarExpLp F p μ`.

## Main declarations

* `MeasureTheory.varExpModular`, `MeasureTheory.eVarExpNorm`, `MeasureTheory.varExpNorm`,
  `MeasureTheory.MemVarExpLp`, `MeasureTheory.varExpSubmodule`, `MeasureTheory.VarExpLp`,
  `MeasureTheory.IsBoundedVarExponent`.
* `MeasureTheory.varExpModular_withDensity`, `MeasureTheory.eVarExpNorm_le_coe_iff`,
  `MeasureTheory.eVarExpNorm_le_one_iff`, `MeasureTheory.lintegral_div_eVarExpNorm_le_one`,
  `MeasureTheory.eVarExpNorm_eq_zero_iff_ae_eq_zero`, `MeasureTheory.eVarExpNorm_add_le`,
  `MeasureTheory.eVarExpNorm_const_smul_of_pos`.
* `MeasureTheory.min_rpow_varExpModular_le_eVarExpNorm`,
  `MeasureTheory.eVarExpNorm_le_max_rpow_varExpModular`,
  `MeasureTheory.min_rpow_varExpModular_le_varExpNorm`,
  `MeasureTheory.varExpNorm_le_max_rpow_varExpModular`,
  `MeasureTheory.eVarExpNorm_lt_top_iff_varExpModular_lt_top`,
  `MeasureTheory.memVarExpLp_iff_varExpModular_lt_top`,
  `MeasureTheory.eVarExpNorm_const`, `MeasureTheory.memVarExpLp_const_iff`,
  `MeasureTheory.varExpModular_le_add_of_between`, `MeasureTheory.memVarExpLp_of_memLp_of_between`.
* `MeasureTheory.VarExpLp.instNormedAddCommGroup`, `MeasureTheory.VarExpLp.instNormedSpace`,
  `MeasureTheory.VarExpLp.instCompleteSpace`,
  `MeasureTheory.nontrivial_varExpLp_real`, `MeasureTheory.not_memVarExpLp_const_one_real`.

## References

* L. Diening, P. Harjulehto, P. Hästö, M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, Chapter 2–3
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section ModularAndNorm

variable {α 𝕜 F F₁ F₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]

/-- The variable exponent modular `ρ_{p(·)}(f; μ) = ∫⁻ x, ‖f x‖ₑ ^ p x ∂μ`. -/
@[expose] def varExpModular (p : α → ℝ) (f : α → F) (μ : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ p x ∂μ

/-- Definitional unfolding of `MeasureTheory.varExpModular`. -/
theorem varExpModular_def (p : α → ℝ) (f : α → F) (μ : Measure α) :
    varExpModular p f μ = ∫⁻ x, ‖f x‖ₑ ^ p x ∂μ := (rfl)

/-- The modular of the zero function vanishes when `0 < p x` `μ`-a.e. -/
theorem varExpModular_zero_of_pos {p : α → ℝ} {μ : Measure α} (hp : ∀ᵐ x ∂μ, 0 < p x) :
    varExpModular p (0 : α → F) μ = 0 := by
  have hz : (fun x ↦ ‖(0 : α → F) x‖ₑ ^ p x) =ᵐ[μ] fun _ ↦ 0 :=
    hp.mono fun x hx ↦ by simp [ENNReal.zero_rpow_of_pos hx]
  rw [varExpModular_def, lintegral_congr_ae hz, lintegral_zero]

/-- The modular of the zero function vanishes when `1 ≤ p x` `μ`-a.e. -/
@[simp, grind =]
theorem varExpModular_zero_of_one_le {p : α → ℝ} {μ : Measure α} (hp : ∀ᵐ x ∂μ, 1 ≤ p x) :
    varExpModular p (0 : α → F) μ = 0 :=
  varExpModular_zero_of_pos (hp.mono fun _ hx ↦ zero_lt_one.trans_le hx)

/-- The modular vanishes identically on the zero measure. -/
@[simp] theorem varExpModular_zero_measure (p : α → ℝ) (f : α → F) :
    varExpModular p f (0 : Measure α) = 0 := by simp [varExpModular_def]

/-- Negation invariance of `MeasureTheory.varExpModular`. -/
@[simp] theorem varExpModular_neg (p : α → ℝ) (f : α → F) (μ : Measure α) :
    varExpModular p (-f) μ = varExpModular p f μ := by simp [varExpModular_def]

/-- Almost-everywhere `enorm` congruence invariance of `MeasureTheory.varExpModular`. -/
theorem varExpModular_congr_enorm_ae {p : α → ℝ} {f : α → F₁} {g : α → F₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) :
    varExpModular p f μ = varExpModular p g μ :=
  lintegral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere congruence invariance of `MeasureTheory.varExpModular`. -/
theorem varExpModular_congr_ae {p : α → ℝ} {f g : α → F} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    varExpModular p f μ = varExpModular p g μ :=
  varExpModular_congr_enorm_ae (hfg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere monotonicity of `MeasureTheory.varExpModular` when `0 ≤ p x` `μ`-a.e. -/
theorem varExpModular_mono_ae {p : α → ℝ} {f : α → F₁} {g : α → F₂} {μ : Measure α}
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    varExpModular p f μ ≤ varExpModular p g μ :=
  lintegral_mono_ae ((hp.and hfg).mono fun _ ⟨hpx, hle⟩ ↦ ENNReal.rpow_le_rpow hle hpx)

/-- Weighted variable exponent modular expressed via `μ.withDensity`. -/
theorem varExpModular_withDensity {p : α → ℝ} {f : α → F} {μ : Measure α} {w : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hp : AEMeasurable p μ) (hf : AEStronglyMeasurable f μ) :
    varExpModular p f (μ.withDensity w) = ∫⁻ x, w x * ‖f x‖ₑ ^ p x ∂μ := by
  rw [varExpModular_def, lintegral_withDensity_eq_lintegral_mul₀ hw (hf.eNorm.pow hp)]
  rfl

/-- Bridge from `varExpModular` with `μ.withDensity (ENNReal.ofReal ∘ ω)` to the real Bochner
weighted modular `∫ x, ‖f x‖ ^ p x * ω x ∂μ`. -/
theorem varExpModular_withDensity_eq_ofReal_integral {p : α → ℝ} {f : α → F} {μ : Measure α}
    {ω : α → ℝ} (hω_meas : AEMeasurable ω μ) (hω_nn : ∀ᵐ x ∂μ, 0 ≤ ω x)
    (hp_meas : AEMeasurable p μ) (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hf : AEStronglyMeasurable f μ)
    (hmod : varExpModular p f (μ.withDensity fun x ↦ ENNReal.ofReal (ω x)) ≠ ∞) :
    varExpModular p f (μ.withDensity fun x ↦ ENNReal.ofReal (ω x)) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ p x * ω x ∂μ) := by
  have hden : AEMeasurable (fun x ↦ ENNReal.ofReal (ω x)) μ := hω_meas.ennreal_ofReal
  have heq : (fun x ↦ ENNReal.ofReal (ω x) * ‖f x‖ₑ ^ p x) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (‖f x‖ ^ p x * ω x) := by
    filter_upwards [hω_nn, hp_nn] with x hωx hpx
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpx,
      ← ENNReal.ofReal_mul hωx, mul_comm]
  have hint_eq : varExpModular p f (μ.withDensity fun x ↦ ENNReal.ofReal (ω x)) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p x * ω x) ∂μ := by
    rw [varExpModular_withDensity hden hp_meas hf]
    exact lintegral_congr_ae heq
  have hint_fin : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p x * ω x) ∂μ ≠ ∞ := hint_eq ▸ hmod
  have hmeas_real : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ p x * ω x) μ :=
    (hf.norm.aemeasurable.pow hp_meas).aestronglyMeasurable.mul hω_meas.aestronglyMeasurable
  have hnn_real : 0 ≤ᵐ[μ] fun x ↦ ‖f x‖ ^ p x * ω x :=
    hω_nn.mono fun x hωx ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hωx
  have hint : Integrable (fun x ↦ ‖f x‖ ^ p x * ω x) μ :=
    ⟨hmeas_real, (hasFiniteIntegral_iff_ofReal hnn_real).2 hint_fin.lt_top⟩
  rw [hint_eq, ofReal_integral_eq_lintegral_ofReal hint hnn_real]

/-- The extended Luxemburg seminorm `‖f‖_{L^{p(·)}(μ)} = inf { c > 0 : ρ_{p(·)}(f / c; μ) ≤ 1 }`. -/
@[expose] def eVarExpNorm (p : α → ℝ) (f : α → F) (μ : Measure α) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1), (c : ℝ≥0∞)

/-- The real-valued Luxemburg seminorm `(eVarExpNorm p f μ).toReal`. -/
@[expose] def varExpNorm (p : α → ℝ) (f : α → F) (μ : Measure α) : ℝ :=
  (eVarExpNorm p f μ).toReal

/-- Membership in the variable exponent Lebesgue space `L^{p(·)}(μ)`. -/
@[expose] def MemVarExpLp (p : α → ℝ) (f : α → F) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧ eVarExpNorm p f μ < ∞

/-- Definitional unfolding of `MeasureTheory.eVarExpNorm`. -/
theorem eVarExpNorm_def (p : α → ℝ) (f : α → F) (μ : Measure α) :
    eVarExpNorm p f μ = ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1), ↑c := (rfl)

/-- Definitional unfolding of `MeasureTheory.varExpNorm`. -/
theorem varExpNorm_def (p : α → ℝ) (f : α → F) (μ : Measure α) :
    varExpNorm p f μ = (eVarExpNorm p f μ).toReal := (rfl)

/-- Equivalence characterization of `MeasureTheory.MemVarExpLp`. -/
@[simp, grind =]
theorem memVarExpLp_iff {p : α → ℝ} {f : α → F} {μ : Measure α} :
    MemVarExpLp p f μ ↔ AEStronglyMeasurable f μ ∧ eVarExpNorm p f μ < ∞ := Iff.rfl

/-- Every function in `MemVarExpLp` is `μ`-almost everywhere strongly measurable. -/
theorem MemVarExpLp.aestronglyMeasurable {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hf : MemVarExpLp p f μ) : AEStronglyMeasurable f μ := hf.1

/-- Every function in `MemVarExpLp` has finite extended Luxemburg seminorm. -/
theorem MemVarExpLp.eVarExpNorm_lt_top {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hf : MemVarExpLp p f μ) : eVarExpNorm p f μ < ∞ := hf.2

/-- Membership in `MemVarExpLp` is invariant under almost-everywhere equality. -/
theorem MemVarExpLp.congr_ae {p : α → ℝ} {f g : α → F} {μ : Measure α}
    (hf : MemVarExpLp p f μ) (hfg : f =ᵐ[μ] g) : MemVarExpLp p g μ := by
  refine ⟨hf.1.congr hfg, ?_⟩
  have hint : ∀ c : ℝ≥0, ∫⁻ x, (‖g x‖ₑ / c) ^ p x ∂μ = ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ := fun c ↦
    lintegral_congr_ae (hfg.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  simpa only [eVarExpNorm_def, hint] using hf.2

/-- The extended Luxemburg seminorm of `0` vanishes whenever `0 < p x` `μ`-a.e. -/
theorem eVarExpNorm_zero_of_pos {p : α → ℝ} {μ : Measure α} (hp : ∀ᵐ x ∂μ, 0 < p x) :
    eVarExpNorm p (0 : α → F) μ = 0 := by
  refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
  rw [zero_add, eVarExpNorm_def]
  refine iInf₂_le_of_le c hc (iInf_le _ ?_)
  have hz : (fun x ↦ (‖(0 : α → F) x‖ₑ / c) ^ p x) =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [hp] with x hx
    simp [ENNReal.zero_div, ENNReal.zero_rpow_of_pos hx]
  rw [lintegral_congr_ae hz, lintegral_zero]
  exact zero_le_one

/-- The extended Luxemburg seminorm of `0` vanishes whenever `1 ≤ p x` `μ`-a.e. -/
@[simp, grind =]
theorem eVarExpNorm_zero_of_one_le {p : α → ℝ} {μ : Measure α} (hp : ∀ᵐ x ∂μ, 1 ≤ p x) :
    eVarExpNorm p (0 : α → F) μ = 0 :=
  eVarExpNorm_zero_of_pos (hp.mono fun _ hx ↦ zero_lt_one.trans_le hx)

/-- The extended Luxemburg seminorm vanishes identically on the zero measure. -/
@[simp] theorem eVarExpNorm_zero_measure (p : α → ℝ) (f : α → F) :
    eVarExpNorm p f (0 : Measure α) = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, eVarExpNorm_def]
    exact iInf₂_le_of_le c hc (iInf_le _ (by simp))

/-- Negation invariance of `MeasureTheory.eVarExpNorm`. -/
@[simp, grind =] theorem eVarExpNorm_neg (p : α → ℝ) (f : α → F) (μ : Measure α) :
    eVarExpNorm p (-f) μ = eVarExpNorm p f μ := by simp [eVarExpNorm_def]

/-- Almost-everywhere `enorm` congruence invariance of `MeasureTheory.eVarExpNorm`. -/
theorem eVarExpNorm_congr_enorm_ae {p : α → ℝ} {f : α → F₁} {g : α → F₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) :
    eVarExpNorm p f μ = eVarExpNorm p g μ := by
  have hint : ∀ c : ℝ≥0, ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ = ∫⁻ x, (‖g x‖ₑ / c) ^ p x ∂μ := fun c ↦
    lintegral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])
  simp_rw [eVarExpNorm_def, hint]

/-- Almost-everywhere congruence invariance of `MeasureTheory.eVarExpNorm`. -/
theorem eVarExpNorm_congr_ae {p : α → ℝ} {f g : α → F} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    eVarExpNorm p f μ = eVarExpNorm p g μ :=
  eVarExpNorm_congr_enorm_ae (hfg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere monotonicity of `MeasureTheory.eVarExpNorm` when `0 ≤ p x` `μ`-a.e. -/
theorem eVarExpNorm_mono_ae {p : α → ℝ} {f : α → F₁} {g : α → F₂} {μ : Measure α}
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eVarExpNorm p f μ ≤ eVarExpNorm p g μ := by
  refine le_iInf₂ fun c hc ↦ le_iInf fun hg ↦ iInf₂_le_of_le c hc <| iInf_le _ ?_
  exact (lintegral_mono_ae ((hp.and hfg).mono fun _ ⟨hpx, hle⟩ ↦
    ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hle _) hpx)).trans hg

/-- Scalar homogeneity of `MeasureTheory.eVarExpNorm` when `0 < p x` `μ`-a.e. -/
theorem eVarExpNorm_const_smul_of_pos [NormedField 𝕜] [NormedSpace 𝕜 F] {p : α → ℝ}
    {μ : Measure α} (hp : ∀ᵐ x ∂μ, 0 < p x) (k : 𝕜) (f : α → F) :
    eVarExpNorm p (k • f) μ = ‖k‖ₑ * eVarExpNorm p f μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [eVarExpNorm_zero_of_pos hp]
  · have hscale : ∀ (k' : 𝕜) (_ : k' ≠ 0) (g : α → F),
        eVarExpNorm p (k' • g) μ ≤ ‖k'‖ₑ * eVarExpNorm p g μ := fun k' hk' g ↦ by
      have hk'0 : 0 < ‖k'‖₊ := nnNorm_pos.2 hk'
      have hke0 : ‖k'‖ₑ ≠ 0 := eNorm_ne_zero.2 hk'
      rw [← ENNReal.inv_mul_le_iff hke0 eNorm_ne_top, eVarExpNorm_def, eVarExpNorm_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
      have hint' : ∫⁻ x, (‖(k' • g) x‖ₑ / (‖k'‖₊ * c : ℝ≥0)) ^ p x ∂μ ≤ 1 := by
        refine (lintegral_congr fun x ↦ ?_).trans_le hint
        rw [Pi.smul_apply, eNorm_smul, ENNReal.coe_mul, ← eNorm_eq_nnNorm,
          ENNReal.mul_div_mul_left _ _ hke0 eNorm_ne_top]
      exact (mul_le_mul_of_nonneg_left
        (iInf₂_le_of_le (‖k'‖₊ * c) (mul_pos hk'0 hc) (iInf_le _ hint')) zero_le).trans_eq (by
          rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← mul_assoc,
            ENNReal.inv_mul_cancel hke0 eNorm_ne_top, one_mul])
    refine le_antisymm (hscale k hk f) ?_
    exact (inv_smul_smul₀ hk f ▸ mul_le_mul_of_nonneg_left
      (hscale k⁻¹ (inv_ne_zero hk) (k • f)) zero_le).trans_eq
      (by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hk, eNorm_one, one_mul])

/-- Nonnegativity of `MeasureTheory.varExpNorm`. -/
@[simp] theorem varExpNorm_nonneg (p : α → ℝ) (f : α → F) (μ : Measure α) :
    0 ≤ varExpNorm p f μ := ENNReal.toReal_nonneg

/-- Negation invariance of `MeasureTheory.varExpNorm`. -/
@[simp] theorem varExpNorm_neg (p : α → ℝ) (f : α → F) (μ : Measure α) :
    varExpNorm p (-f) μ = varExpNorm p f μ := by
  simp only [varExpNorm_def, eVarExpNorm_neg]

/-- Almost-everywhere congruence invariance of `MeasureTheory.varExpNorm`. -/
theorem varExpNorm_congr_ae {p : α → ℝ} {f g : α → F} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    varExpNorm p f μ = varExpNorm p g μ := by
  simp only [varExpNorm_def, eVarExpNorm_congr_ae hfg]

/-- Scalar homogeneity of `MeasureTheory.varExpNorm` when `0 < p x` `μ`-a.e. -/
theorem varExpNorm_const_smul_of_pos [NormedField 𝕜] [NormedSpace 𝕜 F] {p : α → ℝ}
    {μ : Measure α} (hp : ∀ᵐ x ∂μ, 0 < p x) (k : 𝕜) (f : α → F) :
    varExpNorm p (k • f) μ = ‖k‖ * varExpNorm p f μ := by
  simp only [varExpNorm_def, eVarExpNorm_const_smul_of_pos hp, ENNReal.toReal_mul, toReal_eNorm]

end ModularAndNorm

section LuxemburgProperties

variable {α 𝕜 F F₁ F₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]

/-- **Threshold attainment**: for `0 < c`, `eVarExpNorm p f μ ≤ c ↔ ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1`
whenever `p` is `AEMeasurable` and `0 ≤ p x` `μ`-a.e. -/
theorem eVarExpNorm_le_coe_iff {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hf : AEStronglyMeasurable f μ)
    {c : ℝ≥0} (hc : 0 < c) :
    eVarExpNorm p f μ ≤ (c : ℝ≥0∞) ↔ ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hint ↦ iInf₂_le_of_le c hc (iInf_le _ hint)⟩
  set cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + ((n : ℝ≥0) + 1)⁻¹)
  have hc_lt : ∀ n, c < cSeq n := fun n ↦
    lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (inv_pos.2 (by positivity)))
  have hseq_le : ∀ n, ∫⁻ x, (‖f x‖ₑ / cSeq n) ^ p x ∂μ ≤ 1 := fun n ↦ by
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.2 (hc_lt n))
    simp only [eVarExpNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, _, hd_int, hdc⟩ := hlt
    refine (lintegral_mono_ae (hp_nn.mono fun x hpx ↦ ENNReal.rpow_le_rpow ?_ hpx)).trans hd_int
    exact ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 hdc.le)) _
  have hae_meas : ∀ n, AEMeasurable (fun x ↦ (‖f x‖ₑ / cSeq n) ^ p x) μ := fun n ↦
    (hf.eNorm.div_const _).pow hp_meas
  have hmono : ∀ᵐ x ∂μ, Monotone (fun n ↦ (‖f x‖ₑ / cSeq n) ^ p x) := by
    filter_upwards [hp_nn] with x hpx m n hmn
    refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 ?_) _) hpx
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)) 1)
      zero_le
  have hsup : ∀ᵐ x ∂μ, (⨆ n, (‖f x‖ₑ / cSeq n) ^ p x) = (‖f x‖ₑ / c) ^ p x := by
    filter_upwards [hp_nn] with x hpx
    have htend_c : Tendsto (fun n : ℕ ↦ ((cSeq n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (c : ℝ≥0∞)) := by
      have h1 : Tendsto (fun n : ℕ ↦ c * (1 + ((n : ℝ≥0) + 1)⁻¹)) atTop (𝓝 c) := by
        simpa only [one_div, add_zero, mul_one] using (tendsto_const_nhds (x := c)).mul
          ((tendsto_const_nhds (x := (1 : ℝ≥0))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)))
      exact (ENNReal.continuous_coe.tendsto c).comp h1
    have htend_div : Tendsto (fun n ↦ ‖f x‖ₑ / cSeq n) atTop (𝓝 (‖f x‖ₑ / c)) :=
      ENNReal.Tendsto.const_div htend_c (Or.inr eNorm_ne_top)
    have hpow : Tendsto (fun n ↦ (‖f x‖ₑ / cSeq n) ^ p x) atTop (𝓝 ((‖f x‖ₑ / c) ^ p x)) :=
      htend_div.ennrpow_const (p x)
    refine tendsto_nhds_unique (tendsto_atTop_ciSup ?_ ⟨(‖f x‖ₑ / c) ^ p x, ?_⟩) hpow
    · intro m n hmn
      refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 ?_) _) hpx
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)) 1)
        zero_le
    · rintro _ ⟨n, rfl⟩
      exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_left
        (ENNReal.coe_le_coe.2 (hc_lt n).le) _) hpx
  calc ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ
      = ∫⁻ x, ⨆ n, (‖f x‖ₑ / cSeq n) ^ p x ∂μ :=
          lintegral_congr_ae (hsup.mono fun _ h ↦ h.symm)
    _ = ⨆ n, ∫⁻ x, (‖f x‖ₑ / cSeq n) ^ p x ∂μ := lintegral_iSup' hae_meas hmono
    _ ≤ 1 := iSup_le hseq_le

/-- **Unit-ball characterization**: `eVarExpNorm p f μ ≤ 1 ↔ varExpModular p f μ ≤ 1`. -/
theorem eVarExpNorm_le_one_iff {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hf : AEStronglyMeasurable f μ) :
    eVarExpNorm p f μ ≤ 1 ↔ varExpModular p f μ ≤ 1 := by
  simpa [varExpModular_def] using eVarExpNorm_le_coe_iff hp_meas hp_nn hf zero_lt_one

/-- **Modular attainment at the Luxemburg norm** when `0 < eVarExpNorm p f μ < ∞`. -/
theorem lintegral_div_eVarExpNorm_le_one {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hf : AEStronglyMeasurable f μ)
    (h0 : eVarExpNorm p f μ ≠ 0) (htop : eVarExpNorm p f μ ≠ ∞) :
    ∫⁻ x, (‖f x‖ₑ / (eVarExpNorm p f μ).toNNReal) ^ p x ∂μ ≤ 1 :=
  (eVarExpNorm_le_coe_iff hp_meas hp_nn hf (ENNReal.toNNReal_pos h0 htop)).1
    (ENNReal.coe_toNNReal htop).symm.le

/-- **Nullity characterization**: for `1 ≤ p x` `μ`-a.e.,
`eVarExpNorm p f μ = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ = 0`. -/
theorem eVarExpNorm_eq_zero_iff {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x) (hf : AEStronglyMeasurable f μ) :
    eVarExpNorm p f μ = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ = 0 := by
  have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x := hp_one.mono fun _ hx ↦ zero_le_one.trans hx
  constructor
  · intro h0
    have h_eps : ∀ ε : ℝ≥0, 0 < ε → μ {x | ε ≤ ‖f x‖₊} = 0 := fun ε hε ↦ by
      by_contra hμ_ne
      obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, 1 < (M : ℝ≥0∞) * μ {x | ε ≤ ‖f x‖₊} := by
        rcases eq_or_ne (μ {x | ε ≤ ‖f x‖₊}) ∞ with htop | hfin
        · exact ⟨1, by rw [htop, ENNReal.coe_one, one_mul]; exact ENNReal.one_lt_top⟩
        · lift μ {x | ε ≤ ‖f x‖₊} to ℝ≥0 using hfin with m
          have hm0 : 0 < m := pos_iff_ne_zero.2 (by exact_mod_cast hμ_ne)
          exact ⟨2 / m, by rw [← ENNReal.coe_mul, div_mul_cancel₀ 2 hm0.ne']; norm_cast⟩
      let u : ℝ≥0 := max M 1
      have huM : M ≤ u := le_max_left M 1
      have hu0 : 0 < u := zero_lt_one.trans_le (le_max_right M 1)
      have hc : 0 < ε / u := div_pos hε hu0
      have hint := (eVarExpNorm_le_coe_iff hp_meas hp_nn hf hc).1 (h0 ▸ zero_le)
      have hge_one : ∀ x ∈ {x | ε ≤ ‖f x‖₊}, (u : ℝ≥0∞) ≤ ‖f x‖ₑ / ↑(ε / u) := fun x hx ↦ by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hc.ne'))
          (Or.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul, mul_div_cancel₀ _ hu0.ne',
          eNorm_eq_nnNorm, ENNReal.coe_le_coe]
        exact hx
      have hge_pow : ∀ᵐ x ∂μ,
          x ∈ {x | ε ≤ ‖f x‖₊} → (u : ℝ≥0∞) ≤ (‖f x‖ₑ / ↑(ε / u)) ^ p x := by
        filter_upwards [hp_one] with x hpx hx
        have h1 : (1 : ℝ≥0∞) ≤ ‖f x‖ₑ / ↑(ε / u) :=
          (ENNReal.one_le_coe_iff.2 (le_max_right M 1)).trans (hge_one x hx)
        exact (hge_one x hx).trans (by
          simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le h1 hpx)
      have hs_null : NullMeasurableSet {x | ε ≤ ‖f x‖₊} μ :=
        nullMeasurableSet_le aemeasurable_const hf.nnNorm.aemeasurable
      have hint_ind : ∫⁻ x in {x | ε ≤ ‖f x‖₊}, (u : ℝ≥0∞) ∂μ ≤
          ∫⁻ x, (‖f x‖ₑ / ↑(ε / u)) ^ p x ∂μ := by
        rw [← lintegral_indicator₀ hs_null]
        refine lintegral_mono_ae (hge_pow.mono fun x hx ↦ ?_)
        by_cases hmem : x ∈ {x | ε ≤ ‖f x‖₊}
        · simpa [hmem] using hx hmem
        · simp [hmem]
      have hm_le : (M : ℝ≥0∞) * μ {x | ε ≤ ‖f x‖₊} ≤
          ∫⁻ x in {x | ε ≤ ‖f x‖₊}, (u : ℝ≥0∞) ∂μ := by
        rw [setLIntegral_const]
        exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 huM) zero_le
      exact (hM.trans_le (hm_le.trans (hint_ind.trans hint))).false
    have hae : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖f x‖₊ < 1 / ((n : ℝ≥0) + 1) :=
      ae_all_iff.2 fun n ↦ ae_iff.2 (by simpa only [not_lt] using h_eps _ (by positivity))
    filter_upwards [hae] with x hx
    rw [← coe_nnNorm, NNReal.coe_eq_zero]
    exact le_antisymm (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (hx n).le) zero_le
  · intro hae
    refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
    rw [zero_add, eVarExpNorm_le_coe_iff hp_meas hp_nn hf hc]
    have hae0 : (fun x ↦ (‖f x‖ₑ / c) ^ p x) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae, hp_one] with x hx hpx
      rw [← ofReal_norm, hx, ENNReal.ofReal_zero, ENNReal.zero_div,
        ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hpx)]
    rw [lintegral_congr_ae hae0, lintegral_zero]
    exact zero_le_one

/-- On a normed group `F`, `eVarExpNorm p f μ = 0 ↔ f =ᵐ[μ] 0`. -/
theorem eVarExpNorm_eq_zero_iff_ae_eq_zero {F' : Type*} [NormedAddCommGroup F']
    {p : α → ℝ} {f : α → F'} {μ : Measure α} (hp_meas : AEMeasurable p μ)
    (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x) (hf : AEStronglyMeasurable f μ) :
    eVarExpNorm p f μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [eVarExpNorm_eq_zero_iff hp_meas hp_one hf]
  simp only [norm_eq_zero, Filter.EventuallyEq, Pi.zero_apply]

/-- **Triangle inequality for `eVarExpNorm`** whenever `p` is `AEMeasurable` and `1 ≤ p x`
`μ`-a.e. -/
theorem eVarExpNorm_add_le {p : α → ℝ} {f g : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eVarExpNorm p (f + g) μ ≤ eVarExpNorm p f μ + eVarExpNorm p g μ := by
  have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x := hp_one.mono fun _ hx ↦ zero_le_one.trans hx
  have hzero : ∀ {u v : α → F}, AEStronglyMeasurable u μ → eVarExpNorm p u μ = 0 →
      eVarExpNorm p (u + v) μ = eVarExpNorm p v μ := by
    intro u v hu hu0
    refine eVarExpNorm_congr_enorm_ae ?_
    filter_upwards [(eVarExpNorm_eq_zero_iff hp_meas hp_one hu).1 hu0] with x hx
    rw [Pi.add_apply, ← ofReal_norm, ← ofReal_norm]
    congr 1
    exact le_antisymm ((norm_add_le _ _).trans_eq (by rw [hx, zero_add]))
      (by simpa [hx] using norm_sub_le (u x + v x) (u x))
  rcases eq_or_ne (eVarExpNorm p f μ) ∞ with hftop | hffin
  · simp [hftop]
  rcases eq_or_ne (eVarExpNorm p g μ) ∞ with hgtop | hgfin
  · simp [hgtop]
  rcases eq_or_ne (eVarExpNorm p f μ) 0 with hf0 | hf0
  · rw [hf0, zero_add, hzero hf hf0]
  rcases eq_or_ne (eVarExpNorm p g μ) 0 with hg0 | hg0
  · rw [hg0, add_zero, add_comm f g, hzero hg hg0]
  lift eVarExpNorm p f μ to ℝ≥0 using hffin with a ha
  lift eVarExpNorm p g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hg0)
  have hab0 : 0 < a + b := add_pos ha0 hb0
  rw [← ENNReal.coe_add, eVarExpNorm_le_coe_iff hp_meas hp_nn (hf.add hg) hab0]
  have hint_f : ∫⁻ x, (‖f x‖ₑ / a) ^ p x ∂μ ≤ 1 :=
    (eVarExpNorm_le_coe_iff hp_meas hp_nn hf ha0).1 ha.symm.le
  have hint_g : ∫⁻ x, (‖g x‖ₑ / b) ^ p x ∂μ ≤ 1 :=
    (eVarExpNorm_le_coe_iff hp_meas hp_nn hg hb0).1 hb.symm.le
  have hconv : ∀ᵐ x ∂μ, (‖(f + g) x‖ₑ / (a + b : ℝ≥0)) ^ p x ≤
      ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * (‖f x‖ₑ / a) ^ p x +
        ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * (‖g x‖ₑ / b) ^ p x := by
    filter_upwards [hp_one] with x hpx
    have ht1 : (a / (a + b) : ℝ) + (b / (a + b) : ℝ) = 1 := by
      have : (a : ℝ) + b ≠ 0 := NNReal.coe_pos.2 hab0 |>.ne'
      field_simp [this]
    have htri : (‖(f + g) x‖ / (a + b : ℝ)) ≤
        (a / (a + b) : ℝ) * (‖f x‖ / a) + (b / (a + b) : ℝ) * (‖g x‖ / b) := by
      have ha' : (a : ℝ) ≠ 0 := (NNReal.coe_pos.2 ha0).ne'
      have hb' : (b : ℝ) ≠ 0 := (NNReal.coe_pos.2 hb0).ne'
      have hab' : (a : ℝ) + b ≠ 0 := (NNReal.coe_pos.2 hab0).ne'
      calc ‖(f + g) x‖ / (a + b : ℝ)
          ≤ (‖f x‖ + ‖g x‖) / (a + b : ℝ) :=
            div_le_div_of_nonneg_right (norm_add_le (f x) (g x)) (NNReal.coe_pos.2 hab0).le
        _ = (a / (a + b) : ℝ) * (‖f x‖ / a) + (b / (a + b) : ℝ) * (‖g x‖ / b) := by
            field_simp [ha', hb', hab']
    have hpow := (convexOn_rpow hpx).2
      (mem_Ici.2 (div_nonneg (norm_nonneg (f x)) a.coe_nonneg))
      (mem_Ici.2 (div_nonneg (norm_nonneg (g x)) b.coe_nonneg))
      (div_nonneg a.coe_nonneg hab0.le) (div_nonneg b.coe_nonneg hab0.le) ht1
    simp only [smul_eq_mul] at hpow
    have hcomb : (‖(f + g) x‖ / (a + b : ℝ)) ^ p x ≤
        (a / (a + b) : ℝ) * (‖f x‖ / a) ^ p x + (b / (a + b) : ℝ) * (‖g x‖ / b) ^ p x :=
      (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hab0.le) htri
        (zero_le_one.trans hpx)).trans hpow
    have hp_nnx : 0 ≤ p x := zero_le_one.trans hpx
    have hab_real_pos : (0 : ℝ) < (a : ℝ) + b := by positivity
    calc (‖(f + g) x‖ₑ / ↑(a + b)) ^ p x
        = (ENNReal.ofReal (‖(f + g) x‖ / (↑a + ↑b))) ^ p x := by
          rw [ENNReal.ofReal_div_of_pos hab_real_pos, ofReal_norm,
            ENNReal.ofReal_add a.coe_nonneg b.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.coe_add]
      _ = ENNReal.ofReal ((‖(f + g) x‖ / (↑a + ↑b)) ^ p x) :=
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) hab_real_pos.le) hp_nnx
      _ ≤ ENNReal.ofReal
            ((a / (a + b) : ℝ) * (‖f x‖ / a) ^ p x + (b / (a + b) : ℝ) * (‖g x‖ / b) ^ p x) :=
          ENNReal.ofReal_le_ofReal hcomb
      _ = ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * (‖f x‖ₑ / a) ^ p x +
            ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * (‖g x‖ₑ / b) ^ p x := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_div_of_pos hab_real_pos, ENNReal.ofReal_div_of_pos hab_real_pos,
            ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) a.coe_nonneg) hp_nnx,
            ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) b.coe_nonneg) hp_nnx,
            ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 ha0),
            ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 hb0),
            ofReal_norm, ofReal_norm, ENNReal.ofReal_add a.coe_nonneg b.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
            ← ENNReal.coe_add, ← ENNReal.coe_div hab0.ne', ← ENNReal.coe_div hab0.ne']
  have hm_f : AEMeasurable (fun x ↦ ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * (‖f x‖ₑ / a) ^ p x) μ :=
    ((hf.eNorm.div_const _).pow hp_meas).const_mul _
  refine (lintegral_mono_ae hconv).trans ?_
  rw [lintegral_add_left' hm_f, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have ht_enn : ((a / (a + b) : ℝ≥0) : ℝ≥0∞) + ((b / (a + b) : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, ← add_div, div_self hab0.ne', ENNReal.coe_one]
  exact (add_le_add (mul_le_mul_of_nonneg_left hint_f zero_le)
    (mul_le_mul_of_nonneg_left hint_g zero_le)).trans_eq (by rw [mul_one, mul_one, ht_enn])

/-- Triangle inequality for the real-valued Luxemburg seminorm `varExpNorm`. -/
theorem varExpNorm_add_le {p : α → ℝ} {f g : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf_top : eVarExpNorm p f μ ≠ ∞) (hg_top : eVarExpNorm p g μ ≠ ∞) :
    varExpNorm p (f + g) μ ≤ varExpNorm p f μ + varExpNorm p g μ := by
  rw [varExpNorm_def, varExpNorm_def, varExpNorm_def, ← ENNReal.toReal_add hf_top hg_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf_top, hg_top⟩)
    (eVarExpNorm_add_le hp_meas hp_one hf hg)

/-- The zero function belongs to `MemVarExpLp` when `0 < p x` `μ`-a.e. -/
theorem MemVarExpLp.zero {p : α → ℝ} {μ : Measure α} (hp : ∀ᵐ x ∂μ, 0 < p x) :
    MemVarExpLp p (0 : α → F) μ :=
  ⟨aestronglyMeasurable_zero, by simp [eVarExpNorm_zero_of_pos hp]⟩

/-- Closure of `MemVarExpLp` under addition. -/
theorem MemVarExpLp.add {p : α → ℝ} {f g : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x)
    (hf : MemVarExpLp p f μ) (hg : MemVarExpLp p g μ) :
    MemVarExpLp p (f + g) μ :=
  ⟨hf.1.add hg.1, (eVarExpNorm_add_le hp_meas hp_one hf.1 hg.1).trans_lt
    (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

/-- Closure of `MemVarExpLp` under negation. -/
theorem MemVarExpLp.neg {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hf : MemVarExpLp p f μ) : MemVarExpLp p (-f) μ :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- Closure of `MemVarExpLp` under subtraction. -/
theorem MemVarExpLp.sub {p : α → ℝ} {f g : α → F} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x)
    (hf : MemVarExpLp p f μ) (hg : MemVarExpLp p g μ) :
    MemVarExpLp p (f - g) μ := by
  simpa [sub_eq_add_neg] using hf.add hp_meas hp_one hg.neg

/-- Closure of `MemVarExpLp` under scalar multiplication. -/
theorem MemVarExpLp.const_smul [NormedField 𝕜] [NormedSpace 𝕜 F] {p : α → ℝ} {f : α → F}
    {μ : Measure α} (hp : ∀ᵐ x ∂μ, 0 < p x) (k : 𝕜) (hf : MemVarExpLp p f μ) :
    MemVarExpLp p (k • f) μ :=
  ⟨hf.1.const_smul k,
    (eVarExpNorm_const_smul_of_pos hp k f).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

variable (𝕜 F) in
/-- **Variable exponent Lebesgue space as a `𝕜`-linear submodule of `α → F`.** -/
def varExpSubmodule [NormedField 𝕜] [NormedSpace 𝕜 F] {p : α → ℝ} {μ : Measure α}
    (hp_meas : AEMeasurable p μ) (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x) : Submodule 𝕜 (α → F) where
  carrier := {f | MemVarExpLp p f μ}
  zero_mem' := MemVarExpLp.zero (hp_one.mono fun _ hx ↦ zero_lt_one.trans_le hx)
  add_mem' hf hg := hf.add hp_meas hp_one hg
  smul_mem' k _ hf := hf.const_smul (hp_one.mono fun _ hx ↦ zero_lt_one.trans_le hx) k

/-- Membership characterization for `MeasureTheory.varExpSubmodule`. -/
@[simp, grind =] theorem mem_varExpSubmodule_iff [NormedField 𝕜] [NormedSpace 𝕜 F]
    {p : α → ℝ} {μ : Measure α} (hp_meas : AEMeasurable p μ) (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x)
    {f : α → F} : f ∈ varExpSubmodule 𝕜 F hp_meas hp_one ↔ MemVarExpLp p f μ := Iff.rfl

end LuxemburgProperties

section SandwichAndEmbeddings

variable {α F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]

/-- **Finite modular implies finite Luxemburg norm** when `1 ≤ p x` `μ`-a.e. -/
theorem eVarExpNorm_lt_top_of_varExpModular_lt_top {p : α → ℝ} {f : α → F} {μ : Measure α}
    (hp_one : ∀ᵐ x ∂μ, 1 ≤ p x) (hmod : varExpModular p f μ < ∞) :
    eVarExpNorm p f μ < ∞ := by
  lift varExpModular p f μ to ℝ≥0 using hmod.ne with M hM
  set c : ℝ≥0 := max 1 M
  have hc1 : 1 ≤ c := le_max_left 1 M
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hcinv_le : (c : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (ENNReal.one_le_coe_iff.2 hc1)
  have hint : ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1 := by
    have hpt : ∀ᵐ x ∂μ, (‖f x‖ₑ / c) ^ p x ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ‖f x‖ₑ ^ p x := by
      filter_upwards [hp_one] with x hpx
      rw [div_eq_mul_inv, ENNReal.coe_inv hc0.ne',
        ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hpx), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge hcinv_le hpx)
        zero_le
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← varExpModular_def, ← hM, ← ENNReal.coe_mul,
      ENNReal.coe_le_one_iff]
    exact (inv_mul_le_iff₀ hc0).2 ((le_max_right 1 M).trans_eq (mul_one c).symm)
  exact (iInf₂_le_of_le c hc0 (iInf_le _ hint)).trans_lt ENNReal.coe_lt_top

/-- **Norm–modular lower sandwich (extended)**:
`min (ρ ^ pPlus⁻¹) (ρ ^ pMinus⁻¹) ≤ eVarExpNorm p f μ`. -/
theorem min_rpow_varExpModular_le_eVarExpNorm {p : α → ℝ} {f : α → F} {μ : Measure α}
    {pMinus pPlus : ℝ} (hp_meas : AEMeasurable p μ) (hpm : 0 < pMinus)
    (hp_bounds : ∀ᵐ x ∂μ, pMinus ≤ p x ∧ p x ≤ pPlus) (hf : AEStronglyMeasurable f μ) :
    min (varExpModular p f μ ^ pMinus⁻¹) (varExpModular p f μ ^ pPlus⁻¹) ≤
      eVarExpNorm p f μ := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp [ENNReal.zero_rpow_of_pos (inv_pos.2 hpm)]
  have : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨_, hx1, hx2⟩ := hp_bounds.exists
  have hpP : 0 < pPlus := hpm.trans_le (hx1.trans hx2)
  have hp_one : ∀ᵐ x ∂μ, 0 ≤ p x := hp_bounds.mono fun _ hx ↦ hpm.le.trans hx.1
  rcases eq_or_ne (eVarExpNorm p f μ) ∞ with htop | hfin
  · simp [htop]
  rcases eq_or_ne (eVarExpNorm p f μ) 0 with hf0 | hf0
  · have hpt_le : ∀ {c : ℝ≥0}, 0 < c → c ≤ 1 →
        varExpModular p f μ ≤ (c : ℝ≥0∞) ^ pMinus := fun {c} hc hc1 ↦ by
      have hint := (eVarExpNorm_le_coe_iff hp_meas hp_one hf hc).1 (hf0 ▸ zero_le)
      have hdiv : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ p x ≤ (c : ℝ≥0∞) ^ pMinus * (‖f x‖ₑ / c) ^ p x := by
        filter_upwards [hp_bounds] with y ⟨hym, _⟩
        calc ‖f y‖ₑ ^ p y
            = ((c : ℝ≥0∞) * (‖f y‖ₑ / c)) ^ p y := by
              rw [ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top]
          _ = (c : ℝ≥0∞) ^ p y * (‖f y‖ₑ / c) ^ p y :=
              ENNReal.mul_rpow_of_nonneg _ _ (hpm.le.trans hym)
          _ ≤ (c : ℝ≥0∞) ^ pMinus * (‖f y‖ₑ / c) ^ p y := mul_le_mul_of_nonneg_right
              (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.coe_le_one_iff.2 hc1) hym) zero_le
      calc varExpModular p f μ
          ≤ ∫⁻ y, (c : ℝ≥0∞) ^ pMinus * (‖f y‖ₑ / c) ^ p y ∂μ := lintegral_mono_ae hdiv
        _ = (c : ℝ≥0∞) ^ pMinus * ∫⁻ y, (‖f y‖ₑ / c) ^ p y ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpm.le ENNReal.coe_ne_top)
        _ ≤ (c : ℝ≥0∞) ^ pMinus := (mul_le_mul_of_nonneg_left hint zero_le).trans_eq (mul_one _)
    have hmod0 : varExpModular p f μ = 0 := by
      refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      set δ : ℝ≥0 := min 1 ((ε / 2) ^ pMinus⁻¹)
      have hδ0 : 0 < δ := lt_min zero_lt_one (NNReal.rpow_pos (half_pos hε))
      have hδ1 : δ ≤ 1 := min_le_left _ _
      refine (hpt_le hδ0 hδ1).trans ?_
      rw [← ENNReal.coe_rpow_of_nonneg _ hpm.le, ENNReal.coe_le_coe]
      exact ((NNReal.rpow_le_rpow (min_le_right _ _) hpm.le).trans_eq (by
        rw [← NNReal.rpow_mul, inv_mul_cancel₀ hpm.ne', NNReal.rpow_one])).trans
        (half_le_self hε.le)
    simp [hmod0, hf0, ENNReal.zero_rpow_of_pos (inv_pos.2 hpm)]
  · set c := eVarExpNorm p f μ
    have hint : ∫⁻ y, (‖f y‖ₑ / (c.toNNReal : ℝ≥0∞)) ^ p y ∂μ ≤ 1 := by
      simpa only [c] using lintegral_div_eVarExpNorm_le_one hp_meas hp_one hf hf0 hfin
    have hc_eq : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hfin
    rcases le_or_gt c 1 with hc1 | hc1
    · have hmod : varExpModular p f μ ≤ c ^ pMinus := by
        have hpt : ∀ᵐ y ∂μ, ‖f y‖ₑ ^ p y ≤ c ^ pMinus * (‖f y‖ₑ / (c.toNNReal : ℝ≥0∞)) ^ p y := by
          filter_upwards [hp_bounds] with y ⟨hym, _⟩
          have hmul : ‖f y‖ₑ ^ p y = c ^ p y * (‖f y‖ₑ / c) ^ p y := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (hpm.le.trans hym),
              ENNReal.mul_div_cancel hf0 hfin]
          rw [hc_eq, hmul]
          exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow_of_exponent_ge hc1 hym) zero_le
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpm.le hfin)]
        exact (mul_le_mul_of_nonneg_left hint zero_le).trans_eq (mul_one _)
      exact min_le_of_left_le <|
        (ENNReal.rpow_le_rpow hmod (inv_pos.2 hpm).le).trans_eq (by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hpm.ne', ENNReal.rpow_one])
    · have hmod : varExpModular p f μ ≤ c ^ pPlus := by
        have hpt : ∀ᵐ y ∂μ, ‖f y‖ₑ ^ p y ≤ c ^ pPlus * (‖f y‖ₑ / (c.toNNReal : ℝ≥0∞)) ^ p y := by
          filter_upwards [hp_bounds] with y ⟨hym, hyP⟩
          have hmul : ‖f y‖ₑ ^ p y = c ^ p y * (‖f y‖ₑ / c) ^ p y := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (hpm.le.trans hym),
              ENNReal.mul_div_cancel hf0 hfin]
          rw [hc_eq, hmul]
          exact mul_le_mul_of_nonneg_right
            (ENNReal.rpow_le_rpow_of_exponent_le hc1.le hyP) zero_le
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpP.le hfin)]
        exact (mul_le_mul_of_nonneg_left hint zero_le).trans_eq (mul_one _)
      exact min_le_of_right_le <|
        (ENNReal.rpow_le_rpow hmod (inv_pos.2 hpP).le).trans_eq (by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hpP.ne', ENNReal.rpow_one])

/-- **Norm–modular upper sandwich (extended)**:
`eVarExpNorm p f μ ≤ max (ρ ^ pMinus⁻¹) (ρ ^ pPlus⁻¹)`. -/
theorem eVarExpNorm_le_max_rpow_varExpModular {p : α → ℝ} {f : α → F} {μ : Measure α}
    {pMinus pPlus : ℝ} (hp_meas : AEMeasurable p μ) (hpm : 0 < pMinus)
    (hp_bounds : ∀ᵐ x ∂μ, pMinus ≤ p x ∧ p x ≤ pPlus) (hf : AEStronglyMeasurable f μ) :
    eVarExpNorm p f μ ≤
      max (varExpModular p f μ ^ pMinus⁻¹) (varExpModular p f μ ^ pPlus⁻¹) := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  have : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨_, hx₀1, hx₀2⟩ := hp_bounds.exists
  have hpP : 0 < pPlus := hpm.trans_le (hx₀1.trans hx₀2)
  have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x := hp_bounds.mono fun _ hx ↦ hpm.le.trans hx.1
  rcases eq_or_ne (varExpModular p f μ) ∞ with htop | hfin
  · rw [htop, ENNReal.top_rpow_of_pos (inv_pos.2 hpm)]; simp
  rcases eq_or_ne (varExpModular p f μ) 0 with h0 | h0
  · have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ p x = 0 := (lintegral_eq_zero_iff'
      (hf.eNorm.pow hp_meas)).1 h0
    have hnorm0 : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := (hae.and hp_bounds).mono fun x ⟨hpow, hpx⟩ ↦
      (ENNReal.rpow_eq_zero_iff.1 hpow).elim (fun h ↦ h.1)
        (fun h ↦ (not_lt.2 (hpm.trans_le hpx.1).le h.2).elim)
    have heq : eVarExpNorm p f μ = 0 := by
      refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
      rw [zero_add, eVarExpNorm_le_coe_iff hp_meas hp_nn hf hc]
      have hae0 : (fun x ↦ (‖f x‖ₑ / c) ^ p x) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hnorm0, hp_bounds] with x hx hpx
        simp [hx, ENNReal.zero_div, ENNReal.zero_rpow_of_pos (hpm.trans_le hpx.1)]
      rw [lintegral_congr_ae hae0, lintegral_zero]; exact zero_le_one
    rw [heq]; exact zero_le
  · set ρ := varExpModular p f μ
    rcases le_or_gt ρ 1 with hρ1 | hρ1
    · set cENN : ℝ≥0∞ := ρ ^ pPlus⁻¹
      have hc0 : cENN ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hfin).ne'
      have hc_top : cENN ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 hpP).le hfin
      lift cENN to ℝ≥0 using hc_top with c hc
      have hcp : 0 < c := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hc0)
      have hinv_ge : (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞)⁻¹ :=
        ENNReal.one_le_inv.2 (hc ▸ ENNReal.rpow_le_one hρ1 (inv_pos.2 hpP).le)
      have hpow_c : (c : ℝ≥0∞)⁻¹ ^ pPlus = ρ⁻¹ := by
        rw [ENNReal.inv_rpow, hc, ← ENNReal.rpow_mul, inv_mul_cancel₀ hpP.ne', ENNReal.rpow_one]
      have hint : ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1 := by
        have hpt : ∀ᵐ x ∂μ, (‖f x‖ₑ / c) ^ p x ≤ ρ⁻¹ * ‖f x‖ₑ ^ p x := by
          filter_upwards [hp_bounds] with x ⟨hxm, hxP⟩
          rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (hpm.le.trans hxm), mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((ENNReal.rpow_le_rpow_of_exponent_le hinv_ge hxP).trans_eq hpow_c) zero_le
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0), ← varExpModular_def]
        exact (ENNReal.inv_mul_cancel h0 hfin).le
      exact ((eVarExpNorm_le_coe_iff hp_meas hp_nn hf hcp).2 hint).trans (hc ▸ le_max_right _ _)
    · set cENN : ℝ≥0∞ := ρ ^ pMinus⁻¹
      have hc0 : cENN ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hfin).ne'
      have hc_top : cENN ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 hpm).le hfin
      lift cENN to ℝ≥0 using hc_top with c hc
      have hcp : 0 < c := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hc0)
      have hc1 : (1 : ℝ≥0∞) ≤ cENN := ENNReal.one_le_rpow hρ1.le (inv_pos.2 hpm)
      have hinv_le : (c : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (hc ▸ hc1)
      have hpow_c : (c : ℝ≥0∞)⁻¹ ^ pMinus = ρ⁻¹ := by
        rw [ENNReal.inv_rpow, hc, ← ENNReal.rpow_mul, inv_mul_cancel₀ hpm.ne', ENNReal.rpow_one]
      have hint : ∫⁻ x, (‖f x‖ₑ / c) ^ p x ∂μ ≤ 1 := by
        have hpt : ∀ᵐ x ∂μ, (‖f x‖ₑ / c) ^ p x ≤ ρ⁻¹ * ‖f x‖ₑ ^ p x := by
          filter_upwards [hp_bounds] with x ⟨hxm, _⟩
          rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (hpm.le.trans hxm), mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((ENNReal.rpow_le_rpow_of_exponent_ge hinv_le hxm).trans_eq hpow_c) zero_le
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0), ← varExpModular_def]
        exact (ENNReal.inv_mul_cancel h0 hfin).le
      exact ((eVarExpNorm_le_coe_iff hp_meas hp_nn hf hcp).2 hint).trans (hc ▸ le_max_left _ _)

/-- **Real norm–modular lower sandwich** (lower bound):
`min (ρ.toReal ^ pMinus⁻¹) (ρ.toReal ^ pPlus⁻¹) ≤ varExpNorm p f μ` whenever `ρ < ∞`. -/
theorem min_rpow_varExpModular_le_varExpNorm {p : α → ℝ} {f : α → F} {μ : Measure α}
    {pMinus pPlus : ℝ} (hp_meas : AEMeasurable p μ) (hpm : 0 < pMinus)
    (hp_bounds : ∀ᵐ x ∂μ, pMinus ≤ p x ∧ p x ≤ pPlus) (hf : AEStronglyMeasurable f μ)
    (hmod : varExpModular p f μ < ∞) :
    min ((varExpModular p f μ).toReal ^ pMinus⁻¹) ((varExpModular p f μ).toReal ^ pPlus⁻¹) ≤
      varExpNorm p f μ := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp only [varExpModular_zero_measure, ENNReal.toReal_zero,
      varExpNorm_def, eVarExpNorm_zero_measure]
    exact min_le_of_left_le (by rw [Real.zero_rpow (inv_pos.2 hpm).ne'])
  have : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨_, hx1, hx2⟩ := hp_bounds.exists
  have hpP : 0 < pPlus := hpm.trans_le (hx1.trans hx2)
  have htop1 : varExpModular p f μ ^ pMinus⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 hpm).le hmod.ne
  have htop2 : varExpModular p f μ ^ pPlus⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 hpP).le hmod.ne
  have hnorm_lt : eVarExpNorm p f μ < ∞ :=
    (eVarExpNorm_le_max_rpow_varExpModular hp_meas hpm hp_bounds hf).trans_lt
      (max_lt htop1.lt_top htop2.lt_top)
  have h1 := ENNReal.toReal_mono hnorm_lt.ne
    (min_rpow_varExpModular_le_eVarExpNorm hp_meas hpm hp_bounds hf)
  rwa [ENNReal.toReal_min htop1 htop2, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1

/-- **Real norm–modular upper sandwich** (upper bound):
`varExpNorm p f μ ≤ max (ρ.toReal ^ pMinus⁻¹) (ρ.toReal ^ pPlus⁻¹)`. -/
theorem varExpNorm_le_max_rpow_varExpModular {p : α → ℝ} {f : α → F} {μ : Measure α}
    {pMinus pPlus : ℝ} (hp_meas : AEMeasurable p μ) (hpm : 0 < pMinus)
    (hp_bounds : ∀ᵐ x ∂μ, pMinus ≤ p x ∧ p x ≤ pPlus) (hf : AEStronglyMeasurable f μ)
    (hmod : varExpModular p f μ < ∞) :
    varExpNorm p f μ ≤
      max ((varExpModular p f μ).toReal ^ pMinus⁻¹) ((varExpModular p f μ).toReal ^ pPlus⁻¹) := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp only [varExpNorm_def, eVarExpNorm_zero_measure, ENNReal.toReal_zero,
      varExpModular_zero_measure]
    exact le_max_of_le_left (by rw [Real.zero_rpow (inv_pos.2 hpm).ne'])
  have : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨_, hx1, hx2⟩ := hp_bounds.exists
  have hpP : 0 < pPlus := hpm.trans_le (hx1.trans hx2)
  have htop1 : varExpModular p f μ ^ pMinus⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 hpm).le hmod.ne
  have htop2 : varExpModular p f μ ^ pPlus⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 hpP).le hmod.ne
  have h1 := ENNReal.toReal_mono (max_lt htop1.lt_top htop2.lt_top).ne
    (eVarExpNorm_le_max_rpow_varExpModular hp_meas hpm hp_bounds hf)
  rwa [ENNReal.toReal_max htop1 htop2, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1

/-- **Equivalence of finite norm and finite modular** under `1 ≤ pMinus ≤ p x ≤ pPlus` `μ`-a.e. -/
theorem eVarExpNorm_lt_top_iff_varExpModular_lt_top {p : α → ℝ} {f : α → F} {μ : Measure α}
    {pMinus pPlus : ℝ} (hp_meas : AEMeasurable p μ) (hpm : 1 ≤ pMinus)
    (hp_bounds : ∀ᵐ x ∂μ, pMinus ≤ p x ∧ p x ≤ pPlus) (hf : AEStronglyMeasurable f μ) :
    eVarExpNorm p f μ < ∞ ↔ varExpModular p f μ < ∞ := by
  refine ⟨fun hlt ↦ ?_, eVarExpNorm_lt_top_of_varExpModular_lt_top
    (hp_bounds.mono fun _ hx ↦ hpm.trans hx.1)⟩
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  have : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨_, hx1, hx2⟩ := hp_bounds.exists
  have hpm_pos : 0 < pMinus := zero_lt_one.trans_le hpm
  have hpP_pos : 0 < pPlus := hpm_pos.trans_le (hx1.trans hx2)
  have hmin := (min_rpow_varExpModular_le_eVarExpNorm hp_meas hpm_pos hp_bounds hf).trans_lt hlt
  by_contra! htop
  have htop' : varExpModular p f μ = ∞ := top_le_iff.1 htop
  rw [htop', ENNReal.top_rpow_of_pos (inv_pos.2 hpm_pos),
    ENNReal.top_rpow_of_pos (inv_pos.2 hpP_pos), min_self] at hmin
  exact hmin.false

/-- Equivalence of `MemVarExpLp` and finite modular when `1 ≤ pMinus ≤ p x ≤ pPlus` `μ`-a.e. -/
theorem memVarExpLp_iff_varExpModular_lt_top {p : α → ℝ} {f : α → F} {μ : Measure α}
    {pMinus pPlus : ℝ} (hp_meas : AEMeasurable p μ) (hpm : 1 ≤ pMinus)
    (hp_bounds : ∀ᵐ x ∂μ, pMinus ≤ p x ∧ p x ≤ pPlus) :
    MemVarExpLp p f μ ↔ AEStronglyMeasurable f μ ∧ varExpModular p f μ < ∞ :=
  ⟨fun ⟨hf, hlt⟩ ↦
      ⟨hf, (eVarExpNorm_lt_top_iff_varExpModular_lt_top hp_meas hpm hp_bounds hf).1 hlt⟩,
    fun ⟨hf, hmod⟩ ↦ ⟨hf, eVarExpNorm_lt_top_of_varExpModular_lt_top
      (hp_bounds.mono fun _ hx ↦ hpm.trans hx.1) hmod⟩⟩

/-- **Exact `L^q(μ)` norm recovery for constant exponents (`1 ≤ q < ∞`).** -/
theorem eVarExpNorm_const {q : ℝ} (hq : 1 ≤ q) {f : α → F} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eVarExpNorm (fun _ ↦ q) f μ = eLpNorm f (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq0.le]
  have hcond : ∀ {c : ℝ≥0}, 0 < c →
      (∫⁻ x, (‖f x‖ₑ / c) ^ q ∂μ ≤ 1 ↔ eLpNorm' f q μ ≤ (c : ℝ≥0∞)) := by
    intro c hc
    have hcp0 : (c : ℝ≥0∞) ^ q ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc) ENNReal.coe_ne_top).ne'
    have hcp_top : (c : ℝ≥0∞) ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top
    have hfn : ∀ x, (‖f x‖ₑ / c) ^ q = ((c : ℝ≥0∞) ^ q)⁻¹ * ‖f x‖ₑ ^ q := fun x ↦ by
      rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.inv_rpow, mul_comm]
    simp_rw [hfn, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hcp0)]
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq0, ENNReal.inv_mul_le_iff hcp0 hcp_top,
      mul_one, ENNReal.rpow_le_rpow_iff hq0]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_)
    (le_iInf₂ fun _ hc ↦ le_iInf fun hint ↦ (hcond hc).1 hint)
  have hc : 0 < (eLpNorm' f q μ).toNNReal + ε := add_pos_of_nonneg_of_pos zero_le hε
  rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add]
  exact iInf₂_le_of_le _ hc <| iInf_le _ <| (hcond hc).2 <|
    (ENNReal.coe_toNNReal hlt.ne).symm.trans_le <| ENNReal.coe_le_coe.2 le_self_add

/-- **Constant-exponent membership recovery (`1 ≤ q < ∞`).** -/
theorem memVarExpLp_const_iff {q : ℝ} (hq : 1 ≤ q) {f : α → F} {μ : Measure α} :
    MemVarExpLp (fun _ ↦ q) f μ ↔ MemLp f (ENNReal.ofReal q) μ :=
  ⟨fun ⟨hf, hlt⟩ ↦ by
    rwa [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne',
      ← eVarExpNorm_const hq hf],
    fun h ↦ ⟨h.aestronglyMeasurable,
      (eVarExpNorm_const hq h.aestronglyMeasurable).trans_lt h.eLpNorm_lt_top⟩⟩

/-- Pointwise modular domination `ρ_{p(·)}(f) ≤ ∫⁻ ‖f‖^{p⁻} + ∫⁻ ‖f‖^{p⁺}` when
`pMinus ≤ p x ≤ pPlus` `μ`-a.e. -/
theorem varExpModular_le_add_of_between {p : α → ℝ} {f : α → F} {μ : Measure α}
    {pMinus pPlus : ℝ} (hp_bounds : ∀ᵐ x ∂μ, pMinus ≤ p x ∧ p x ≤ pPlus)
    (hf : AEStronglyMeasurable f μ) :
    varExpModular p f μ ≤
      ∫⁻ x, ‖f x‖ₑ ^ pMinus ∂μ + ∫⁻ x, ‖f x‖ₑ ^ pPlus ∂μ := by
  have hpt : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ p x ≤ ‖f x‖ₑ ^ pMinus + ‖f x‖ₑ ^ pPlus := by
    filter_upwards [hp_bounds] with x ⟨hxm, hxP⟩
    rcases le_or_gt ‖f x‖ₑ 1 with h1 | h1
    · exact (ENNReal.rpow_le_rpow_of_exponent_ge h1 hxm).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h1.le hxP).trans le_add_self
  exact (lintegral_mono_ae hpt).trans
    (lintegral_add_left' (hf.eNorm.pow_const pMinus) _).le

/-- **Intersection embedding `L^{p⁻} ∩ L^{p⁺} ⊆ L^{p(·)}`** whenever
`1 ≤ pMinus ≤ p x ≤ pPlus` `μ`-a.e. -/
theorem memVarExpLp_of_memLp_of_between {p : α → ℝ} {f : α → F} {μ : Measure α}
    {pMinus pPlus : ℝ} (hpm : 1 ≤ pMinus) (hp_bounds : ∀ᵐ x ∂μ, pMinus ≤ p x ∧ p x ≤ pPlus)
    (hfm : MemLp f (ENNReal.ofReal pMinus) μ) (hfP : MemLp f (ENNReal.ofReal pPlus) μ) :
    MemVarExpLp p f μ := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · exact ⟨hfm.aestronglyMeasurable, by simp⟩
  have : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨_, hx1, hx2⟩ := hp_bounds.exists
  have hpm_pos : 0 < pMinus := zero_lt_one.trans_le hpm
  have hpP_pos : 0 < pPlus := hpm_pos.trans_le (hx1.trans hx2)
  have hm_top : ∫⁻ x, ‖f x‖ₑ ^ pMinus ∂μ < ∞ := by
    have hlt := hfm.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hpm_pos).ne' ENNReal.ofReal_ne_top
      hfm.aestronglyMeasurable, ENNReal.toReal_ofReal hpm_pos.le,
      eLpNorm'_eq_lintegral_eNorm, one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.2 hpm_pos)).1 hlt
  have hP_top : ∫⁻ x, ‖f x‖ₑ ^ pPlus ∂μ < ∞ := by
    have hlt := hfP.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hpP_pos).ne' ENNReal.ofReal_ne_top
      hfP.aestronglyMeasurable, ENNReal.toReal_ofReal hpP_pos.le,
      eLpNorm'_eq_lintegral_eNorm, one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.2 hpP_pos)).1 hlt
  exact ⟨hfm.aestronglyMeasurable, eVarExpNorm_lt_top_of_varExpModular_lt_top
    (hp_bounds.mono fun _ hx ↦ hpm.trans hx.1)
    ((varExpModular_le_add_of_between hp_bounds hfm.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.2 ⟨hm_top, hP_top⟩))⟩

end SandwichAndEmbeddings

section QuotientSpace

/-- The quotient variable exponent Lebesgue space `VarExpLp F p μ` of `μ`-a.e. equivalence classes
in `α →ₘ[μ] F` having finite Luxemburg norm under `1 ≤ p x` `μ`-a.e. -/
@[expose] def VarExpLp {α : Type*} (F : Type*) [MeasurableSpace α] [NormedAddCommGroup F]
    (p : α → ℝ) (μ : Measure α := by volume_tac)
    [hp_meas : Fact (AEMeasurable p μ)] [hp_one : Fact (∀ᵐ x ∂μ, 1 ≤ p x)] :
    AddSubgroup (α →ₘ[μ] F) where
  carrier := {f | eVarExpNorm p f μ < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eVarExpNorm_congr_ae AEEqFun.coeFn_zero,
      eVarExpNorm_zero_of_one_le hp_one.out]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eVarExpNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eVarExpNorm_add_le hp_meas.out hp_one.out f.aestronglyMeasurable
      g.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eVarExpNorm_congr_ae (AEEqFun.coeFn_neg f), eVarExpNorm_neg]

section Interface

section ToVarExpLp

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {p : α → ℝ} {μ : Measure α}

/-- Construct an element of `VarExpLp F p μ` from a `MemVarExpLp` representative. -/
@[expose] def MemVarExpLp.toVarExpLp (f : α → F) (hf : MemVarExpLp p f μ)
    [hp_meas : Fact (AEMeasurable p μ)] [hp_one : Fact (∀ᵐ x ∂μ, 1 ≤ p x)] : VarExpLp F p μ :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
    change eVarExpNorm p (AEEqFun.mk f hf.aestronglyMeasurable) μ < ∞
    rw [eVarExpNorm_congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable)]
    exact hf.eVarExpNorm_lt_top⟩

end ToVarExpLp

variable {α 𝕜 F F' : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedAddCommGroup F']
  {p : α → ℝ} {μ : Measure α}
  {hp_meas : Fact (AEMeasurable p μ)} {hp_one : Fact (∀ᵐ x ∂μ, 1 ≤ p x)}

namespace VarExpLp

/-- Coercion of an element of `VarExpLp F p μ` to its canonical `AEEqFun` representative. -/
instance instCoeFun : CoeFun (VarExpLp F p μ) (fun _ ↦ α → F) :=
  ⟨fun f ↦ ((f : α →ₘ[μ] F) : α → F)⟩

/-- Almost-everywhere extensionality on `VarExpLp F p μ`. -/
@[ext high] theorem ext {f g : VarExpLp F p μ} (h : (f : α → F) =ᵐ[μ] g) : f = g := by
  ext; exact h

/-- Membership characterization for `VarExpLp F p μ`. -/
@[simp, grind =] theorem mem_iff {f : α →ₘ[μ] F} :
    f ∈ VarExpLp F p μ ↔ eVarExpNorm p f μ < ∞ := Iff.rfl

/-- Every element of `VarExpLp F p μ` has finite extended Luxemburg norm. -/
theorem eVarExpNorm_lt_top (f : VarExpLp F p μ) : eVarExpNorm p f μ < ∞ := f.prop

/-- Every element of `VarExpLp F p μ` has non-top extended Luxemburg norm. -/
theorem eVarExpNorm_ne_top (f : VarExpLp F p μ) : eVarExpNorm p f μ ≠ ∞ :=
  (eVarExpNorm_lt_top f).ne

/-- Representatives of `VarExpLp F p μ` are strongly measurable. -/
@[fun_prop] protected theorem stronglyMeasurable (f : VarExpLp F p μ) :
    StronglyMeasurable f := f.val.stronglyMeasurable

/-- Representatives of `VarExpLp F p μ` are `μ`-a.e. strongly measurable. -/
@[fun_prop] protected theorem aestronglyMeasurable (f : VarExpLp F p μ) :
    AEStronglyMeasurable f μ := f.val.aestronglyMeasurable

/-- Every element of `VarExpLp F p μ` satisfies `MemVarExpLp`. -/
protected theorem memVarExpLp (f : VarExpLp F p μ) : MemVarExpLp p f μ :=
  memVarExpLp_iff.2 ⟨VarExpLp.aestronglyMeasurable f, eVarExpNorm_lt_top f⟩

/-- Representative of `0` in `VarExpLp F p μ`. -/
theorem coeFn_zero : ⇑(0 : VarExpLp F p μ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero

/-- Representative of `-f` in `VarExpLp F p μ`. -/
theorem coeFn_neg (f : VarExpLp F p μ) : ⇑(-f) =ᵐ[μ] -f := AEEqFun.coeFn_neg _

/-- Representative of `f + g` in `VarExpLp F p μ`. -/
theorem coeFn_add (f g : VarExpLp F p μ) : ⇑(f + g) =ᵐ[μ] f + g := AEEqFun.coeFn_add _ _

/-- Representative of `f - g` in `VarExpLp F p μ`. -/
theorem coeFn_sub (f g : VarExpLp F p μ) : ⇑(f - g) =ᵐ[μ] f - g := AEEqFun.coeFn_sub _ _

/-- Representative of a finite sum in `VarExpLp F p μ`. -/
theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → VarExpLp F p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  simpa using AEEqFun.coeFn_finsetSum s (fun i ↦ (f i : α →ₘ[μ] F))

/-- Representative of `hf.toVarExpLp f`. -/
theorem coeFn_toVarExpLp {f : α → F} (hf : MemVarExpLp p f μ)
    [Fact (AEMeasurable p μ)] [Fact (∀ᵐ x ∂μ, 1 ≤ p x)] :
    ⇑(hf.toVarExpLp f) =ᵐ[μ] f := AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- Almost-everywhere equal functions yield equal elements in `VarExpLp F p μ`. -/
theorem toVarExpLp_congr {f g : α → F} (hf : MemVarExpLp p f μ) (hg : MemVarExpLp p g μ)
    [Fact (AEMeasurable p μ)] [Fact (∀ᵐ x ∂μ, 1 ≤ p x)]
    (hfg : f =ᵐ[μ] g) : hf.toVarExpLp f = hg.toVarExpLp g :=
  ext <| (coeFn_toVarExpLp hf).trans (hfg.trans (coeFn_toVarExpLp hg).symm)

/-- Equality criterion for `MemVarExpLp.toVarExpLp`. -/
@[simp] theorem toVarExpLp_eq_iff {f g : α → F} (hf : MemVarExpLp p f μ)
    (hg : MemVarExpLp p g μ) [Fact (AEMeasurable p μ)] [Fact (∀ᵐ x ∂μ, 1 ≤ p x)] :
    hf.toVarExpLp f = hg.toVarExpLp g ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ (coeFn_toVarExpLp hf).symm.trans ((VarExpLp.ext_iff.1 h).trans (coeFn_toVarExpLp hg)),
    toVarExpLp_congr hf hg⟩

/-- Round-trip of `toVarExpLp` on `f : VarExpLp F p μ`. -/
@[simp] theorem toVarExpLp_coeFn (f : VarExpLp F p μ) :
    MemVarExpLp.toVarExpLp (hp_meas := hp_meas) (hp_one := hp_one) f (VarExpLp.memVarExpLp f) =
      f := by
  let := hp_meas; let := hp_one
  exact ext (coeFn_toVarExpLp _)

/-- Luxemburg norm on `VarExpLp F p μ`. -/
instance instNorm : Norm (VarExpLp F p μ) where norm f := varExpNorm p f μ

/-- Nonnegative Luxemburg norm on `VarExpLp F p μ`. -/
instance instNNNorm : NNNorm (VarExpLp F p μ) where
  nnNorm f := ⟨‖f‖, varExpNorm_nonneg p f μ⟩

/-- Metric distance on `VarExpLp F p μ`. -/
instance instDist : Dist (VarExpLp F p μ) where dist f g := ‖-f + g‖

/-- Extended metric distance on `VarExpLp F p μ`. -/
instance instEDist : EDist (VarExpLp F p μ) where
  edist f g := eVarExpNorm p (-⇑f + ⇑g) μ

/-- Definitional unfolding of the norm on `VarExpLp F p μ`. -/
theorem norm_def (f : VarExpLp F p μ) : ‖f‖ = varExpNorm p f μ := rfl

/-- Norm of `hf.toVarExpLp f`. -/
@[simp] theorem norm_toVarExpLp {f : α → F} (hf : MemVarExpLp p f μ)
    [Fact (AEMeasurable p μ)] [Fact (∀ᵐ x ∂μ, 1 ≤ p x)] :
    ‖hf.toVarExpLp f‖ = varExpNorm p f μ := by
  rw [norm_def, varExpNorm_def, varExpNorm_def, eVarExpNorm_congr_ae (coeFn_toVarExpLp hf)]

/-- An element of `VarExpLp F p μ` is zero iff its representative vanishes `μ`-a.e. -/
theorem eq_zero_iff_ae_eq_zero {f : VarExpLp F p μ} : f = 0 ↔ (f : α → F) =ᵐ[μ] 0 := by
  rw [VarExpLp.ext_iff]; exact EventuallyEq.congr_right coeFn_zero

/-- Compatibility of `edist` and `dist` on `VarExpLp F p μ`. -/
protected theorem edist_dist (f g : VarExpLp F p μ) : edist f g = .ofReal (dist f g) := by
  change eVarExpNorm p (-⇑f + ⇑g) μ = .ofReal (varExpNorm p ⇑(-f + g) μ)
  rw [varExpNorm_def, ENNReal.ofReal_toReal (eVarExpNorm_ne_top (-f + g))]
  exact eVarExpNorm_congr_ae ((coeFn_add (-f) g).trans ((coeFn_neg f).add .rfl)).symm

/-- `VarExpLp F p μ` is a normed abelian group under the Luxemburg norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup (VarExpLp F p μ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : VarExpLp F p μ → ℝ)
        map_zero' := by
          rw [norm_def, varExpNorm_def, eVarExpNorm_congr_ae coeFn_zero,
            eVarExpNorm_zero_of_one_le hp_one.out, ENNReal.toReal_zero]
        neg' := fun f ↦ by
          rw [norm_def, norm_def, varExpNorm_def, varExpNorm_def,
            eVarExpNorm_congr_ae (coeFn_neg f), eVarExpNorm_neg]
        add_le' := fun f g ↦ by
          rw [norm_def, norm_def, norm_def, varExpNorm_def,
            eVarExpNorm_congr_ae (coeFn_add f g), ← varExpNorm_def]
          exact varExpNorm_add_le hp_meas.out hp_one.out
            (VarExpLp.aestronglyMeasurable f) (VarExpLp.aestronglyMeasurable g)
            (eVarExpNorm_ne_top f) (eVarExpNorm_ne_top g)
        eq_zero_of_map_eq_zero' := fun f hf ↦ eq_zero_iff_ae_eq_zero.2 <| by
          refine (eVarExpNorm_eq_zero_iff_ae_eq_zero hp_meas.out hp_one.out
            (VarExpLp.aestronglyMeasurable f)).1 ?_
          rw [norm_def, varExpNorm_def] at hf
          exact (ENNReal.toReal_eq_zero_iff _).1 hf |>.resolve_right (eVarExpNorm_ne_top f) } with
    edist := edist, edist_dist := VarExpLp.edist_dist }

/-- Extended norm on `VarExpLp F p μ` equals `eVarExpNorm`. -/
theorem enorm_def (f : VarExpLp F p μ) : ‖f‖ₑ = eVarExpNorm p f μ := by
  rw [← ofReal_norm, norm_def, varExpNorm_def, ENNReal.ofReal_toReal (eVarExpNorm_ne_top f)]

/-- Pointwise a.e. norm domination implies Luxemburg norm domination in `VarExpLp`. -/
theorem norm_le_norm_of_ae_le {f : VarExpLp F p μ} {g : VarExpLp F' p μ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : ‖f‖ ≤ ‖g‖ := by
  rw [norm_def, norm_def, varExpNorm_def, varExpNorm_def]
  exact ENNReal.toReal_mono (eVarExpNorm_ne_top g)
    (eVarExpNorm_mono_ae (hp_one.out.mono fun _ hx ↦ zero_le_one.trans hx)
      (h.mono fun _ hx ↦ by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hx))

/-- Scalar multiplication on `VarExpLp F p μ`. -/
instance instSMul [NormedField 𝕜] [NormedSpace 𝕜 F] : SMul 𝕜 (VarExpLp F p μ) where
  smul k f := ⟨k • (f : α →ₘ[μ] F), by
    change eVarExpNorm p ⇑(k • (f : α →ₘ[μ] F)) μ < ∞
    rw [eVarExpNorm_congr_ae (AEEqFun.coeFn_smul k (f : α →ₘ[μ] F)),
      eVarExpNorm_const_smul_of_pos (hp_one.out.mono fun _ hx ↦ zero_lt_one.trans_le hx)]
    exact ENNReal.mul_lt_top eNorm_lt_top (eVarExpNorm_lt_top f)⟩

/-- `𝕜`-module structure on `VarExpLp F p μ` inherited from `α →ₘ[μ] F`. -/
instance instModule [NormedField 𝕜] [NormedSpace 𝕜 F] : Module 𝕜 (VarExpLp F p μ) :=
  fast_instance% Function.Injective.module 𝕜 (VarExpLp F p μ).subtype
    Subtype.coe_injective (fun _ _ ↦ rfl)

/-- Representative of `k • f` in `VarExpLp F p μ`. -/
theorem coeFn_smul [NormedField 𝕜] [NormedSpace 𝕜 F] (k : 𝕜) (f : VarExpLp F p μ) :
    ⇑(k • f) =ᵐ[μ] k • ⇑f := AEEqFun.coeFn_smul k (f : α →ₘ[μ] F)

/-- `VarExpLp F p μ` is a normed `𝕜`-vector space for any normed field `𝕜`. -/
instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 F] : NormedSpace 𝕜 (VarExpLp F p μ) where
  norm_smul_le k f := by
    rw [norm_def, norm_def, varExpNorm_def, eVarExpNorm_congr_ae (coeFn_smul k f),
      ← varExpNorm_def, varExpNorm_const_smul_of_pos
        (hp_one.out.mono fun _ hx ↦ zero_lt_one.trans_le hx)]

end VarExpLp

end Interface

end QuotientSpace

section Completeness

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [CompleteSpace F]
  {p : α → ℝ} {μ : Measure α} {hp_meas : Fact (AEMeasurable p μ)}
  {hp_one : Fact (∀ᵐ x ∂μ, 1 ≤ p x)}

private lemma rpow_sum_div_le {N : ℕ} {a r : ℕ → ℝ} {R q : ℝ}
    (hq : 1 ≤ q) (ha : ∀ k, 0 ≤ a k) (hr : ∀ k, 0 < r k) (hR : 0 < R)
    (hsum : ∑ k ∈ Finset.range N, r k ≤ R) :
    ((∑ k ∈ Finset.range N, a k) / R) ^ q ≤
      ∑ k ∈ Finset.range N, (r k / R) * (a k / r k) ^ q := by
  let w : Option (Fin N) → ℝ := fun
    | none => 1 - (∑ k ∈ Finset.range N, r k) / R | some i => r i / R
  let z : Option (Fin N) → ℝ := fun | none => 0 | some i => a i / r i
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), 0 ≤ w o := by
    rintro (_ | i) _; · exact sub_nonneg.2 ((div_le_one hR).2 hsum)
    · exact div_nonneg (hr i).le hR.le
  have hz_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), z o ∈ Ici (0 : ℝ) := by
    rintro (_ | i) _; · exact mem_Ici.2 le_rfl
    · exact mem_Ici.2 (div_nonneg (ha i) (hr i).le)
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin N))), w o = 1 := by
    rw [Fintype.sum_option, ← Finset.sum_div, Fin.sum_univ_eq_sum_range]; exact sub_add_cancel 1 _
  have hc := (convexOn_rpow hq).map_sum_le hw_nn hw_sum hz_nn
  simp only [Fintype.sum_option, smul_eq_mul, w, z, mul_zero, zero_add,
    Real.zero_rpow (zero_lt_one.trans_le hq).ne'] at hc
  have harg : (∑ i : Fin N, r i / R * (a i / r i)) = (∑ k ∈ Finset.range N, a k) / R := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ r k / R * (a k / r k)), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [(hr k).ne', hR.ne']
  rwa [harg, Fin.sum_univ_eq_sum_range (fun k ↦ r k / R * (a k / r k) ^ q) N] at hc

/-- **Riesz–Fischer completeness of variable exponent Lebesgue spaces** `VarExpLp F p μ`. -/
instance VarExpLp.instCompleteSpace : CompleteSpace (VarExpLp F p μ) := by
  have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x := hp_one.out.mono fun _ hx ↦ zero_le_one.trans hx
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) fun x hx ↦ ?_
  let u : ℕ → VarExpLp F p μ := fun n ↦ x (n + 1) - x n
  let r : ℕ → ℝ≥0 := fun n ↦ (1 / 2 : ℝ≥0) ^ n
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
  have hu_le : ∀ n, ∫⁻ a, (‖u n a‖ₑ / r n) ^ p a ∂μ ≤ 1 := fun n ↦ by
    refine (eVarExpNorm_le_coe_iff hp_meas.out hp_nn
      (VarExpLp.aestronglyMeasurable (u n)) (hr_pos n)).1 ?_
    have h := hx n (n + 1) n (Nat.le_succ n) le_rfl
    rw [dist_eq_norm] at h
    rw [← VarExpLp.enorm_def (u n), ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa [u, r] using h.le)
  have hsum_r : ∀ m N, ∑ k ∈ Finset.range N, (r (m + k) : ℝ) ≤ 2 * (r m : ℝ) := fun m N ↦ by
    have hgeom : ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity,
        show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
    calc ∑ k ∈ Finset.range N, (r (m + k) : ℝ)
        = (r m : ℝ) * ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [r, pow_add, mul_comm]
      _ ≤ 2 * (r m : ℝ) := by nlinarith [(r m).coe_nonneg]
  have hpart : ∀ m N,
      ∫⁻ a, ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)) ^ p a ∂μ ≤ 1 := by
    intro m N
    let fterm : ℕ → α → ℝ≥0∞ := fun k a ↦
      ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) * (‖u (m + k) a‖ₑ / r (m + k)) ^ p a
    have hpt : ∀ᵐ a ∂μ,
        ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)) ^ p a ≤
          ∑ k ∈ Finset.range N, fterm k a := by
      filter_upwards [hp_one.out] with a hpa
      have hc := rpow_sum_div_le hpa (fun k ↦ norm_nonneg (u (m + k) a))
        (fun k ↦ NNReal.coe_pos.2 (hr_pos _)) (by positivity) (hsum_r m N)
      have hcoe : (∑ k ∈ Finset.range N, (‖u (m + k) a‖₊ : ℝ≥0∞)) / (2 * (r m : ℝ≥0∞)) =
          ENNReal.ofReal ((∑ k ∈ Finset.range N, ‖u (m + k) a‖) / (2 * (r m : ℝ))) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_sum_of_nonneg
          fun _ _ ↦ norm_nonneg _]
        simp_rw [ofReal_norm, eNorm_eq_nnNorm]
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      rw [hcoe, ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Finset.sum_nonneg
        fun _ _ ↦ norm_nonneg _) (by positivity)) (zero_le_one.trans hpa)]
      refine (ENNReal.ofReal_le_ofReal hc).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [fterm]
      have hden_nn : (0 : ℝ) ≤ (r (m + k) : ℝ) := NNReal.coe_nonneg _
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) hden_nn)
          (zero_le_one.trans hpa),
        ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 (hr_pos (m + k))), ofReal_norm,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_div
          (by positivity)]
    have hm_fterm : ∀ k, AEMeasurable (fterm k) μ := fun k ↦
      (((VarExpLp.aestronglyMeasurable (u (m + k))).eNorm.div_const _).pow
        hp_meas.out).const_mul _
    have hsum_lint : ∫⁻ a, ∑ k ∈ Finset.range N, fterm k a ∂μ =
        ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ a, (‖u (m + k) a‖ₑ / r (m + k)) ^ p a ∂μ := by
      rw [lintegral_finsetSum' _ fun k _ ↦ hm_fterm k]
      exact Finset.sum_congr rfl fun k _ ↦ lintegral_const_mul' _ _ ENNReal.coe_ne_top
    calc ∫⁻ a, ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)) ^ p a ∂μ
        ≤ ∫⁻ a, ∑ k ∈ Finset.range N, fterm k a ∂μ := lintegral_mono_ae hpt
      _ = ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ a, (‖u (m + k) a‖ₑ / r (m + k)) ^ p a ∂μ := hsum_lint
      _ ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) * 1 := by
          gcongr with k _; exact hu_le (m + k)
      _ ≤ 1 := by
          simp only [mul_one, show ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) =
            ((∑ k ∈ Finset.range N, r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
            ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one,
            NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, ← Finset.sum_div]
          exact (div_le_one (by positivity)).2 (by simpa using hsum_r m N)
  have hmeas_part : ∀ m N, AEMeasurable (fun a ↦
      ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)) ^ p a) μ := fun m N ↦ by
    have hsum_m : AEMeasurable
        (fun a ↦ ∑ k ∈ Finset.range N, (‖u (m + k) a‖₊ : ℝ≥0∞)) μ := by
      convert Finset.aemeasurable_sum (Finset.range N) fun k _ ↦
        (VarExpLp.stronglyMeasurable (u (m + k))).nnNorm.measurable.coe_nnreal_ennreal.aemeasurable
      simp only [Finset.sum_apply]
    exact (hsum_m.div_const _).pow hp_meas.out
  have hmono_part : ∀ m, ∀ᵐ a ∂μ, Monotone (fun N ↦
      ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)) ^ p a) := fun m ↦ by
    filter_upwards [hp_nn] with a hpa N₁ N₂ hN
    exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_right
      (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) _) hpa
  have hsup_le : ∀ m, ∫⁻ a, (⨆ N,
      ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)) ^ p a) ∂μ ≤ 1 := fun m ↦ by
    rw [lintegral_iSup' (hmeas_part m) (hmono_part m)]
    exact iSup_le (hpart m)
  have hae_summable_norm : ∀ᵐ a ∂μ, Summable (fun k ↦ ‖u k a‖) := by
    have hsup_ae : ∀ᵐ a ∂μ, (⨆ N,
        ((∑ k ∈ Finset.range N, ‖u (0 + k) a‖₊ : ℝ≥0∞) / (2 * r 0)) ^ p a) < ∞ :=
      ae_lt_top' (AEMeasurable.iSup (hmeas_part 0)) ((hsup_le 0).trans_lt ENNReal.one_lt_top).ne
    filter_upwards [hsup_ae, hp_one.out] with a ha hpa
    lift (⨆ N, ((∑ k ∈ Finset.range N, ‖u (0 + k) a‖₊ : ℝ≥0∞) / (2 * r 0)) ^ p a)
      to ℝ≥0 using ha.ne with B hB
    have hbound : ∀ N, ∑ k ∈ Finset.range N, ‖u k a‖ ≤ (max B 1 : ℝ) * (2 * (r 0 : ℝ)) := by
      intro N
      have hpow_le : (((∑ k ∈ Finset.range N, ‖u k a‖₊ : ℝ≥0∞) / (2 * r 0)) ^ p a) ≤
          (B : ℝ≥0∞) := by
        rw [hB]
        simpa only [zero_add] using le_iSup
          (fun N ↦ ((∑ k ∈ Finset.range N, ‖u (0 + k) a‖₊ : ℝ≥0∞) / (2 * r 0)) ^ p a) N
      have hdiv_le : ((∑ k ∈ Finset.range N, ‖u k a‖₊ : ℝ≥0∞) / (2 * r 0)) ≤ max B 1 := by
        by_contra! hgt
        have h1 : (1 : ℝ≥0∞) < (∑ k ∈ Finset.range N, ‖u k a‖₊ : ℝ≥0∞) / (2 * r 0) :=
          (ENNReal.one_le_coe_iff.2 (le_max_right B 1)).trans_lt hgt
        have hpow_gt : (B : ℝ≥0∞) <
            ((∑ k ∈ Finset.range N, ‖u k a‖₊ : ℝ≥0∞) / (2 * r 0)) ^ p a :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (le_max_left B 1))
            (hgt.trans_le (by
              simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le h1.le hpa))
        exact hpow_gt.not_ge hpow_le
      have hcoe : (∑ k ∈ Finset.range N, ‖u k a‖) / (2 * (r 0 : ℝ)) ≤ max (B : ℝ) 1 := by
        have h' : ((∑ k ∈ Finset.range N, ‖u k a‖₊ : ℝ≥0) / (2 * r 0) : ℝ≥0) ≤ max B 1 := by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_div (by positivity)]
          push_cast
          simpa using hdiv_le
        simpa [NNReal.coe_mul] using NNReal.coe_le_coe.2 h'
      exact (div_le_iff₀ (show (0 : ℝ) < 2 * (r 0 : ℝ) by positivity)).1 hcoe
    exact summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hbound
  have hae_summable : ∀ᵐ a ∂μ, Summable (fun k ↦ u k a) :=
    hae_summable_norm.mono fun _ h ↦ h.of_norm
  let v : α → F := fun a ↦ x 0 a + ∑' k, u k a
  have hv_meas : AEStronglyMeasurable v μ :=
    (VarExpLp.aestronglyMeasurable (x 0)).add <| aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        VarExpLp.aestronglyMeasurable (u k))
      (hae_summable.mono fun a ha ↦ ha.hasSum.tendsto_sum_nat)
  have hae_diff : ∀ m, ∀ᵐ a ∂μ, v a - x m a = ∑' k, u (m + k) a := fun m ↦ by
    have hsum : x m - x 0 = ∑ k ∈ Finset.range m, u k := by
      induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp [u]
    filter_upwards [VarExpLp.coeFn_sub (x m) (x 0),
      VarExpLp.coeFn_finsetSum (Finset.range m) u, VarExpLp.ext_iff.1 hsum, hae_summable]
      with a h1 h2 h3 h4
    simp only [Pi.sub_apply, Finset.sum_apply] at h1 h2
    rw [show v a - x m a = (∑' k, u k a) - (x m a - x 0 a) by dsimp [v]; abel, ← h1, h3, h2,
      ← h4.sum_add_tsum_nat_add m, add_sub_cancel_left]
    simp_rw [add_comm _ m]
  have htail_le : ∀ m, eVarExpNorm p (v - ⇑(x m)) μ ≤ (2 * r m : ℝ≥0) := by
    intro m
    rw [eVarExpNorm_le_coe_iff hp_meas.out hp_nn
      (hv_meas.sub (VarExpLp.aestronglyMeasurable (x m))) (by positivity)]
    refine (lintegral_mono_ae ?_).trans (hsup_le m)
    filter_upwards [hae_diff m, hae_summable_norm, hp_nn] with a hdiff hsum hpa
    have hshift : Summable (fun k ↦ ‖u (m + k) a‖) := by
      simpa only [add_comm m] using (summable_nat_add_iff m).2 hsum
    have hnorm_le : ‖(v - ⇑(x m)) a‖ ≤ ∑' k, ‖u (m + k) a‖ := by
      change ‖v a - x m a‖ ≤ ∑' k, ‖u (m + k) a‖
      rw [hdiff]; exact norm_tsum_le_tsum_norm hshift
    have hsum_enn_eq : ENNReal.ofReal (∑' k, ‖u (m + k) a‖) = ∑' k, (‖u (m + k) a‖₊ : ℝ≥0∞) := by
      rw [← hshift.hasSum.tsum_eq]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hshift).trans
        (by simp [ofReal_norm, eNorm_eq_nnNorm])
    have ht1 : Tendsto (fun N ↦ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)))
        atTop (𝓝 ((∑' k, (‖u (m + k) a‖₊ : ℝ≥0∞)) / (2 * r m))) := by
      have htsum_enn :
          Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (‖u (m + k) a‖₊ : ℝ≥0∞)) atTop
            (𝓝 (∑' k, (‖u (m + k) a‖₊ : ℝ≥0∞))) := by
        have h1 := ENNReal.continuous_ofReal.tendsto (∑' k, ‖u (m + k) a‖) |>.comp
          hshift.hasSum.tendsto_sum_nat
        rw [hsum_enn_eq] at h1
        refine h1.congr' (Eventually.of_forall fun N ↦ ?_)
        dsimp only [Function.comp_def]
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp [ofReal_norm, eNorm_eq_nnNorm]
      exact ENNReal.Tendsto.div_const htsum_enn (Or.inr (by positivity))
    have hpow_lim :
        Tendsto (fun N ↦ (((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)) ^ p a))
          atTop (𝓝 (((∑' k, (‖u (m + k) a‖₊ : ℝ≥0∞)) / (2 * r m)) ^ p a)) :=
      ht1.ennrpow_const (p a)
    have hsum_enn : ‖(v - ⇑(x m)) a‖ₑ ≤ ∑' k, (‖u (m + k) a‖₊ : ℝ≥0∞) :=
      (ofReal_norm ((v - ⇑(x m)) a) ▸ ENNReal.ofReal_le_ofReal hnorm_le).trans_eq hsum_enn_eq
    have hmono_lim :=
      ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hsum_enn (2 * r m)) hpa
    exact hmono_lim.trans (le_of_tendsto' hpow_lim fun N ↦ le_iSup
      (fun N ↦ ((∑ k ∈ Finset.range N, ‖u (m + k) a‖₊ : ℝ≥0∞) / (2 * r m)) ^ p a) N)
  have hv_mem : MemVarExpLp p v μ := by
    have h1 : MemVarExpLp p (v - ⇑(x 0)) μ :=
      memVarExpLp_iff.2 ⟨hv_meas.sub (VarExpLp.aestronglyMeasurable (x 0)),
        (htail_le 0).trans_lt ENNReal.coe_lt_top⟩
    simpa [sub_add_cancel] using h1.add hp_meas.out hp_one.out (VarExpLp.memVarExpLp (x 0))
  let := hp_meas; let := hp_one
  refine ⟨hv_mem.toVarExpLp v, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have htend : Tendsto (fun m : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun m hm ↦ lt_of_le_of_lt ?_ (hN m hm)⟩
  rw [dist_comm, dist_eq_norm, VarExpLp.norm_def, varExpNorm_def,
    eVarExpNorm_congr_ae ((VarExpLp.coeFn_sub _ _).trans
      ((VarExpLp.coeFn_toVarExpLp hv_mem).sub .rfl))]
  simpa [r] using ENNReal.toReal_mono ENNReal.coe_ne_top (htail_le m)

end Completeness

section Witnesses

/-- Positive non-vacuity witness: `VarExpLp ℝ p volume` is nontrivial (`1_{[0, 1]} ≠ 0`) for any
measurable exponent `p ≥ 1` a.e. -/
theorem nontrivial_varExpLp_real (p : ℝ → ℝ) [hp_meas : Fact (AEMeasurable p volume)]
    [hp_one : Fact (∀ᵐ x ∂(volume : Measure ℝ), 1 ≤ p x)] :
    Nontrivial (VarExpLp ℝ p (volume : Measure ℝ)) := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ 1
  have hmod : varExpModular p f (volume : Measure ℝ) ≤ 1 := by
    rw [varExpModular_def]
    have hpt : ∀ᵐ x ∂(volume : Measure ℝ),
        ‖f x‖ₑ ^ p x ≤ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      filter_upwards [hp_one.out] with x hx_p
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [f, hx]
      · simp [f, hx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hx_p)]
    calc ∫⁻ x, ‖f x‖ₑ ^ p x ∂(volume : Measure ℝ)
        ≤ ∫⁻ x, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(volume : Measure ℝ) :=
          lintegral_mono_ae hpt
      _ = 1 := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
          simp [Real.volume_Icc]
  have hmem : MemVarExpLp p f (volume : Measure ℝ) :=
    ⟨(aestronglyMeasurable_const).indicator measurableSet_Icc,
      eVarExpNorm_lt_top_of_varExpModular_lt_top hp_one.out (hmod.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨⟨hmem.toVarExpLp f, 0, fun h ↦ ?_⟩⟩
  have hae : f =ᵐ[volume] (0 : ℝ → ℝ) :=
    (VarExpLp.coeFn_toVarExpLp hmem).symm.trans
      ((VarExpLp.ext_iff.1 h).trans VarExpLp.coeFn_zero)
  have hvol0 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)
    simp only [Set.mem_Icc] at hx
    simp [f, hx.1, hx.2]
  simp [Real.volume_Icc] at hvol0

/-- Negative non-vacuity witness: the nonzero constant function `1 : ℝ → ℝ` fails `MemVarExpLp`
on `(ℝ, volume)` whenever `p x ≤ pPlus` a.e. -/
theorem not_memVarExpLp_const_one_real {p : ℝ → ℝ} {pPlus : ℝ}
    (hp_meas : AEMeasurable p (volume : Measure ℝ))
    (hp_bounds : ∀ᵐ x ∂(volume : Measure ℝ), 1 ≤ p x ∧ p x ≤ pPlus) :
    ¬ MemVarExpLp p (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
  rw [memVarExpLp_iff_varExpModular_lt_top hp_meas le_rfl hp_bounds]
  rintro ⟨_, hlt⟩
  simp [varExpModular_def] at hlt

end Witnesses

section BoundedExponent

variable {α F : Type*} [MeasurableSpace α]

/-- Optional upper-bound typeclass asserting `p : α → ℝ` is `μ`-a.e. measurable, `1 ≤ p x`
`μ`-almost everywhere, and essentially bounded above on `(α, μ)`. -/
class IsBoundedVarExponent (p : α → ℝ) (μ : Measure α) : Prop where
  /-- The exponent function is `μ`-almost everywhere measurable. -/
  aemeasurable : AEMeasurable p μ
  /-- The exponent satisfies `1 ≤ p x` `μ`-almost everywhere. -/
  one_le : ∀ᵐ x ∂μ, 1 ≤ p x
  /-- The exponent is essentially bounded above `μ`-almost everywhere. -/
  bddAbove : ∃ M : ℝ, ∀ᵐ x ∂μ, p x ≤ M

/-- Extract `Fact (AEMeasurable p μ)` from `IsBoundedVarExponent p μ`. -/
instance IsBoundedVarExponent.fact_aemeasurable {p : α → ℝ} {μ : Measure α}
    [hp : IsBoundedVarExponent p μ] : Fact (AEMeasurable p μ) :=
  ⟨hp.aemeasurable⟩

/-- Extract `Fact (∀ᵐ x ∂μ, 1 ≤ p x)` from `IsBoundedVarExponent p μ`. -/
instance IsBoundedVarExponent.fact_one_le {p : α → ℝ} {μ : Measure α}
    [hp : IsBoundedVarExponent p μ] : Fact (∀ᵐ x ∂μ, 1 ≤ p x) :=
  ⟨hp.one_le⟩

/-- Restriction of a measure preserves `IsBoundedVarExponent`. -/
instance IsBoundedVarExponent.restrict {p : α → ℝ} {μ : Measure α} [hp : IsBoundedVarExponent p μ]
    {s : Set α} : IsBoundedVarExponent p (μ.restrict s) :=
  ⟨hp.aemeasurable.restrict, ae_restrict_of_ae hp.one_le,
    let ⟨M, hM⟩ := hp.bddAbove; ⟨M, ae_restrict_of_ae hM⟩⟩

/-- Every constant exponent `c ≥ 1` satisfies `IsBoundedVarExponent`. -/
theorem isBoundedVarExponent_const {c : ℝ} (hc : 1 ≤ c) (μ : Measure α) :
    IsBoundedVarExponent (fun _ : α ↦ c) μ :=
  ⟨aemeasurable_const, Eventually.of_forall fun _ ↦ hc, ⟨c, Eventually.of_forall fun _ ↦ le_rfl⟩⟩

/-- Under `[IsBoundedVarExponent p μ]`, `MemVarExpLp p f μ` is equivalent to `μ`-a.e. strong
measurability together with finite modular `varExpModular p f μ < ∞`. -/
theorem IsBoundedVarExponent.memVarExpLp_iff_varExpModular_lt_top [SeminormedAddCommGroup F]
    {p : α → ℝ} {f : α → F} {μ : Measure α} [hp : IsBoundedVarExponent p μ] :
    MemVarExpLp p f μ ↔ AEStronglyMeasurable f μ ∧ varExpModular p f μ < ∞ :=
  let ⟨M, hM⟩ := hp.bddAbove
  _root_.MeasureTheory.memVarExpLp_iff_varExpModular_lt_top (pMinus := 1) (pPlus := M)
    hp.aemeasurable le_rfl (hp.one_le.and hM)

end BoundedExponent

end MeasureTheory
