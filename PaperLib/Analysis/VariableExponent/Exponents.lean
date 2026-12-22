module

public import PaperLib.Analysis.VariableExponent.Lebesgue
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Variable-Exponent Bounds, Conjugate Exponents, Extended Luxemburg Norms, and Generalized Hölder

Building directly on the canonical variable-exponent Lebesgue carriers (`eVarLpModular`,
`eVarLpNorm`, `varLpNorm`, `MemVarLp`, `VariableLp`, `IsBoundedExponent`, `IsBoundedVarExponent`)
in `PaperLib.Analysis.VariableExponent.Lebesgue`, this module develops:

1. **Admissible bounded variable exponents** (`IsVariableExponent μ p`): essential minimum and
   maximum exponents `eVarExpMin`, `eVarExpMax`, `varExpMin`, `varExpMax` defined via `ℝ≥0∞`,
   bridges to `IsBoundedExponent` and `IsBoundedVarExponent`, and constant-exponent instances.
2. **Conjugate and Nakai–Sawano mixed exponents** (`conjVarExp`, `nakaiSawanoExp`): reciprocal
   identities, involution, stability of `IsVariableExponent`, and exact formulas for `varExpMin`
   and `varExpMax`.
3. **Extended `[ENorm E]` / `ℝ≥0∞` Luxemburg seminorm** (`enormVarLpModular`, `enormVarLpNorm`)
   agreeing with `eVarLpModular` and `eVarLpNorm` on every `SeminormedAddCommGroup`
   (`enormVarLpNorm_eq_eVarLpNorm`), together with indicator restriction, unit-ball and threshold
   equivalences, nullity and a.e. finiteness characterizations, modular-norm comparison bounds,
   `ℝ≥0∞` positive homogeneity, countable `tsum` subadditivity, `varLpSubmodule`, and
   constant-exponent coincidence with `eLpNorm`.
4. **Generalized Hölder inequalities**: the Kováčik–Rákosník generalized Hölder inequality with
   sharp constant `1 + 1 / p_- - 1 / p_+` (`ℝ≥0∞`, `enorm`, and real Bochner forms) and the
   Nakai–Sawano mixed variable-exponent Hölder inequality.
5. **Intended-domain non-vacuity witnesses on `(ℝ, volume)`**: explicit variable exponent
   `p(x) = 2 + 1 / (1 + x^2)` with `p_- = 2` and `p_+ = 3`, together with positive and negative
   `MemVarLp` witnesses.

## Main declarations

* `MeasureTheory.eVarExpMin`, `MeasureTheory.eVarExpMax`, `MeasureTheory.varExpMin`,
  `MeasureTheory.varExpMax`, `MeasureTheory.IsVariableExponent`,
  `MeasureTheory.IsVariableExponent.isBoundedExponent`,
  `MeasureTheory.IsVariableExponent.isBoundedVarExponent`: essential exponent bounds and bridges
  to `IsBoundedExponent` / `IsBoundedVarExponent`.
* `MeasureTheory.conjVarExp`, `MeasureTheory.nakaiSawanoExp`,
  `MeasureTheory.IsVariableExponent.conjVarExp`, `MeasureTheory.IsVariableExponent.nakaiSawanoExp`,
  `MeasureTheory.varExpMin_conjVarExp`, `MeasureTheory.varExpMax_conjVarExp`: pointwise conjugate
  and Nakai–Sawano mixed variable exponents.
* `MeasureTheory.enormVarLpModular`, `MeasureTheory.enormVarLpNorm`,
  `MeasureTheory.enormVarLpModular_eq_eVarLpModular`, `MeasureTheory.enormVarLpNorm_eq_eVarLpNorm`,
  `MeasureTheory.enormVarLpNorm_eq_sInf`, `MeasureTheory.enormVarLpNorm_tsum_le`,
  `MeasureTheory.ae_lt_top_of_enormVarLpNorm_lt_top`,
  `MeasureTheory.eVarLpNorm_indicator_eq_restrict`,
  `MeasureTheory.eVarLpNorm_le_iff`, `MeasureTheory.eVarLpModular_div_eVarLpNorm_le_one`,
  `MeasureTheory.varLpSubmodule`: extended `[ENorm E]` Luxemburg API and `eVarLpNorm` extensions.
* `MeasureTheory.lintegral_mul_le_enormVarLpNorm_mul_conjVarExp`,
  `MeasureTheory.lintegral_enorm_mul_le_eVarLpNorm_mul_conjVarExp`,
  `MeasureTheory.integral_abs_mul_le_varLpNorm_mul_conjVarExp`,
  `MeasureTheory.enormVarLpNorm_enorm_mul_le_nakaiSawanoExp_mul_eLpNorm`,
  `MeasureTheory.eVarLpNorm_mul_le_nakaiSawanoExp_mul_eLpNorm`: Kováčik–Rákosník and Nakai–Sawano
  generalized Hölder inequalities.
* `MeasureTheory.benchmarkVarExp`, `MeasureTheory.isVariableExponent_benchmarkVarExp`,
  `MeasureTheory.varExpMin_benchmarkVarExp`, `MeasureTheory.varExpMax_benchmarkVarExp`,
  `MeasureTheory.exists_memVarLp_and_not_memVarLp_benchmarkVarExp`: non-vacuity witnesses on `ℝ`.

## References

* Ferit Gurbuz, *The boundedness of rough generalized commutators with Lipschitz functions on
  homogeneous variable exponent Herz type spaces*, arXiv:2506.12164 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory


/-! ### 1. Essential Exponent Bounds and Admissible Variable Exponents (`def:varexp-space`) -/

section VariableExponent

variable {α : Type*} [MeasurableSpace α]

/-- Extended essential minimum `essInf (fun x ↦ ENNReal.ofReal (p x)) μ` of an exponent `p`. -/
noncomputable def eVarExpMin (μ : Measure α) (p : α → ℝ) : ℝ≥0∞ :=
  essInf (fun x ↦ ENNReal.ofReal (p x)) μ

/-- Extended essential maximum `essSup (fun x ↦ ENNReal.ofReal (p x)) μ` of an exponent `p`. -/
noncomputable def eVarExpMax (μ : Measure α) (p : α → ℝ) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal (p x)) μ

/-- Essential minimum `(eVarExpMin μ p).toReal` of a variable exponent `p`. -/
noncomputable def varExpMin (μ : Measure α) (p : α → ℝ) : ℝ := (eVarExpMin μ p).toReal

/-- Essential maximum `(eVarExpMax μ p).toReal` of a variable exponent `p`. -/
noncomputable def varExpMax (μ : Measure α) (p : α → ℝ) : ℝ := (eVarExpMax μ p).toReal

/-- A function `p : α → ℝ` is an admissible bounded variable exponent (`p ∈ 𝒫(α, μ)`) if it is
`μ`-almost everywhere measurable and satisfies `1 ≤ eVarExpMin μ p` and `eVarExpMax μ p < ⊤`. -/
@[expose] def IsVariableExponent (μ : Measure α) (p : α → ℝ) : Prop :=
  AEMeasurable p μ ∧ 1 ≤ eVarExpMin μ p ∧ eVarExpMax μ p < ⊤

theorem eVarExpMin_def (μ : Measure α) (p : α → ℝ) :
    eVarExpMin μ p = essInf (fun x ↦ ENNReal.ofReal (p x)) μ := by rfl

theorem eVarExpMax_def (μ : Measure α) (p : α → ℝ) :
    eVarExpMax μ p = essSup (fun x ↦ ENNReal.ofReal (p x)) μ := by rfl

theorem varExpMin_def (μ : Measure α) (p : α → ℝ) :
    varExpMin μ p = (eVarExpMin μ p).toReal := by rfl

theorem varExpMax_def (μ : Measure α) (p : α → ℝ) :
    varExpMax μ p = (eVarExpMax μ p).toReal := by rfl

/-- Characterization of `MeasureTheory.IsVariableExponent`. -/
@[grind =] theorem isVariableExponent_iff {μ : Measure α} {p : α → ℝ} :
    IsVariableExponent μ p ↔ AEMeasurable p μ ∧ 1 ≤ eVarExpMin μ p ∧ eVarExpMax μ p < ⊤ := by rfl

@[simp, grind =] theorem eVarExpMin_zero_measure (p : α → ℝ) : eVarExpMin (0 : Measure α) p = ⊤ :=
  by simp [eVarExpMin_def]

@[simp, grind =] theorem eVarExpMax_zero_measure (p : α → ℝ) : eVarExpMax (0 : Measure α) p = 0 :=
  by simp [eVarExpMax_def]

theorem eVarExpMin_congr_ae {μ : Measure α} {p₁ p₂ : α → ℝ} (h : p₁ =ᵐ[μ] p₂) :
    eVarExpMin μ p₁ = eVarExpMin μ p₂ := essInf_congr_ae (h.mono fun _ hx ↦ by dsimp; rw [hx])

theorem eVarExpMax_congr_ae {μ : Measure α} {p₁ p₂ : α → ℝ} (h : p₁ =ᵐ[μ] p₂) :
    eVarExpMax μ p₁ = eVarExpMax μ p₂ := essSup_congr_ae (h.mono fun _ hx ↦ by dsimp; rw [hx])

theorem varExpMin_congr_ae {μ : Measure α} {p₁ p₂ : α → ℝ} (h : p₁ =ᵐ[μ] p₂) :
    varExpMin μ p₁ = varExpMin μ p₂ := by rw [varExpMin_def, varExpMin_def, eVarExpMin_congr_ae h]

theorem varExpMax_congr_ae {μ : Measure α} {p₁ p₂ : α → ℝ} (h : p₁ =ᵐ[μ] p₂) :
    varExpMax μ p₁ = varExpMax μ p₂ := by rw [varExpMax_def, varExpMax_def, eVarExpMax_congr_ae h]

theorem IsVariableExponent.aemeasurable {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : AEMeasurable p μ := hp.1

theorem IsVariableExponent.one_le_eVarExpMin {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : 1 ≤ eVarExpMin μ p := hp.2.1

theorem IsVariableExponent.eVarExpMax_lt_top {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : eVarExpMax μ p < ⊤ := hp.2.2

/-- Almost-everywhere congruence transfer for `MeasureTheory.IsVariableExponent`. -/
theorem IsVariableExponent.congr_ae {μ : Measure α} {p₁ p₂ : α → ℝ}
    (hp : IsVariableExponent μ p₁) (h : p₁ =ᵐ[μ] p₂) : IsVariableExponent μ p₂ :=
  ⟨hp.1.congr h, eVarExpMin_congr_ae h ▸ hp.2.1, eVarExpMax_congr_ae h ▸ hp.2.2⟩

/-- Restriction of an admissible variable exponent to any subset `S : Set α`. -/
theorem IsVariableExponent.restrict {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) (S : Set α) : IsVariableExponent (μ.restrict S) p :=
  ⟨hp.1.restrict,
    hp.2.1.trans (essInf_antitone_measure Measure.restrict_le_self.absolutelyContinuous),
    (essSup_mono_measure' Measure.restrict_le_self).trans_lt hp.2.2⟩

/-- Reconstructing `eVarExpMax μ p` from `varExpMax μ p` for an admissible variable exponent. -/
theorem IsVariableExponent.ofReal_varExpMax {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : ENNReal.ofReal (varExpMax μ p) = eVarExpMax μ p :=
  ENNReal.ofReal_toReal hp.eVarExpMax_lt_top.ne

/-- Every admissible variable exponent satisfies `1 ≤ p x` `μ`-almost everywhere. -/
theorem IsVariableExponent.ae_one_le {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : ∀ᵐ x ∂μ, 1 ≤ p x := by
  filter_upwards [ae_essInf_le (f := fun x ↦ ENNReal.ofReal (p x)) (μ := μ)] with x hx
  exact ENNReal.one_le_ofReal.mp (hp.one_le_eVarExpMin.trans hx)

/-- Every admissible variable exponent satisfies `0 < p x` `μ`-almost everywhere. -/
theorem IsVariableExponent.ae_pos {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : ∀ᵐ x ∂μ, 0 < p x :=
  hp.ae_one_le.mono fun _ hx ↦ zero_lt_one.trans_le hx

/-- Every admissible variable exponent satisfies `0 ≤ p x` `μ`-almost everywhere. -/
theorem IsVariableExponent.ae_nonneg {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : ∀ᵐ x ∂μ, 0 ≤ p x :=
  hp.ae_pos.mono fun _ hx ↦ hx.le

/-- Every admissible variable exponent satisfies `p x ≤ varExpMax μ p` `μ`-almost everywhere. -/
theorem IsVariableExponent.ae_le_varExpMax {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : ∀ᵐ x ∂μ, p x ≤ varExpMax μ p := by
  filter_upwards [ENNReal.ae_le_essSup (fun x ↦ ENNReal.ofReal (p x))] with x hx
  exact (ENNReal.ofReal_le_iff_le_toReal hp.eVarExpMax_lt_top.ne).mp hx

/-- Under `[NeZero μ]`, `eVarExpMin μ p ≤ eVarExpMax μ p`. -/
theorem eVarExpMin_le_eVarExpMax (μ : Measure α) [NeZero μ] (p : α → ℝ) :
    eVarExpMin μ p ≤ eVarExpMax μ p := by
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  exact Filter.liminf_le_limsup

/-- Under `[NeZero μ]`, an admissible variable exponent has `eVarExpMin μ p < ⊤`. -/
theorem IsVariableExponent.eVarExpMin_lt_top {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) : eVarExpMin μ p < ⊤ :=
  (eVarExpMin_le_eVarExpMax μ p).trans_lt hp.eVarExpMax_lt_top

/-- Reconstructing `eVarExpMin μ p` from `varExpMin μ p` when `[NeZero μ]`. -/
theorem IsVariableExponent.ofReal_varExpMin {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) : ENNReal.ofReal (varExpMin μ p) = eVarExpMin μ p :=
  ENNReal.ofReal_toReal hp.eVarExpMin_lt_top.ne

/-- Under `[NeZero μ]`, an admissible variable exponent satisfies `1 ≤ varExpMin μ p`. -/
theorem IsVariableExponent.one_le_varExpMin {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) : 1 ≤ varExpMin μ p := by
  rw [varExpMin_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono hp.eVarExpMin_lt_top.ne hp.one_le_eVarExpMin

/-- Under `[NeZero μ]`, an admissible exponent satisfies `varExpMin μ p ≤ varExpMax μ p`. -/
theorem IsVariableExponent.varExpMin_le_varExpMax {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) : varExpMin μ p ≤ varExpMax μ p :=
  ENNReal.toReal_mono hp.eVarExpMax_lt_top.ne (eVarExpMin_le_eVarExpMax μ p)

/-- Under `[NeZero μ]`, an admissible variable exponent satisfies `1 ≤ varExpMax μ p`. -/
theorem IsVariableExponent.one_le_varExpMax {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) : 1 ≤ varExpMax μ p :=
  hp.one_le_varExpMin.trans hp.varExpMin_le_varExpMax

/-- Every admissible variable exponent satisfies `varExpMin μ p ≤ p x ∧ p x ≤ varExpMax μ p`
`μ`-almost everywhere. -/
theorem IsVariableExponent.ae_mem_Icc {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : ∀ᵐ x ∂μ, varExpMin μ p ≤ p x ∧ p x ≤ varExpMax μ p := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp
  · filter_upwards [ae_essInf_le (f := fun x ↦ ENNReal.ofReal (p x)) (μ := μ),
      hp.ae_le_varExpMax, hp.ae_nonneg] with x hmin hmax hx0
    exact ⟨(ENNReal.ofReal_le_ofReal_iff hx0).mp (hp.ofReal_varExpMin.symm ▸ hmin), hmax⟩

/-- Almost-everywhere lower bound characterization of `varExpMin μ p` under `[NeZero μ]`. -/
theorem IsVariableExponent.le_varExpMin_iff {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) {c : ℝ} :
    c ≤ varExpMin μ p ↔ ∀ᵐ x ∂μ, c ≤ p x := by
  refine ⟨fun hc ↦ hp.ae_mem_Icc.mono fun _ hx ↦ hc.trans hx.1, fun hc ↦ ?_⟩
  have hle := le_essInf_of_ae_le _ (hc.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
  have hmin0 : 0 ≤ varExpMin μ p := zero_le_one.trans hp.one_le_varExpMin
  rcases le_or_gt c 0 with hc0 | _
  · exact hc0.trans hmin0
  · exact (ENNReal.ofReal_le_ofReal_iff hmin0).mp (hp.ofReal_varExpMin.symm ▸ hle)

/-- Almost-everywhere upper bound characterization of `varExpMax μ p` under `[NeZero μ]`. -/
theorem IsVariableExponent.varExpMax_le_iff {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) {c : ℝ} :
    varExpMax μ p ≤ c ↔ ∀ᵐ x ∂μ, p x ≤ c := by
  refine ⟨fun hc ↦ hp.ae_mem_Icc.mono fun _ hx ↦ hx.2.trans hc, fun hc ↦ ?_⟩
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  obtain ⟨_, hx₀1, hx₀c⟩ := (hp.ae_one_le.and hc).exists
  have hle := essSup_le_of_ae_le _ (hc.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
  exact (ENNReal.ofReal_le_ofReal_iff ((zero_le_one.trans hx₀1).trans hx₀c)).mp
    (hp.ofReal_varExpMax.symm ▸ hle)

/-- Any constant `q ≥ 1` defines an admissible variable exponent `fun _ ↦ q`. -/
theorem isVariableExponent_const (μ : Measure α) {q : ℝ} (hq : 1 ≤ q) :
    IsVariableExponent μ (fun _ ↦ q) := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp [IsVariableExponent]
  · exact ⟨aemeasurable_const, by simp [eVarExpMin_def, ENNReal.one_le_ofReal.mpr hq],
      by simp [eVarExpMax_def]⟩

@[simp] theorem varExpMin_const (μ : Measure α) [NeZero μ] {q : ℝ} (hq : 0 ≤ q) :
    varExpMin μ (fun _ ↦ q) = q := by
  rw [varExpMin_def, eVarExpMin_def, essInf_const', ENNReal.toReal_ofReal hq]

@[simp] theorem varExpMax_const (μ : Measure α) [NeZero μ] {q : ℝ} (hq : 0 ≤ q) :
    varExpMax μ (fun _ ↦ q) = q := by
  rw [varExpMax_def, eVarExpMax_def, essSup_const', ENNReal.toReal_ofReal hq]

end VariableExponent

/-! ### 2. Conjugate and Nakai–Sawano Variable Exponents (`def:varexp-space`) -/

section ConjugateAndNakaiSawano

section Pointwise

variable {α : Type*}

/-- Pointwise Hölder conjugate variable exponent `p'(x) = p(x) / (p(x) - 1)`. -/
@[expose] noncomputable def conjVarExp (p : α → ℝ) (x : α) : ℝ := p x / (p x - 1)

/-- Pointwise Nakai–Sawano mixed variable exponent `q̃(x) = p(x) * q / (q - p(x))`. -/
@[expose] noncomputable def nakaiSawanoExp (p : α → ℝ) (q : ℝ) (x : α) : ℝ := p x * q / (q - p x)

/-- Definitional unfolding of `MeasureTheory.conjVarExp`. -/
theorem conjVarExp_def (p : α → ℝ) : conjVarExp p = fun x ↦ p x / (p x - 1) := by rfl

@[simp, grind =] theorem conjVarExp_apply (p : α → ℝ) (x : α) :
    conjVarExp p x = p x / (p x - 1) := by rfl

/-- Definitional unfolding of `MeasureTheory.nakaiSawanoExp`. -/
theorem nakaiSawanoExp_def (p : α → ℝ) (q : ℝ) :
    nakaiSawanoExp p q = fun x ↦ p x * q / (q - p x) := by rfl

@[simp, grind =] theorem nakaiSawanoExp_apply (p : α → ℝ) (q : ℝ) (x : α) :
    nakaiSawanoExp p q x = p x * q / (q - p x) := by rfl

/-- Pointwise reciprocal Hölder identity `1 / p x + 1 / conjVarExp p x = 1` for `1 < p x`. -/
theorem one_div_add_one_div_conjVarExp {p : α → ℝ} {x : α} (hx : 1 < p x) :
    1 / p x + 1 / conjVarExp p x = 1 := by
  rw [conjVarExp_apply, one_div_div]; field_simp [(zero_lt_one.trans hx).ne']; ring

/-- Strictly greater than `1` bound `1 < conjVarExp p x` whenever `1 < p x`. -/
theorem one_lt_conjVarExp {p : α → ℝ} {x : α} (hx : 1 < p x) : 1 < conjVarExp p x := by
  rw [conjVarExp_apply, one_lt_div (sub_pos.mpr hx)]; linarith

/-- `p x` and `conjVarExp p x` form a `Real.HolderConjugate` pair whenever `1 < p x`. -/
theorem holderConjugate_conjVarExp {p : α → ℝ} {x : α} (hx : 1 < p x) :
    (p x).HolderConjugate (conjVarExp p x) :=
  Real.holderConjugate_iff.mpr ⟨hx, by simpa [one_div] using one_div_add_one_div_conjVarExp hx⟩

/-- Pointwise involution `conjVarExp (conjVarExp p) x = p x` whenever `1 < p x`. -/
theorem conjVarExp_conjVarExp_apply {p : α → ℝ} {x : α} (hx : 1 < p x) :
    conjVarExp (conjVarExp p) x = p x := by
  have hsub : p x - 1 ≠ 0 := (sub_pos.mpr hx).ne'
  have hsub' : p x / (p x - 1) - 1 = 1 / (p x - 1) := by field_simp [hsub]; ring
  rw [conjVarExp_apply, conjVarExp_apply, hsub']; field_simp [hsub]

/-- Pointwise reciprocal Nakai–Sawano identity `1 / q + 1 / nakaiSawanoExp p q x = 1 / p x`. -/
theorem one_div_add_one_div_nakaiSawanoExp {p : α → ℝ} {q : ℝ} {x : α}
    (hp : 0 < p x) (hq : 0 < q) (hpq : p x ≠ q) :
    1 / q + 1 / nakaiSawanoExp p q x = 1 / p x := by
  have hns : nakaiSawanoExp p q x ≠ 0 :=
    div_ne_zero (mul_ne_zero hp.ne' hq.ne') (sub_ne_zero.mpr hpq.symm)
  rw [div_add_div _ _ hq.ne' hns, div_eq_div_iff (mul_ne_zero hq.ne' hns) hp.ne',
    nakaiSawanoExp_apply]
  field_simp [sub_ne_zero.mpr hpq.symm]; ring

/-- Strictly greater than `1` bound `1 < nakaiSawanoExp p q x` when `1 ≤ p x < q`. -/
theorem one_lt_nakaiSawanoExp {p : α → ℝ} {q : ℝ} {x : α} (hp1 : 1 ≤ p x) (hpq : p x < q) :
    1 < nakaiSawanoExp p q x := by
  rw [nakaiSawanoExp_apply, one_lt_div (sub_pos.mpr hpq)]; nlinarith

end Pointwise

section Measurable

variable {α : Type*} [MeasurableSpace α]

private lemma div_sub_one_antitone {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
    t / (t - 1) ≤ s / (s - 1) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hst)) (sub_pos.mpr hs)]; nlinarith

private lemma nakai_mono {q s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htq : t < q) :
    s * q / (q - s) ≤ t * q / (q - t) := by
  have hsq : 0 < q ^ 2 := sq_pos_of_pos ((hs.trans_le hst).trans htq)
  rw [div_le_div_iff₀ (sub_pos.mpr (hst.trans_lt htq)) (sub_pos.mpr htq)]; nlinarith

/-- Almost-everywhere involution `conjVarExp (conjVarExp p) =ᵐ[μ] p` when `1 < varExpMin μ p`. -/
theorem conjVarExp_conjVarExp_ae_eq {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) (hmin : 1 < varExpMin μ p) :
    conjVarExp (conjVarExp p) =ᵐ[μ] p :=
  hp.ae_mem_Icc.mono fun _ hx ↦ conjVarExp_conjVarExp_apply (hmin.trans_le hx.1)

/-- If `p` is an admissible variable exponent with `1 < varExpMin μ p` (`[NeZero μ]`), then
`conjVarExp p` is also an admissible variable exponent. -/
theorem IsVariableExponent.conjVarExp {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) (hmin : 1 < varExpMin μ p) :
    IsVariableExponent μ (MeasureTheory.conjVarExp p) := by
  have hmax : 1 < varExpMax μ p := hmin.trans_le hp.varExpMin_le_varExpMax
  have hlo : 1 < varExpMax μ p / (varExpMax μ p - 1) := by
    rw [one_lt_div (sub_pos.mpr hmax)]; linarith
  have hae := hp.ae_mem_Icc.mono fun _ hx ↦
    (⟨div_sub_one_antitone (hmin.trans_le hx.1) hx.2, div_sub_one_antitone hmin hx.1⟩ :
      varExpMax μ p / (varExpMax μ p - 1) ≤ MeasureTheory.conjVarExp p _ ∧
        MeasureTheory.conjVarExp p _ ≤ varExpMin μ p / (varExpMin μ p - 1))
  exact ⟨hp.aemeasurable.div (hp.aemeasurable.sub_const 1),
    (ENNReal.one_le_ofReal.mpr hlo.le).trans
      (le_essInf_of_ae_le _ (hae.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.1)),
    (essSup_le_of_ae_le (ENNReal.ofReal (varExpMin μ p / (varExpMin μ p - 1)))
      (hae.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.2)).trans_lt ENNReal.ofReal_lt_top⟩

/-- Essential minimum of the conjugate exponent:
`varExpMin μ (conjVarExp p) = varExpMax μ p / (varExpMax μ p - 1)`. -/
theorem varExpMin_conjVarExp {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) (hmin : 1 < varExpMin μ p) :
    varExpMin μ (conjVarExp p) = varExpMax μ p / (varExpMax μ p - 1) := by
  have hp' := hp.conjVarExp hmin
  have hmax : 1 < varExpMax μ p := hmin.trans_le hp.varExpMin_le_varExpMax
  have hlo : 1 < varExpMax μ p / (varExpMax μ p - 1) := by
    rw [one_lt_div (sub_pos.mpr hmax)]; linarith
  have hge : varExpMax μ p / (varExpMax μ p - 1) ≤ varExpMin μ (conjVarExp p) :=
    hp'.le_varExpMin_iff.mpr (hp.ae_mem_Icc.mono fun _ hx ↦
      div_sub_one_antitone (hmin.trans_le hx.1) hx.2)
  have hmin' : 1 < varExpMin μ (conjVarExp p) := hlo.trans_le hge
  have hmax'' : varExpMax μ (conjVarExp (conjVarExp p)) ≤
      varExpMin μ (conjVarExp p) / (varExpMin μ (conjVarExp p) - 1) :=
    (hp'.conjVarExp hmin').varExpMax_le_iff.mpr (hp'.ae_mem_Icc.mono fun _ hx ↦
      div_sub_one_antitone hmin' hx.1)
  rw [varExpMax_congr_ae (conjVarExp_conjVarExp_ae_eq hp hmin)] at hmax''
  have hle := div_sub_one_antitone hmax hmax''
  have hinv := conjVarExp_conjVarExp_apply (p := fun _ : Unit ↦ varExpMin μ (conjVarExp p))
    (x := ()) hmin'
  simp only [conjVarExp_apply] at hinv
  exact le_antisymm (hinv ▸ hle) hge

/-- Essential maximum of the conjugate exponent:
`varExpMax μ (conjVarExp p) = varExpMin μ p / (varExpMin μ p - 1)`. -/
theorem varExpMax_conjVarExp {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) (hmin : 1 < varExpMin μ p) :
    varExpMax μ (conjVarExp p) = varExpMin μ p / (varExpMin μ p - 1) := by
  have hp' := hp.conjVarExp hmin
  have hmax : 1 < varExpMax μ p := hmin.trans_le hp.varExpMin_le_varExpMax
  have hmin' : 1 < varExpMin μ (conjVarExp p) := by
    rw [varExpMin_conjVarExp hp hmin, one_lt_div (sub_pos.mpr hmax)]; linarith
  have h1 := varExpMin_conjVarExp hp' hmin'
  rw [varExpMin_congr_ae (conjVarExp_conjVarExp_ae_eq hp hmin)] at h1
  have hinv := conjVarExp_conjVarExp_apply (p := fun _ : Unit ↦ varExpMax μ (conjVarExp p))
    (x := ()) (hmin'.trans_le hp'.varExpMin_le_varExpMax)
  simp only [conjVarExp_apply] at hinv
  exact hinv.symm.trans (by rw [← h1])

/-- If `p` is an admissible variable exponent and `varExpMax μ p < q` (`[NeZero μ]`), then
`nakaiSawanoExp p q` is also an admissible variable exponent. -/
theorem IsVariableExponent.nakaiSawanoExp {μ : Measure α} [NeZero μ] {p : α → ℝ} {q : ℝ}
    (hp : IsVariableExponent μ p) (hq : varExpMax μ p < q) :
    IsVariableExponent μ (MeasureTheory.nakaiSawanoExp p q) := by
  have hmin_pos : 0 < varExpMin μ p := zero_lt_one.trans_le hp.one_le_varExpMin
  have hq_pos : 0 < q := (zero_lt_one.trans_le hp.one_le_varExpMax).trans hq
  have hlo1 : 1 < varExpMin μ p * q / (q - varExpMin μ p) := by
    rw [one_lt_div (sub_pos.mpr (hp.varExpMin_le_varExpMax.trans_lt hq))]
    linarith [le_mul_of_one_le_left hq_pos.le hp.one_le_varExpMin]
  have hae := hp.ae_mem_Icc.mono fun _ hx ↦
    (⟨nakai_mono hmin_pos hx.1 (hx.2.trans_lt hq),
      nakai_mono (hmin_pos.trans_le hx.1) hx.2 hq⟩ :
      varExpMin μ p * q / (q - varExpMin μ p) ≤ MeasureTheory.nakaiSawanoExp p q _ ∧
        MeasureTheory.nakaiSawanoExp p q _ ≤ varExpMax μ p * q / (q - varExpMax μ p))
  exact ⟨(hp.aemeasurable.mul_const q).div (aemeasurable_const.sub hp.aemeasurable),
    (ENNReal.one_le_ofReal.mpr hlo1.le).trans
      (le_essInf_of_ae_le _ (hae.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.1)),
    (essSup_le_of_ae_le (ENNReal.ofReal (varExpMax μ p * q / (q - varExpMax μ p)))
      (hae.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.2)).trans_lt ENNReal.ofReal_lt_top⟩

end Measurable

end ConjugateAndNakaiSawano


section UpstreamBridges

variable {α : Type*} [MeasurableSpace α]

/-- Every admissible variable exponent on a nonzero measure satisfies `IsBoundedExponent` with
bounds `varExpMin μ p` and `varExpMax μ p`. -/
theorem IsVariableExponent.isBoundedExponent {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) :
    IsBoundedExponent p μ (varExpMin μ p) (varExpMax μ p) :=
  isBoundedExponent_iff.mpr
    ⟨hp.one_le_varExpMin, hp.varExpMin_le_varExpMax, hp.aemeasurable, hp.ae_mem_Icc⟩

/-- Every admissible variable exponent satisfies `IsBoundedVarExponent`. -/
theorem IsVariableExponent.isBoundedVarExponent {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) : IsBoundedVarExponent p μ :=
  ⟨hp.aemeasurable, hp.ae_one_le, ⟨varExpMax μ p, hp.ae_le_varExpMax⟩⟩

end UpstreamBridges

/-! ### 3. Extended `[ENorm E]` Luxemburg Seminorm and `eVarLpNorm` Extensions
(`def:varexp-space`, `thm:varexp-norm-properties`) -/

section ModularAndNorm

variable {α 𝕜 E F : Type*} [MeasurableSpace α]

/-- Extended-codomain variable-exponent modular `∫⁻ x, ‖f x‖ₑ ^ p x ∂μ` for `[ENorm E]`,
coinciding with `MeasureTheory.eVarLpModular` on seminormed additive commutative groups. -/
noncomputable def enormVarLpModular [ENorm E] (p : α → ℝ) (f : α → E) (μ : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ p x ∂μ

/-- Extended-codomain variable-exponent Luxemburg seminorm for `[ENorm E]` (including `ℝ≥0∞`-valued
maximal and potential operators), coinciding with `MeasureTheory.eVarLpNorm` on every
`SeminormedAddCommGroup`. -/
noncomputable def enormVarLpNorm [ENorm E] (p : α → ℝ) (f : α → E) (μ : Measure α) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : 0 < r) (_ : ∫⁻ x, (‖f x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂μ ≤ 1), (r : ℝ≥0∞)

theorem enormVarLpModular_def [ENorm E] (p : α → ℝ) (f : α → E) (μ : Measure α) :
    enormVarLpModular p f μ = ∫⁻ x, ‖f x‖ₑ ^ p x ∂μ := by rfl

theorem enormVarLpNorm_def [ENorm E] (p : α → ℝ) (f : α → E) (μ : Measure α) :
    enormVarLpNorm p f μ =
      ⨅ (r : ℝ≥0) (_ : 0 < r) (_ : ∫⁻ x, (‖f x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂μ ≤ 1), (r : ℝ≥0∞) := by
  rfl

/-- Coincidence of `enormVarLpModular` with upstream `eVarLpModular` on seminormed groups. -/
@[simp] theorem enormVarLpModular_eq_eVarLpModular [SeminormedAddCommGroup E] (p : α → ℝ)
    (u : α → E) (μ : Measure α) : enormVarLpModular p u μ = eVarLpModular p u μ := by
  rw [enormVarLpModular_def, eVarLpModular_def]

/-- Coincidence of `enormVarLpNorm` with upstream `eVarLpNorm` on seminormed groups. -/
@[simp] theorem enormVarLpNorm_eq_eVarLpNorm [SeminormedAddCommGroup E] (p : α → ℝ) (u : α → E)
    (μ : Measure α) : enormVarLpNorm p u μ = eVarLpNorm p u μ := by
  rw [enormVarLpNorm_def, eVarLpNorm_def]

/-- Equivalent `sInf` characterization of `enormVarLpNorm` over `(0, ∞) ⊂ ℝ≥0∞`. -/
theorem enormVarLpNorm_eq_sInf [ENorm E] (p : α → ℝ) (f : α → E) (μ : Measure α) :
    enormVarLpNorm p f μ =
      sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂μ ≤ 1} := by
  rw [enormVarLpNorm_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun η ⟨hη0, hη_top, hint⟩ ↦ ?_
    lift η to ℝ≥0 using hη_top.ne
    exact iInf₂_le_of_le η (ENNReal.coe_pos.mp hη0) (iInf_le _ hint)
  · refine le_iInf₂ fun r hr ↦ le_iInf fun hint ↦ ?_
    exact sInf_le ⟨ENNReal.coe_pos.mpr hr, ENNReal.coe_lt_top, hint⟩

/-- Equivalent `sInf` characterization of upstream `eVarLpNorm` over `(0, ∞) ⊂ ℝ≥0∞`. -/
theorem eVarLpNorm_eq_sInf [SeminormedAddCommGroup E] (p : α → ℝ) (u : α → E) (μ : Measure α) :
    eVarLpNorm p u μ =
      sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ ∫⁻ x, (‖u x‖ₑ / η) ^ p x ∂μ ≤ 1} := by
  rw [← enormVarLpNorm_eq_eVarLpNorm, enormVarLpNorm_eq_sInf]

@[simp, grind =] theorem enormVarLpModular_zero_measure [ENorm E] (p : α → ℝ) (f : α → E) :
    enormVarLpModular p f (0 : Measure α) = 0 := by simp [enormVarLpModular_def]

@[simp, grind =] theorem enormVarLpNorm_zero_measure [ENorm E] (p : α → ℝ) (f : α → E) :
    enormVarLpNorm p f (0 : Measure α) = 0 := by
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add, enormVarLpNorm_eq_sInf]
  exact sInf_le ⟨ENNReal.coe_pos.mpr hε, ENNReal.coe_lt_top, by simp⟩

@[simp, grind =, nolint simpNF]
theorem eVarLpNorm_zero_measure [SeminormedAddCommGroup E]
    (p : α → ℝ) (u : α → E) : eVarLpNorm p u (0 : Measure α) = 0 := by
  rw [← enormVarLpNorm_eq_eVarLpNorm, enormVarLpNorm_zero_measure]

@[simp] theorem enormVarLpNorm_enorm [ENorm E] (p : α → ℝ) (f : α → E) (μ : Measure α) :
    enormVarLpNorm p (fun x ↦ ‖f x‖ₑ) μ = enormVarLpNorm p f μ := by
  simp [enormVarLpNorm_def]

/-- Almost-everywhere `enorm` congruence invariance of `MeasureTheory.enormVarLpNorm`. -/
theorem enormVarLpNorm_congr_enorm_ae [ENorm E] [ENorm F] {p : α → ℝ} {f : α → E} {g : α → F}
    {μ : Measure α} (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) :
    enormVarLpNorm p f μ = enormVarLpNorm p g μ := by
  have hint : ∀ η : ℝ≥0∞, ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂μ = ∫⁻ x, (‖g x‖ₑ / η) ^ p x ∂μ := fun η ↦
    lintegral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])
  simp_rw [enormVarLpNorm_eq_sInf, hint]

/-- Almost-everywhere congruence invariance of `MeasureTheory.enormVarLpNorm`. -/
theorem enormVarLpNorm_congr_ae [ENorm E] {p : α → ℝ} {f g : α → E} {μ : Measure α}
    (hfg : f =ᵐ[μ] g) : enormVarLpNorm p f μ = enormVarLpNorm p g μ :=
  enormVarLpNorm_congr_enorm_ae (hfg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere exponent congruence invariance of `MeasureTheory.enormVarLpNorm`. -/
theorem enormVarLpNorm_congr_exp_ae [ENorm E] {p₁ p₂ : α → ℝ} {f : α → E} {μ : Measure α}
    (hp : p₁ =ᵐ[μ] p₂) : enormVarLpNorm p₁ f μ = enormVarLpNorm p₂ f μ := by
  have hint : ∀ η : ℝ≥0∞, ∫⁻ x, (‖f x‖ₑ / η) ^ p₁ x ∂μ = ∫⁻ x, (‖f x‖ₑ / η) ^ p₂ x ∂μ := fun η ↦
    lintegral_congr_ae (hp.mono fun _ hx ↦ by dsimp only; rw [hx])
  simp_rw [enormVarLpNorm_eq_sInf, hint]

/-- Almost-everywhere exponent congruence invariance of upstream `MeasureTheory.eVarLpNorm`. -/
theorem eVarLpNorm_congr_exp_ae [SeminormedAddCommGroup E] {p₁ p₂ : α → ℝ} {u : α → E}
    {μ : Measure α} (hp : p₁ =ᵐ[μ] p₂) : eVarLpNorm p₁ u μ = eVarLpNorm p₂ u μ := by
  rw [← enormVarLpNorm_eq_eVarLpNorm, ← enormVarLpNorm_eq_eVarLpNorm]
  exact enormVarLpNorm_congr_exp_ae hp

/-- Almost-everywhere monotonicity of `MeasureTheory.enormVarLpNorm` when `0 ≤ p x` `μ`-a.e. -/
theorem enormVarLpNorm_mono_ae [ENorm E] [ENorm F] {p : α → ℝ} {f : α → E} {g : α → F}
    {μ : Measure α} (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x) (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    enormVarLpNorm p f μ ≤ enormVarLpNorm p g μ := by
  rw [enormVarLpNorm_eq_sInf, enormVarLpNorm_eq_sInf]
  refine sInf_le_sInf fun η ⟨hη0, hη_top, hint⟩ ↦ ⟨hη0, hη_top, (lintegral_mono_ae ?_).trans hint⟩
  filter_upwards [hp0, hfg] with x hpx hx
  exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hx η) hpx

/-- The extended Luxemburg seminorm of `0` vanishes whenever `0 < p x` `μ`-almost everywhere. -/
theorem enormVarLpNorm_zero_of_ae_pos [TopologicalSpace E] [ESeminormedAddMonoid E]
    {p : α → ℝ} {μ : Measure α} (hp : ∀ᵐ x ∂μ, 0 < p x) :
    enormVarLpNorm p (0 : α → E) μ = 0 := by
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add, enormVarLpNorm_eq_sInf]
  refine sInf_le ⟨ENNReal.coe_pos.mpr hε, ENNReal.coe_lt_top, ?_⟩
  have hae : (fun x : α ↦ (‖(0 : α → E) x‖ₑ / (ε : ℝ≥0∞)) ^ p x) =ᵐ[μ] fun _ ↦ 0 :=
    hp.mono fun _ hx ↦ by simp [ENNReal.zero_rpow_of_pos hx]
  rw [lintegral_congr_ae hae, lintegral_zero]; exact zero_le_one

/-- The extended Luxemburg seminorm of `0` vanishes for any admissible variable exponent `p`. -/
@[simp, grind =] theorem enormVarLpNorm_zero [TopologicalSpace E] [ESeminormedAddMonoid E]
    {p : α → ℝ} {μ : Measure α} (hp : IsVariableExponent μ p) :
    enormVarLpNorm p (0 : α → E) μ = 0 := enormVarLpNorm_zero_of_ae_pos hp.ae_pos

/-- **Indicator-restriction identity** for `enormVarLpNorm`: for any measurable set `S`,
`enormVarLpNorm p (S.indicator f) μ = enormVarLpNorm p f (μ.restrict S)`. -/
theorem enormVarLpNorm_indicator_eq_restrict [TopologicalSpace E] [ESeminormedAddMonoid E]
    {p : α → ℝ} {μ : Measure α} (hp : IsVariableExponent μ p)
    {S : Set α} (hS : MeasurableSet S) (f : α → E) :
    enormVarLpNorm p (S.indicator f) μ = enormVarLpNorm p f (μ.restrict S) := by
  have hint : ∀ η : ℝ≥0∞, ∫⁻ x, (‖S.indicator f x‖ₑ / η) ^ p x ∂μ =
      ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂(μ.restrict S) := fun η ↦ by
    rw [← lintegral_indicator hS]
    refine lintegral_congr_ae (hp.ae_pos.mono fun x hx ↦ ?_)
    by_cases hxS : x ∈ S <;> simp [hxS, ENNReal.zero_rpow_of_pos hx]
  simp_rw [enormVarLpNorm_eq_sInf, hint]

/-- **Indicator-restriction identity** for upstream `eVarLpNorm`. -/
theorem eVarLpNorm_indicator_eq_restrict [SeminormedAddCommGroup E]
    {p : α → ℝ} {μ : Measure α} (hp : IsVariableExponent μ p)
    {S : Set α} (hS : MeasurableSet S) (u : α → E) :
    eVarLpNorm p (S.indicator u) μ = eVarLpNorm p u (μ.restrict S) := by
  rw [← enormVarLpNorm_eq_eVarLpNorm, ← enormVarLpNorm_eq_eVarLpNorm]
  exact enormVarLpNorm_indicator_eq_restrict hp hS u

/-- **Unit-ball threshold equivalence** for `enormVarLpNorm`: for `0 < η < ⊤` and an admissible
variable exponent `p`, `enormVarLpNorm p f μ ≤ η ↔ ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂μ ≤ 1`. -/
theorem enormVarLpNorm_le_iff [ENorm E] {p : α → ℝ} {μ : Measure α} (hp : IsVariableExponent μ p)
    {f : α → E} {η : ℝ≥0∞} (hη0 : 0 < η) (hη_top : η < ⊤) :
    enormVarLpNorm p f μ ≤ η ↔ ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂μ ≤ 1 := by
  rw [enormVarLpNorm_eq_sInf]
  refine ⟨fun hle ↦ ?_, fun hint ↦ sInf_le ⟨hη0, hη_top, hint⟩⟩
  set B : ℝ := max 1 (varExpMax μ p)
  have hae_B : ∀ᵐ x ∂μ, 1 ≤ p x ∧ p x ≤ B :=
    hp.ae_one_le.and (hp.ae_le_varExpMax.mono fun _ hx ↦ hx.trans (le_max_right _ _))
  have hbound : ∀ r : ℝ, 1 < r →
      ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂μ ≤ ENNReal.ofReal (r ^ B) := fun r hr ↦ by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hof_gt : 1 < ENNReal.ofReal r :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hr
    have hη_lt : η < ENNReal.ofReal r * η :=
      (mul_one η).symm.trans_lt ((ENNReal.mul_lt_mul_right hη0.ne' hη_top.ne hof_gt).trans_eq
        (mul_comm _ _))
    obtain ⟨δ, ⟨_, _, hδ_int⟩, hδ_lt⟩ := sInf_lt_iff.mp (hle.trans_lt hη_lt)
    have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
    have hc_pos : 0 < (r⁻¹) ^ B := Real.rpow_pos_of_pos hrinv_pos B
    have hpt : ∀ᵐ x ∂μ,
        ENNReal.ofReal ((r⁻¹) ^ B) * (‖f x‖ₑ / η) ^ p x ≤ (‖f x‖ₑ / δ) ^ p x := by
      filter_upwards [hae_B] with x ⟨hx1, hxB⟩
      have hx0 : 0 ≤ p x := zero_le_one.trans hx1
      have hdiv : ‖f x‖ₑ / (ENNReal.ofReal r * η) = ENNReal.ofReal r⁻¹ * (‖f x‖ₑ / η) := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hr0).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos hr0, div_eq_mul_inv]; ring
      have hrpow_le : ENNReal.ofReal ((r⁻¹) ^ B) ≤ (ENNReal.ofReal r⁻¹) ^ p x := by
        rw [ENNReal.ofReal_rpow_of_pos hrinv_pos]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_exponent_ge hrinv_pos (inv_le_one_of_one_le₀ hr.le) hxB)
      calc
        ENNReal.ofReal ((r⁻¹) ^ B) * (‖f x‖ₑ / η) ^ p x
          ≤ (ENNReal.ofReal r⁻¹) ^ p x * (‖f x‖ₑ / η) ^ p x := by gcongr
        _ = (‖f x‖ₑ / (ENNReal.ofReal r * η)) ^ p x := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hx0, hdiv]
        _ ≤ (‖f x‖ₑ / δ) ^ p x :=
            ENNReal.rpow_le_rpow (ENNReal.div_le_div_left hδ_lt.le _) hx0
    have hint1 : ENNReal.ofReal ((r⁻¹) ^ B) * ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂μ ≤ 1 :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans_le
        ((lintegral_mono_ae hpt).trans hδ_int)
    have hc_ne0 : ENNReal.ofReal ((r⁻¹) ^ B) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hinv_eq : (ENNReal.ofReal ((r⁻¹) ^ B))⁻¹ = ENNReal.ofReal (r ^ B) := by
      rw [← ENNReal.ofReal_inv_of_pos hc_pos, ← Real.inv_rpow hrinv_pos.le, inv_inv]
    calc
      ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂μ
        = (ENNReal.ofReal ((r⁻¹) ^ B))⁻¹ *
            (ENNReal.ofReal ((r⁻¹) ^ B) * ∫⁻ x, (‖f x‖ₑ / η) ^ p x ∂μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal ((r⁻¹) ^ B))⁻¹ * 1 := by gcongr
      _ = ENNReal.ofReal (r ^ B) := by rw [mul_one, hinv_eq]
  have htend_r : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.continuousAt_rpow_const 1 B (Or.inl one_ne_zero)).tendsto.comp htend_r)
  rw [Real.one_rpow, ENNReal.ofReal_one] at htend
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦
    hbound _ (lt_add_of_pos_right 1 (one_div_pos.mpr (Nat.cast_add_one_pos n))))

/-- **Unit-ball threshold equivalence** for upstream `eVarLpNorm`. -/
theorem eVarLpNorm_le_iff [SeminormedAddCommGroup E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : α → E} {η : ℝ≥0∞} (hη0 : 0 < η) (hη_top : η < ⊤) :
    eVarLpNorm p u μ ≤ η ↔ ∫⁻ x, (‖u x‖ₑ / η) ^ p x ∂μ ≤ 1 := by
  rw [← enormVarLpNorm_eq_eVarLpNorm]
  exact enormVarLpNorm_le_iff hp hη0 hη_top

/-- **Unit-ball characterization** for `enormVarLpNorm`:
`enormVarLpNorm p f μ ≤ 1 ↔ enormVarLpModular p f μ ≤ 1`. -/
theorem enormVarLpNorm_le_one_iff [ENorm E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {f : α → E} :
    enormVarLpNorm p f μ ≤ 1 ↔ enormVarLpModular p f μ ≤ 1 := by
  simpa [enormVarLpModular_def] using enormVarLpNorm_le_iff hp zero_lt_one ENNReal.one_lt_top

/-- **Modular attainment at the extended Luxemburg norm**: when `0 < enormVarLpNorm p f μ < ⊤`,
`∫⁻ x, (‖f x‖ₑ / enormVarLpNorm p f μ) ^ p x ∂μ ≤ 1`. -/
theorem enormVarLpModular_div_enormVarLpNorm_le_one [ENorm E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {f : α → E}
    (h0 : 0 < enormVarLpNorm p f μ) (htop : enormVarLpNorm p f μ < ⊤) :
    ∫⁻ x, (‖f x‖ₑ / enormVarLpNorm p f μ) ^ p x ∂μ ≤ 1 :=
  (enormVarLpNorm_le_iff hp h0 htop).mp le_rfl

/-- **Modular attainment at upstream `eVarLpNorm`**. -/
theorem eVarLpModular_div_eVarLpNorm_le_one [SeminormedAddCommGroup E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : α → E}
    (h0 : 0 < eVarLpNorm p u μ) (htop : eVarLpNorm p u μ < ⊤) :
    ∫⁻ x, (‖u x‖ₑ / eVarLpNorm p u μ) ^ p x ∂μ ≤ 1 :=
  (eVarLpNorm_le_iff hp h0 htop).mp le_rfl

/-- Nullity characterization for `AEMeasurable` nonnegative extended functions `u : α → ℝ≥0∞`. -/
theorem enormVarLpNorm_ennreal_eq_zero_iff {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) :
    enormVarLpNorm p u μ = 0 ↔ u =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ (enormVarLpNorm_congr_ae hae).trans (enormVarLpNorm_zero hp)⟩
  have hmeas_zero : ∀ k : ℕ, μ {x | ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ u x} = 0 := fun k ↦ by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := one_div_pos.mpr (Nat.cast_add_one_pos k)
    by_contra hμ_ne
    have hbound : ∀ m : ℕ, (m : ℝ≥0∞) * μ {x | ENNReal.ofReal ε ≤ u x} ≤ 1 := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      set η : ℝ≥0∞ := ENNReal.ofReal (ε / m)
      have hint : ∫⁻ x, (u x / η) ^ p x ∂μ ≤ 1 :=
        (enormVarLpNorm_le_iff hp (ENNReal.ofReal_pos.mpr (div_pos hε hm_pos))
          ENNReal.ofReal_lt_top).mp (h0.trans_le bot_le)
      have hsub : {x | ENNReal.ofReal ε ≤ u x} ∩ {x | 1 ≤ p x} ⊆
          {x | (m : ℝ≥0∞) ≤ (u x / η) ^ p x} := fun x ⟨hxu, hxp⟩ ↦ by
        have hm_eq : ENNReal.ofReal ε / η = (m : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_div_of_pos (div_pos hε hm_pos), div_div_cancel₀ hε.ne',
            ENNReal.ofReal_natCast]
        have h1 : (m : ℝ≥0∞) ≤ u x / η := hm_eq ▸ ENNReal.div_le_div_right hxu η
        exact (ENNReal.rpow_one (m : ℝ≥0∞)).symm.trans_le
          ((ENNReal.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0))
            hxp).trans (ENNReal.rpow_le_rpow h1 (zero_le_one.trans hxp)))
      calc
        (m : ℝ≥0∞) * μ {x | ENNReal.ofReal ε ≤ u x}
          = (m : ℝ≥0∞) * μ ({x | ENNReal.ofReal ε ≤ u x} ∩ {x | 1 ≤ p x}) := by
            rw [measure_inter_conull (ae_iff.mp hp.ae_one_le)]
        _ ≤ (m : ℝ≥0∞) * μ {x | (m : ℝ≥0∞) ≤ (u x / η) ^ p x} := by gcongr
        _ ≤ ∫⁻ x, (u x / η) ^ p x ∂μ :=
            mul_meas_ge_le_lintegral₀ ((hu.div_const η).pow hp.aemeasurable) m
        _ ≤ 1 := hint
    have hfin : μ {x | ENNReal.ofReal ε ≤ u x} ≠ ⊤ :=
      ((one_mul _).symm.trans_le (by simpa using hbound 1)).trans_lt ENNReal.one_lt_top |>.ne
    lift μ {x | ENNReal.ofReal ε ≤ u x} to ℝ≥0 using hfin with v
    have hv_pos : 0 < (v : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun hv0 ↦ hμ_ne (by simp [hv0]))
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / (v : ℝ))
    have hcoe : ((m * v : ℝ≥0) : ℝ≥0∞) ≤ 1 := by simpa using hbound m
    have hreal : (m : ℝ) * (v : ℝ) ≤ 1 := by exact_mod_cast ENNReal.coe_le_one_iff.mp hcoe
    linarith [(div_lt_iff₀ hv_pos).mp hm]
  have hae_lt : ∀ᵐ x ∂μ, ∀ k : ℕ, u x < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    ae_all_iff.mpr fun k ↦ ae_iff.mpr (by simpa only [not_lt] using hmeas_zero k)
  filter_upwards [hae_lt] with x hx
  change u x = 0
  have htend : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun k ↦ (hx k).le)) bot_le

/-- Every measurable `ℝ≥0∞`-valued function with finite `enormVarLpNorm` is finite `μ`-a.e. -/
theorem ae_lt_top_of_enormVarLpNorm_lt_top {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hfin : enormVarLpNorm p u μ < ⊤) : ∀ᵐ x ∂μ, u x < ⊤ := by
  set η : ℝ≥0∞ := max 1 (enormVarLpNorm p u μ)
  have hη0 : 0 < η := zero_lt_one.trans_le (le_max_left _ _)
  have hη_top : η < ⊤ := max_lt ENNReal.one_lt_top hfin
  have hint : ∫⁻ x, (u x / η) ^ p x ∂μ ≤ 1 :=
    (enormVarLpNorm_le_iff hp hη0 hη_top).mp (le_max_right _ _)
  have hae_fin : ∀ᵐ x ∂μ, (u x / η) ^ p x < ⊤ :=
    ae_lt_top' ((hu.div_const η).pow hp.aemeasurable) (hint.trans_lt ENNReal.one_lt_top).ne
  filter_upwards [hae_fin, hp.ae_pos] with x hxf hpx
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hdiv : u x / η = ⊤ := by rw [htop, ENNReal.top_div_of_ne_top hη_top.ne]
  rw [hdiv, ENNReal.top_rpow_of_pos hpx] at hxf
  exact lt_irrefl ⊤ hxf

/-- Bridge from a finite-norm `ℝ≥0∞`-valued function `u` to upstream `eVarLpNorm` of `u.toReal`. -/
theorem eVarLpNorm_toReal_eq_enormVarLpNorm {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hfin : enormVarLpNorm p u μ < ⊤) :
    eVarLpNorm p (fun x ↦ (u x).toReal) μ = enormVarLpNorm p u μ := by
  rw [← enormVarLpNorm_eq_eVarLpNorm]
  refine enormVarLpNorm_congr_enorm_ae ?_
  filter_upwards [ae_lt_top_of_enormVarLpNorm_lt_top hp hu hfin] with x hx
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne, eNorm_eq_self]

/-- Every measurable `ℝ≥0∞`-valued function with finite `enormVarLpNorm` has `toReal` in upstream
`MemVarLp`. -/
theorem memVarLp_toReal_of_enormVarLpNorm_lt_top {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hfin : enormVarLpNorm p u μ < ⊤) :
    MemVarLp p (fun x ↦ (u x).toReal) μ :=
  ⟨hu.ennreal_toReal.aestronglyMeasurable,
    (eVarLpNorm_toReal_eq_enormVarLpNorm hp hu hfin).trans_lt hfin⟩

/-- **Sharp modular-to-norm upper bound**: if `∫⁻ x, ‖f x‖ₑ ^ p x ∂μ ≤ M` with `1 ≤ M < ⊤`, then
`enormVarLpNorm p f μ ≤ M ^ (1 / varExpMin μ p)`. -/
theorem enormVarLpNorm_le_rpow_of_modular_le [ENorm E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {f : α → E} {M : ℝ≥0∞}
    (hmod : ∫⁻ x, ‖f x‖ₑ ^ p x ∂μ ≤ M) (hM1 : 1 ≤ M) (hM_top : M < ⊤) :
    enormVarLpNorm p f μ ≤ M ^ (1 / varExpMin μ p) := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp
  have hpmin_pos : 0 < varExpMin μ p := zero_lt_one.trans_le hp.one_le_varExpMin
  have hexp_pos : 0 < 1 / varExpMin μ p := div_pos one_pos hpmin_pos
  set η : ℝ≥0∞ := M ^ (1 / varExpMin μ p)
  have hη1 : 1 ≤ η := ENNReal.one_le_rpow hM1 hexp_pos
  rw [enormVarLpNorm_le_iff hp (zero_lt_one.trans_le hη1)
    (ENNReal.rpow_lt_top_of_nonneg hexp_pos.le hM_top.ne)]
  have hpt : ∀ᵐ x ∂μ, (‖f x‖ₑ / η) ^ p x ≤ M⁻¹ * ‖f x‖ₑ ^ p x := by
    filter_upwards [hp.ae_mem_Icc] with x hx
    have hpow : (η⁻¹) ^ p x ≤ M⁻¹ :=
      (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.mpr hη1) hx.1).trans_eq
        (by rw [ENNReal.inv_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hpmin_pos.ne',
          ENNReal.rpow_one])
    rw [div_eq_mul_inv, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (hpmin_pos.le.trans hx.1)]
    gcongr
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hM1).ne')]
  exact (mul_le_mul_right hmod M⁻¹).trans_eq
    (ENNReal.inv_mul_cancel (zero_lt_one.trans_le hM1).ne' hM_top.ne)

/-- **Sharp modular-to-norm upper bound** for upstream `eVarLpNorm`. -/
theorem eVarLpNorm_le_rpow_of_modular_le [SeminormedAddCommGroup E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : α → E} {M : ℝ≥0∞}
    (hmod : ∫⁻ x, ‖u x‖ₑ ^ p x ∂μ ≤ M) (hM1 : 1 ≤ M) (hM_top : M < ⊤) :
    eVarLpNorm p u μ ≤ M ^ (1 / varExpMin μ p) := by
  rw [← enormVarLpNorm_eq_eVarLpNorm]
  exact enormVarLpNorm_le_rpow_of_modular_le hp hmod hM1 hM_top

/-- **Modular-to-norm linear bound**: if `∫⁻ x, ‖f x‖ₑ ^ p x ∂μ ≤ M` with `1 ≤ M < ⊤`, then
`enormVarLpNorm p f μ ≤ M`. -/
theorem enormVarLpNorm_le_of_modular_le [ENorm E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {f : α → E} {M : ℝ≥0∞}
    (hmod : ∫⁻ x, ‖f x‖ₑ ^ p x ∂μ ≤ M) (hM1 : 1 ≤ M) (hM_top : M < ⊤) :
    enormVarLpNorm p f μ ≤ M := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp
  exact (enormVarLpNorm_le_rpow_of_modular_le hp hmod hM1 hM_top).trans
    ((ENNReal.rpow_le_rpow_of_exponent_le hM1
      (div_le_one_of_le₀ hp.one_le_varExpMin (zero_le_one.trans hp.one_le_varExpMin))).trans_eq
      (ENNReal.rpow_one M))

/-- **Modular-to-norm linear bound** for upstream `eVarLpNorm`. -/
theorem eVarLpNorm_le_of_modular_le [SeminormedAddCommGroup E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : α → E} {M : ℝ≥0∞}
    (hmod : ∫⁻ x, ‖u x‖ₑ ^ p x ∂μ ≤ M) (hM1 : 1 ≤ M) (hM_top : M < ⊤) :
    eVarLpNorm p u μ ≤ M := by
  rw [← enormVarLpNorm_eq_eVarLpNorm]
  exact enormVarLpNorm_le_of_modular_le hp hmod hM1 hM_top

/-- Finiteness of the modular implies finiteness of `enormVarLpNorm`. -/
theorem enormVarLpNorm_lt_top_of_modular_lt_top [ENorm E] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {f : α → E} (hmod : enormVarLpModular p f μ < ⊤) :
    enormVarLpNorm p f μ < ⊤ := by
  have hmax_lt : max 1 (enormVarLpModular p f μ) < ⊤ := max_lt ENNReal.one_lt_top hmod
  exact (enormVarLpNorm_le_of_modular_le hp (le_max_right _ _) (le_max_left _ _) hmax_lt).trans_lt
    hmax_lt

/-- **Positive homogeneity on `ℝ≥0∞`**: for `c ≠ ⊤`,
`enormVarLpNorm p (fun x ↦ c * u x) μ = c * enormVarLpNorm p u μ`. -/
theorem enormVarLpNorm_const_mul {p : α → ℝ} {μ : Measure α} (hp : IsVariableExponent μ p)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (u : α → ℝ≥0∞) :
    enormVarLpNorm p (fun x ↦ c * u x) μ = c * enormVarLpNorm p u μ := by
  rcases eq_or_ne c 0 with rfl | hc0
  · have h0 : (fun x ↦ (0 : ℝ≥0∞) * u x) = 0 := by ext; simp
    rw [h0, zero_mul, enormVarLpNorm_zero hp]
  · have hscale : ∀ {d : ℝ≥0∞}, d ≠ 0 → d ≠ ⊤ → ∀ v : α → ℝ≥0∞,
        enormVarLpNorm p (fun x ↦ d * v x) μ ≤ d * enormVarLpNorm p v μ := fun {d} hd0 hd_top v ↦ by
      rw [← ENNReal.inv_mul_le_iff hd0 hd_top]
      conv_rhs => rw [enormVarLpNorm_eq_sInf]
      refine le_sInf fun η ⟨hη0, hη_top, hint⟩ ↦ ?_
      have hdiv : ∀ x, ‖d * v x‖ₑ / (d * η) = ‖v x‖ₑ / η := fun x ↦ by
        simp only [eNorm_eq_self, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hd0) (Or.inl hd_top)]
        calc
          d * v x * (d⁻¹ * η⁻¹) = (d * d⁻¹) * (v x * η⁻¹) := by ring
          _ = v x * η⁻¹ := by rw [ENNReal.mul_inv_cancel hd0 hd_top, one_mul]
      have hle_sInf : enormVarLpNorm p (fun x ↦ d * v x) μ ≤ d * η := by
        rw [enormVarLpNorm_eq_sInf]
        exact sInf_le ⟨ENNReal.mul_pos hd0 hη0.ne', ENNReal.mul_lt_top hd_top.lt_top hη_top,
          by simpa only [hdiv] using hint⟩
      exact (mul_le_mul_right hle_sInf d⁻¹).trans_eq
        (by rw [← mul_assoc, ENNReal.inv_mul_cancel hd0 hd_top, one_mul])
    refine le_antisymm (hscale hc0 hc u) ?_
    have hstep := hscale (ENNReal.inv_ne_zero.mpr hc) (ENNReal.inv_ne_top.mpr hc0)
      (fun x ↦ c * u x)
    have heq : (fun x ↦ c⁻¹ * (c * u x)) = u := by
      ext x; rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
    rw [heq] at hstep
    exact (mul_le_mul_right hstep c).trans_eq
      (by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul])

private lemma ennreal_tsum_mul_rpow_le {ι : Type*} (w z : ι → ℝ≥0∞) (hw : ∑' i, w i ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) :
    (∑' i, w i * z i) ^ q ≤ ∑' i, w i * z i ^ q := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  have hq0 : 0 < q := zero_lt_one.trans hq1
  set T : ℝ≥0∞ := ∑' i, w i * z i
  rcases eq_or_ne T 0 with hT0 | hT0
  · simp [hT0, ENNReal.zero_rpow_of_pos hq0]
  rcases eq_or_ne T ⊤ with hT_top | hT_fin
  · rw [show T ^ q = ⊤ by rw [hT_top, ENNReal.top_rpow_of_pos hq0]]
    by_contra! hlt
    have hle_i : ∀ i, w i * z i ≤ w i + w i * z i ^ q := fun i ↦ by
      rcases le_or_gt (z i) 1 with hzi | hzi
      · exact (mul_le_mul_right hzi (w i)).trans ((mul_one _).trans_le le_self_add)
      · have hpow := (ENNReal.rpow_one (z i)).symm.trans_le
          (ENNReal.rpow_le_rpow_of_exponent_le hzi.le hq)
        exact (mul_le_mul_right hpow (w i)).trans le_add_self
    have hsum : T ≤ (∑' i, w i) + ∑' i, w i * z i ^ q := by
      simpa [tsum_add] using tsum_le_tsum hle_i
    have hlt_top : T < ⊤ :=
      hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨hw.trans_lt ENNReal.one_lt_top, hlt⟩)
    exact lt_irrefl _ (hT_top ▸ hlt_top)
  set q' : ℝ := q / (q - 1)
  have hpq : q.HolderConjugate q' :=
    holderConjugate_conjVarExp (p := fun _ : Unit ↦ q) (x := ()) hq1
  have hq_ofReal0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hTq0 : T ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hT0) hT_fin).ne'
  have hTq_fin : T ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le hT_fin
  have hpt : ∀ i, w i * (z i * T⁻¹) ≤
      (w i * z i ^ q) * ((T ^ q)⁻¹ * (ENNReal.ofReal q)⁻¹) +
        w i * (ENNReal.ofReal q')⁻¹ := fun i ↦ by
    have hy := ENNReal.young_inequality (z i / T) 1 hpq
    simp only [mul_one, ENNReal.one_rpow, div_eq_mul_inv] at hy
    have hmul : w i * (z i * T⁻¹) ≤
        w i * ((z i * T⁻¹) ^ q * (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal q')⁻¹) := by
      simpa [one_mul] using mul_le_mul_right hy (w i)
    rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.inv_rpow] at hmul
    simpa [mul_assoc] using hmul
  have hsum := tsum_le_tsum hpt
  have hlhs : ∑' i, w i * (z i * T⁻¹) = 1 := by
    simp_rw [← mul_assoc]; rw [ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hT0 hT_fin]
  rw [hlhs, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right] at hsum
  have hsum' : (1 : ℝ≥0∞) ≤
      (∑' i, w i * z i ^ q) * ((T ^ q)⁻¹ * (ENNReal.ofReal q)⁻¹) + 1 * (ENNReal.ofReal q')⁻¹ :=
    hsum.trans (by gcongr)
  have hrec : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal q')⁻¹ = 1 := by
    rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hpq.symm.pos.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  rw [one_mul, ← hrec, add_comm (ENNReal.ofReal q)⁻¹] at hsum'
  have hcancel : (ENNReal.ofReal q)⁻¹ ≤
      (∑' i, w i * z i ^ q) * ((T ^ q)⁻¹ * (ENNReal.ofReal q)⁻¹) :=
    (ENNReal.add_le_add_iff_left
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne')).mp
      (by simpa [add_comm] using hsum')
  have hmul_q : (ENNReal.ofReal q)⁻¹ * ENNReal.ofReal q ≤
      ((∑' i, w i * z i ^ q) * ((T ^ q)⁻¹ * (ENNReal.ofReal q)⁻¹)) * ENNReal.ofReal q := by gcongr
  rw [ENNReal.inv_mul_cancel hq_ofReal0 ENNReal.ofReal_ne_top, mul_assoc, mul_assoc,
    ENNReal.inv_mul_cancel hq_ofReal0 ENNReal.ofReal_ne_top, mul_one] at hmul_q
  have hmul_T : 1 * T ^ q ≤ ((∑' i, w i * z i ^ q) * (T ^ q)⁻¹) * T ^ q := by gcongr
  rwa [one_mul, mul_assoc, ENNReal.inv_mul_cancel hTq0 hTq_fin, mul_one] at hmul_T

/-- **Countable subadditivity (`tsum`) of the extended variable-exponent Luxemburg seminorm.** -/
theorem enormVarLpNorm_tsum_le {ι : Type*} [Countable ι] {p : α → ℝ} {μ : Measure α}
    (hp : IsVariableExponent μ p) {u : ι → α → ℝ≥0∞} (hu : ∀ i, AEMeasurable (u i) μ) :
    enormVarLpNorm p (fun x ↦ ∑' i, u i x) μ ≤ ∑' i, enormVarLpNorm p (u i) μ := by
  set a : ι → ℝ≥0∞ := fun i ↦ enormVarLpNorm p (u i) μ
  set S : ℝ≥0∞ := ∑' i, a i
  rcases eq_or_ne S ⊤ with hS_top | hS_fin
  · simp [S, a, hS_top]
  rcases eq_or_ne S 0 with hS0 | hS0
  · have hu0 : ∀ᵐ x ∂μ, ∀ i, u i x = 0 :=
      ae_all_iff.mpr fun i ↦
        (enormVarLpNorm_ennreal_eq_zero_iff hp (hu i)).mp (tsum_eq_zero_iff.mp hS0 i)
    have hsum0 : (fun x ↦ ∑' i, u i x) =ᵐ[μ] 0 := hu0.mono fun _ hx ↦ by simp [hx]
    rw [enormVarLpNorm_congr_ae hsum0, enormVarLpNorm_zero hp]
    exact bot_le
  rw [enormVarLpNorm_le_iff hp (pos_iff_ne_zero.mpr hS0) hS_fin.lt_top]
  set w : ι → ℝ≥0∞ := fun i ↦ a i / S
  have hw_sum : ∑' i, w i = 1 := by
    simp only [w, div_eq_mul_inv]; rw [ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hS0 hS_fin]
  have ha_fin : ∀ i, a i < ⊤ := fun i ↦ (le_tsum a i).trans_lt hS_fin.lt_top
  let z : ι → α → ℝ≥0∞ := fun i x ↦ if a i = 0 then 0 else u i x / a i
  have hae_zero : ∀ᵐ x ∂μ, ∀ i, a i = 0 → u i x = 0 := ae_all_iff.mpr fun i ↦ by
    by_cases hai : a i = 0
    · exact ((enormVarLpNorm_ennreal_eq_zero_iff hp (hu i)).mp hai).mono fun _ hx _ ↦ hx
    · exact Eventually.of_forall fun _ h ↦ (hai h).elim
  have hpt : ∀ᵐ x ∂μ, ((∑' i, u i x) / S) ^ p x ≤ ∑' i, w i * (z i x) ^ p x := by
    filter_upwards [hp.ae_one_le, hae_zero] with x hpx hzx
    have hterm : ∀ i, u i x * S⁻¹ = w i * z i x := fun i ↦ by
      by_cases hai : a i = 0
      · simp [w, z, hai, hzx i hai]
      · simp only [w, z, hai, ↓reduceIte, div_eq_mul_inv]
        calc
          u i x * S⁻¹ = (a i * (a i)⁻¹) * (u i x * S⁻¹) := by
            rw [ENNReal.mul_inv_cancel hai (ha_fin i).ne, one_mul]
          _ = a i * S⁻¹ * (u i x * (a i)⁻¹) := by ring
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, tsum_congr hterm]
    exact ennreal_tsum_mul_rpow_le w (fun i ↦ z i x) hw_sum.le hpx
  have hm_term : ∀ i, AEMeasurable (fun x ↦ w i * (z i x) ^ p x) μ := fun i ↦ by
    by_cases hai : a i = 0
    · simp [w, hai, aemeasurable_const]
    · simp only [z, hai, ↓reduceIte]
      exact (((hu i).div_const (a i)).pow hp.aemeasurable).const_mul (w i)
  have hint_z : ∀ i, ∫⁻ x, (z i x) ^ p x ∂μ ≤ 1 := fun i ↦ by
    by_cases hai : a i = 0
    · have hae0 : (fun x ↦ (z i x) ^ p x) =ᵐ[μ] fun _ ↦ 0 :=
        hp.ae_pos.mono fun _ hx ↦ by simp [z, hai, ENNReal.zero_rpow_of_pos hx]
      rw [lintegral_congr_ae hae0, lintegral_zero]
      exact zero_le_one
    · simp only [z, hai, ↓reduceIte]
      simpa [eNorm_eq_self] using
        enormVarLpModular_div_enormVarLpNorm_le_one hp (pos_iff_ne_zero.mpr hai) (ha_fin i)
  refine (lintegral_mono_ae (by simpa [eNorm_eq_self] using hpt)).trans ?_
  rw [lintegral_tsum hm_term]
  have hw_fin : ∀ i, w i ≠ ⊤ := fun i ↦
    ((le_tsum w i).trans hw_sum.le).trans_lt ENNReal.one_lt_top |>.ne
  calc
    ∑' i, ∫⁻ x, w i * (z i x) ^ p x ∂μ
      = ∑' i, w i * ∫⁻ x, (z i x) ^ p x ∂μ :=
        tsum_congr fun i ↦ lintegral_const_mul' (w i) _ (hw_fin i)
    _ ≤ ∑' i, w i * 1 := tsum_le_tsum fun i ↦ by have := hint_z i; gcongr
    _ = 1 := by simpa using hw_sum

/-- **Triangle inequality on `ℝ≥0∞`-valued functions** for `MeasureTheory.enormVarLpNorm`. -/
theorem enormVarLpNorm_add_le_ennreal {p : α → ℝ} {μ : Measure α} (hp : IsVariableExponent μ p)
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    enormVarLpNorm p (fun x ↦ u x + v x) μ ≤ enormVarLpNorm p u μ + enormVarLpNorm p v μ := by
  let fam : Bool → α → ℝ≥0∞ := fun b x ↦ if b then u x else v x
  have hfam : ∀ b, AEMeasurable (fam b) μ := fun b ↦ by cases b <;> simpa [fam]
  simpa [fam, tsum_bool, add_comm] using enormVarLpNorm_tsum_le hp hfam

/-- Closure of upstream `MemVarLp` under measurable set indicator truncation. -/
theorem MemVarLp.indicator [SeminormedAddCommGroup E] {p : α → ℝ} {f : α → E} {μ : Measure α}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S) (hf : MemVarLp p f μ) :
    MemVarLp p (S.indicator f) μ :=
  ⟨hf.1.indicator hS,
    (eVarLpNorm_mono_ae hp.ae_nonneg
      (Eventually.of_forall fun x ↦ eNorm_indicator_le_eNorm_self (s := S) f x)).trans_lt hf.2⟩

variable (𝕜 E) in
/-- `MemVarLp p · μ` packaged as a `𝕜`-submodule of `α → E`. -/
def varLpSubmodule [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : α → ℝ} {μ : Measure α} (hp : IsVariableExponent μ p) : Submodule 𝕜 (α → E) where
  carrier := {f | MemVarLp p f μ}
  zero_mem' := MemVarLp.zero hp.ae_pos
  add_mem' hf hg := by
    obtain rfl | _ := eq_zero_or_neZero μ
    · exact memVarLp_iff.mpr ⟨hf.1.add hg.1, by simp⟩
    · exact hf.add hp.isBoundedExponent hg
  smul_mem' c _ hf := hf.const_smul hp.ae_pos c

@[simp] theorem mem_varLpSubmodule_iff [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : α → ℝ} {μ : Measure α} (hp : IsVariableExponent μ p) {f : α → E} :
    f ∈ varLpSubmodule 𝕜 E hp ↔ MemVarLp p f μ := by rfl

/-- **Constant-exponent coincidence (`eLpNorm'`)** for `enormVarLpNorm`: for `1 ≤ q`,
`enormVarLpNorm (fun _ ↦ q) f μ = eLpNorm' f q μ`. -/
theorem enormVarLpNorm_const_eq_eLpNorm' [ENorm E] {q : ℝ} (hq : 1 ≤ q) (f : α → E)
    (μ : Measure α) : enormVarLpNorm (fun _ ↦ q) f μ = eLpNorm' f q μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hcond : ∀ {η : ℝ≥0∞}, 0 < η → η < ⊤ →
      (∫⁻ x, (‖f x‖ₑ / η) ^ q ∂μ ≤ 1 ↔ eLpNorm' f q μ ≤ η) := fun {η} hη0 hη_top ↦ by
    have hηq0 : η ^ q ≠ 0 := (ENNReal.rpow_pos hη0 hη_top.ne).ne'
    have hηq_top : η ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le hη_top.ne
    have hfn : ∀ x, (‖f x‖ₑ / η) ^ q = (η ^ q)⁻¹ * ‖f x‖ₑ ^ q := fun x ↦ by
      rw [ENNReal.div_rpow_of_nonneg _ _ hq0.le, div_eq_mul_inv, mul_comm]
    simp_rw [hfn, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hηq0),
      lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq0, ENNReal.inv_mul_le_iff hηq0 hηq_top,
      mul_one, ENNReal.rpow_le_rpow_iff hq0]
  rw [enormVarLpNorm_eq_sInf]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_)
    (le_sInf fun η ⟨hη0, hη_top, hint⟩ ↦ (hcond hη0 hη_top).mp hint)
  have hη0 : 0 < eLpNorm' f q μ + (ε : ℝ≥0∞) := lt_of_lt_of_le (ENNReal.coe_pos.mpr hε) le_add_self
  have hη_top : eLpNorm' f q μ + (ε : ℝ≥0∞) < ⊤ := ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.coe_lt_top⟩
  exact sInf_le ⟨hη0, hη_top, (hcond hη0 hη_top).mpr le_self_add⟩

/-- **Constant-exponent coincidence (`eLpNorm`)** for `enormVarLpNorm`: for `1 ≤ q` and
`AEStronglyMeasurable f μ`, `enormVarLpNorm (fun _ ↦ q) f μ = eLpNorm f (ENNReal.ofReal q) μ`. -/
theorem enormVarLpNorm_const_eq_eLpNorm [TopologicalSpace E] [ENorm E] {q : ℝ} (hq : 1 ≤ q)
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    enormVarLpNorm (fun _ ↦ q) f μ = eLpNorm f (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq0.le, enormVarLpNorm_const_eq_eLpNorm' hq]

/-- **Constant-exponent coincidence (`eLpNorm`)** for upstream `eVarLpNorm`. -/
theorem eVarLpNorm_const_eq_eLpNorm [SeminormedAddCommGroup E] {q : ℝ} (hq : 1 ≤ q)
    {u : α → E} {μ : Measure α} (hu : AEStronglyMeasurable u μ) :
    eVarLpNorm (fun _ ↦ q) u μ = eLpNorm u (ENNReal.ofReal q) μ :=
  eVarLpNorm_const hq hu

/-- **Constant-exponent membership equivalence** for upstream `MemVarLp`. -/
theorem memVarLp_const_iff [SeminormedAddCommGroup E] {q : ℝ} (hq : 1 ≤ q)
    {u : α → E} {μ : Measure α} :
    MemVarLp (fun _ ↦ q) u μ ↔ MemLp u (ENNReal.ofReal q) μ :=
  memVarLp_const_iff_memLp hq

end ModularAndNorm

/-! ### 4. Generalized Hölder Inequalities
(`thm:varexp-kovacik-rakosnik-holder`, `thm:varexp-nakai-sawano-holder`) -/

section HolderInequalities

variable {α E F : Type*} [MeasurableSpace α]

/-- **Kováčik–Rákosník generalized Hölder inequality (`ℝ≥0∞` form)**: for `[NeZero μ]` and an
admissible variable exponent `p` with `1 < varExpMin μ p`,
`∫⁻ x, u x * v x ∂μ ≤ (1 + 1 / p_- - 1 / p_+) * enormVarLpNorm p u μ *
  enormVarLpNorm (conjVarExp p) v μ`.
-/
theorem lintegral_mul_le_enormVarLpNorm_mul_conjVarExp {μ : Measure α} [NeZero μ]
    {p : α → ℝ} (hp : IsVariableExponent μ p) (hmin : 1 < varExpMin μ p)
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    ∫⁻ x, u x * v x ∂μ ≤
      ENNReal.ofReal (1 + 1 / varExpMin μ p - 1 / varExpMax μ p) *
        enormVarLpNorm p u μ * enormVarLpNorm (conjVarExp p) v μ := by
  have hp' := hp.conjVarExp hmin
  set A := enormVarLpNorm p u μ
  set B := enormVarLpNorm (conjVarExp p) v μ
  set rp : ℝ := 1 + 1 / varExpMin μ p - 1 / varExpMax μ p
  have hrp1 : 1 ≤ rp := by
    have := one_div_le_one_div_of_le (zero_lt_one.trans hmin) hp.varExpMin_le_varExpMax
    dsimp [rp]; linarith
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hu0 := (enormVarLpNorm_ennreal_eq_zero_iff hp hu).mp hA0
    rw [lintegral_congr_ae (hu0.mono fun _ hx ↦ by simp [hx] :
      (fun x ↦ u x * v x) =ᵐ[μ] fun _ ↦ 0), lintegral_zero]
    exact bot_le
  rcases eq_or_ne B 0 with hB0 | hB0
  · have hv0 := (enormVarLpNorm_ennreal_eq_zero_iff hp' hv).mp hB0
    rw [lintegral_congr_ae (hv0.mono fun _ hx ↦ by simp [hx] :
      (fun x ↦ u x * v x) =ᵐ[μ] fun _ ↦ 0), lintegral_zero]
    exact bot_le
  have hrp_ne0 : ENNReal.ofReal rp ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hrp1)).ne'
  rcases eq_or_ne A ⊤ with hA_top | hA_fin
  · rw [hA_top, ENNReal.mul_top hrp_ne0, ENNReal.top_mul hB0]; exact le_top
  rcases eq_or_ne B ⊤ with hB_top | hB_fin
  · rw [hB_top, ENNReal.mul_top (mul_ne_zero hrp_ne0 hA0)]; exact le_top
  have hint_u : ∫⁻ x, (u x / A) ^ p x ∂μ ≤ 1 := by
    simpa [eNorm_eq_self] using
      enormVarLpModular_div_enormVarLpNorm_le_one hp (pos_iff_ne_zero.mpr hA0) hA_fin.lt_top
  have hint_v : ∫⁻ x, (v x / B) ^ conjVarExp p x ∂μ ≤ 1 := by
    simpa [eNorm_eq_self] using
      enormVarLpModular_div_enormVarLpNorm_le_one hp' (pos_iff_ne_zero.mpr hB0) hB_fin.lt_top
  have hpt : ∀ᵐ x ∂μ, (A * B)⁻¹ * (u x * v x) ≤
      ENNReal.ofReal (1 / varExpMin μ p) * (u x / A) ^ p x +
        ENNReal.ofReal (1 - 1 / varExpMax μ p) * (v x / B) ^ conjVarExp p x := by
    filter_upwards [hp.ae_mem_Icc] with x hx
    have hpx1 : 1 < p x := hmin.trans_le hx.1
    have hpq := holderConjugate_conjVarExp hpx1
    have hlhs : (A * B)⁻¹ * (u x * v x) = (u x / A) * (v x / B) := by
      rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl hA_fin), div_eq_mul_inv, div_eq_mul_inv]; ring
    have h1 : (ENNReal.ofReal (p x))⁻¹ ≤ ENNReal.ofReal (1 / varExpMin μ p) := by
      rw [← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hpx1), one_div]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (zero_lt_one.trans hmin) hx.1)
    have h2 : (ENNReal.ofReal (conjVarExp p x))⁻¹ ≤ ENNReal.ofReal (1 - 1 / varExpMax μ p) := by
      rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos]
      have heq : (conjVarExp p x)⁻¹ = 1 - 1 / p x := by
        have h := one_div_add_one_div_conjVarExp hpx1; simp only [one_div] at h ⊢; linarith
      have hdiv := one_div_le_one_div_of_le (zero_lt_one.trans hpx1) hx.2
      exact ENNReal.ofReal_le_ofReal (by rw [heq]; linarith)
    rw [hlhs]
    refine (ENNReal.young_inequality (u x / A) (v x / B) hpq).trans ?_
    rw [div_eq_mul_inv ((u x / A) ^ p x), div_eq_mul_inv ((v x / B) ^ conjVarExp p x),
      mul_comm ((u x / A) ^ p x), mul_comm ((v x / B) ^ conjVarExp p x)]
    gcongr
  have hAB0 : A * B ≠ 0 := mul_ne_zero hA0 hB0
  have hscaled : (A * B)⁻¹ * ∫⁻ x, u x * v x ∂μ ≤ ENNReal.ofReal rp := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hAB0)]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left' (((hu.div_const A).pow hp.aemeasurable).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1q_nonneg : 0 ≤ 1 - 1 / varExpMax μ p :=
      sub_nonneg.mpr (div_le_one_of_le₀ hp.one_le_varExpMax (zero_le_one.trans hp.one_le_varExpMax))
    refine (by gcongr : _ ≤ ENNReal.ofReal (1 / varExpMin μ p) * 1 +
      ENNReal.ofReal (1 - 1 / varExpMax μ p) * 1).trans_eq ?_
    rw [mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) h1q_nonneg]
    congr 1; dsimp [rp]; ring
  calc
    ∫⁻ x, u x * v x ∂μ = ((A * B)⁻¹ * ∫⁻ x, u x * v x ∂μ) * (A * B) := by
      rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hAB0 (ENNReal.mul_ne_top hA_fin hB_fin),
        one_mul]
    _ ≤ ENNReal.ofReal rp * (A * B) := by gcongr
    _ = ENNReal.ofReal rp * A * B := (mul_assoc _ _ _).symm

/-- **Kováčik–Rákosník generalized Hölder inequality (`enorm` form)** on seminormed groups. -/
theorem lintegral_enorm_mul_le_eVarLpNorm_mul_conjVarExp
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {μ : Measure α} [NeZero μ]
    {p : α → ℝ} (hp : IsVariableExponent μ p) (hmin : 1 < varExpMin μ p)
    {f : α → E} {g : α → F} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      ENNReal.ofReal (1 + 1 / varExpMin μ p - 1 / varExpMax μ p) *
        eVarLpNorm p f μ * eVarLpNorm (conjVarExp p) g μ := by
  simpa [enormVarLpNorm_enorm, enormVarLpNorm_eq_eVarLpNorm] using
    lintegral_mul_le_enormVarLpNorm_mul_conjVarExp hp hmin hf.eNorm hg.eNorm

/-- Integrability of `fun x ↦ f x * g x` for `f ∈ L^{p(·)}(μ)` and `g ∈ L^{p'(·)}(μ)`. -/
theorem MemVarLp.integrable_mul {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) (hmin : 1 < varExpMin μ p) {f g : α → ℝ}
    (hf : MemVarLp p f μ) (hg : MemVarLp (conjVarExp p) g μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [hasFiniteIntegral_def]
  simp_rw [eNorm_mul]
  exact (lintegral_enorm_mul_le_eVarLpNorm_mul_conjVarExp hp hmin hf.1 hg.1).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2) hg.2)

/-- **Kováčik–Rákosník generalized Hölder inequality (real Bochner form).** -/
theorem integral_abs_mul_le_varLpNorm_mul_conjVarExp {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) (hmin : 1 < varExpMin μ p) {f g : α → ℝ}
    (hf : MemVarLp p f μ) (hg : MemVarLp (conjVarExp p) g μ) :
    ∫ x, |f x * g x| ∂μ ≤
      (1 + 1 / varExpMin μ p - 1 / varExpMax μ p) *
        varLpNorm p f μ * varLpNorm (conjVarExp p) g μ := by
  have hint := (hf.integrable_mul hp hmin hg).norm
  set rp : ℝ := 1 + 1 / varExpMin μ p - 1 / varExpMax μ p
  have hrp0 : 0 ≤ rp := by
    have := one_div_le_one_div_of_le (zero_lt_one.trans hmin) hp.varExpMin_le_varExpMax
    dsimp [rp]; linarith
  have heq : (fun x ↦ ENNReal.ofReal |f x * g x|) = fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ := by
    ext x; rw [← Real.eNorm_eq_ofReal_abs, eNorm_mul]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hint.aestronglyMeasurable), heq]
  exact (ENNReal.toReal_mono
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2) hg.2).ne
    (lintegral_enorm_mul_le_eVarLpNorm_mul_conjVarExp hp hmin hf.1 hg.1)).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hrp0,
      varLpNorm_def, varLpNorm_def])

/-- **Nakai–Sawano mixed variable-exponent Hölder inequality (`enorm` form)**: for `[NeZero μ]`,
`hp : IsVariableExponent μ p`, and `varExpMax μ p < q`,
`enormVarLpNorm p (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) μ ≤
  2 * eVarLpNorm (nakaiSawanoExp p q) f μ * eLpNorm g q`.
-/
theorem enormVarLpNorm_enorm_mul_le_nakaiSawanoExp_mul_eLpNorm
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {μ : Measure α} [NeZero μ]
    {p : α → ℝ} {q : ℝ} (hp : IsVariableExponent μ p) (hq : varExpMax μ p < q)
    {f : α → E} (hf : AEStronglyMeasurable f μ) (g : α → F) :
    enormVarLpNorm p (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) μ ≤
      2 * eVarLpNorm (nakaiSawanoExp p q) f μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have hpq := hp.nakaiSawanoExp hq
  have hq1 : 1 < q := hp.one_le_varExpMax.trans_lt hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  set A := eVarLpNorm (nakaiSawanoExp p q) f μ
  set B := eLpNorm g (ENNReal.ofReal q) μ
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hf0 := (enormVarLpNorm_ennreal_eq_zero_iff hpq hf.eNorm).mp
      (by simpa [A, enormVarLpNorm_enorm, enormVarLpNorm_eq_eVarLpNorm] using hA0)
    have hmul0 : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] 0 := hf0.mono fun _ hx ↦ by simp [hx]
    rw [enormVarLpNorm_congr_ae hmul0, enormVarLpNorm_zero hp]
    exact bot_le
  rcases eq_or_ne B 0 with hB0 | hB0
  · have hg : AEStronglyMeasurable g μ :=
      aestronglyMeasurable_of_eLpNorm_ne_top (by simp [B, hB0] : B ≠ ⊤)
    have hvar0 : enormVarLpNorm (fun _ ↦ q) (fun x ↦ ‖g x‖ₑ) μ = 0 := by
      rw [enormVarLpNorm_enorm, enormVarLpNorm_eq_eVarLpNorm, eVarLpNorm_const_eq_eLpNorm hq1.le hg]
      exact hB0
    have hg0 :=
      (enormVarLpNorm_ennreal_eq_zero_iff (isVariableExponent_const μ hq1.le) hg.eNorm).mp hvar0
    have hmul0 : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] 0 := hg0.mono fun _ hx ↦ by simp [hx]
    rw [enormVarLpNorm_congr_ae hmul0, enormVarLpNorm_zero hp]
    exact bot_le
  rcases eq_or_ne A ⊤ with hA_top | hA_fin
  · rw [hA_top, ENNReal.mul_top (by norm_num), ENNReal.top_mul hB0]; exact le_top
  rcases eq_or_ne B ⊤ with hB_top | hB_fin
  · rw [hB_top, ENNReal.mul_top (mul_ne_zero (by norm_num) hA0)]; exact le_top
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_eLpNorm_ne_top hB_fin
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [enormVarLpNorm_le_iff hp (ENNReal.mul_pos (mul_ne_zero h2_ne0 hA0) hB0)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hA_fin.lt_top) hB_fin.lt_top)]
  have hint_f : ∫⁻ x, (‖f x‖ₑ / A) ^ nakaiSawanoExp p q x ∂μ ≤ 1 :=
    eVarLpModular_div_eVarLpNorm_le_one hpq (pos_iff_ne_zero.mpr hA0) hA_fin.lt_top
  have hint_g : ∫⁻ x, (‖g x‖ₑ / B) ^ q ∂μ ≤ 1 := by
    have hBq0 : B ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hB_fin).ne'
    have hBq_fin : B ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le hB_fin
    have hB_eq : B = eLpNorm' g q μ := by
      dsimp only [B]
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hg,
        ENNReal.toReal_ofReal hq0.le]
    have hfn : ∀ x, (‖g x‖ₑ / B) ^ q = (B ^ q)⁻¹ * ‖g x‖ₑ ^ q := fun x ↦ by
      rw [ENNReal.div_rpow_of_nonneg _ _ hq0.le, div_eq_mul_inv, mul_comm]
    simp_rw [hfn]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hBq0),
      lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq0, ← hB_eq, ENNReal.inv_mul_cancel hBq0 hBq_fin]
  have hpt : ∀ᵐ x ∂μ, ((‖f x‖ₑ * ‖g x‖ₑ) / (2 * A * B)) ^ p x ≤
      2⁻¹ * (‖f x‖ₑ / A) ^ nakaiSawanoExp p q x + 2⁻¹ * (‖g x‖ₑ / B) ^ q := by
    filter_upwards [hp.ae_one_le, hp.ae_le_varExpMax] with x hx1 hxmax
    have hpx_lt_q : p x < q := hxmax.trans_lt hq
    have hpx0 : 0 < p x := zero_lt_one.trans_le hx1
    set s : ℝ := nakaiSawanoExp p q x / p x
    set t : ℝ := q / p x
    have ht1 : 1 < t := (one_lt_div hpx0).mpr hpx_lt_q
    have hs1 : 1 < s := by
      have h1 : s = q / (q - p x) := by
        dsimp only [s]; rw [nakaiSawanoExp_apply]
        field_simp [hpx0.ne', (sub_pos.mpr hpx_lt_q).ne']
      rw [h1, one_lt_div (sub_pos.mpr hpx_lt_q)]; linarith
    have hst : s.HolderConjugate t := by
      refine Real.holderConjugate_iff.mpr ⟨hs1, ?_⟩
      have hrec := one_div_add_one_div_nakaiSawanoExp hpx0 hq0 hpx_lt_q.ne
      dsimp only [s, t]
      have hcalc : (nakaiSawanoExp p q x / p x)⁻¹ + (q / p x)⁻¹ =
          p x * (1 / q + 1 / nakaiSawanoExp p q x) := by rw [inv_div, inv_div]; ring
      rw [hcalc, hrec, mul_one_div_cancel hpx0.ne']
    have hdiv_eq : (‖f x‖ₑ * ‖g x‖ₑ) / (2 * A * B) = 2⁻¹ * ((‖f x‖ₑ / A) * (‖g x‖ₑ / B)) := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (mul_ne_zero h2_ne0 hA0))
        (Or.inl (ENNReal.mul_ne_top (by norm_num) hA_fin)),
        ENNReal.mul_inv (Or.inl h2_ne0) (Or.inl (by norm_num)), div_eq_mul_inv, div_eq_mul_inv]
      ring
    have h2pow : (2⁻¹ : ℝ≥0∞) ^ p x ≤ 2⁻¹ :=
      (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.mpr one_le_two) hx1).trans_eq
        (ENNReal.rpow_one _)
    have hs_inv : (ENNReal.ofReal s)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (ENNReal.one_le_ofReal.mpr hs1.le)
    have ht_inv : (ENNReal.ofReal t)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (ENNReal.one_le_ofReal.mpr ht1.le)
    have hyoung : (‖f x‖ₑ / A) ^ p x * (‖g x‖ₑ / B) ^ p x ≤
        (‖f x‖ₑ / A) ^ nakaiSawanoExp p q x + (‖g x‖ₑ / B) ^ q := by
      have hy := ENNReal.young_inequality ((‖f x‖ₑ / A) ^ p x) ((‖g x‖ₑ / B) ^ p x) hst
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hpx0.ne',
        mul_div_cancel₀ _ hpx0.ne', div_eq_mul_inv, div_eq_mul_inv] at hy
      exact hy.trans (add_le_add ((mul_le_mul_right hs_inv _).trans_eq (mul_one _))
        ((mul_le_mul_right ht_inv _).trans_eq (mul_one _)))
    rw [hdiv_eq, ENNReal.mul_rpow_of_nonneg _ _ hpx0.le, ENNReal.mul_rpow_of_nonneg _ _ hpx0.le]
    exact (by gcongr : _ ≤ 2⁻¹ * ((‖f x‖ₑ / A) ^ nakaiSawanoExp p q x + (‖g x‖ₑ / B) ^ q)).trans_eq
      (mul_add _ _ _)
  refine (lintegral_mono_ae (by simpa only [eNorm_eq_self] using hpt)).trans ?_
  rw [lintegral_add_right' _ (((hg.eNorm.div_const B).pow_const q).const_mul _),
    lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
  exact (by gcongr : _ ≤ (2⁻¹ : ℝ≥0∞) * 1 + 2⁻¹ * 1).trans_eq
    (by rw [mul_one, ENNReal.inv_two_add_inv_two])

/-- **Nakai–Sawano mixed variable-exponent Hölder inequality (real pointwise product form).** -/
theorem eVarLpNorm_mul_le_nakaiSawanoExp_mul_eLpNorm {μ : Measure α} [NeZero μ]
    {p : α → ℝ} {q : ℝ} (hp : IsVariableExponent μ p) (hq : varExpMax μ p < q)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (g : α → ℝ) :
    eVarLpNorm p (fun x ↦ f x * g x) μ ≤
      2 * eVarLpNorm (nakaiSawanoExp p q) f μ * eLpNorm g (ENNReal.ofReal q) μ := by
  rw [← enormVarLpNorm_eq_eVarLpNorm,
    enormVarLpNorm_congr_enorm_ae (Eventually.of_forall fun x ↦ by simp [eNorm_mul] :
      ∀ᵐ x ∂μ, ‖f x * g x‖ₑ = ‖‖f x‖ₑ * ‖g x‖ₑ‖ₑ)]
  exact enormVarLpNorm_enorm_mul_le_nakaiSawanoExp_mul_eLpNorm hp hq hf g

/-- Membership form of the Nakai–Sawano mixed Hölder inequality for real-valued functions. -/
theorem MemVarLp.mul_memLp_of_nakaiSawanoExp {μ : Measure α} [NeZero μ]
    {p : α → ℝ} {q : ℝ} (hp : IsVariableExponent μ p) (hq : varExpMax μ p < q)
    {f g : α → ℝ} (hf : MemVarLp (nakaiSawanoExp p q) f μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    MemVarLp p (fun x ↦ f x * g x) μ :=
  ⟨hf.1.mul hg.aestronglyMeasurable,
    (eVarLpNorm_mul_le_nakaiSawanoExp_mul_eLpNorm hp hq hf.1 g).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hf.2) hg.eLpNorm_lt_top)⟩

end HolderInequalities

/-! ### 5. Intended-Domain Non-Vacuity Witnesses on `(ℝ, volume)` -/

section BenchmarkWitnesses

/-- Benchmark variable exponent `p(x) = 2 + 1 / (1 + x ^ 2)` on `ℝ`. -/
noncomputable def benchmarkVarExp (x : ℝ) : ℝ := 2 + 1 / (1 + x ^ 2)

/-- Definitional unfolding of `MeasureTheory.benchmarkVarExp`. -/
theorem benchmarkVarExp_def : benchmarkVarExp = fun x : ℝ ↦ 2 + 1 / (1 + x ^ 2) := by rfl

@[simp, grind =] theorem benchmarkVarExp_apply (x : ℝ) :
    benchmarkVarExp x = 2 + 1 / (1 + x ^ 2) := by rfl

private lemma continuous_benchmarkVarExp : Continuous benchmarkVarExp :=
  continuous_const.add
    (continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity)

private lemma benchmarkVarExp_mem_Icc (x : ℝ) :
    2 ≤ benchmarkVarExp x ∧ benchmarkVarExp x ≤ 3 := by
  rw [benchmarkVarExp_apply]
  have h1 : 0 ≤ 1 / (1 + x ^ 2) := by positivity
  have h2 : 1 / (1 + x ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg x)) (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- `benchmarkVarExp` (`x ↦ 2 + 1 / (1 + x ^ 2)`) is an admissible exponent on `(ℝ, volume)`. -/
theorem isVariableExponent_benchmarkVarExp : IsVariableExponent volume benchmarkVarExp :=
  ⟨continuous_benchmarkVarExp.measurable.aemeasurable,
    (ENNReal.one_le_ofReal.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans
      (le_essInf_of_ae_le _ (Eventually.of_forall fun x ↦
        ENNReal.ofReal_le_ofReal (benchmarkVarExp_mem_Icc x).1)),
    (essSup_le_of_ae_le (ENNReal.ofReal 3) (Eventually.of_forall fun x ↦
      ENNReal.ofReal_le_ofReal (benchmarkVarExp_mem_Icc x).2)).trans_lt ENNReal.ofReal_lt_top⟩

/-- Exact essential minimum `varExpMin volume benchmarkVarExp = 2`. -/
theorem varExpMin_benchmarkVarExp : varExpMin volume benchmarkVarExp = 2 := by
  have hp := isVariableExponent_benchmarkVarExp
  refine le_antisymm ?_
    (hp.le_varExpMin_iff.mpr (Eventually.of_forall fun x ↦ (benchmarkVarExp_mem_Icc x).1))
  by_contra! hgt
  set c := varExpMin volume benchmarkVarExp
  let U : Set ℝ := {x : ℝ | benchmarkVarExp x < c}
  have hU_ne : U.Nonempty := by
    let x₀ : ℝ := max 1 (1 / (c - 2))
    have hc2 : 0 < c - 2 := sub_pos.mpr hgt
    have hx₀1 : 1 ≤ x₀ := le_max_left _ _
    have hx₀c : 1 / (c - 2) ≤ x₀ := le_max_right _ _
    have hd : 1 / (c - 2) < 1 + x₀ ^ 2 := by nlinarith
    have hlt : 1 / (1 + x₀ ^ 2) < c - 2 :=
      (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hc2).mp hd |>.trans_eq (mul_comm _ _))
    exact ⟨x₀, by change 2 + 1 / (1 + x₀ ^ 2) < c; linarith⟩
  exact ((isOpen_lt continuous_benchmarkVarExp continuous_const).measure_ne_zero volume hU_ne)
    (measure_mono_null (fun _ hx ↦ not_le.mpr hx) (ae_iff.mp (hp.ae_mem_Icc.mono fun _ hx ↦ hx.1)))

/-- Exact essential maximum `varExpMax volume benchmarkVarExp = 3`. -/
theorem varExpMax_benchmarkVarExp : varExpMax volume benchmarkVarExp = 3 := by
  have hp := isVariableExponent_benchmarkVarExp
  refine le_antisymm
    (hp.varExpMax_le_iff.mpr (Eventually.of_forall fun x ↦ (benchmarkVarExp_mem_Icc x).2)) ?_
  by_contra! hlt
  set c := varExpMax volume benchmarkVarExp
  have hU_ne : ({x : ℝ | c < benchmarkVarExp x}).Nonempty :=
    ⟨0, by dsimp; norm_num; exact hlt⟩
  exact ((isOpen_lt continuous_const continuous_benchmarkVarExp).measure_ne_zero volume hU_ne)
    (measure_mono_null (fun _ hx ↦ not_le.mpr hx) (ae_iff.mp (hp.ae_mem_Icc.mono fun _ hx ↦ hx.2)))

/-- Positive non-vacuity witness: `(Set.Icc 0 1).indicator 1` belongs to
`MemVarLp benchmarkVarExp · volume` with exact Luxemburg norm `1`. -/
theorem memVarLp_indicator_Icc_benchmarkVarExp :
    MemVarLp benchmarkVarExp ((Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) volume ∧
      eVarLpNorm benchmarkVarExp ((Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) volume = 1 := by
  have hp := isVariableExponent_benchmarkVarExp
  set f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  have hf_meas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_const.indicator measurableSet_Icc
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hmod : eVarLpModular benchmarkVarExp f volume = 1 := by
    rw [eVarLpModular_def]
    have heq : (fun x ↦ ‖f x‖ₑ ^ benchmarkVarExp x) =
        (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ≥0∞) := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [f, hx]
      · simp only [f, indicator_of_notMem hx, eNorm_zero]
        exact ENNReal.zero_rpow_of_pos (by linarith [(benchmarkVarExp_mem_Icc x).1])
    rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, hvol]
  have hle1 : eVarLpNorm benchmarkVarExp f volume ≤ 1 :=
    (eVarLpNorm_le_one_iff hp.isBoundedExponent hf_meas).mpr hmod.le
  have hge1 : 1 ≤ eVarLpNorm benchmarkVarExp f volume := by
    by_contra! hlt1
    have hf_ne0 : ¬ f =ᵐ[volume] 0 := fun hae ↦ by
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ {x | ¬ f x = 0} := fun x hx hfx ↦ by
        dsimp only [f] at hfx; rw [indicator_of_mem hx] at hfx; exact one_ne_zero hfx
      have h0 : volume (Set.Icc (0 : ℝ) 1) = 0 := measure_mono_null hsub (ae_iff.mp hae)
      exact one_ne_zero (hvol.symm.trans h0)
    have hpos : 0 < eVarLpNorm benchmarkVarExp f volume :=
      pos_iff_ne_zero.mpr fun h0 ↦
        hf_ne0 ((eVarLpNorm_eq_zero_iff_ae_eq_zero hp.isBoundedExponent hf_meas).mp h0)
    set η := eVarLpNorm benchmarkVarExp f volume
    have hint := eVarLpModular_div_eVarLpNorm_le_one hp hpos (hlt1.trans ENNReal.one_lt_top)
    have hgt1 : 1 < η⁻¹ := inv_one (G := ℝ≥0∞) ▸ ENNReal.inv_lt_inv.mpr hlt1
    have hsub : ∀ x, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ η⁻¹) x ≤
        (‖f x‖ₑ / η) ^ benchmarkVarExp x := fun x ↦ by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp only [f, hx, indicator_of_mem, eNorm_one, one_div]
        have hpx : 1 ≤ benchmarkVarExp x := by linarith [(benchmarkVarExp_mem_Icc x).1]
        exact (ENNReal.rpow_one η⁻¹).symm.trans_le (ENNReal.rpow_le_rpow_of_exponent_le hgt1.le hpx)
      · simp [hx]
    have hge_inv : η⁻¹ ≤ ∫⁻ x, (‖f x‖ₑ / η) ^ benchmarkVarExp x ∂volume := by
      calc
        η⁻¹ = η⁻¹ * volume (Set.Icc (0 : ℝ) 1) := by rw [hvol, mul_one]
        _ = ∫⁻ x, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ η⁻¹) x ∂volume := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ x, (‖f x‖ₑ / η) ^ benchmarkVarExp x ∂volume := lintegral_mono hsub
    exact (hgt1.trans_le (hge_inv.trans hint)).false
  have heq1 : eVarLpNorm benchmarkVarExp f volume = 1 := le_antisymm hle1 hge1
  exact ⟨⟨hf_meas, heq1.trans_lt ENNReal.one_lt_top⟩, heq1⟩

/-- Negative non-vacuity witness: the constant function `1` on `ℝ` does not belong to
`MemVarLp benchmarkVarExp · volume`. -/
theorem not_memVarLp_const_one_benchmarkVarExp :
    ¬ MemVarLp benchmarkVarExp (fun _ : ℝ ↦ (1 : ℝ)) volume := by
  intro ⟨_, hlt⟩
  set η : ℝ≥0∞ := max 1 (eVarLpNorm benchmarkVarExp (fun _ : ℝ ↦ (1 : ℝ)) volume)
  have hη1 : 1 ≤ η := le_max_left _ _
  have hη_top : η < ⊤ := max_lt ENNReal.one_lt_top hlt
  have hint := (eVarLpNorm_le_iff isVariableExponent_benchmarkVarExp (zero_lt_one.trans_le hη1)
    hη_top).mp (le_max_right _ _)
  have hpow_pos : (η⁻¹) ^ (3 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.inv_pos.mpr hη_top.ne)
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hη1).ne')).ne'
  have hpt : ∀ x : ℝ, (η⁻¹) ^ (3 : ℝ) ≤ (‖(1 : ℝ)‖ₑ / η) ^ benchmarkVarExp x := fun x ↦ by
    simp only [eNorm_one, one_div]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.mpr hη1)
      (benchmarkVarExp_mem_Icc x).2
  have htop : ∫⁻ _ : ℝ, (η⁻¹) ^ (3 : ℝ) ∂volume = ⊤ := by
    rw [lintegral_const, Real.volume_univ, ENNReal.mul_top hpow_pos]
  exact ENNReal.one_ne_top (top_unique (htop ▸ (lintegral_mono hpt).trans hint))

/-- Joint non-vacuity and non-tautology witness on `(ℝ, volume)`. -/
theorem exists_memVarLp_and_not_memVarLp_benchmarkVarExp :
    (∃ f : ℝ → ℝ, MemVarLp benchmarkVarExp f volume ∧ eVarLpNorm benchmarkVarExp f volume ≠ 0) ∧
      ∃ g : ℝ → ℝ, AEStronglyMeasurable g volume ∧ ¬ MemVarLp benchmarkVarExp g volume :=
  ⟨⟨(Set.Icc 0 1).indicator fun _ ↦ 1, memVarLp_indicator_Icc_benchmarkVarExp.1,
    memVarLp_indicator_Icc_benchmarkVarExp.2 ▸ one_ne_zero⟩,
    ⟨fun _ ↦ 1, aestronglyMeasurable_const, not_memVarLp_const_one_benchmarkVarExp⟩⟩

end BenchmarkWitnesses

end MeasureTheory
