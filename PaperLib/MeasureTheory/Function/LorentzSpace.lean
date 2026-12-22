module

public import PaperLib.MeasureTheory.Function.Equimeasurable

import PaperLib.MeasureTheory.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Lorentz Spaces, Weak `L^p` Duality, and the Exponent Staircase

For a measure space `(α, μ)`, target `E` with `ENorm`, and `p, q : ℝ≥0∞`, `eLorentzNorm f p q μ` is
`0` when `p = 0 ∨ q = 0`, `⨆ s ∈ Ioi 0, s ^ (1/p) * f* s` at `q = ∞`, and
`(∫⁻ s in Ioi 0, (s ^ (1/p) * f* s) ^ q * s⁻¹) ^ (1/q)` for `0 < q < ∞`, while `MemLorentz f p q μ`
conjoins `AEStronglyMeasurable f μ` with `eLorentzNorm f p q μ < ∞`.

## Main declarations

* `MeasureTheory.eLorentzNorm`, `MeasureTheory.MemLorentz`.
* `MeasureTheory.eLorentzNorm_same_eq_eLpNorm`, `MeasureTheory.memLorentz_same_iff_memLp`,
  `MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt`,
  `MeasureTheory.eLorentzNorm_indicator_top_right`, `MeasureTheory.eLorentzNorm_indicator`,
  `MeasureTheory.eLorentzNorm_const_smul`, `MeasureTheory.eLorentzNorm_add_le`,
  `MeasureTheory.lorentzSubmodule`.
* `MeasureTheory.eLorentzNorm_le_of_exponent_le`, `MeasureTheory.MemLorentz.mono_exponent`,
  `MeasureTheory.eLorentzNorm_top_right_le_same`, `MeasureTheory.weakLpPowerProfile`,
  `MeasureTheory.exists_memLorentz_top_and_not_memLorentz`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

section Helpers

private lemma eq_of_forall_ofReal_lt_iff {a b : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → (ENNReal.ofReal r < a ↔ ENNReal.ofReal r < b)) : a = b :=
  le_antisymm
    (ENNReal.le_of_forall_pos_nnreal_lt fun r hr ha ↦
      ENNReal.ofReal_coe_nnreal ▸ ((h r hr).1 (ENNReal.ofReal_coe_nnreal.symm ▸ ha)).le)
    (ENNReal.le_of_forall_pos_nnreal_lt fun r hr hb ↦
      ENNReal.ofReal_coe_nnreal ▸ ((h r hr).2 (ENNReal.ofReal_coe_nnreal.symm ▸ hb)).le)

end Helpers

section Defs

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- The **Lorentz functional** `‖f‖_{L^{p,q}(μ)} : ℝ≥0∞` of `f : α → E` for `p, q : ℝ≥0∞`:
`0` when `p = 0 ∨ q = 0`, `⨆ s ∈ Set.Ioi 0, s ^ (1/p) * f* s` at `q = ∞`, and
`(∫⁻ s in Set.Ioi 0, (s ^ (1/p) * f* s) ^ q * s⁻¹) ^ (1/q)` for `0 < q < ∞`. -/
def eLorentzNorm {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  if p = 0 ∨ q = 0 then 0
  else if q = ∞ then
    ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s
  else (∫⁻ s in Ioi (0 : ℝ),
    (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
      (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal

/-- Membership in the **Lorentz space** `L^{p,q}(μ)`: `AEStronglyMeasurable f μ` and
`eLorentzNorm f p q μ < ∞`. -/
def MemLorentz {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧ eLorentzNorm f p q μ < ∞

private lemma eLorentzNorm_eq_rearrFunctional {E : Type*} [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p q μ = lorentzRearrFunctional (μ.decreasingRearrangement (‖f ·‖ₑ)) p q := (rfl)

/-- Definitional unfolding of `MeasureTheory.eLorentzNorm`. -/
theorem eLorentzNorm_def {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p q μ = if p = 0 ∨ q = 0 then 0
      else if q = ∞ then
        ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s
      else (∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
          (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal := (rfl)

/-- Definitional equivalence unfolding of `MeasureTheory.MemLorentz`. -/
@[simp, grind =]
theorem memLorentz_iff {E : Type*} [TopologicalSpace E] [ENorm E] {f : α → E} {p q : ℝ≥0∞} :
    MemLorentz f p q μ ↔ AEStronglyMeasurable f μ ∧ eLorentzNorm f p q μ < ∞ := Iff.rfl

/-- `MeasureTheory.eLorentzNorm` vanishes when the primary exponent `p` is `0`. -/
@[simp, grind =] theorem eLorentzNorm_exponent_zero_left {E : Type*} [ENorm E] (f : α → E)
    (q : ℝ≥0∞) (μ : Measure α) : eLorentzNorm f 0 q μ = 0 :=
  lorentzRearrFunctional_exponent_zero_left _ q

/-- `MeasureTheory.eLorentzNorm` vanishes when the secondary exponent `q` is `0`. -/
@[simp, grind =] theorem eLorentzNorm_exponent_zero_right {E : Type*} [ENorm E] (f : α → E)
    (p : ℝ≥0∞) (μ : Measure α) : eLorentzNorm f p 0 μ = 0 :=
  lorentzRearrFunctional_exponent_zero_right _ p

/-- Evaluation of `MeasureTheory.eLorentzNorm` at `q = ∞` for `p ≠ 0`. -/
theorem eLorentzNorm_top_right {E : Type*} [ENorm E] (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (μ : Measure α) : eLorentzNorm f p ∞ μ =
      ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s :=
  lorentzRearrFunctional_top_right _ hp0

/-- Logarithmic Haar integral formula for `MeasureTheory.eLorentzNorm` when `0 < q < ∞`. -/
theorem eLorentzNorm_eq_lintegral_rpow {E : Type*} [ENorm E] (f : α → E) {p q : ℝ≥0∞}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p q μ = (∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal :=
  lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop

/-- Norm-equimeasurable mappings across arbitrary measure spaces have equal Lorentz functionals. -/
theorem EquimeasurableENorm.eLorentzNorm_eq {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    {f : α → E₁} {g : β → E₂} (h : EquimeasurableENorm f μ g ν) (p q : ℝ≥0∞) :
    eLorentzNorm f p q μ = eLorentzNorm g p q ν := by
  simp only [eLorentzNorm, h.decreasingRearrangement_enorm_eq]

/-- Norm-equimeasurable almost-everywhere strongly measurable mappings satisfy
`MemLorentz f p q μ ↔ MemLorentz g p q ν`. -/
theorem EquimeasurableENorm.memLorentz_iff {E₁ E₂ : Type*} [TopologicalSpace E₁] [ENorm E₁]
    [TopologicalSpace E₂] [ENorm E₂] {f : α → E₁} {g : β → E₂} (h : EquimeasurableENorm f μ g ν)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) {p q : ℝ≥0∞} :
    MemLorentz f p q μ ↔ MemLorentz g p q ν := by
  rw [MeasureTheory.memLorentz_iff, MeasureTheory.memLorentz_iff, h.eLorentzNorm_eq p q,
    and_iff_right hf, and_iff_right hg]

/-- Almost-everywhere equal functions have equal Lorentz functionals. -/
theorem eLorentzNorm_congr_ae {E : Type*} [ENorm E] {f₁ f₂ : α → E} (h : f₁ =ᵐ[μ] f₂)
    (p q : ℝ≥0∞) : eLorentzNorm f₁ p q μ = eLorentzNorm f₂ p q μ :=
  (EquimeasurableENorm.of_ae_eq h).eLorentzNorm_eq p q

/-- Membership in `L^{p,q}(μ)` is invariant under almost-everywhere equality. -/
theorem MemLorentz.congr_ae {E : Type*} [TopologicalSpace E] [ENorm E] {f₁ f₂ : α → E}
    {p q : ℝ≥0∞} (hf₁ : MemLorentz f₁ p q μ) (h : f₁ =ᵐ[μ] f₂) : MemLorentz f₂ p q μ :=
  ⟨hf₁.1.congr h, (eLorentzNorm_congr_ae h p q).symm ▸ hf₁.2⟩

/-- `MeasureTheory.eLorentzNorm` vanishes identically on the zero measure. -/
@[simp, grind =] theorem eLorentzNorm_zero_measure {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞) :
    eLorentzNorm f p q (0 : Measure α) = 0 := by
  have hrearr : (0 : Measure α).decreasingRearrangement (‖f ·‖ₑ) = fun _ ↦ 0 := by
    ext s; exact le_antisymm ((0 : Measure α).decreasingRearrangement_le_iff.2 (by simp)) zero_le
  rw [eLorentzNorm_eq_rearrFunctional, hrearr, lorentzRearrFunctional_zero]

/-- `MeasureTheory.eLorentzNorm` vanishes on the zero function. -/
@[simp, grind =] theorem eLorentzNorm_zero {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (p q : ℝ≥0∞) (μ : Measure α) : eLorentzNorm (0 : α → E) p q μ = 0 := by
  have hrearr : μ.decreasingRearrangement (‖(0 : α → E) ·‖ₑ) = fun _ ↦ 0 := by
    ext s; exact le_antisymm (μ.decreasingRearrangement_le_iff.2 (by simp)) zero_le
  rw [eLorentzNorm_eq_rearrFunctional, hrearr, lorentzRearrFunctional_zero]

/-- The zero function belongs to `L^{p,q}(μ)` for all exponents `p, q : ℝ≥0∞`. -/
theorem MemLorentz.zero {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {p q : ℝ≥0∞} {μ : Measure α} : MemLorentz (0 : α → E) p q μ :=
  ⟨aestronglyMeasurable_zero, by simp⟩

private theorem eLorentzNorm_const_mul_ennreal (f : α → ℝ≥0∞) (a p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (fun x ↦ a * f x) p q μ = a * eLorentzNorm f p q μ := by
  have hrearr : μ.decreasingRearrangement (‖(fun x ↦ a * f x) ·‖ₑ) =
      fun s ↦ a * μ.decreasingRearrangement (‖f ·‖ₑ) s := by
    ext s; simpa using μ.decreasingRearrangement_const_mul f a s
  rw [eLorentzNorm_eq_rearrFunctional, hrearr,
    lorentzRearrFunctional_const_mul (μ.measurable_decreasingRearrangement _),
    ← eLorentzNorm_eq_rearrFunctional]

end Defs

section DiagonalAndWeakLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- At `(∞, ∞)`, the Lorentz functional equals `eLpNormEssSup f μ` for every function `f`. -/
theorem eLorentzNorm_top_top_eq_eLpNormEssSup {E : Type*} [ENorm E] (f : α → E) (μ : Measure α) :
    eLorentzNorm f ∞ ∞ μ = eLpNormEssSup f μ := by
  simp only [eLorentzNorm, ENNReal.top_ne_zero, or_self, ↓reduceIte, ENNReal.inv_top,
    ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul]
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact le_antisymm (iSup₂_le fun s _ ↦ μ.decreasingRearrangement_le_essSup (‖f ·‖ₑ) s)
    (le_of_tendsto (μ.tendsto_decreasingRearrangement_nhdsGT_zero (‖f ·‖ₑ))
      (eventually_nhdsWithin_of_forall fun _ hs ↦ le_biSup (μ.decreasingRearrangement (‖f ·‖ₑ)) hs))

/-- **Diagonal identity with `L^p`.** For `p : ℝ≥0∞` and `AEStronglyMeasurable f μ`,
`eLorentzNorm f p p μ = eLpNorm f p μ`. -/
theorem eLorentzNorm_same_eq_eLpNorm {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    eLorentzNorm f p p μ = eLpNorm f p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLorentzNorm_exponent_zero_left, eLpNorm_exponent_zero hf]
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNorm_exponent_top hf]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLorentzNorm_eq_lintegral_rpow f hp0 hp0 hptop μ]
  have hcongr : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ p.toReal *
        (ENNReal.ofReal s)⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), μ.decreasingRearrangement (‖f ·‖ₑ) s ^ p.toReal :=
    setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ENNReal.toReal_inv,
        inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one, mul_right_comm,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [hcongr, μ.lintegral_rpow_decreasingRearrangement hf.eNorm hp_pos,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf, ENNReal.toReal_inv, one_div]

/-- **Diagonal membership equivalence for nonzero exponents.** For every function `f : α → E`
(without assuming measurability in advance) and every nonzero `p : ℝ≥0∞`,
`MemLorentz f p p μ ↔ MemLp f p μ`. -/
theorem memLorentz_same_iff_memLp {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (μ : Measure α) : MemLorentz f p p μ ↔ MemLp f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [memLorentz_iff, memLp_iff_eLpNorm_of_ne_zero hp0, eLorentzNorm_same_eq_eLpNorm hf p,
      and_iff_right hf]
  · simp [memLorentz_iff, memLp_iff_eLpNorm_of_ne_zero hp0,
      eLpNorm_of_not_aestronglyMeasurable hf, hf]

/-- **Distribution-function formula for weak `L^p`.** For `0 < p < ∞` (`p ≠ 0`, `p ≠ ∞`) and any
`f : α → E`, `eLorentzNorm f p ∞ μ = ⨆ t ∈ Ioi 0, ofReal t * μ {ofReal t < ‖f ·‖ₑ} ^ (1/p)`. -/
theorem eLorentzNorm_top_right_eq_iSup_meas_lt {E : Type*} [ENorm E]
    (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (μ : Measure α) :
    eLorentzNorm f p ∞ μ =
      ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (p⁻¹).toReal := by
  rw [eLorentzNorm_top_right f hp0 μ]
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpinv : 0 < (p⁻¹).toReal := ENNReal.toReal_inv p ▸ inv_pos.2 hp
  refine eq_of_forall_ofReal_lt_iff fun r hr ↦ ?_
  simp only [lt_iSup_iff, mem_Ioi]; constructor
  · rintro ⟨s, hs, hsr⟩
    set t := r * s ^ (-(p⁻¹).toReal)
    have ht : 0 < t := mul_pos hr (Real.rpow_pos_of_pos hs _)
    have hrs : ENNReal.ofReal r = ENNReal.ofReal s ^ (p⁻¹).toReal * ENNReal.ofReal t := by
      rw [ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [t]
      rw [mul_left_comm, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hrs] at hsr
    have hlt := (ENNReal.mul_lt_mul_iff_right
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hs) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg hpinv.le ENNReal.ofReal_ne_top)).1 hsr
    refine ⟨t, ht, ?_⟩
    rw [hrs, mul_comm]
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).2
      ((ENNReal.rpow_lt_rpow_iff hpinv).2 (μ.lt_decreasingRearrangement_iff.1 hlt))
  · rintro ⟨t, ht, htr⟩
    set s := (r / t) ^ p.toReal
    have hs : 0 < s := Real.rpow_pos_of_pos (div_pos hr ht) _
    have hrt : ENNReal.ofReal r = ENNReal.ofReal t * ENNReal.ofReal s ^ (p⁻¹).toReal := by
      rw [ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul ht.le]; congr 1; dsimp [s]
      rw [← Real.rpow_mul (div_pos hr ht).le, ENNReal.toReal_inv,
        mul_inv_cancel₀ hp.ne', Real.rpow_one, mul_div_cancel₀ _ ht.ne']
    rw [hrt] at htr
    have hlt := (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 ht).ne'
      ENNReal.ofReal_ne_top).1 htr
    refine ⟨s, hs, ?_⟩
    rw [hrt, mul_comm]
    exact (ENNReal.mul_lt_mul_iff_right
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hs) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg hpinv.le ENNReal.ofReal_ne_top)).2
      (μ.lt_decreasingRearrangement_iff.2 ((ENNReal.rpow_lt_rpow_iff hpinv).1 hlt))

private lemma eLorentzNorm_indicator_eq_mul_one {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] (A : Set α) (v : E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (A.indicator fun _ ↦ v) p q μ =
      ‖v‖ₑ * eLorentzNorm (A.indicator fun _ ↦ (1 : ℝ≥0∞)) p q μ := by
  rw [← eLorentzNorm_const_mul_ennreal]
  refine EquimeasurableENorm.eLorentzNorm_eq (equimeasurableENorm_iff.2 fun _ ↦ ?_) p q
  congr 1; ext x; by_cases hx : x ∈ A <;> simp [hx]

/-- **Weak-`L^p` indicator evaluation.** For `A : Set α`, `v : E`, and `0 < p < ∞`,
`eLorentzNorm (A.indicator fun _ ↦ v) p ∞ μ = μ A ^ (p⁻¹).toReal * ‖v‖ₑ`. -/
theorem eLorentzNorm_indicator_top_right {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (A : Set α) (v : E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (μ : Measure α) :
    eLorentzNorm (A.indicator fun _ ↦ v) p ∞ μ = μ A ^ (p⁻¹).toReal * ‖v‖ₑ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpinv : 0 < (p⁻¹).toReal := ENNReal.toReal_inv p ▸ inv_pos.2 hp
  rw [eLorentzNorm_indicator_eq_mul_one, mul_comm _ ‖v‖ₑ]; congr 1
  rw [eLorentzNorm_top_right _ hp0 μ]
  have h1 : (‖A.indicator (fun _ : α ↦ (1 : ℝ≥0∞)) ·‖ₑ) = A.indicator fun _ ↦ (1 : ℝ≥0∞) := by
    ext x; simp
  refine le_antisymm (iSup₂_le fun s (_ : 0 < s) ↦ ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rw [h1, μ.decreasingRearrangement_indicator]
    split_ifs with hlt
    · exact (mul_one _).trans_le (ENNReal.rpow_le_rpow hlt.le hpinv.le)
    · simp
  · rcases eq_or_ne (μ A) 0 with hA0 | hA0
    · rw [hA0, ENNReal.zero_rpow_of_pos hpinv] at hc
      exact (not_lt_zero hc).elim
    have hc_lt : c ^ p.toReal < μ A := by
      have h2 := (ENNReal.rpow_lt_rpow_iff hp).2 hc
      rwa [← ENNReal.rpow_mul, ENNReal.toReal_inv, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at h2
    obtain ⟨d, hcd, hdA⟩ := exists_between hc_lt
    have hd_ne : d ≠ ∞ := ne_top_of_lt hdA
    have hd_pos : 0 < d.toReal := ENNReal.toReal_pos (zero_le.trans_lt hcd).ne' hd_ne
    have hval : ENNReal.ofReal d.toReal ^ (p⁻¹).toReal *
        μ.decreasingRearrangement (‖A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ·‖ₑ) d.toReal =
        d ^ (p⁻¹).toReal := by
      rw [h1, μ.decreasingRearrangement_indicator]
      simp only [ENNReal.ofReal_toReal hd_ne, hdA, ↓reduceIte, mul_one]
    refine lt_of_lt_of_le ?_ (le_iSup₂_of_le d.toReal hd_pos hval.ge)
    have hlt2 := (ENNReal.rpow_lt_rpow_iff hpinv).2 hcd
    rwa [← ENNReal.rpow_mul, ENNReal.toReal_inv p, mul_inv_cancel₀ hp.ne',
      ← ENNReal.toReal_inv p, ENNReal.rpow_one] at hlt2

/-- **Lorentz indicator evaluation for finite `q`.** For `A : Set α`, `v : E`, and `0 < p, q < ∞`,
`eLorentzNorm (A.indicator fun _ ↦ v) p q μ = (p / q) ^ (1/q) * μ A ^ (1/p) * ‖v‖ₑ`. -/
theorem eLorentzNorm_indicator {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (A : Set α) (v : E) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (μ : Measure α) :
    eLorentzNorm (A.indicator fun _ ↦ v) p q μ =
      ENNReal.ofReal (p.toReal / q.toReal) ^ (q⁻¹).toReal * μ A ^ (p⁻¹).toReal * ‖v‖ₑ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  rw [eLorentzNorm_indicator_eq_mul_one, mul_comm ‖v‖ₑ]; congr 1
  rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop μ]
  have h1 : (‖A.indicator (fun _ : α ↦ (1 : ℝ≥0∞)) ·‖ₑ) = A.indicator fun _ ↦ (1 : ℝ≥0∞) := by
    ext x; simp
  have hcongr : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal *
        μ.decreasingRearrangement (‖A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ·‖ₑ) s) ^ q.toReal *
          (ENNReal.ofReal s)⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal (1 * s) < μ A}.indicator
        (fun s ↦ ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1))) s :=
    setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [h1, μ.decreasingRearrangement_indicator]
      simp only [one_mul, indicator_apply, mem_ofPred_eq]
      split_ifs with hlt
      · rw [mul_one, ← ENNReal.rpow_mul, ENNReal.toReal_inv, inv_mul_eq_div,
          ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_inv_of_pos hs,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
          ← Real.rpow_neg_one, ← Real.rpow_add hs, sub_eq_add_neg]
      · simp [ENNReal.zero_rpow_of_pos hq]
  have hs_gt : -1 < q.toReal / p.toReal - 1 := by have := div_pos hq hp; linarith
  rw [hcongr, TauCeti.lintegral_indicator_ofReal_rpow_Ioi hs_gt one_pos (μ A)]
  simp only [sub_add_cancel, Real.one_rpow, one_div_div]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q⁻¹)),
    ← ENNReal.rpow_mul]; congr 2
  rw [ENNReal.toReal_inv, ENNReal.toReal_inv, div_mul_eq_mul_div, mul_inv_cancel₀ hq.ne', one_div]

end DiagonalAndWeakLp

section AlgebraicClosure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Scalar homogeneity of the Lorentz functional.** For `k : 𝕜` and all `p, q : ℝ≥0∞`,
`eLorentzNorm (k • f) p q μ = ‖k‖ₑ * eLorentzNorm f p q μ`. -/
theorem eLorentzNorm_const_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (k : 𝕜) (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (k • f) p q μ = ‖k‖ₑ * eLorentzNorm f p q μ := by
  have heq : EquimeasurableENorm (k • f) μ (fun x ↦ ‖k‖ₑ * ‖f x‖ₑ) μ :=
    equimeasurableENorm_iff.2 fun _ ↦ by congr 1; ext x; simp [eNorm_smul]
  have hnorm : EquimeasurableENorm (‖f ·‖ₑ) μ f μ := equimeasurableENorm_iff.2 fun _ ↦ by simp
  rw [heq.eLorentzNorm_eq, eLorentzNorm_const_mul_ennreal, hnorm.eLorentzNorm_eq]

/-- Negation invariance of the Lorentz functional:
`eLorentzNorm (-f) p q μ = eLorentzNorm f p q μ`. -/
@[simp, grind =] theorem eLorentzNorm_neg {E : Type*} [SeminormedAddCommGroup E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) : eLorentzNorm (-f) p q μ = eLorentzNorm f p q μ :=
  EquimeasurableENorm.eLorentzNorm_eq (equimeasurableENorm_iff.2 fun _ ↦ by simp) p q

/-- **Quasi-triangle inequality for Lorentz functionals.** For `p ≠ 0`, `q ≠ 0`, and arbitrary
mappings `f, g : α → E` into a seminormed additive commutative group, `eLorentzNorm (f + g) p q μ`
is bounded by `2 ^ (1/p + max(1/q - 1, 0)) * (eLorentzNorm f p q μ + eLorentzNorm g p q μ)`. -/
theorem eLorentzNorm_add_le {E : Type*} [SeminormedAddCommGroup E]
    (f g : α → E) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (μ : Measure α) :
    eLorentzNorm (f + g) p q μ ≤
      ENNReal.ofReal (2 ^ ((p⁻¹).toReal + max ((q⁻¹).toReal - 1) 0)) *
        (eLorentzNorm f p q μ + eLorentzNorm g p q μ) := by
  have hshift : ∀ s : ℝ, 0 < s → μ.decreasingRearrangement (‖(f + g) ·‖ₑ) s ≤
      μ.decreasingRearrangement (‖f ·‖ₑ) (2⁻¹ * s) +
        μ.decreasingRearrangement (‖g ·‖ₑ) (2⁻¹ * s) := fun s hs ↦ by
    have hsum : s = 2⁻¹ * s + 2⁻¹ * s := by ring
    calc μ.decreasingRearrangement (‖(f + g) ·‖ₑ) s
        ≤ μ.decreasingRearrangement ((‖f ·‖ₑ) + (‖g ·‖ₑ)) (2⁻¹ * s + 2⁻¹ * s) := by
          rw [← hsum]; exact μ.decreasingRearrangement_mono (fun x ↦ eNorm_add_le (f x) (g x)) s
      _ ≤ _ := μ.decreasingRearrangement_add_le _ _ (by positivity) (by positivity)
  have hs_scale : ∀ s : ℝ, 0 < s → ENNReal.ofReal s ^ (p⁻¹).toReal =
      ENNReal.ofReal (2 ^ (p⁻¹).toReal) * ENNReal.ofReal (2⁻¹ * s) ^ (p⁻¹).toReal := fun s hs ↦ by
    have hs2 : 0 < 2⁻¹ * s := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hs, ENNReal.ofReal_rpow_of_pos hs2,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [← Real.mul_rpow two_pos.le hs2.le, mul_inv_cancel_left₀ two_ne_zero]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · have hmax : max (((∞ : ℝ≥0∞)⁻¹).toReal - 1) 0 = 0 := by simp
    simp only [eLorentzNorm, hp0, ENNReal.top_ne_zero, or_self, ↓reduceIte, hmax, add_zero]
    rw [mul_add]; refine iSup₂_le fun s (hs : 0 < s) ↦ ?_
    have hs2 : 0 < 2⁻¹ * s := by positivity
    refine ((mul_le_mul_right (hshift s hs) _).trans_eq ?_).trans
      (add_le_add (mul_le_mul_right (le_iSup₂_of_le (2⁻¹ * s) hs2 le_rfl) _)
        (mul_le_mul_right (le_iSup₂_of_le (2⁻¹ * s) hs2 le_rfl) _))
    rw [hs_scale s hs, mul_add, mul_assoc, mul_assoc]
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    simp only [eLorentzNorm, hp0, hq0, or_self, ↓reduceIte, hqtop]
    set F : ℝ → ℝ≥0∞ :=
      fun u ↦ ENNReal.ofReal u ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) u
    set G : ℝ → ℝ≥0∞ :=
      fun u ↦ ENNReal.ofReal u ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖g ·‖ₑ) u
    have hF_meas : Measurable F :=
      (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
    have hG_meas : Measurable G :=
      (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
    have hFG2 : Measurable fun s : ℝ ↦
        (F (2⁻¹ * s) + G (2⁻¹ * s)) ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
      (((hF_meas.comp (measurable_id.const_mul 2⁻¹)).add
        (hG_meas.comp (measurable_id.const_mul 2⁻¹))).pow_const _).mul
          ENNReal.measurable_ofReal.fun_inv
    have hint_le : ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal *
          μ.decreasingRearrangement (‖(f + g) ·‖ₑ) s) ^ q.toReal * (ENNReal.ofReal s)⁻¹ ≤
        ENNReal.ofReal (2 ^ (p⁻¹).toReal) ^ q.toReal *
          ∫⁻ u in Ioi (0 : ℝ), (F u + G u) ^ q.toReal * (ENNReal.ofReal u)⁻¹ := by
      rw [← setLIntegral_Ioi_comp_mul_left_mul_inv (fun u ↦ (F u + G u) ^ q.toReal) (c := 2⁻¹)
        (by positivity), ← lintegral_const_mul _ hFG2]
      refine setLIntegral_mono (hFG2.const_mul _) fun s (hs : 0 < s) ↦ ?_
      have hpt : ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖(f + g) ·‖ₑ) s ≤
          ENNReal.ofReal (2 ^ (p⁻¹).toReal) * (F (2⁻¹ * s) + G (2⁻¹ * s)) :=
        (mul_le_mul_right (hshift s hs) _).trans_eq (by rw [hs_scale s hs]; dsimp [F, G]; ring)
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow hpt hq.le) _
    have hstep1 := ENNReal.rpow_le_rpow hint_le (ENNReal.toReal_nonneg (a := q⁻¹))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q⁻¹)), ← ENNReal.rpow_mul,
      ENNReal.toReal_inv q, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one] at hstep1
    have hstep2 := logHaar_Lp_add_le hF_meas hG_meas hq
    simp only [one_div] at hstep2
    rw [Real.rpow_add two_pos, ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.toReal_inv q]
    exact hstep1.trans (mul_le_mul_right hstep2 _)

/-- Closure of `MemLorentz` under addition for all exponents `p, q : ℝ≥0∞`. -/
theorem MemLorentz.add {E : Type*} [SeminormedAddCommGroup E] {f g : α → E} {p q : ℝ≥0∞}
    (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) : MemLorentz (f + g) p q μ := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  exact (eLorentzNorm_add_le f g hp0 hq0 μ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩))

/-- Closure of `MemLorentz` under negation for all exponents `p, q : ℝ≥0∞`. -/
theorem MemLorentz.neg {E : Type*} [SeminormedAddCommGroup E] {f : α → E} {p q : ℝ≥0∞}
    (hf : MemLorentz f p q μ) : MemLorentz (-f) p q μ := ⟨hf.1.neg, by simpa using hf.2⟩

/-- Closure of `MemLorentz` under subtraction for all exponents `p, q : ℝ≥0∞`. -/
theorem MemLorentz.sub {E : Type*} [SeminormedAddCommGroup E] {f g : α → E} {p q : ℝ≥0∞}
    (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) : MemLorentz (f - g) p q μ :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Closure of `MemLorentz` under scalar multiplication over a normed field `𝕜`. -/
theorem MemLorentz.const_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : α → E} {p q : ℝ≥0∞} (hf : MemLorentz f p q μ) (k : 𝕜) :
    MemLorentz (k • f) p q μ :=
  ⟨hf.1.const_smul k, (eLorentzNorm_const_smul k f p q μ).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

/-- The **Lorentz subspace** `L^{p,q}(μ)` bundled as a `𝕜`-linear `Submodule 𝕜 (α → E)`. -/
def lorentzSubmodule (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p q : ℝ≥0∞) (μ : Measure α) : Submodule 𝕜 (α → E) where
  carrier := {f | MemLorentz f p q μ}
  zero_mem' := MemLorentz.zero
  add_mem' hf hg := hf.add hg
  smul_mem' k _ hf := hf.const_smul k

/-- Carrier-set unfolding of `MeasureTheory.lorentzSubmodule`. -/
theorem lorentzSubmodule_def (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p q : ℝ≥0∞) (μ : Measure α) :
    (lorentzSubmodule 𝕜 E p q μ : Set (α → E)) = {f | MemLorentz f p q μ} := (rfl)

/-- Membership characterization for `MeasureTheory.lorentzSubmodule`. -/
@[simp, grind =] theorem mem_lorentzSubmodule_iff {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {p q : ℝ≥0∞} {f : α → E} :
    f ∈ lorentzSubmodule 𝕜 E p q μ ↔ MemLorentz f p q μ := Iff.rfl

end AlgebraicClosure

section Staircase

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma eLorentzNorm_top_right_le {E : Type*} [ENorm E]
    (f : α → E) {p q₁ : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq₁0 : q₁ ≠ 0) (μ : Measure α) :
    eLorentzNorm f p ∞ μ ≤
      ENNReal.ofReal ((q₁.toReal / p.toReal) ^ (q₁⁻¹).toReal) * eLorentzNorm f p q₁ μ := by
  rcases eq_or_ne q₁ ∞ with rfl | hq₁top; · simp
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq₁ : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 hq₁top
  simp only [eLorentzNorm, hp0, hq₁0, ENNReal.top_ne_zero, or_self, ↓reduceIte, hq₁top]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  have hs_gt : -1 < q₁.toReal / p.toReal - 1 := by have := div_pos hq₁ hp; linarith
  have hint_pow : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (q₁.toReal / p.toReal - 1)) =
      ENNReal.ofReal (p.toReal / q₁.toReal) * ENNReal.ofReal t ^ (q₁.toReal / p.toReal) := by
    rw [TauCeti.lintegral_ofReal_rpow_Ioo hs_gt ht.le, sub_add_cancel,
      ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have hmeas_rhs : Measurable fun s : ℝ ↦
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
        (ENNReal.ofReal s)⁻¹ :=
    (((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement _)).pow_const _).mul ENNReal.measurable_ofReal.fun_inv
  have hle_int : ENNReal.ofReal (p.toReal / q₁.toReal) *
      (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ q₁.toReal ≤
      ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
          (ENNReal.ofReal s)⁻¹ := by
    calc ENNReal.ofReal (p.toReal / q₁.toReal) *
            (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) t) ^ q₁.toReal
        = ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (q₁.toReal / p.toReal - 1)) *
            μ.decreasingRearrangement (‖f ·‖ₑ) t ^ q₁.toReal := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq₁.le, ← ENNReal.rpow_mul, ENNReal.toReal_inv,
            inv_mul_eq_div, ← mul_assoc, ← hint_pow, ← lintegral_mul_const _ (by fun_prop)]
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) t,
            (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
              (ENNReal.ofReal s)⁻¹ :=
          setLIntegral_mono hmeas_rhs fun s ⟨hs0, hst⟩ ↦ by
            have hanti := μ.antitone_decreasingRearrangement (‖f ·‖ₑ) hst.le
            have hrew : ENNReal.ofReal (s ^ (q₁.toReal / p.toReal - 1)) =
                (ENNReal.ofReal s ^ (p⁻¹).toReal) ^ q₁.toReal * (ENNReal.ofReal s)⁻¹ := by
              rw [← ENNReal.rpow_mul, ENNReal.toReal_inv, inv_mul_eq_div,
                ENNReal.ofReal_rpow_of_pos hs0, ← ENNReal.ofReal_inv_of_pos hs0,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
                ← Real.rpow_neg_one, ← Real.rpow_add hs0, sub_eq_add_neg]
            rw [hrew, ENNReal.mul_rpow_of_nonneg _ _ hq₁.le, mul_right_comm]; gcongr
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  have hinv_cancel :
      ENNReal.ofReal (q₁.toReal / p.toReal) * ENNReal.ofReal (p.toReal / q₁.toReal) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_cancel₀ hp.ne', div_self hq₁.ne',
      ENNReal.ofReal_one]
  have hmul := mul_le_mul_right hle_int (ENNReal.ofReal (q₁.toReal / p.toReal))
  rw [← mul_assoc, hinv_cancel, one_mul] at hmul
  have hrpow := ENNReal.rpow_le_rpow hmul (ENNReal.toReal_nonneg (a := q₁⁻¹))
  rwa [← ENNReal.rpow_mul, ENNReal.toReal_inv q₁, mul_inv_cancel₀ hq₁.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq₁.le),
    ENNReal.ofReal_rpow_of_pos (div_pos hq₁ hp), ← ENNReal.toReal_inv q₁] at hrpow

/-- **The Lorentz exponent staircase.** For `0 < p < ∞`, `0 < q₁ ≤ q₂ ≤ ∞`, and every function
`f : α → E`, `eLorentzNorm f p q₂ μ ≤ (q₁ / p) ^ (1/q₁ - 1/q₂) * eLorentzNorm f p q₁ μ`. -/
theorem eLorentzNorm_le_of_exponent_le {E : Type*} [ENorm E]
    (f : α → E) {p q₁ q₂ : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq₁0 : q₁ ≠ 0) (hle : q₁ ≤ q₂) (μ : Measure α) :
    eLorentzNorm f p q₂ μ ≤
      ENNReal.ofReal ((q₁.toReal / p.toReal) ^ ((q₁⁻¹).toReal - (q₂⁻¹).toReal)) *
        eLorentzNorm f p q₁ μ := by
  rcases eq_or_ne q₂ ∞ with rfl | hq₂top
  · simpa using eLorentzNorm_top_right_le f hp0 hptop hq₁0 μ
  have hq₁top : q₁ ≠ ∞ := ne_top_of_le_ne_top hq₂top hle
  have hq₂0 : q₂ ≠ 0 := (pos_iff_ne_zero.2 hq₁0 |>.trans_le hle).ne'
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq₁ : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 hq₁top
  have hq₂ : 0 < q₂.toReal := ENNReal.toReal_pos hq₂0 hq₂top
  have hq₁₂ : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂top hle
  have hsub : 0 ≤ q₂.toReal - q₁.toReal := sub_nonneg.2 hq₁₂
  set M := eLorentzNorm f p ∞ μ
  set I₁ := ∫⁻ s in Ioi (0 : ℝ),
    (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
      (ENNReal.ofReal s)⁻¹
  have hmeas : Measurable fun s : ℝ ↦
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₁.toReal *
        (ENNReal.ofReal s)⁻¹ :=
    (((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_decreasingRearrangement _)).pow_const _).mul ENNReal.measurable_ofReal.fun_inv
  have hint_le : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q₂.toReal *
        (ENNReal.ofReal s)⁻¹ ≤ M ^ (q₂.toReal - q₁.toReal) * I₁ := by
    rw [← lintegral_const_mul _ hmeas]
    refine setLIntegral_mono (hmeas.const_mul _) fun s (hs : 0 < s) ↦ ?_
    have huM : ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s ≤ M := by
      simp only [M, eLorentzNorm, hp0, ENNReal.top_ne_zero, or_self, ↓reduceIte]
      exact le_iSup₂_of_le s hs le_rfl
    conv_lhs => rw [← sub_add_cancel q₂.toReal q₁.toReal,
      ENNReal.rpow_add_of_nonneg _ _ hsub hq₁.le, mul_assoc]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow huM hsub) _
  have hrpow := ENNReal.rpow_le_rpow hint_le (ENNReal.toReal_nonneg (a := q₂⁻¹))
  have hlhs := eLorentzNorm_eq_lintegral_rpow f hp0 hq₂0 hq₂top μ
  have hI₁_eq : I₁ ^ (q₂⁻¹).toReal = eLorentzNorm f p q₁ μ ^ (q₁.toReal / q₂.toReal) := by
    simp only [eLorentzNorm, hp0, hq₁0, or_self, ↓reduceIte, hq₁top, I₁, ← ENNReal.rpow_mul,
      ENNReal.toReal_inv]; congr 1; field_simp
  have hexp_nonneg : 0 ≤ 1 - q₁.toReal / q₂.toReal := sub_nonneg.2 ((div_le_one hq₂).2 hq₁₂)
  calc eLorentzNorm f p q₂ μ
      ≤ (M ^ (q₂.toReal - q₁.toReal) * I₁) ^ (q₂⁻¹).toReal := hlhs ▸ hrpow
    _ = M ^ (1 - q₁.toReal / q₂.toReal) * eLorentzNorm f p q₁ μ ^ (q₁.toReal / q₂.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_nonneg (a := q₂⁻¹)),
          ← ENNReal.rpow_mul, hI₁_eq]
        congr 2; rw [ENNReal.toReal_inv]; field_simp
    _ ≤ (ENNReal.ofReal ((q₁.toReal / p.toReal) ^ (q₁⁻¹).toReal) * eLorentzNorm f p q₁ μ) ^
          (1 - q₁.toReal / q₂.toReal) *
          eLorentzNorm f p q₁ μ ^ (q₁.toReal / q₂.toReal) :=
        mul_le_mul_left
          (ENNReal.rpow_le_rpow (eLorentzNorm_top_right_le f hp0 hptop hq₁0 μ) hexp_nonneg) _
    _ = ENNReal.ofReal ((q₁.toReal / p.toReal) ^ ((q₁⁻¹).toReal - (q₂⁻¹).toReal)) *
          eLorentzNorm f p q₁ μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hexp_nonneg, mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ hexp_nonneg (div_nonneg hq₁.le hq₂.le),
          sub_add_cancel, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (div_pos hq₁ hp) _),
          ← Real.rpow_mul (div_pos hq₁ hp).le]
        congr 3; rw [ENNReal.toReal_inv, ENNReal.toReal_inv]; field_simp

/-- **Lorentz staircase inclusion (`L^{p,q₁}(μ) ⊆ L^{p,q₂}(μ)`).** For `0 < p < ∞` and
`0 < q₁ ≤ q₂ ≤ ∞`, membership in `L^{p,q₁}(μ)` implies membership in `L^{p,q₂}(μ)`. -/
theorem MemLorentz.mono_exponent {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : α → E} {p q₁ q₂ : ℝ≥0∞} (hf : MemLorentz f p q₁ μ)
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq₁0 : q₁ ≠ 0) (hle : q₁ ≤ q₂) : MemLorentz f p q₂ μ :=
  ⟨hf.1, (eLorentzNorm_le_of_exponent_le f hp0 hptop hq₁0 hle μ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- **Chebyshev's inequality in Lorentz form (`q₁ = p`, `q₂ = ∞`).** For every `p : ℝ≥0∞` and every
function `f : α → E`, `eLorentzNorm f p ∞ μ ≤ eLorentzNorm f p p μ` with sharp constant `1`. -/
theorem eLorentzNorm_top_right_le_same {E : Type*} [ENorm E] (f : α → E) (p : ℝ≥0∞)
    (μ : Measure α) : eLorentzNorm f p ∞ μ ≤ eLorentzNorm f p p μ := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne p ∞ with rfl | hptop; · exact le_rfl
  simpa [div_self (ENNReal.toReal_pos hp0 hptop).ne'] using
    eLorentzNorm_top_right_le f hp0 hptop hp0 μ

/-- The canonical weak-`L^p` power profile `x ↦ x ^ (-1/p)` on `(0, ∞)` (extended by `0` on
`(-∞, 0]`), separating `L^{p,∞}((0, ∞), dx)` from `L^{p,q}((0, ∞), dx)` for all finite `q`. -/
def weakLpPowerProfile (p : ℝ≥0∞) (x : ℝ) : ℝ := if 0 < x then x ^ (-(p⁻¹).toReal) else 0

/-- Definitional unfolding of `MeasureTheory.weakLpPowerProfile`. -/
theorem weakLpPowerProfile_def (p : ℝ≥0∞) (x : ℝ) :
    weakLpPowerProfile p x = if 0 < x then x ^ (-(p⁻¹).toReal) else 0 := (rfl)

/-- Evaluation of `weakLpPowerProfile p` at positive points `x > 0`. -/
@[simp, grind =] theorem weakLpPowerProfile_of_pos (p : ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    weakLpPowerProfile p x = x ^ (-(p⁻¹).toReal) := ite_eq_left_iff.2 fun h ↦ (h hx).elim

/-- Evaluation of `weakLpPowerProfile p` at nonpositive points `x ≤ 0`. -/
@[simp, grind =] theorem weakLpPowerProfile_of_nonpos (p : ℝ≥0∞) {x : ℝ} (hx : x ≤ 0) :
    weakLpPowerProfile p x = 0 := ite_eq_right_iff.2 fun h ↦ (hx.not_gt h).elim

/-- The canonical weak-`L^p` power profile `weakLpPowerProfile p` is Borel measurable on `ℝ`. -/
@[fun_prop] theorem measurable_weakLpPowerProfile (p : ℝ≥0∞) :
    Measurable (weakLpPowerProfile p) := by
  have heq : weakLpPowerProfile p = (Ioi (0 : ℝ)).indicator (fun x ↦ x ^ (-(p⁻¹).toReal)) := by
    ext x; by_cases hx : 0 < x <;> simp [weakLpPowerProfile, hx]
  exact heq ▸ (measurable_id.pow_const _).indicator measurableSet_Ioi

private theorem decreasingRearrangement_weakLpPowerProfile {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {s : ℝ} (hs : 0 < s) :
    (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement (‖weakLpPowerProfile p ·‖ₑ) s =
      ENNReal.ofReal (s ^ (-(p⁻¹).toReal)) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpinv : 0 < (p⁻¹).toReal := ENNReal.toReal_inv p ▸ inv_pos.2 hp
  have hrpow_swap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      x < y ^ (-p.toReal) ↔ y < x ^ (-(p⁻¹).toReal) := ⟨fun hxy ↦ by
    have h1 := Real.rpow_lt_rpow hx.le hxy hpinv
    rw [← Real.rpow_mul hy.le, ENNReal.toReal_inv p, neg_mul, mul_inv_cancel₀ hp.ne',
      Real.rpow_neg_one] at h1
    have h2 := (lt_inv_comm₀ (Real.rpow_pos_of_pos hx _) hy).1 h1
    rwa [← Real.rpow_neg hx.le, ← ENNReal.toReal_inv p] at h2, fun hyx ↦ by
    have h1 := Real.rpow_lt_rpow hy.le hyx hp
    rw [← Real.rpow_mul hx.le, ENNReal.toReal_inv p, neg_mul, inv_mul_cancel₀ hp.ne',
      Real.rpow_neg_one] at h1
    have h2 := (lt_inv_comm₀ (Real.rpow_pos_of_pos hy _) hx).1 h1
    rwa [← Real.rpow_neg hy.le] at h2⟩
  refine eq_of_forall_ofReal_lt_iff fun r hr ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff,
    ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hs _)]
  have hset : {y : ℝ | ENNReal.ofReal r < ‖weakLpPowerProfile p y‖ₑ} ∩ Ioi 0 =
      Ioo 0 (r ^ (-p.toReal)) := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    refine ⟨fun ⟨hy_lt, hy0⟩ ↦ ?_, fun ⟨hy0, hy_lt⟩ ↦ ⟨?_, hy0⟩⟩
    · rw [weakLpPowerProfile_of_pos p hy0, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hy0 _),
        ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hy0 _)] at hy_lt
      exact ⟨hy0, (hrpow_swap hy0 hr).2 hy_lt⟩
    · rw [weakLpPowerProfile_of_pos p hy0, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hy0 _),
        ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hy0 _)]
      exact (hrpow_swap hy0 hr).1 hy_lt
  rw [Measure.restrict_apply' measurableSet_Ioi, hset, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hr _)]
  exact hrpow_swap hs hr

/-- On `((0, ∞), dx)` and `0 < p < ∞`, `weakLpPowerProfile p` has weak-`L^p` norm equal to `1`. -/
theorem eLorentzNorm_weakLpPowerProfile_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLorentzNorm (weakLpPowerProfile p) p ∞ (volume.restrict (Ioi 0)) = 1 := by
  rw [eLorentzNorm_top_right _ hp0]
  have h1 : ∀ s : ℝ, 0 < s → ENNReal.ofReal s ^ (p⁻¹).toReal *
      (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement
        (‖weakLpPowerProfile p ·‖ₑ) s = 1 := fun s hs ↦ by
    rw [decreasingRearrangement_weakLpPowerProfile hp0 hptop hs,
      ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  exact le_antisymm (iSup₂_le fun s (hs : 0 < s) ↦ (h1 s hs).le)
    (le_iSup₂_of_le 1 (mem_Ioi.2 one_pos) (h1 1 one_pos).ge)

/-- On `((0, ∞), dx)` and `0 < p < ∞`, `weakLpPowerProfile p` belongs to `L^{p,∞}`. -/
theorem memLorentz_weakLpPowerProfile_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    MemLorentz (weakLpPowerProfile p) p ∞ (volume.restrict (Ioi 0)) :=
  ⟨(measurable_weakLpPowerProfile p).aestronglyMeasurable,
    by rw [eLorentzNorm_weakLpPowerProfile_top hp0 hptop]; exact ENNReal.one_lt_top⟩

/-- On `((0, ∞), dx)` and `0 < p < ∞`, `weakLpPowerProfile p` has infinite `L^{p,q}` functional for
every `0 < q < ∞`. -/
theorem eLorentzNorm_weakLpPowerProfile_eq_top {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    eLorentzNorm (weakLpPowerProfile p) p q (volume.restrict (Ioi 0)) = ∞ := by
  have hqinv : 0 < (q⁻¹).toReal :=
    ENNReal.toReal_inv q ▸ inv_pos.2 (ENNReal.toReal_pos hq0 hqtop)
  rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop]
  have hint : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal *
        (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement
          (‖weakLpPowerProfile p ·‖ₑ) s) ^ q.toReal * (ENNReal.ofReal s)⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-1 : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [decreasingRearrangement_weakLpPowerProfile hp0 hptop hs,
        ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one,
        ENNReal.one_rpow, one_mul, ← ENNReal.ofReal_inv_of_pos hs, Real.rpow_neg_one]
  rw [hint, TauCeti.lintegral_ofReal_rpow_Ioi, ENNReal.top_rpow_of_pos hqinv]

/-- On `((0, ∞), dx)` and `0 < p < ∞`, `weakLpPowerProfile p` does not belong to `L^{p,q}` for any
`0 < q < ∞`. -/
theorem not_memLorentz_weakLpPowerProfile {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    ¬ MemLorentz (weakLpPowerProfile p) p q (volume.restrict (Ioi 0)) := by
  rw [memLorentz_iff, eLorentzNorm_weakLpPowerProfile_eq_top hp0 hptop hq0 hqtop]; simp

/-- **Strict separation of weak `L^p` from `L^{p,q}`.** For every `0 < p < ∞`, there exists a
function `f : ℝ → ℝ` belonging to `L^{p,∞}((0, ∞), dx)` with norm `1` that belongs to `L^{p,q}` for
no `0 < q < ∞`. -/
theorem exists_memLorentz_top_and_not_memLorentz {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    ∃ f : ℝ → ℝ, eLorentzNorm f p ∞ (volume.restrict (Ioi 0)) = 1 ∧
      MemLorentz f p ∞ (volume.restrict (Ioi 0)) ∧
      ∀ q : ℝ≥0∞, q ≠ 0 → q ≠ ∞ → ¬ MemLorentz f p q (volume.restrict (Ioi 0)) :=
  ⟨weakLpPowerProfile p, eLorentzNorm_weakLpPowerProfile_top hp0 hptop,
    memLorentz_weakLpPowerProfile_top hp0 hptop,
    fun _ hq0 hqtop ↦ not_memLorentz_weakLpPowerProfile hp0 hptop hq0 hqtop⟩

end Staircase

end MeasureTheory
