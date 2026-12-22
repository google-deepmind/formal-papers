module

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Extended Donsker–Varadhan Inequality, Prior-Mixture Martingales, and Uniform Interval KL

PAC-Bayesian variational bounds, parameterized prior-mixture martingales, and uniform interval
relative entropy for time-uniform coin-betting confidence bands:
- **Extended `ℝ≥0∞` Donsker–Varadhan inequality**: monotone truncation `min (g y) n` over
  `TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv` (`ℝ≥0∞`, `EReal`, and finite
  `ENNReal.ofReal` forms), multiplicative PAC-Bayes corollaries under `EReal.exp (g y) ≤ c * M y`
  (automatically avoiding `Real.log 0`), and the average-exceeds-infimum lemma.
- **Prior-mixture martingales and Ville's inequality**: `mixtureLProcess π M` and its real
  projection `mixtureProcess π M`, proved via Tonelli to preserve `IsTestSupermartingale`,
  `IsEProcess`, and `IsTestMartingale`, coinciding `P`-a.e. with `∫ y, M y n ω ∂π`, with
  infinite-horizon Ville and coverage bounds on measurable events.
- **Uniform interval probability measure and exact KL divergence**: `uniformIccMeasure a b` on
  `[a, b]` (Dirac at `a` for `b ≤ a`), Radon–Nikodym density, and exact KL divergence formulas.

## Main declarations
- `ProbabilityTheory.lintegral_le_klDiv_add_toENNReal_log_lintegral_exp`,
  `ProbabilityTheory.lintegral_le_klDiv_add_log_lintegral_exp`,
  `ProbabilityTheory.lintegral_le_klDiv_add_ofReal_log_lintegral_exp`,
  `ProbabilityTheory.lintegral_le_klDiv_add_toENNReal_log_mul`,
  `ProbabilityTheory.lintegral_le_klDiv_add_log_add_log`,
  `ProbabilityTheory.lintegral_le_klDiv_add_ofReal_log_mul`,
  `ProbabilityTheory.lintegral_le_klDiv_add_ofReal_log_div`,
  `ProbabilityTheory.exists_mem_le_lintegral_of_ae`, `ProbabilityTheory.exists_mem_le_lintegral`.
- `ProbabilityTheory.mixtureLProcess`, `ProbabilityTheory.mixtureProcess`,
  `ProbabilityTheory.stronglyAdapted_mixtureProcess`,
  `ProbabilityTheory.ae_mixtureProcess_eq_integral`,
  `ProbabilityTheory.lintegral_mixtureLProcess_le_one`,
  `ProbabilityTheory.lintegral_mixtureLProcess_eq_one`,
  `ProbabilityTheory.isTestSupermartingale_mixtureProcess`,
  `ProbabilityTheory.isEProcess_mixtureProcess`,
  `ProbabilityTheory.isTestMartingale_mixtureProcess`,
  `ProbabilityTheory.measure_exists_one_div_le_mixtureProcess`,
  `ProbabilityTheory.measureReal_exists_one_div_le_mixtureProcess`,
  `ProbabilityTheory.measure_exists_ofReal_one_div_le_mixtureLProcess`,
  `ProbabilityTheory.one_sub_le_measureReal_forall_mixtureLProcess_lt`,
  `ProbabilityTheory.one_sub_le_measureReal_forall_mixtureLProcess_le`.
- `ProbabilityTheory.uniformIccMeasure`, `ProbabilityTheory.uniformIccMeasure_eq_withDensity`,
  `ProbabilityTheory.klDiv_uniformIccMeasure_of_subset`,
  `ProbabilityTheory.klDiv_uniformIccMeasure_unitInterval`,
  `ProbabilityTheory.klDiv_uniformIccMeasure_of_le`,
  `ProbabilityTheory.klDiv_uniformIccMeasure_self_unitInterval`.
- `ProbabilityTheory.klDiv_uniformIccMeasure_half`,
  `ProbabilityTheory.klDiv_uniformIccMeasure_zero_zero`,
  `ProbabilityTheory.exists_nontrivial_donsker_varadhan_sharp`,
  `ProbabilityTheory.exists_nontrivial_mixtureProcess_martingale_and_supermartingale`.

## References

* Eugenio Clerico, Hamish E Flynn, Patrick Rebeschini, *Uniform mean estimation for monotonic
  processes*, arXiv:2502.01244 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set MeasureTheory InformationTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Extended `ℝ≥0∞` Donsker–Varadhan variational inequality -/

section ExtendedDonskerVaradhan

private lemma monotone_erealExp_coe : Monotone (fun x : ℝ≥0∞ ↦ EReal.exp (x : EReal)) :=
  fun _ _ h ↦ EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)

private lemma erealExp_coe_eq_ofReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    EReal.exp (x : EReal) = ENNReal.ofReal (Real.exp x.toReal) := by lift x to ℝ≥0 using hx; rfl

private lemma one_le_lintegral_erealExp {β : Type*} [MeasurableSpace β] (π : Measure β)
    [IsProbabilityMeasure π] (g : β → ℝ≥0∞) : 1 ≤ ∫⁻ y, EReal.exp (g y : EReal) ∂π :=
  (by simp : (1 : ℝ≥0∞) = ∫⁻ _ : β, 1 ∂π).trans_le <|
    lintegral_mono fun y ↦ EReal.one_le_exp_iff.mpr (EReal.coe_ennreal_nonneg (g y))

private lemma toENNReal_log_eq_ofReal {x : ℝ≥0∞} (h1 : 1 ≤ x) (htop : x ≠ ⊤) :
    (ENNReal.log x).toENNReal = ENNReal.ofReal (Real.log x.toReal) := by
  rw [ENNReal.log_pos_real (zero_lt_one.trans_le h1).ne' htop, EReal.real_coe_toENNReal]

variable {β : Type*} [MeasurableSpace β] {ρ π : Measure β}

private lemma one_le_mul_lintegral_of_ae [IsProbabilityMeasure π] {g M : β → ℝ≥0∞}
    (hM : Measurable M) {c : ℝ≥0∞} (hbound : ∀ᵐ y ∂π, EReal.exp (g y : EReal) ≤ c * M y) :
    1 ≤ c * ∫⁻ y, M y ∂π :=
  (one_le_lintegral_erealExp π g).trans <|
    (lintegral_mono_ae hbound).trans_eq (lintegral_const_mul c hM)

/-- **Extended Donsker–Varadhan inequality (`ℝ≥0∞` form)** via truncation `min (g y) n` over
`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`. -/
theorem lintegral_le_klDiv_add_toENNReal_log_lintegral_exp [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure π] {g : β → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂ρ ≤
      klDiv ρ π + (ENNReal.log (∫⁻ y, EReal.exp (g y : EReal) ∂π)).toENNReal := by
  set Z : ℝ≥0∞ := ∫⁻ y, EReal.exp (g y : EReal) ∂π
  have hZ1 : 1 ≤ Z := one_le_lintegral_erealExp π g
  by_cases hkl : klDiv ρ π = ⊤; · simp [hkl]
  by_cases hZtop : Z = ⊤; · simp [hZtop]
  rw [toENNReal_log_eq_ofReal hZ1 hZtop]
  have hsup : (fun y ↦ ⨆ n : ℕ, min (g y) (n : ℝ≥0∞)) = g := by
    ext y; refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
    by_cases htop : g y = ⊤
    · rw [htop]; simpa only [top_le_iff, min_eq_right le_top] using ENNReal.iSup_natCast
    · obtain ⟨n, hn⟩ := exists_nat_gt (g y).toReal
      exact le_iSup_of_le n (by rw [min_eq_left]; exact (ENNReal.ofReal_toReal htop) ▸
        (ENNReal.ofReal_le_ofReal hn.le).trans_eq (by simp))
  rw [← hsup, lintegral_iSup (fun _ ↦ hg.min measurable_const)
    (fun _ _ hmn _ ↦ min_le_min_left _ (Nat.cast_le.mpr hmn))]
  refine iSup_le fun n ↦ ?_
  let fn : β → ℝ := fun y ↦ (min (g y) (n : ℝ≥0∞)).toReal
  have htop (y : β) : min (g y) (n : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  have hle (y : β) : fn y ≤ n := by
    simpa [fn] using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (g y) n)
  have hfn_int : Integrable fn ρ := .of_bound
    (hg.min measurable_const).ennreal_toReal.aestronglyMeasurable n <|
    Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hle y
  have hexp_int : Integrable (fun y ↦ Real.exp (fn y)) π := .of_bound
    (hg.min measurable_const).ennreal_toReal.exp.aestronglyMeasurable (Real.exp n) <|
    Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hle y)
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ρ) (ν := π)
    hfn_int hexp_int
  have hgn_eq : ∫⁻ y, min (g y) (n : ℝ≥0∞) ∂ρ = ENNReal.ofReal (∫ y, fn y ∂ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfn_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_toReal (htop y)).symm
  have hZn_le : ∫ y, Real.exp (fn y) ∂π ≤ Z.toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.toReal_mono hZtop ?_
    rw [ofReal_integral_eq_lintegral_ofReal hexp_int
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact (lintegral_congr fun y ↦ (erealExp_coe_eq_ofReal (htop y)).symm).trans_le
      (lintegral_mono fun y ↦ monotone_erealExp_coe (min_le_left _ _))
  have hZn_pos : 0 < ∫ y, Real.exp (fn y) ∂π := lt_of_lt_of_le zero_lt_one <|
    (by simp : (1 : ℝ) = ∫ _ : β, 1 ∂π).trans_le <|
      integral_mono (integrable_const 1) hexp_int fun _ ↦ Real.one_le_exp ENNReal.toReal_nonneg
  have hsub : ∫ y, fn y ∂ρ - Real.log (∫ y, Real.exp (fn y) ∂π) ≤ (klDiv ρ π).toReal := by
    by_cases hneg : ∫ y, fn y ∂ρ - Real.log (∫ y, Real.exp (fn y) ∂π) ≤ 0
    · exact hneg.trans ENNReal.toReal_nonneg
    · push Not at hneg; rw [← ENNReal.toReal_ofReal hneg.le]; exact ENNReal.toReal_mono hkl hdv
  rw [hgn_eq, ← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
    (Real.log_nonneg (by simpa using ENNReal.toReal_mono hZtop hZ1))]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_log hZn_pos hZn_le])

/-- **Extended Donsker–Varadhan inequality (`EReal` form)**. -/
theorem lintegral_le_klDiv_add_log_lintegral_exp [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    ((∫⁻ y, g y ∂ρ : ℝ≥0∞) : EReal) ≤
      (klDiv ρ π : EReal) + ENNReal.log (∫⁻ y, EReal.exp (g y : EReal) ∂π) := by
  have hle := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (lintegral_le_klDiv_add_toENNReal_log_lintegral_exp (ρ := ρ) (π := π) hg)
  rwa [EReal.coe_ennreal_add, EReal.coe_toENNReal
    (ENNReal.zero_le_log_iff.mpr (one_le_lintegral_erealExp π g))] at hle

/-- Finite-MGF specialization of extended Donsker–Varadhan in `ENNReal.ofReal` form. -/
theorem lintegral_le_klDiv_add_ofReal_log_lintegral_exp [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure π] {g : β → ℝ≥0∞} (hg : Measurable g)
    (hfin : ∫⁻ y, EReal.exp (g y : EReal) ∂π ≠ ⊤) :
    ∫⁻ y, g y ∂ρ ≤
      klDiv ρ π + ENNReal.ofReal (Real.log (∫⁻ y, EReal.exp (g y : EReal) ∂π).toReal) := by
  have h := lintegral_le_klDiv_add_toENNReal_log_lintegral_exp (ρ := ρ) (π := π) hg
  rwa [toENNReal_log_eq_ofReal (one_le_lintegral_erealExp π g) hfin] at h

/-- **PAC-Bayes multiplicative variational bound (`ℝ≥0∞` form)** under
`EReal.exp (g y : EReal) ≤ c * M y` `π`-a.e. -/
theorem lintegral_le_klDiv_add_toENNReal_log_mul [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    {g M : β → ℝ≥0∞} (hg : Measurable g) (hM : Measurable M) {c : ℝ≥0∞}
    (hbound : ∀ᵐ y ∂π, EReal.exp (g y : EReal) ≤ c * M y) :
    ∫⁻ y, g y ∂ρ ≤ klDiv ρ π + (ENNReal.log (c * ∫⁻ y, M y ∂π)).toENNReal :=
  (lintegral_le_klDiv_add_toENNReal_log_lintegral_exp (ρ := ρ) (π := π) hg).trans <|
    add_le_add_right (EReal.toENNReal_le_toENNReal <| ENNReal.log_le_log <|
      (lintegral_mono_ae hbound).trans_eq (lintegral_const_mul c hM)) _

/-- **PAC-Bayes multiplicative variational bound (`EReal` split form)**. -/
theorem lintegral_le_klDiv_add_log_add_log [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    {g M : β → ℝ≥0∞} (hg : Measurable g) (hM : Measurable M) {c : ℝ≥0∞}
    (hbound : ∀ᵐ y ∂π, EReal.exp (g y : EReal) ≤ c * M y) :
    ((∫⁻ y, g y ∂ρ : ℝ≥0∞) : EReal) ≤
      (klDiv ρ π : EReal) + ENNReal.log c + ENNReal.log (∫⁻ y, M y ∂π) := by
  rw [add_assoc, ← ENNReal.log_mul_add]
  exact (lintegral_le_klDiv_add_log_lintegral_exp hg).trans
    (add_le_add_right (ENNReal.log_le_log <|
      (lintegral_mono_ae hbound).trans_eq (lintegral_const_mul c hM)) _)

/-- Finite real-constant PAC-Bayes variational bound (automatically avoids `Real.log 0`). -/
theorem lintegral_le_klDiv_add_ofReal_log_mul [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    {g M : β → ℝ≥0∞} (hg : Measurable g) (hM : Measurable M) {C : ℝ} (hC : 0 ≤ C)
    (hM_fin : ∫⁻ y, M y ∂π ≠ ⊤)
    (hbound : ∀ᵐ y ∂π, EReal.exp (g y : EReal) ≤ ENNReal.ofReal C * M y) :
    ∫⁻ y, g y ∂ρ ≤ klDiv ρ π + ENNReal.ofReal (Real.log (C * (∫⁻ y, M y ∂π).toReal)) := by
  have h := lintegral_le_klDiv_add_toENNReal_log_mul (ρ := ρ) (π := π) hg hM hbound
  rwa [toENNReal_log_eq_ofReal (one_le_mul_lintegral_of_ae hM hbound)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_fin), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC] at h

/-- Level-`δ` PAC-Bayes variational bound when `∫⁻ y, M y ∂π ≤ ENNReal.ofReal (1 / δ)`. -/
theorem lintegral_le_klDiv_add_ofReal_log_div [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]
    {g M : β → ℝ≥0∞} (hg : Measurable g) (hM : Measurable M) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbound : ∀ᵐ y ∂π, EReal.exp (g y : EReal) ≤ ENNReal.ofReal C * M y)
    (hM_le : ∫⁻ y, M y ∂π ≤ ENNReal.ofReal (1 / δ)) :
    ∫⁻ y, g y ∂ρ ≤ klDiv ρ π + ENNReal.ofReal (Real.log (C / δ)) := by
  have hM_fin : ∫⁻ y, M y ∂π ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM_le
  have hpos : 0 < C * (∫⁻ y, M y ∂π).toReal := by
    have := ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_mul_lintegral_of_ae hM hbound)).ne'
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_fin)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at this
  have hM_toReal : (∫⁻ y, M y ∂π).toReal ≤ 1 / δ := by
    rw [← ENNReal.toReal_ofReal (one_div_nonneg.mpr hδ.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hM_le
  refine (lintegral_le_klDiv_add_ofReal_log_mul hg hM hC hM_fin hbound).trans ?_
  rw [div_eq_mul_one_div]
  exact add_le_add_right (ENNReal.ofReal_le_ofReal
    (Real.log_le_log hpos (mul_le_mul_of_nonneg_left hM_toReal hC))) _

/-- **Average exceeds infimum (`a.e.` support form)**: if `∀ᵐ y ∂ρ, y ∈ s`, then some `y ∈ s`
satisfies `g y ≤ ∫⁻ z, g z ∂ρ`. -/
theorem exists_mem_le_lintegral_of_ae [IsProbabilityMeasure ρ] {s : Set β}
    (hs : ∀ᵐ y ∂ρ, y ∈ s) {g : β → ℝ≥0∞} (hg : AEMeasurable g ρ) :
    ∃ y ∈ s, g y ≤ ∫⁻ z, g z ∂ρ := by
  by_contra h; push Not at h
  set L : ℝ≥0∞ := ∫⁻ z, g z ∂ρ
  by_cases htop : L = ⊤
  · obtain ⟨y, hy⟩ := hs.exists; exact (not_top_lt (htop ▸ h y hy)).elim
  · have hlt : ∀ᵐ y ∂ρ, L < g y := hs.mono fun y hy ↦ h y hy
    have hadd : ∫⁻ y, (L + (g y - L)) ∂ρ = L :=
      lintegral_congr_ae (hlt.mono fun _ hy ↦ add_tsub_cancel_of_le hy.le)
    rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one] at hadd
    have h0 : ∫⁻ y, (g y - L) ∂ρ = 0 := by
      simpa using (ENNReal.add_right_inj htop).mp (by simpa using hadd)
    obtain ⟨y, hy1, hy2⟩ := (hlt.and ((lintegral_eq_zero_iff'
      (hg.sub aemeasurable_const)).mp h0)).exists
    exact (tsub_pos_iff_lt.mpr hy1).ne' hy2

/-- **Average exceeds infimum (`ρ s = 1` form)** on a `ρ`-null-measurable set `s`. -/
theorem exists_mem_le_lintegral [IsProbabilityMeasure ρ] {s : Set β} (hs : NullMeasurableSet s ρ)
    (hρ : ρ s = 1) {g : β → ℝ≥0∞} (hg : AEMeasurable g ρ) : ∃ y ∈ s, g y ≤ ∫⁻ z, g z ∂ρ :=
  exists_mem_le_lintegral_of_ae (mem_ae_iff.mpr ((prob_compl_eq_zero_iff₀ hs).mpr hρ)) hg

end ExtendedDonskerVaradhan

/-! ### Parameterized prior-mixture martingales and Ville's inequality -/

section MixtureMartingale

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β}

/-- The `ℝ≥0∞`-valued prior-mixture process `n ω ↦ ∫⁻ y, ENNReal.ofReal (M y n ω) ∂π`. -/
noncomputable def mixtureLProcess (π : Measure β) (M : β → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (M y n ω) ∂π

lemma mixtureLProcess_def (π : Measure β) (M : β → ℕ → Ω → ℝ) :
    mixtureLProcess π M = fun n ω ↦ ∫⁻ y, ENNReal.ofReal (M y n ω) ∂π := rfl

@[grind =] lemma mixtureLProcess_apply (π : Measure β) (M : β → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mixtureLProcess π M n ω = ∫⁻ y, ENNReal.ofReal (M y n ω) ∂π := rfl

/-- The real-valued prior-mixture process `n ω ↦ (mixtureLProcess π M n ω).toReal`, pointwise
nonnegative everywhere and `ℱ n`-measurable without global slice integrability. -/
noncomputable def mixtureProcess (π : Measure β) (M : β → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (mixtureLProcess π M n ω).toReal

lemma mixtureProcess_def (π : Measure β) (M : β → ℕ → Ω → ℝ) :
    mixtureProcess π M = fun n ω ↦ (mixtureLProcess π M n ω).toReal := rfl

@[grind =] lemma mixtureProcess_apply (π : Measure β) (M : β → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mixtureProcess π M n ω = (mixtureLProcess π M n ω).toReal := rfl

@[simp] lemma mixtureProcess_nonneg (π : Measure β) (M : β → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ mixtureProcess π M n ω := ENNReal.toReal_nonneg

lemma ofReal_mixtureProcess_of_ne_top {π : Measure β} {M : β → ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hfin : mixtureLProcess π M n ω ≠ ⊤) :
    ENNReal.ofReal (mixtureProcess π M n ω) = mixtureLProcess π M n ω := ENNReal.ofReal_toReal hfin

lemma mixtureLProcess_le_ofReal_iff {π : Measure β} {M : β → ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hfin : mixtureLProcess π M n ω ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    mixtureLProcess π M n ω ≤ ENNReal.ofReal r ↔ mixtureProcess π M n ω ≤ r := by
  rw [← ofReal_mixtureProcess_of_ne_top hfin, ENNReal.ofReal_le_ofReal_iff hr]

lemma measurable_mixtureLProcess {ℱ : Filtration ℕ mΩ} {π : Measure β} [SFinite π]
    {M : β → ℕ → Ω → ℝ} {n : ℕ} (hmeas : Measurable[mβ.prod (ℱ n)] (uncurry fun y ω ↦ M y n ω)) :
    Measurable[ℱ n] (mixtureLProcess π M n) := by
  let _ : MeasurableSpace Ω := ℱ n
  have hof : Measurable[mβ.prod (ℱ n)] (uncurry fun y ω ↦ ENNReal.ofReal (M y n ω)) :=
    ENNReal.measurable_ofReal.comp hmeas
  exact hof.lintegral_prod_left

/-- Joint measurability w.r.t. `mβ ⊗ ℱ n` makes `mixtureProcess π M` strongly adapted to `ℱ`. -/
theorem stronglyAdapted_mixtureProcess {ℱ : Filtration ℕ mΩ} {π : Measure β} [SFinite π]
    {M : β → ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable[mβ.prod (ℱ n)] (uncurry fun y ω ↦ M y n ω)) :
    StronglyAdapted ℱ (mixtureProcess π M) := fun n ↦
  (measurable_mixtureLProcess (hmeas n)).ennreal_toReal.stronglyMeasurable

lemma measurableSet_forall_mixtureLProcess_le {ℱ : Filtration ℕ mΩ} {π : Measure β} [SFinite π]
    {M : β → ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable[mβ.prod (ℱ n)] (uncurry fun y ω ↦ M y n ω))
    (c : ℝ≥0∞) : MeasurableSet {ω | ∀ n : ℕ, mixtureLProcess π M n ω ≤ c} := by
  rw [show {ω | ∀ n : ℕ, mixtureLProcess π M n ω ≤ c} =
    ⋂ n, {ω | mixtureLProcess π M n ω ≤ c} by ext ω; simp]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_le ((measurable_mixtureLProcess (hmeas n)).mono (ℱ.le n) le_rfl) measurable_const

lemma measurableSet_forall_mixtureLProcess_lt {ℱ : Filtration ℕ mΩ} {π : Measure β} [SFinite π]
    {M : β → ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable[mβ.prod (ℱ n)] (uncurry fun y ω ↦ M y n ω))
    (c : ℝ≥0∞) : MeasurableSet {ω | ∀ n : ℕ, mixtureLProcess π M n ω < c} := by
  rw [show {ω | ∀ n : ℕ, mixtureLProcess π M n ω < c} =
    ⋂ n, {ω | mixtureLProcess π M n ω < c} by ext ω; simp]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_lt ((measurable_mixtureLProcess (hmeas n)).mono (ℱ.le n) le_rfl) measurable_const

lemma setLIntegral_mixtureLProcess_eq {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [SFinite P]
    {π : Measure β} [SFinite π] {M : β → ℕ → Ω → ℝ} {n : ℕ}
    (hmeas : Measurable[mβ.prod (ℱ n)] (uncurry fun y ω ↦ M y n ω)) (s : Set Ω) :
    ∫⁻ ω in s, mixtureLProcess π M n ω ∂P =
      ∫⁻ y, ∫⁻ ω in s, ENNReal.ofReal (M y n ω) ∂P ∂π := by
  have hmΩ : Measurable (uncurry fun y ω ↦ ENNReal.ofReal (M y n ω)) :=
    ENNReal.measurable_ofReal.comp (hmeas.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le n)) le_rfl)
  exact (lintegral_lintegral_swap (μ := π) (ν := P.restrict s) hmΩ.aemeasurable).symm

section SupermartingaleAndMartingale

variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
  {π : Measure β} [IsProbabilityMeasure π] {M : β → ℕ → Ω → ℝ}
  (hmeas : ∀ n, Measurable[mβ.prod (ℱ n)] (uncurry fun y ω ↦ M y n ω))
include hmeas

private lemma setLIntegral_mixtureLProcess_of_super
    (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) (n : ℕ) (s : Set Ω) :
    ∫⁻ ω in s, mixtureLProcess π M n ω ∂P = ∫⁻ y, ENNReal.ofReal (∫ ω in s, M y n ω ∂P) ∂π := by
  rw [setLIntegral_mixtureLProcess_eq (hmeas n) s]
  exact lintegral_congr fun y ↦ (ofReal_integral_eq_lintegral_ofReal
    ((hM y).integrable n).integrableOn (ae_restrict_of_ae ((hM y).ae_nonneg n))).symm

/-- Every coordinate of the `ℝ≥0∞`-valued mixture of test supermartingales has `P`-lintegral
`≤ 1`. -/
theorem lintegral_mixtureLProcess_le_one (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) (n : ℕ) :
    ∫⁻ ω, mixtureLProcess π M n ω ∂P ≤ 1 := by
  rw [← setLIntegral_univ, setLIntegral_mixtureLProcess_of_super hmeas hM n Set.univ]
  exact (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun y ↦ by
    rw [setIntegral_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((hM y).integral_le_one n)).trans (by simp)

/-- Every coordinate of the `ℝ≥0∞`-valued mixture of test martingales has `P`-lintegral `= 1`. -/
theorem lintegral_mixtureLProcess_eq_one (hM : ∀ y, IsTestMartingale (M y) ℱ P) (n : ℕ) :
    ∫⁻ ω, mixtureLProcess π M n ω ∂P = 1 := by
  rw [← setLIntegral_univ, setLIntegral_mixtureLProcess_of_super hmeas
    (fun y ↦ (hM y).isTestSupermartingale) n Set.univ]
  have hc : (fun y ↦ ENNReal.ofReal (∫ ω in Set.univ, M y n ω ∂P)) = fun _ ↦ 1 := by
    ext y; rw [setIntegral_univ, (hM y).integral_eq_one n, ENNReal.ofReal_one]
  rw [hc]; simp

lemma ae_mixtureLProcess_ne_top (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) (n : ℕ) :
    ∀ᵐ ω ∂P, mixtureLProcess π M n ω ≠ ⊤ :=
  (ae_lt_top ((measurable_mixtureLProcess (hmeas n)).mono (ℱ.le n) le_rfl)
    ((lintegral_mixtureLProcess_le_one hmeas hM n).trans_lt ENNReal.one_lt_top).ne).mono
    fun _ h ↦ h.ne

lemma ae_forall_mixtureLProcess_ne_top (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, mixtureLProcess π M n ω ≠ ⊤ :=
  ae_all_iff.mpr fun n ↦ ae_mixtureLProcess_ne_top hmeas hM n

lemma measure_exists_mixtureLProcess_eq_top (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) :
    P {ω | ∃ n : ℕ, mixtureLProcess π M n ω = ⊤} = 0 := by
  have hae : P {ω | ¬ ∀ n : ℕ, mixtureLProcess π M n ω ≠ ⊤} = 0 :=
    ae_iff.mp (ae_forall_mixtureLProcess_ne_top hmeas hM)
  simpa only [not_forall, Classical.not_not] using hae

lemma integrable_mixtureProcess (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) (n : ℕ) :
    Integrable (mixtureProcess π M n) P := by
  have hsm := (stronglyAdapted_mixtureProcess (π := π) hmeas n).mono (ℱ.le n)
  rw [← lintegral_ofReal_ne_top_iff_integrable hsm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ mixtureProcess_nonneg π M n ω),
    lintegral_congr_ae ((ae_mixtureLProcess_ne_top hmeas hM n).mono
      fun _ h ↦ ofReal_mixtureProcess_of_ne_top h)]
  exact ((lintegral_mixtureLProcess_le_one hmeas hM n).trans_lt ENNReal.one_lt_top).ne

/-- For `P`-a.e. `ω`, `y ↦ M y n ω` is `π`-integrable and `mixtureProcess π M n ω` equals
`∫ y, M y n ω ∂π`. -/
theorem ae_mixtureProcess_eq_integral (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) (n : ℕ) :
    ∀ᵐ ω ∂P, Integrable (fun y ↦ M y n ω) π ∧ mixtureProcess π M n ω = ∫ y, M y n ω ∂π := by
  have hM_m : Measurable (uncurry fun y ω ↦ M y n ω) :=
    (hmeas n).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le n)) le_rfl
  let negSet : Set (β × Ω) := {p | M p.1 n p.2 < 0}
  have hneg : MeasurableSet negSet := measurableSet_lt hM_m measurable_const
  have hprod0 : (π.prod P) negSet = 0 := by
    rw [Measure.prod_apply hneg, lintegral_eq_zero_iff (measurable_measure_prodMk_left hneg)]
    exact Eventually.of_forall fun y ↦ by
      simpa only [Pi.zero_apply, negSet, Set.preimage_ofPred_eq, not_le] using
        (ae_iff.mp ((hM y).ae_nonneg n))
  have hae_nn : ∀ᵐ ω ∂P, ∀ᵐ y ∂π, 0 ≤ M y n ω := by
    rw [Measure.prod_apply_symm hneg,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hneg)] at hprod0
    filter_upwards [hprod0] with ω hω
    rw [ae_iff]; simpa only [Pi.zero_apply, negSet, Set.preimage_ofPred_eq, not_le] using hω
  filter_upwards [ae_mixtureLProcess_ne_top (π := π) hmeas hM n, hae_nn] with ω hfin hnn
  have hint : Integrable (fun y ↦ M y n ω) π := (lintegral_ofReal_ne_top_iff_integrable
    (hM_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hnn).mp hfin
  exact ⟨hint, by rw [mixtureProcess_apply, mixtureLProcess_apply,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]⟩

private lemma ofReal_setIntegral_mixtureProcess_eq
    (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) (n : ℕ) (s : Set Ω) :
    ENNReal.ofReal (∫ ω in s, mixtureProcess π M n ω ∂P) =
      ∫⁻ y, ENNReal.ofReal (∫ ω in s, M y n ω ∂P) ∂π := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_mixtureProcess hmeas hM n).integrableOn
    (ae_restrict_of_ae (Eventually.of_forall fun ω ↦ mixtureProcess_nonneg π M n ω)),
    lintegral_congr_ae (ae_restrict_of_ae <|
      (ae_mixtureLProcess_ne_top hmeas hM n).mono fun _ h ↦ ofReal_mixtureProcess_of_ne_top h),
    setLIntegral_mixtureLProcess_of_super hmeas hM n s]

/-- **Prior-mixture test supermartingale theorem**. -/
theorem isTestSupermartingale_mixtureProcess (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) :
    IsTestSupermartingale (mixtureProcess π M) ℱ P := by
  refine ⟨supermartingale_of_setIntegral_succ_le (stronglyAdapted_mixtureProcess hmeas)
    (integrable_mixtureProcess hmeas hM) fun i s hs ↦ ?_,
    fun n ↦ Eventually.of_forall fun ω ↦ mixtureProcess_nonneg π M n ω, ?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (ℱ.le i s hs) fun _ _ ↦
        mixtureProcess_nonneg _ _ _ _), ofReal_setIntegral_mixtureProcess_eq hmeas hM (i + 1) s,
      ofReal_setIntegral_mixtureProcess_eq hmeas hM i s]
    exact lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal ((hM y).supermartingale.setIntegral_le (Nat.le_succ i) hs)
  · refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_
    rw [← setIntegral_univ, ofReal_setIntegral_mixtureProcess_eq hmeas hM 0 Set.univ,
      ← setLIntegral_mixtureLProcess_of_super hmeas hM 0 Set.univ, setLIntegral_univ,
      ENNReal.ofReal_one]
    exact lintegral_mixtureLProcess_le_one hmeas hM 0

/-- Every prior-mixture of test supermartingales is an e-process. -/
theorem isEProcess_mixtureProcess (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) :
    IsEProcess (mixtureProcess π M) ℱ P :=
  (isTestSupermartingale_mixtureProcess hmeas hM).isEProcess

/-- **Prior-mixture test martingale theorem**. -/
theorem isTestMartingale_mixtureProcess (hM : ∀ y, IsTestMartingale (M y) ℱ P) :
    IsTestMartingale (mixtureProcess π M) ℱ P := by
  have hsup : ∀ y, IsTestSupermartingale (M y) ℱ P := fun y ↦ (hM y).isTestSupermartingale
  refine ⟨martingale_of_setIntegral_eq_succ (stronglyAdapted_mixtureProcess hmeas)
    (integrable_mixtureProcess hmeas hsup) fun i s hs ↦ ?_,
    fun n ↦ Eventually.of_forall fun ω ↦ mixtureProcess_nonneg π M n ω, ?_⟩
  · rw [← ENNReal.ofReal_eq_ofReal_iff
        (setIntegral_nonneg (ℱ.le i s hs) fun _ _ ↦ mixtureProcess_nonneg _ _ _ _)
        (setIntegral_nonneg (ℱ.le i s hs) fun _ _ ↦ mixtureProcess_nonneg _ _ _ _),
      ofReal_setIntegral_mixtureProcess_eq hmeas hsup i s,
      ofReal_setIntegral_mixtureProcess_eq hmeas hsup (i + 1) s]
    exact lintegral_congr fun y ↦ congrArg ENNReal.ofReal
      ((hM y).martingale.setIntegral_eq (Nat.le_succ i) hs)
  · rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ mixtureProcess_nonneg _ _ _ _)
        zero_le_one, ← setIntegral_univ,
      ofReal_setIntegral_mixtureProcess_eq hmeas hsup 0 Set.univ,
      ← setLIntegral_mixtureLProcess_of_super hmeas hsup 0 Set.univ,
      setLIntegral_univ, ENNReal.ofReal_one]
    exact lintegral_mixtureLProcess_eq_one hmeas hM 0

/-- **Ville's inequality for `mixtureProcess` (`ℝ≥0∞` form)**. -/
theorem measure_exists_one_div_le_mixtureProcess
    (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ n : ℕ, 1 / δ ≤ mixtureProcess π M n ω} ≤ ENNReal.ofReal δ :=
  (isEProcess_mixtureProcess hmeas hM).measure_exists_one_div_le hδ

/-- **Ville's inequality for `mixtureProcess` (real-measure form)**. -/
theorem measureReal_exists_one_div_le_mixtureProcess
    (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ, 1 / δ ≤ mixtureProcess π M n ω} ≤ δ :=
  (isEProcess_mixtureProcess hmeas hM).measureReal_exists_one_div_le hδ

/-- **Ville's inequality for `mixtureLProcess` (`ℝ≥0∞` form)** accounting for the `P`-null event
where `mixtureLProcess` reaches `⊤`. -/
theorem measure_exists_ofReal_one_div_le_mixtureLProcess
    (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ n : ℕ, ENNReal.ofReal (1 / δ) ≤ mixtureLProcess π M n ω} ≤ ENNReal.ofReal δ := by
  have hsub : {ω | ∃ n : ℕ, ENNReal.ofReal (1 / δ) ≤ mixtureLProcess π M n ω} ⊆
      {ω | ∃ n : ℕ, mixtureLProcess π M n ω = ⊤} ∪
        {ω | ∃ n : ℕ, 1 / δ ≤ mixtureProcess π M n ω} := by
    rintro ω ⟨n, hn⟩
    by_cases htop : mixtureLProcess π M n ω = ⊤
    · exact Or.inl ⟨n, htop⟩
    · exact Or.inr ⟨n, by
        rw [mixtureProcess_apply, ← ENNReal.toReal_ofReal (one_div_nonneg.mpr hδ.le)]
        exact ENNReal.toReal_mono htop hn⟩
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  rw [measure_exists_mixtureLProcess_eq_top hmeas hM, zero_add]
  exact measure_exists_one_div_le_mixtureProcess hmeas hM hδ

end SupermartingaleAndMartingale

section Coverage

variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {π : Measure β} [IsProbabilityMeasure π] {M : β → ℕ → Ω → ℝ}
  (hmeas : ∀ n, Measurable[mβ.prod (ℱ n)] (uncurry fun y ω ↦ M y n ω))
include hmeas

/-- **Anytime-valid strict coverage bound for `mixtureLProcess`**. -/
theorem one_sub_le_measureReal_forall_mixtureLProcess_lt
    (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ n : ℕ, mixtureLProcess π M n ω < ENNReal.ofReal (1 / δ)} := by
  set E : Set Ω := {ω | ∀ n : ℕ, mixtureLProcess π M n ω < ENNReal.ofReal (1 / δ)}
  have hE : MeasurableSet E := measurableSet_forall_mixtureLProcess_lt (π := π) hmeas _
  have hc : Eᶜ = {ω | ∃ n : ℕ, ENNReal.ofReal (1 / δ) ≤ mixtureLProcess π M n ω} := by
    ext ω; simp [E]
  have hbad : P.real Eᶜ ≤ δ := by
    rw [hc, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (measure_exists_ofReal_one_div_le_mixtureLProcess hmeas hM hδ)).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  rw [probReal_compl_eq_one_sub hE] at hbad; linarith

/-- **Anytime-valid coverage bound for `mixtureLProcess`**. -/
theorem one_sub_le_measureReal_forall_mixtureLProcess_le
    (hM : ∀ y, IsTestSupermartingale (M y) ℱ P) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ n : ℕ, mixtureLProcess π M n ω ≤ ENNReal.ofReal (1 / δ)} :=
  (one_sub_le_measureReal_forall_mixtureLProcess_lt hmeas hM hδ).trans <|
    measureReal_mono (μ := P) (fun _ h n ↦ (h n).le)

end Coverage

end MixtureMartingale

/-! ### Uniform interval probability measure and exact KL divergence -/

section UniformIccMeasure

/-- Uniform probability measure on `[a, b] ⊆ ℝ`, degenerating to `Measure.dirac a` for `b ≤ a`. -/
noncomputable def uniformIccMeasure (a b : ℝ) : Measure ℝ :=
  if a < b then (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b) else Measure.dirac a

lemma uniformIccMeasure_def (a b : ℝ) :
    uniformIccMeasure a b = if a < b then (ENNReal.ofReal (b - a))⁻¹ •
      volume.restrict (Set.Icc a b) else Measure.dirac a := rfl

lemma uniformIccMeasure_of_lt {a b : ℝ} (h : a < b) :
    uniformIccMeasure a b = (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b) :=
  ite_eq_left h

lemma uniformIccMeasure_of_le {a b : ℝ} (h : b ≤ a) :
    uniformIccMeasure a b = Measure.dirac a := ite_eq_right (not_lt.mpr h)

@[simp, grind =] lemma uniformIccMeasure_self (a : ℝ) :
    uniformIccMeasure a a = Measure.dirac a := uniformIccMeasure_of_le le_rfl

@[simp, grind =] lemma uniformIccMeasure_unitInterval :
    uniformIccMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [uniformIccMeasure_of_lt zero_lt_one]; simp

/-- `uniformIccMeasure a b` is a probability measure for all `a, b : ℝ`. -/
instance isProbabilityMeasure_uniformIccMeasure (a b : ℝ) :
    IsProbabilityMeasure (uniformIccMeasure a b) := by
  by_cases h : a < b
  · rw [uniformIccMeasure_of_lt h]; refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' ENNReal.ofReal_ne_top
  · rw [uniformIccMeasure_of_le (not_lt.mp h)]; infer_instance

lemma uniformIccMeasure_Icc_eq_one {a b : ℝ} (h : a ≤ b) :
    uniformIccMeasure a b (Set.Icc a b) = 1 := by
  rcases h.eq_or_lt with rfl | hlt
  · simp
  · rw [uniformIccMeasure_of_lt hlt]
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
      Real.volume_Icc]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
      ENNReal.ofReal_ne_top

lemma ae_mem_Icc_uniformIccMeasure {a b : ℝ} (h : a ≤ b) :
    ∀ᵐ x ∂uniformIccMeasure a b, x ∈ Set.Icc a b :=
  mem_ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (uniformIccMeasure_Icc_eq_one h))

/-- For nested intervals `c ≤ a < b ≤ d`, `uniformIccMeasure a b` has constant density
`(d - c) / (b - a)` on `[a, b]` with respect to `uniformIccMeasure c d`. -/
theorem uniformIccMeasure_eq_withDensity {a b c d : ℝ} (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d) :
    uniformIccMeasure a b = (uniformIccMeasure c d).withDensity
      ((Set.Icc a b).indicator fun _ ↦ ENNReal.ofReal ((d - c) / (b - a))) := by
  have hcd : c < d := lt_of_le_of_lt hca (lt_of_lt_of_le hab hbd)
  ext s hs
  rw [withDensity_apply _ hs, lintegral_indicator measurableSet_Icc, setLIntegral_const,
    Measure.restrict_apply measurableSet_Icc, uniformIccMeasure_of_lt hcd,
    uniformIccMeasure_of_lt hab]
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_Icc.inter hs)]
  have hinter : Set.Icc a b ∩ s ∩ Set.Icc c d = s ∩ Set.Icc a b := by
    rw [Set.inter_comm (Set.Icc a b) s]
    exact Set.inter_eq_left.mpr (Set.inter_subset_right.trans (Set.Icc_subset_Icc hca hbd))
  have hinv : ENNReal.ofReal ((d - c) / (b - a)) * (ENNReal.ofReal (d - c))⁻¹ =
      (ENNReal.ofReal (b - a))⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hab), div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne' ENNReal.ofReal_ne_top,
      one_mul]
  rw [hinter, ← mul_assoc, hinv, Measure.restrict_apply hs]

/-- **Exact KL divergence between nested uniform interval measures** (`c ≤ a < b ≤ d`). -/
theorem klDiv_uniformIccMeasure_of_subset {a b c d : ℝ} (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d) :
    klDiv (uniformIccMeasure a b) (uniformIccMeasure c d) =
      ENNReal.ofReal (Real.log ((d - c) / (b - a))) := by
  set r : ℝ := (d - c) / (b - a)
  set μ := uniformIccMeasure a b; set ν := uniformIccMeasure c d
  set f : ℝ → ℝ≥0∞ := (Set.Icc a b).indicator fun _ ↦ ENNReal.ofReal r
  have hr_pos : 0 < r :=
    div_pos (sub_pos.mpr (lt_of_le_of_lt hca (lt_of_lt_of_le hab hbd))) (sub_pos.mpr hab)
  have hwd : μ = ν.withDensity f := uniformIccMeasure_eq_withDensity hca hab hbd
  have hac : μ ≪ ν := hwd ▸ withDensity_absolutelyContinuous ν f
  have hrn : μ.rnDeriv ν =ᵐ[ν] f :=
    hwd ▸ Measure.rnDeriv_withDensity ν (measurable_const.indicator measurableSet_Icc)
  have hllr : llr μ ν =ᵐ[μ] fun _ ↦ Real.log r := by
    filter_upwards [hac hrn, ae_mem_Icc_uniformIccMeasure hab.le] with x hx hmem
    change Real.log (μ.rnDeriv ν x).toReal = Real.log r
    rw [hx]; dsimp only [f]; rw [Set.indicator_of_mem hmem, ENNReal.toReal_ofReal hr_pos.le]
  rw [klDiv_of_ac_of_integrable hac ((integrable_const (Real.log r)).congr hllr.symm),
    integral_congr_ae hllr]; simp

/-- **Exact KL divergence against `[0, 1]`** (`0 ≤ a < b ≤ 1`). -/
theorem klDiv_uniformIccMeasure_unitInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    klDiv (uniformIccMeasure a b) (uniformIccMeasure 0 1) = ENNReal.ofReal (-Real.log (b - a)) := by
  rw [klDiv_uniformIccMeasure_of_subset ha hab hb]; simp [Real.log_inv]

/-- **Degenerate uniform interval KL divergence** (`b ≤ a`, `c < d`): equals `⊤`. -/
theorem klDiv_uniformIccMeasure_of_le {a b c d : ℝ} (hab : b ≤ a) (hcd : c < d) :
    klDiv (uniformIccMeasure a b) (uniformIccMeasure c d) = ⊤ := by
  refine klDiv_of_not_ac fun hac ↦ ?_
  have hν0 : uniformIccMeasure c d {a} = 0 := by
    rw [uniformIccMeasure_of_lt hcd]
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton a),
      measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
  have hμ0 := hac hν0
  rw [uniformIccMeasure_of_le hab, Measure.dirac_apply' _ (measurableSet_singleton a)] at hμ0
  simp at hμ0

/-- The Dirac mass `uniformIccMeasure a a` has infinite KL divergence against `[0, 1]`. -/
theorem klDiv_uniformIccMeasure_self_unitInterval (a : ℝ) :
    klDiv (uniformIccMeasure a a) (uniformIccMeasure 0 1) = ⊤ :=
  klDiv_uniformIccMeasure_of_le le_rfl zero_lt_one

end UniformIccMeasure

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness on `[0, 1]`: `klDiv` of `[0, 1/2]` against `[0, 1]` is `log 2 ∈ (0, ∞)`. -/
theorem klDiv_uniformIccMeasure_half :
    klDiv (uniformIccMeasure 0 (1 / 2)) (uniformIccMeasure 0 1) = ENNReal.ofReal (Real.log 2) ∧
      0 < klDiv (uniformIccMeasure 0 (1 / 2)) (uniformIccMeasure 0 1) ∧
      klDiv (uniformIccMeasure 0 (1 / 2)) (uniformIccMeasure 0 1) ≠ ⊤ := by
  have heq : klDiv (uniformIccMeasure 0 (1 / 2)) (uniformIccMeasure 0 1) =
      ENNReal.ofReal (Real.log 2) := by
    rw [klDiv_uniformIccMeasure_unitInterval le_rfl (by norm_num) (by norm_num)]
    congr 1; rw [sub_zero, one_div, Real.log_inv, neg_neg]
  exact ⟨heq, by rw [heq, ENNReal.ofReal_pos]; exact Real.log_pos (by norm_num),
    heq ▸ ENNReal.ofReal_ne_top⟩

/-- Negative singularity witness on `[0, 1]`: `klDiv` of the Dirac mass at `0` is `⊤`. -/
theorem klDiv_uniformIccMeasure_zero_zero :
    klDiv (uniformIccMeasure 0 0) (uniformIccMeasure 0 1) = ⊤ :=
  klDiv_uniformIccMeasure_self_unitInterval 0

private lemma lintegral_bernoulliBool (p : unitInterval) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂bernoulliMeasure true false p =
      ENNReal.ofReal (p : ℝ) * f true + ENNReal.ofReal (1 - (p : ℝ)) * f false := by
  simp only [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    ENNReal.smul_def, smul_eq_mul]
  congr 1 <;> congr 1 <;> rw [ENNReal.coe_nnreal_eq] <;> rfl

private noncomputable abbrev fairCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private lemma lintegral_fairCoin (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂fairCoinMeasure =
      ENNReal.ofReal (1 / 2) * f true + ENNReal.ofReal (1 / 2) * f false := by
  rw [fairCoinMeasure, lintegral_bernoulliBool]; norm_num

private lemma integral_fairCoin (g : Bool → ℝ) :
    ∫ b, g b ∂fairCoinMeasure = 2⁻¹ * g true + 2⁻¹ * g false := by
  simp only [fairCoinMeasure, integral_bernoulliMeasure, smul_eq_mul]; ring

private lemma mixtureProcess_fairCoin_eq (M : Bool → ℕ → Bool → ℝ) (n : ℕ) (b : Bool)
    (ht : 0 ≤ M true n b) (hf : 0 ≤ M false n b) :
    mixtureProcess fairCoinMeasure M n b = 1 / 2 * M true n b + 1 / 2 * M false n b := by
  rw [mixtureProcess_apply, mixtureLProcess_apply, lintegral_fairCoin,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) ht) (mul_nonneg (by norm_num) hf),
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (by norm_num) ht) (mul_nonneg (by norm_num) hf))]

private def boolRevealFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

private def twoStepProc (g : Bool → ℝ) : ℕ → Bool → ℝ | 0, _ => 1 | _ + 1, b => g b

private lemma measurable_twoStepProc_family (M : Bool → ℕ → Bool → ℝ)
    (h0 : ∀ y, M y 0 true = M y 0 false) (n : ℕ) :
    Measurable[(inferInstance : MeasurableSpace Bool).prod (boolRevealFiltration n)]
      (uncurry fun y b ↦ M y n b) := by
  cases n with
  | zero =>
    rw [show (uncurry fun y b ↦ M y 0 b) = fun p : Bool × Bool ↦ M p.1 0 true from by
      ext ⟨y, b⟩; cases b <;> simp [h0 y]]
    exact (show Measurable (fun y : Bool ↦ M y 0 true) from .of_discrete).comp
      (@measurable_fst Bool Bool inferInstance (boolRevealFiltration 0))
  | succ k =>
    have htop : (inferInstance : MeasurableSpace Bool).prod (boolRevealFiltration (k + 1)) = ⊤ := by
      ext t; constructor <;> intro _; · trivial
      rw [show t = ⋃ p ∈ t, {p} by ext x; simp]
      exact MeasurableSet.biUnion (Set.toFinite t).countable fun p _ ↦ by
        rw [show ({p} : Set (Bool × Bool)) = {p.1} ×ˢ {p.2} by ext ⟨a, b⟩; simp [Prod.ext_iff]]
        exact MeasurableSet.prod trivial trivial
    rw [htop]; intro _ _; trivial

/-- Sharpness witness for `lintegral_le_klDiv_add_toENNReal_log_lintegral_exp` on `Bool`:
`ρ = Ber(true, false, 3/4)`, `π = Ber(true, false, 1/2)`, `g b = if b then log 3 else 0`. -/
theorem exists_nontrivial_donsker_varadhan_sharp :
    Nontrivial Bool ∧ ∃ (ρ π : Measure Bool) (g : Bool → ℝ≥0∞),
      IsProbabilityMeasure ρ ∧ IsProbabilityMeasure π ∧ ρ ≠ π ∧ g true ≠ g false ∧ Measurable g ∧
      ∫⁻ y, g y ∂ρ =
        klDiv ρ π + (ENNReal.log (∫⁻ y, EReal.exp (g y : EReal) ∂π)).toENNReal := by
  let p34 : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let ρ : Measure Bool := bernoulliMeasure true false p34
  let π : Measure Bool := fairCoinMeasure
  let g : Bool → ℝ≥0∞ := fun b ↦ if b then ENNReal.ofReal (Real.log 3) else 0
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hne : ρ ≠ π := fun h ↦ by
    have := congrArg (fun m : Measure Bool ↦ m.real {true}) h
    simp [ρ, π, fairCoinMeasure, p34] at this; norm_num at this
  let f : Bool → ℝ≥0∞ := fun b ↦ if b then ENNReal.ofReal (3 / 2) else ENNReal.ofReal (1 / 2)
  have hwd : ρ = π.withDensity f := by
    refine (eq_bernoulliMeasure (x := true) (y := false) (p := p34) ?_ ?_ ?_ ?_).symm <;>
      intro s hs ht hf <;> rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_fairCoin]
    · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hf, f, ↓reduceIte,
        Bool.false_eq_true]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · simp only [Set.indicator_of_mem ht, Set.indicator_of_notMem hf, f, ↓reduceIte, mul_zero,
        add_zero]; rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by norm_num)]; norm_num [p34]
    · simp only [Set.indicator_of_notMem ht, Set.indicator_of_mem hf, f, Bool.false_eq_true,
        ↓reduceIte, mul_zero, zero_add]
      rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by norm_num)]; norm_num [p34]
    · simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hf]
  have hac : ρ ≪ π := hwd ▸ withDensity_absolutelyContinuous π f
  have hrn : ρ.rnDeriv π =ᵐ[π] f := hwd ▸ Measure.rnDeriv_withDensity π .of_discrete
  have hkl : klDiv ρ π = ENNReal.ofReal (3 / 4 * Real.log 3 - Real.log 2) := by
    have hllr : llr ρ π =ᵐ[ρ] fun b ↦ if b then Real.log (3 / 2) else Real.log (1 / 2) := by
      filter_upwards [hac hrn] with b hb; change Real.log (ρ.rnDeriv π b).toReal = _
      cases b <;> simp only [hb, f, ↓reduceIte, Bool.false_eq_true,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [klDiv_of_ac_of_integrable hac Integrable.of_finite, integral_congr_ae hllr]
    simp only [ρ, integral_bernoulliMeasure, smul_eq_mul, ↓reduceIte, Bool.false_eq_true,
      probReal_univ, add_sub_cancel_right]
    congr 1; simp only [p34, Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      one_div, Real.log_inv]; ring
  have hZ : ∫⁻ y, EReal.exp (g y : EReal) ∂π = 2 := by
    rw [lintegral_fairCoin, show EReal.exp (g true : EReal) = ENNReal.ofReal 3 by
      rw [show g true = ENNReal.ofReal (Real.log 3) from rfl,
        erealExp_coe_eq_ofReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hlog3.le,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)],
      show EReal.exp (g false : EReal) = ENNReal.ofReal 1 by simp [g],
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hkl_nn : 0 ≤ 3 / 4 * Real.log 3 - Real.log 2 := by
    have hlog := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 4 ≤ 3 ^ 3 by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  refine ⟨inferInstance, ρ, π, g, inferInstance, inferInstance, hne,
    by simp only [g, ↓reduceIte, Bool.false_eq_true]; exact (ENNReal.ofReal_pos.mpr hlog3).ne',
    .of_discrete, ?_⟩
  rw [hkl, hZ, toENNReal_log_eq_ofReal (by norm_num) (by simp), ENNReal.toReal_ofNat,
    ← ENNReal.ofReal_add hkl_nn (Real.log_pos (by norm_num)).le, sub_add_cancel,
    lintegral_bernoulliBool]
  simp only [g, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, p34]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]

/-- Nontrivial positive and negative witnesses for `mixtureProcess` on `Bool` separating
`IsTestMartingale` from `IsTestSupermartingale`. -/
theorem exists_nontrivial_mixtureProcess_martingale_and_supermartingale :
    Nontrivial Bool ∧
      ∃ (P π : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (M₁ M₂ : Bool → ℕ → Bool → ℝ),
        IsProbabilityMeasure P ∧ IsProbabilityMeasure π ∧
        (∀ y, IsTestMartingale (M₁ y) ℱ P) ∧ IsTestMartingale (mixtureProcess π M₁) ℱ P ∧
        mixtureProcess π M₁ 1 true ≠ mixtureProcess π M₁ 1 false ∧
        (∀ y, IsTestSupermartingale (M₂ y) ℱ P) ∧ IsTestSupermartingale (mixtureProcess π M₂) ℱ P ∧
        ¬ IsTestMartingale (mixtureProcess π M₂) ℱ P := by
  let M₁ : Bool → ℕ → Bool → ℝ := fun y ↦
    if y then twoStepProc (fun b ↦ if b then 2 else 0) else twoStepProc (fun _ ↦ 1)
  let M₂ : Bool → ℕ → Bool → ℝ := fun y ↦
    if y then twoStepProc (fun b ↦ if b then 2 else 0) else twoStepProc (fun b ↦ if b then 1 else 0)
  have mkAdp (g : Bool → ℝ) : StronglyAdapted boolRevealFiltration (twoStepProc g) := fun n ↦ by
    cases n with
    | zero => exact stronglyMeasurable_const
    | succ _ => exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have mkMart (g : Bool → ℝ) (hg : ∀ b, 0 ≤ g b) (heq : 2⁻¹ * g true + 2⁻¹ * g false = 1) :
      IsTestMartingale (twoStepProc g) boolRevealFiltration fairCoinMeasure := by
    refine ⟨martingale_of_setIntegral_eq_succ (mkAdp g) (fun _ ↦ Integrable.of_finite)
      fun i s hs ↦ ?_, fun n ↦ Eventually.of_forall fun b ↦ by
        cases n <;> [exact zero_le_one; exact hg b],
      by rw [integral_fairCoin]; simp [twoStepProc]; ring⟩
    cases i with
    | zero =>
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp only [setIntegral_univ, twoStepProc]
        rw [integral_const, integral_fairCoin, probReal_univ, one_smul]; exact heq.symm
    | succ _ => rfl
  have hM₁ : ∀ y, IsTestMartingale (M₁ y) boolRevealFiltration fairCoinMeasure := fun y ↦ by
    cases y
    · exact mkMart _ (fun _ ↦ zero_le_one) (by norm_num)
    · exact mkMart _ (fun b ↦ by cases b <;> norm_num) (by norm_num)
  have hM₂ : ∀ y, IsTestSupermartingale (M₂ y) boolRevealFiltration fairCoinMeasure := fun y ↦ by
    cases y
    · change IsTestSupermartingale (twoStepProc (fun b ↦ if b then 1 else 0)) _ _
      refine ⟨supermartingale_of_setIntegral_succ_le (mkAdp _) (fun _ ↦ Integrable.of_finite)
        fun i s hs ↦ ?_, fun n ↦ Eventually.of_forall fun b ↦ by
          cases n <;> [exact zero_le_one; (cases b <;> simp [twoStepProc])],
        by rw [integral_fairCoin]; simp [twoStepProc]; norm_num⟩
      cases i with
      | zero =>
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · simp only [setIntegral_univ, twoStepProc]
          rw [integral_fairCoin, integral_const, probReal_univ, one_smul]; norm_num
      | succ _ => exact le_rfl
    · exact (hM₁ true).isTestSupermartingale
  have hm₁ := measurable_twoStepProc_family M₁ (fun y ↦ by cases y <;> rfl)
  have hm₂ := measurable_twoStepProc_family M₂ (fun y ↦ by cases y <;> rfl)
  refine ⟨inferInstance, fairCoinMeasure, fairCoinMeasure, boolRevealFiltration, M₁, M₂,
    inferInstance, inferInstance, hM₁, isTestMartingale_mixtureProcess hm₁ hM₁, ?_, hM₂,
    isTestSupermartingale_mixtureProcess hm₂ hM₂, ?_⟩
  · rw [mixtureProcess_fairCoin_eq M₁ 1 true (by norm_num [M₁, twoStepProc])
        (by norm_num [M₁, twoStepProc]),
      mixtureProcess_fairCoin_eq M₁ 1 false (by norm_num [M₁, twoStepProc])
        (by norm_num [M₁, twoStepProc])]
    norm_num [M₁, twoStepProc]
  · intro hmart; have h1 := hmart.integral_eq_one 1
    rw [integral_fairCoin,
      mixtureProcess_fairCoin_eq M₂ 1 true (by norm_num [M₂, twoStepProc])
        (by norm_num [M₂, twoStepProc]),
      mixtureProcess_fairCoin_eq M₂ 1 false (by norm_num [M₂, twoStepProc])
        (by norm_num [M₂, twoStepProc])] at h1
    norm_num [M₂, twoStepProc] at h1

end Witnesses

end ProbabilityTheory
