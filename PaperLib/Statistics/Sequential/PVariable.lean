module

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Bernoulli

/-!
# P-Variables, Direct and Reciprocal P-to-E Calibrators, and Cavalieri Calibration

This module develops p-variables, direct and reciprocal p-to-e calibrators, and the fundamental
Cavalieri p-to-e calibration theorem within `PaperLib.ProbabilityTheory`, proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **P-variables (`IsPVariable`)**: a.e.-measurable `[0, 1]`-valued random variables satisfying
  `P {ω | p ω ≤ α} ≤ ENNReal.ofReal α` on `[0, 1]`, automatic a.e.-positivity and sub-probability
  normalization `P Set.univ ≤ 1` without `[IsFiniteMeasure P]`, and general cumulative and survival
  p-variables `fun ω ↦ P.real {ω' | f ω' ≤ f ω}` and `fun ω ↦ P.real {ω' | f ω ≤ f ω'}` without
  continuity or atomlessness assumptions.
- **Direct and reciprocal calibrators**: `IsPToECalibrator`, `IsAdmissiblePToECalibrator`
  (antitone on `[0, 1]`, `g 0 = ⊤`, left-continuous on `(0, 1]`, unit integral on `(0, 1)`),
  `IsReciprocalCalibrator`, and `IsAdmissibleReciprocalCalibrator` (monotone on `[0, 1]`, `γ 0 = 0`,
  left-continuous on `(0, 1]`, unit reciprocal integral on `(0, 1)`), exact `(·)⁻¹` duality,
  semicontinuity and pointwise maximality/minimality characterizations, the Markov envelope
  `g u ≤ (ofReal u)⁻¹ < ⊤` on `(0, 1]`, and divergence of naive `u⁻¹`.
- **Fundamental calibration theorem**: `∫⁻ ω, g (p ω) ∂P ≤ ∫⁻ u in Ioo 0 1, g u` for antitone `g`
  on `[0, 1]`, yielding `∫⁻ ω, g (p ω) ∂P ≤ 1` and unconditional `IsEVariable` calibration.

## Main declarations

- `PaperLib.ProbabilityTheory.IsPVariable`, `PaperLib.ProbabilityTheory.IsPVariable.ae_pos`,
  `PaperLib.ProbabilityTheory.IsPVariable.measure_le`,
  `PaperLib.ProbabilityTheory.isPVariable_const_one`,
  `PaperLib.ProbabilityTheory.isPVariable_measureReal_le`,
  `PaperLib.ProbabilityTheory.isPVariable_measureReal_ge`.
- `PaperLib.ProbabilityTheory.IsPToECalibrator`,
  `PaperLib.ProbabilityTheory.IsAdmissiblePToECalibrator`,
  `PaperLib.ProbabilityTheory.IsReciprocalCalibrator`,
  `PaperLib.ProbabilityTheory.IsAdmissibleReciprocalCalibrator`,
  `PaperLib.ProbabilityTheory.isReciprocalCalibrator_iff_isPToECalibrator_inv`,
  `PaperLib.ProbabilityTheory.isAdmissibleReciprocalCalibrator_iff_isAdmissiblePToECalibrator_inv`,
  `PaperLib.ProbabilityTheory.isAdmissiblePToECalibrator_iff_upperSemicontinuousOn`,
  `PaperLib.ProbabilityTheory.isAdmissiblePToECalibrator_iff_maximal`,
  `PaperLib.ProbabilityTheory.isAdmissibleReciprocalCalibrator_iff_minimal`,
  `PaperLib.ProbabilityTheory.IsPToECalibrator.le_inv_ofReal`,
  `PaperLib.ProbabilityTheory.setLIntegral_inv_ofReal_Ioo`,
  `PaperLib.ProbabilityTheory.not_isPToECalibrator_inv_ofReal`.
- `PaperLib.ProbabilityTheory.IsPVariable.lintegral_comp_le_setLIntegral_Ioo`,
  `PaperLib.ProbabilityTheory.IsPVariable.lintegral_comp_le_one`,
  `PaperLib.ProbabilityTheory.IsPVariable.isEVariable_toReal_comp`,
  `PaperLib.ProbabilityTheory.IsPVariable.lintegral_inv_comp_le_one`,
  `PaperLib.ProbabilityTheory.IsPVariable.isEVariable_toReal_inv_comp`.

## References

- V. Vovk and R. Wang, *E-values: Calibration, combination and applications*, Ann. Statist. **49**
  (2021), no. 3, 1736–1754, `doi:10.1214/20-aos2020`.
- A. Ramdas, P. Grünwald, V. Vovk, and G. Shafer, *Game-Theoretic Statistics and Safe
  Anytime-Valid Inference*, Statist. Sci. **38** (2023), no. 4, 576–601,
  `doi:10.1214/23-sts894`.
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, New York,
  2005, `doi:10.1007/0-387-27605-x`.
- L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer, New York,
  2004, `doi:10.1007/978-0-387-21736-9`.
* Ryan Martin, *Regularized e-processes: anytime valid inference with knowledge-based efficiency
  gains*, arXiv:2410.01427 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Interval

namespace PaperLib.ProbabilityTheory

/-! ### P-variables and general survival tail construction -/

section PVariable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A *p-variable* under a measure `P` is a `P`-almost everywhere measurable random variable
`p : Ω → ℝ` taking values `P`-almost everywhere in `[0, 1]` and satisfying the super-uniform tail
bound `P {ω | p ω ≤ α} ≤ ENNReal.ofReal α` for every threshold `α ∈ Set.Icc (0 : ℝ) 1`. -/
@[expose]
def IsPVariable (p : Ω → ℝ) (P : Measure Ω) : Prop :=
  AEMeasurable p P ∧ (0 ≤ᵐ[P] p) ∧ (p ≤ᵐ[P] 1) ∧
    ∀ α ∈ Set.Icc (0 : ℝ) 1, P {ω | p ω ≤ α} ≤ ENNReal.ofReal α

/-- Characterization of `IsPVariable` by `P`-almost everywhere measurability, `[0, 1]` bounds,
and `ℝ≥0∞`-valued super-uniform tail inequalities on `Set.Icc (0 : ℝ) 1`. -/
lemma isPVariable_iff {p : Ω → ℝ} {P : Measure Ω} :
    IsPVariable p P ↔ AEMeasurable p P ∧ (0 ≤ᵐ[P] p) ∧ (p ≤ᵐ[P] 1) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, P {ω | p ω ≤ α} ≤ ENNReal.ofReal α := Iff.rfl

private lemma measureReal_le_one_of_prob {P : Measure Ω} [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ

section Projections

variable {P : Measure Ω} {p : Ω → ℝ}

/-- Every p-variable under `P` is `P`-almost everywhere measurable. -/
protected lemma IsPVariable.aemeasurable (h : IsPVariable p P) : AEMeasurable p P := h.1

/-- Every p-variable under `P` is `P`-almost everywhere nonnegative. -/
protected lemma IsPVariable.ae_nonneg (h : IsPVariable p P) : 0 ≤ᵐ[P] p := h.2.1

/-- Every p-variable under `P` is `P`-almost everywhere bounded above by `1`. -/
protected lemma IsPVariable.ae_le_one (h : IsPVariable p P) : p ≤ᵐ[P] 1 := h.2.2.1

/-- Every p-variable under `P` takes values `P`-almost everywhere in `Set.Icc (0 : ℝ) 1`. -/
lemma IsPVariable.ae_mem_Icc (h : IsPVariable p P) : ∀ᵐ ω ∂P, p ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [h.ae_nonneg, h.ae_le_one] with _ h0 h1 using ⟨h0, h1⟩

/-- Super-uniform `ℝ≥0∞` tail bound `P {ω | p ω ≤ α} ≤ ENNReal.ofReal α` for
`α ∈ Set.Icc (0 : ℝ) 1`. -/
lemma IsPVariable.measure_le_of_mem_Icc (h : IsPVariable p P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : P {ω | p ω ≤ α} ≤ ENNReal.ofReal α := h.2.2.2 α hα

/-- Super-uniform real tail bound `P.real {ω | p ω ≤ α} ≤ α` for `α ∈ Set.Icc (0 : ℝ) 1`. -/
lemma IsPVariable.measureReal_le (h : IsPVariable p P) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | p ω ≤ α} ≤ α := calc
  P.real {ω | p ω ≤ α} = (P {ω | p ω ≤ α}).toReal := measureReal_def _ _
  _ ≤ (ENNReal.ofReal α).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.measure_le_of_mem_Icc hα)
  _ = α := ENNReal.toReal_ofReal hα.1

/-- Any measure admitting a p-variable has total mass at most `1`. -/
lemma IsPVariable.measure_univ_le_one (h : IsPVariable p P) : P Set.univ ≤ 1 := by
  have hsub : (Set.univ : Set Ω) ≤ᵐ[P] {ω | p ω ≤ 1} := by
    filter_upwards [h.ae_le_one] with ω hω _ using hω
  exact (measure_mono_ae hsub).trans
    ((h.measure_le_of_mem_Icc ⟨zero_le_one, le_rfl⟩).trans_eq ENNReal.ofReal_one)

/-- Every p-variable under any measure `P` is `P`-almost everywhere strictly positive. -/
theorem IsPVariable.ae_pos (h : IsPVariable p P) : ∀ᵐ ω ∂P, 0 < p ω := by
  rw [ae_iff]
  have h0 : P {ω | p ω ≤ 0} = 0 := by
    simpa only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] using
      h.measure_le_of_mem_Icc ⟨le_rfl, zero_le_one⟩
  convert h0 using 2; ext ω; simp

/-- Every p-variable under any measure `P` takes values `P`-a.e. in `Set.Ioc (0 : ℝ) 1`. -/
lemma IsPVariable.ae_mem_Ioc (h : IsPVariable p P) : ∀ᵐ ω ∂P, p ω ∈ Set.Ioc (0 : ℝ) 1 := by
  filter_upwards [h.ae_pos, h.ae_le_one] with _ h0 h1 using ⟨h0, h1⟩

/-- Under any measure `P`, `P {ω | p ω ≤ α} ≤ ENNReal.ofReal α` holds for all `0 ≤ α`. -/
theorem IsPVariable.measure_le (h : IsPVariable p P) {α : ℝ} (hα : 0 ≤ α) :
    P {ω | p ω ≤ α} ≤ ENNReal.ofReal α := by
  rcases le_or_gt α 1 with hα1 | hα1
  · exact h.measure_le_of_mem_Icc ⟨hα, hα1⟩
  · exact (measure_mono (subset_univ _)).trans
      (h.measure_univ_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hα1.le))

/-- `IsPVariable` is preserved under `P`-almost everywhere equality. -/
protected lemma IsPVariable.congr {p₁ p₂ : Ω → ℝ} (h : IsPVariable p₁ P) (heq : p₁ =ᵐ[P] p₂) :
    IsPVariable p₂ P := by
  refine ⟨h.aemeasurable.congr heq, h.ae_nonneg.trans_eq heq, heq.symm.trans_le h.ae_le_one,
    fun α hα ↦ ?_⟩
  have hmeas : P {ω | p₂ ω ≤ α} = P {ω | p₁ ω ≤ α} := measure_congr <| by
    filter_upwards [heq] with _ hω
    exact ⟨fun hle ↦ hω.trans_le hle, fun hle ↦ hω.symm.trans_le hle⟩
  rw [hmeas]; exact h.measure_le_of_mem_Icc hα

/-- Two `P`-almost everywhere equal random variables satisfy `IsPVariable` simultaneously. -/
lemma isPVariable_congr {p₁ p₂ : Ω → ℝ} (heq : p₁ =ᵐ[P] p₂) :
    IsPVariable p₁ P ↔ IsPVariable p₂ P := ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

end Projections

/-- Every real random variable is a p-variable under the zero measure. -/
@[simp]
lemma isPVariable_zero_measure (p : Ω → ℝ) : IsPVariable p (0 : Measure Ω) :=
  ⟨aemeasurable_zero_measure, by simp only [ae_zero]; exact Filter.eventually_bot,
    by simp only [ae_zero]; exact Filter.eventually_bot, fun _ _ ↦ by simp⟩

/-- The constant random variable `1` is a p-variable under any probability measure `P`. -/
theorem isPVariable_const_one (P : Measure Ω) [IsProbabilityMeasure P] :
    IsPVariable (fun _ ↦ 1) P := by
  refine ⟨aemeasurable_const, Eventually.of_forall fun _ ↦ zero_le_one,
    Eventually.of_forall fun _ ↦ le_rfl, fun α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · exact (measure_mono (subset_univ _)).trans (by simp)
  · rw [show {ω : Ω | (1 : ℝ) ≤ α} = ∅ by ext; simp [not_le.mpr hlt], measure_empty]
    exact bot_le

/-- The constant random variable `1` is a p-variable under any probability measure `P`. -/
@[simp]
lemma isPVariable_one (P : Measure Ω) [IsProbabilityMeasure P] : IsPVariable 1 P :=
  isPVariable_const_one P

/-- **General cumulative p-variable**: for any probability measure `P` and measurable statistic
`f : Ω → ℝ` (allowing arbitrary atoms and discontinuities), `fun ω ↦ P.real {ω' | f ω' ≤ f ω}` is
a p-variable under `P`. -/
theorem isPVariable_measureReal_le {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) : IsPVariable (fun ω ↦ P.real {ω' | f ω' ≤ f ω}) P := by
  let F : ℝ → ℝ := fun x ↦ P.real {ω' | f ω' ≤ x}
  have hF_mono : Monotone F := fun _ _ hxy ↦ measureReal_mono fun _ (h : f _ ≤ _) ↦ h.trans hxy
  refine ⟨(hF_mono.measurable.comp hf).aemeasurable,
    Eventually.of_forall fun _ ↦ measureReal_nonneg,
    Eventually.of_forall fun _ ↦ measureReal_le_one_of_prob _, fun α hα ↦ ?_⟩
  let A : Set Ω := {ω | F (f ω) ≤ α}
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · exact (measure_mono (subset_univ A)).trans (by simp)
  rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
  · change P A ≤ ENNReal.ofReal α; rw [hA_emp, measure_empty]; exact bot_le
  let S : Set ℝ := f '' A
  have hS_ne : S.Nonempty := hA_ne.image f
  have hS_bdd : BddAbove S := by
    let B : ℕ → Set Ω := fun n ↦ {ω' | f ω' ≤ n}
    have hB_mono : Monotone B := fun m n hmn _ (h : f _ ≤ m) ↦ h.trans (Nat.cast_le.mpr hmn)
    have hB_union : ⋃ n : ℕ, B n = univ := Set.ext fun ω' ↦ by
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, B]
      exact exists_nat_ge (f ω')
    have hsup : ⨆ n : ℕ, P (B n) = 1 := by
      rw [← hB_mono.measure_iUnion, hB_union, measure_univ]
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp
      (hsup ▸ ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hα1)
    refine ⟨N, ?_⟩
    rintro _ ⟨ω, hω, rfl⟩
    refine le_of_not_gt fun hgt ↦ not_lt_of_ge ?_ hN
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal ((hF_mono hgt.le).trans hω)
  let b : ℝ := sSup S
  by_cases hbS : b ∈ S
  · obtain ⟨ω₀, hω₀, hfb⟩ := hbS
    have hA_eq : A = {ω' | f ω' ≤ b} := Set.ext fun ω' ↦
      ⟨fun h ↦ le_csSup hS_bdd ⟨ω', h, rfl⟩, fun h ↦ (hF_mono h).trans (hfb ▸ hω₀)⟩
    change P A ≤ ENNReal.ofReal α; rw [hA_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hfb ▸ hω₀)
  · let C : ℕ → Set Ω := fun n ↦ {ω' | f ω' ≤ b - 1 / (n + 1 : ℝ)}
    have hC_mono : Monotone C := fun m n hmn _ (h : f _ ≤ b - 1 / (m + 1 : ℝ)) ↦
      h.trans <| sub_le_sub_left
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) b
    have hstep : ∀ n : ℕ, ∃ ω₁ ∈ A, b - 1 / (n + 1 : ℝ) < f ω₁ := fun n ↦ by
      obtain ⟨_, ⟨ω₁, hω₁, rfl⟩, hx⟩ :=
        (lt_csSup_iff hS_bdd hS_ne).mp (sub_lt_self b (by positivity : (0 : ℝ) < 1 / (n + 1)))
      exact ⟨ω₁, hω₁, hx⟩
    have hA_eq : A = ⋃ n : ℕ, C n := Set.ext fun ω' ↦ by
      simp only [mem_iUnion]
      refine ⟨fun hω' ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr <|
          (le_csSup hS_bdd ⟨ω', hω', rfl⟩).lt_of_ne fun heq ↦ hbS ⟨ω', hω', heq⟩)
        exact ⟨n, show f ω' ≤ b - 1 / (n + 1 : ℝ) by linarith⟩
      · obtain ⟨ω₁, hω₁, hx⟩ := hstep n; exact (hF_mono (hn.trans hx.le)).trans hω₁
    change P A ≤ ENNReal.ofReal α
    rw [hA_eq, hC_mono.measure_iUnion]
    exact iSup_le fun n ↦ let ⟨_, hω₁, hx⟩ := hstep n; (ENNReal.ofReal_toReal
      (measure_ne_top P _)) ▸ ENNReal.ofReal_le_ofReal ((hF_mono hx.le).trans hω₁)

/-- **General upper-tail survival p-variable**: for any probability measure `P` and measurable
statistic `f : Ω → ℝ`, `fun ω ↦ P.real {ω' | f ω ≤ f ω'}` is a p-variable under `P`. -/
theorem isPVariable_measureReal_ge {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) : IsPVariable (fun ω ↦ P.real {ω' | f ω ≤ f ω'}) P := by
  simpa only [neg_le_neg_iff] using isPVariable_measureReal_le (P := P) (f := fun ω ↦ -f ω) hf.neg

end PVariable

/-! ### Direct and reciprocal p-to-e calibrators, duality, and Markov envelope -/

section CalibratorDefs

private def clampIccUnit (x : ℝ) : ℝ := max 0 (min x 1)

private lemma clampIccUnit_mem_Icc (x : ℝ) : clampIccUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clampIccUnit_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampIccUnit x = x := by simp only [clampIccUnit, min_eq_left hx.2, max_eq_right hx.1]

private lemma monotone_clampIccUnit : Monotone clampIccUnit :=
  fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_right 1 hxy)

private lemma aemeasurable_Ioo_of_antitoneOn {g : ℝ → ℝ≥0∞} (hg : AntitoneOn g (Set.Icc 0 1)) :
    AEMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let G : ℝ → ℝ≥0∞ := fun x ↦ g (clampIccUnit x)
  have hG_anti : Antitone G := fun x y hxy ↦
    hg (clampIccUnit_mem_Icc x) (clampIccUnit_mem_Icc y) (monotone_clampIccUnit hxy)
  refine hG_anti.measurable.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact congrArg g (clampIccUnit_of_mem_Icc ⟨hu.1.le, hu.2.le⟩)

/-- A *p-to-e calibrator* is a function `g : ℝ → ℝ≥0∞` that is antitone on `Set.Icc (0 : ℝ) 1`
and satisfies `(∫⁻ u in Set.Ioo (0 : ℝ) 1, g u) ≤ 1`. -/
@[expose]
def IsPToECalibrator (g : ℝ → ℝ≥0∞) : Prop :=
  AntitoneOn g (Set.Icc 0 1) ∧ (∫⁻ u in Set.Ioo (0 : ℝ) 1, g u) ≤ 1

/-- Characterization of `IsPToECalibrator` by antitonicity on `[0, 1]` and unit integral bound. -/
lemma isPToECalibrator_iff {g : ℝ → ℝ≥0∞} :
    IsPToECalibrator g ↔ AntitoneOn g (Set.Icc 0 1) ∧ (∫⁻ u in Set.Ioo (0 : ℝ) 1, g u) ≤ 1 :=
  Iff.rfl

/-- An *admissible p-to-e calibrator* (Vovk–Wang) is a function `g : ℝ → ℝ≥0∞` that is antitone on
`Set.Icc (0 : ℝ) 1`, satisfies `g 0 = ⊤`, is left-continuous at every `u ∈ Set.Ioc (0 : ℝ) 1`,
and integrates to `1` over `Set.Ioo (0 : ℝ) 1`. -/
@[expose]
def IsAdmissiblePToECalibrator (g : ℝ → ℝ≥0∞) : Prop :=
  AntitoneOn g (Set.Icc 0 1) ∧ g 0 = ⊤ ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt g (Set.Iic u) u) ∧
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u = 1

/-- Characterization of `IsAdmissiblePToECalibrator` by antitonicity on `[0, 1]`, `g 0 = ⊤`,
left-continuity on `(0, 1]`, and unit integral over `(0, 1)`. -/
lemma isAdmissiblePToECalibrator_iff {g : ℝ → ℝ≥0∞} :
    IsAdmissiblePToECalibrator g ↔
      AntitoneOn g (Set.Icc 0 1) ∧ g 0 = ⊤ ∧
        (∀ u ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt g (Set.Iic u) u) ∧
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u = 1 := Iff.rfl

/-- A *reciprocal contour calibrator* is a function `γ : ℝ → ℝ≥0∞` that is monotone on
`Set.Icc (0 : ℝ) 1` and satisfies `(∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹) ≤ 1`. -/
@[expose]
def IsReciprocalCalibrator (γ : ℝ → ℝ≥0∞) : Prop :=
  MonotoneOn γ (Set.Icc 0 1) ∧ (∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹) ≤ 1

/-- Characterization of `IsReciprocalCalibrator` by monotonicity and reciprocal integral bound. -/
lemma isReciprocalCalibrator_iff {γ : ℝ → ℝ≥0∞} :
    IsReciprocalCalibrator γ ↔
      MonotoneOn γ (Set.Icc 0 1) ∧ (∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹) ≤ 1 := Iff.rfl

/-- An *admissible reciprocal contour calibrator* is a function `γ : ℝ → ℝ≥0∞` that is monotone on
`Set.Icc (0 : ℝ) 1`, satisfies `γ 0 = 0`, is left-continuous at every `u ∈ Set.Ioc (0 : ℝ) 1`, and
satisfies `∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹ = 1`. -/
@[expose]
def IsAdmissibleReciprocalCalibrator (γ : ℝ → ℝ≥0∞) : Prop :=
  MonotoneOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt γ (Set.Iic u) u) ∧
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹ = 1

/-- Characterization of `IsAdmissibleReciprocalCalibrator` by monotonicity on `[0, 1]`, `γ 0 = 0`,
left-continuity on `(0, 1]`, and unit reciprocal integral over `(0, 1)`. -/
lemma isAdmissibleReciprocalCalibrator_iff {γ : ℝ → ℝ≥0∞} :
    IsAdmissibleReciprocalCalibrator γ ↔
      MonotoneOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧
        (∀ u ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt γ (Set.Iic u) u) ∧
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹ = 1 := Iff.rfl

/-- Every p-to-e calibrator is antitone on `Set.Icc (0 : ℝ) 1`. -/
protected lemma IsPToECalibrator.antitoneOn {g : ℝ → ℝ≥0∞} (h : IsPToECalibrator g) :
    AntitoneOn g (Set.Icc 0 1) := h.1

/-- Every p-to-e calibrator has Lebesgue integral at most `1` over `Set.Ioo (0 : ℝ) 1`. -/
lemma IsPToECalibrator.setLIntegral_Ioo_le_one {g : ℝ → ℝ≥0∞} (h : IsPToECalibrator g) :
    (∫⁻ u in Set.Ioo (0 : ℝ) 1, g u) ≤ 1 := h.2

/-- Every admissible p-to-e calibrator is antitone on `Set.Icc (0 : ℝ) 1`. -/
protected lemma IsAdmissiblePToECalibrator.antitoneOn {g : ℝ → ℝ≥0∞}
    (h : IsAdmissiblePToECalibrator g) : AntitoneOn g (Set.Icc 0 1) := h.1

/-- Every admissible p-to-e calibrator satisfies `g 0 = ⊤`. -/
protected lemma IsAdmissiblePToECalibrator.apply_zero {g : ℝ → ℝ≥0∞}
    (h : IsAdmissiblePToECalibrator g) : g 0 = ⊤ := h.2.1

/-- Every admissible p-to-e calibrator is left-continuous on `Set.Ioc (0 : ℝ) 1`. -/
protected lemma IsAdmissiblePToECalibrator.continuousWithinAt {g : ℝ → ℝ≥0∞}
    (h : IsAdmissiblePToECalibrator g) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt g (Set.Iic u) u := h.2.2.1 u hu

/-- Every admissible p-to-e calibrator integrates to `1` over `Set.Ioo (0 : ℝ) 1`. -/
lemma IsAdmissiblePToECalibrator.setLIntegral_Ioo_eq_one {g : ℝ → ℝ≥0∞}
    (h : IsAdmissiblePToECalibrator g) : ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u = 1 := h.2.2.2

/-- Every admissible p-to-e calibrator is a p-to-e calibrator. -/
protected lemma IsAdmissiblePToECalibrator.isPToECalibrator {g : ℝ → ℝ≥0∞}
    (h : IsAdmissiblePToECalibrator g) : IsPToECalibrator g :=
  ⟨h.antitoneOn, h.setLIntegral_Ioo_eq_one.le⟩

/-- Every reciprocal contour calibrator is monotone on `Set.Icc (0 : ℝ) 1`. -/
protected lemma IsReciprocalCalibrator.monotoneOn {γ : ℝ → ℝ≥0∞} (h : IsReciprocalCalibrator γ) :
    MonotoneOn γ (Set.Icc 0 1) := h.1

/-- Every reciprocal contour calibrator has reciprocal integral at most `1` on `(0, 1)`. -/
lemma IsReciprocalCalibrator.setLIntegral_inv_Ioo_le_one {γ : ℝ → ℝ≥0∞}
    (h : IsReciprocalCalibrator γ) : (∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹) ≤ 1 := h.2

/-- Every admissible reciprocal contour calibrator is monotone on `Set.Icc (0 : ℝ) 1`. -/
protected lemma IsAdmissibleReciprocalCalibrator.monotoneOn {γ : ℝ → ℝ≥0∞}
    (h : IsAdmissibleReciprocalCalibrator γ) : MonotoneOn γ (Set.Icc 0 1) := h.1

/-- Every admissible reciprocal contour calibrator satisfies `γ 0 = 0`. -/
protected lemma IsAdmissibleReciprocalCalibrator.apply_zero {γ : ℝ → ℝ≥0∞}
    (h : IsAdmissibleReciprocalCalibrator γ) : γ 0 = 0 := h.2.1

/-- Every admissible reciprocal contour calibrator is left-continuous on `Set.Ioc (0 : ℝ) 1`. -/
protected lemma IsAdmissibleReciprocalCalibrator.continuousWithinAt {γ : ℝ → ℝ≥0∞}
    (h : IsAdmissibleReciprocalCalibrator γ) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt γ (Set.Iic u) u := h.2.2.1 u hu

/-- Every admissible reciprocal contour calibrator has reciprocal integral `1` on `(0, 1)`. -/
lemma IsAdmissibleReciprocalCalibrator.setLIntegral_inv_Ioo_eq_one {γ : ℝ → ℝ≥0∞}
    (h : IsAdmissibleReciprocalCalibrator γ) : ∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹ = 1 :=
  h.2.2.2

/-- Every admissible reciprocal contour calibrator is a reciprocal contour calibrator. -/
protected lemma IsAdmissibleReciprocalCalibrator.isReciprocalCalibrator {γ : ℝ → ℝ≥0∞}
    (h : IsAdmissibleReciprocalCalibrator γ) : IsReciprocalCalibrator γ :=
  ⟨h.monotoneOn, h.setLIntegral_inv_Ioo_eq_one.le⟩

/-- The zero function is a p-to-e calibrator. -/
@[simp]
lemma isPToECalibrator_zero : IsPToECalibrator 0 :=
  ⟨fun _ _ _ _ _ ↦ le_rfl, by simp⟩

/-- The constant function `1` is a p-to-e calibrator. -/
@[simp]
lemma isPToECalibrator_one : IsPToECalibrator 1 :=
  ⟨fun _ _ _ _ _ ↦ le_rfl, by simp⟩

/-- The constant function `1` is a reciprocal contour calibrator. -/
@[simp]
lemma isReciprocalCalibrator_one : IsReciprocalCalibrator 1 :=
  ⟨fun _ _ _ _ _ ↦ le_rfl, by simp⟩

/-- The constant function `⊤` is a reciprocal contour calibrator. -/
@[simp]
lemma isReciprocalCalibrator_top : IsReciprocalCalibrator ⊤ :=
  ⟨fun _ _ _ _ _ ↦ le_rfl, by simp⟩

private lemma monotoneOn_iff_antitoneOn_inv {γ : ℝ → ℝ≥0∞} {s : Set ℝ} :
    MonotoneOn γ s ↔ AntitoneOn (fun u ↦ (γ u)⁻¹) s :=
  ⟨fun h _ hx _ hy hxy ↦ ENNReal.inv_le_inv.mpr (h hx hy hxy),
    fun h _ hx _ hy hxy ↦ ENNReal.inv_le_inv.mp (h hx hy hxy)⟩

private lemma continuousWithinAt_inv_iff {γ : ℝ → ℝ≥0∞} {s : Set ℝ} {u : ℝ} :
    ContinuousWithinAt (fun x ↦ (γ x)⁻¹) s u ↔ ContinuousWithinAt γ s u := by
  refine ⟨fun h ↦ ?_, fun h ↦ continuous_inv.continuousAt.comp_continuousWithinAt h⟩
  simpa only [Function.comp_def, inv_inv] using
    continuous_inv.continuousAt.comp_continuousWithinAt h

/-- **Reciprocal calibrator duality**: `γ` is a reciprocal contour calibrator if and only if
`fun u ↦ (γ u)⁻¹` is a p-to-e calibrator. -/
theorem isReciprocalCalibrator_iff_isPToECalibrator_inv {γ : ℝ → ℝ≥0∞} :
    IsReciprocalCalibrator γ ↔ IsPToECalibrator (fun u ↦ (γ u)⁻¹) :=
  and_congr_left' monotoneOn_iff_antitoneOn_inv

/-- **Admissible reciprocal calibrator duality**: `γ` is an admissible reciprocal contour
calibrator if and only if `fun u ↦ (γ u)⁻¹` is an admissible p-to-e calibrator. -/
theorem isAdmissibleReciprocalCalibrator_iff_isAdmissiblePToECalibrator_inv {γ : ℝ → ℝ≥0∞} :
    IsAdmissibleReciprocalCalibrator γ ↔ IsAdmissiblePToECalibrator (fun u ↦ (γ u)⁻¹) := by
  simp only [isAdmissibleReciprocalCalibrator_iff, isAdmissiblePToECalibrator_iff]
  refine and_congr monotoneOn_iff_antitoneOn_inv (and_congr ENNReal.inv_eq_top.symm ?_)
  exact and_congr_left' <| forall₂_congr fun _ _ ↦ continuousWithinAt_inv_iff.symm

/-- Pointwise inversion sends a reciprocal contour calibrator to a p-to-e calibrator. -/
lemma IsReciprocalCalibrator.isPToECalibrator_inv {γ : ℝ → ℝ≥0∞} (h : IsReciprocalCalibrator γ) :
    IsPToECalibrator (fun u ↦ (γ u)⁻¹) := isReciprocalCalibrator_iff_isPToECalibrator_inv.mp h

/-- Pointwise inversion sends an admissible reciprocal calibrator to an admissible calibrator. -/
lemma IsAdmissibleReciprocalCalibrator.isAdmissiblePToECalibrator_inv {γ : ℝ → ℝ≥0∞}
    (h : IsAdmissibleReciprocalCalibrator γ) : IsAdmissiblePToECalibrator (fun u ↦ (γ u)⁻¹) :=
  isAdmissibleReciprocalCalibrator_iff_isAdmissiblePToECalibrator_inv.mp h

private lemma antitoneOn_leftContinuous_iff_upperSemicontinuousOn {g : ℝ → ℝ≥0∞}
    (hanti : AntitoneOn g (Set.Icc 0 1)) (h0 : g 0 = ⊤) :
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt g (Set.Iic u) u) ↔
      UpperSemicontinuousOn g (Set.Icc 0 1) := by
  constructor
  · intro hcont u hu b hgb
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · exact absurd hgb (by simp [h0])
    · have hev : {x | g x < b} ∈ 𝓝[Set.Iic u] u :=
        (hcont u ⟨hu_pos, hu.2⟩).eventually (Iio_mem_nhds hgb)
      rw [Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨r, hr_pos, hr_sub⟩ := hev
      let a : ℝ := max 0 (u - r / 2)
      have hau : a < u := max_lt hu_pos (sub_lt_self u (half_pos hr_pos))
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hau), self_mem_nhdsWithin] with x hax hx_mem
      rcases le_or_gt x u with hxu | hux
      · refine hr_sub ⟨?_, hxu⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxu)]
        have hax' : u - r / 2 < x := (le_max_right _ _).trans_lt hax
        linarith
      · exact (hanti hu hx_mem hux.le).trans_lt hgb
  · intro husc u hu
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioc_mem_nhdsLE hu.1] with x hx
      exact ha.trans_le (hanti ⟨hx.1.le, hx.2.trans hu.2⟩ ⟨hu.1.le, hu.2⟩ hx.2)
    · have hmem : {x | g x < b} ∈ 𝓝[Set.Icc (0 : ℝ) 1] u := husc u ⟨hu.1.le, hu.2⟩ b hb
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
      obtain ⟨t, ht_nhds, ht_sub⟩ := hmem
      filter_upwards [nhdsWithin_le_nhds ht_nhds, Ioc_mem_nhdsLE hu.1] with x hxt hxIoc
      exact ht_sub ⟨hxt, hxIoc.1.le, hxIoc.2.trans hu.2⟩

/-- Characterization of `IsAdmissiblePToECalibrator` using `UpperSemicontinuousOn` on `[0, 1]`. -/
theorem isAdmissiblePToECalibrator_iff_upperSemicontinuousOn {g : ℝ → ℝ≥0∞} :
    IsAdmissiblePToECalibrator g ↔
      AntitoneOn g (Set.Icc 0 1) ∧ g 0 = ⊤ ∧
        UpperSemicontinuousOn g (Set.Icc 0 1) ∧ ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u = 1 :=
  ⟨fun h ↦ ⟨h.1, h.2.1, (antitoneOn_leftContinuous_iff_upperSemicontinuousOn h.1 h.2.1).mp h.2.2.1,
      h.2.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, (antitoneOn_leftContinuous_iff_upperSemicontinuousOn h.1 h.2.1).mpr
      h.2.2.1, h.2.2.2⟩⟩

/-- Every admissible p-to-e calibrator is upper semicontinuous on `Set.Icc (0 : ℝ) 1`. -/
lemma IsAdmissiblePToECalibrator.upperSemicontinuousOn {g : ℝ → ℝ≥0∞}
    (h : IsAdmissiblePToECalibrator g) : UpperSemicontinuousOn g (Set.Icc 0 1) :=
  (isAdmissiblePToECalibrator_iff_upperSemicontinuousOn.mp h).2.2.1

private lemma lowerSemicontinuousOn_iff_upperSemicontinuousOn_inv {γ : ℝ → ℝ≥0∞} {s : Set ℝ} :
    LowerSemicontinuousOn γ s ↔ UpperSemicontinuousOn (fun u ↦ (γ u)⁻¹) s := by
  constructor
  · intro h x hx b hinv
    have hb : b⁻¹ < γ x := by simpa only [inv_inv] using ENNReal.inv_lt_inv.mpr hinv
    filter_upwards [h x hx b⁻¹ hb] with y hy
    simpa only [inv_inv] using ENNReal.inv_lt_inv.mpr hy
  · intro h x hx a ha
    have hainv : (γ x)⁻¹ < a⁻¹ := ENNReal.inv_lt_inv.mpr ha
    filter_upwards [h x hx a⁻¹ hainv] with y hy
    exact ENNReal.inv_lt_inv.mp hy

/-- Characterization of `IsAdmissibleReciprocalCalibrator` using `LowerSemicontinuousOn` on
`[0, 1]`. -/
theorem isAdmissibleReciprocalCalibrator_iff_lowerSemicontinuousOn {γ : ℝ → ℝ≥0∞} :
    IsAdmissibleReciprocalCalibrator γ ↔
      MonotoneOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧
        LowerSemicontinuousOn γ (Set.Icc 0 1) ∧ ∫⁻ u in Set.Ioo (0 : ℝ) 1, (γ u)⁻¹ = 1 := by
  rw [isAdmissibleReciprocalCalibrator_iff_isAdmissiblePToECalibrator_inv,
    isAdmissiblePToECalibrator_iff_upperSemicontinuousOn]
  exact and_congr monotoneOn_iff_antitoneOn_inv.symm
    (and_congr ENNReal.inv_eq_top
      (and_congr lowerSemicontinuousOn_iff_upperSemicontinuousOn_inv.symm Iff.rfl))

/-- Every admissible reciprocal contour calibrator is lower semicontinuous on `Set.Icc (0 : ℝ) 1`.
-/
lemma IsAdmissibleReciprocalCalibrator.lowerSemicontinuousOn {γ : ℝ → ℝ≥0∞}
    (h : IsAdmissibleReciprocalCalibrator γ) : LowerSemicontinuousOn γ (Set.Icc 0 1) :=
  (isAdmissibleReciprocalCalibrator_iff_lowerSemicontinuousOn.mp h).2.2.1

private lemma mul_ofReal_le_setLIntegral_Ioo_of_antitoneOn {g : ℝ → ℝ≥0∞}
    (hg : AntitoneOn g (Set.Icc 0 1)) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    g u * ENNReal.ofReal u ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1, g s := by
  calc g u * ENNReal.ofReal u
      = g u * volume (Set.Ioo (0 : ℝ) u) := by rw [Real.volume_Ioo, sub_zero]
    _ = ∫⁻ _ in Set.Ioo (0 : ℝ) u, g u := (setLIntegral_const (Set.Ioo (0 : ℝ) u) (g u)).symm
    _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) u, g s := setLIntegral_mono' measurableSet_Ioo fun s hs ↦
        hg ⟨hs.1.le, hs.2.le.trans hu.2⟩ ⟨hu.1.le, hu.2⟩ hs.2.le
    _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1, g s := lintegral_mono_set (Set.Ioo_subset_Ioo_right hu.2)

/-- **Markov calibrator product bound**: for any p-to-e calibrator `g` and `u ∈ Set.Ioc (0 : ℝ) 1`,
`g u * ENNReal.ofReal u ≤ 1`. -/
theorem IsPToECalibrator.mul_ofReal_le_one {g : ℝ → ℝ≥0∞} (hg : IsPToECalibrator g) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) : g u * ENNReal.ofReal u ≤ 1 :=
  (mul_ofReal_le_setLIntegral_Ioo_of_antitoneOn hg.antitoneOn hu).trans hg.setLIntegral_Ioo_le_one

/-- **Pointwise Markov envelope for p-to-e calibrators**: for any p-to-e calibrator `g` and
`u ∈ Set.Ioc (0 : ℝ) 1`, `g u ≤ (ENNReal.ofReal u)⁻¹`. -/
theorem IsPToECalibrator.le_inv_ofReal {g : ℝ → ℝ≥0∞} (hg : IsPToECalibrator g) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) : g u ≤ (ENNReal.ofReal u)⁻¹ :=
  calc g u = (g u * ENNReal.ofReal u) * (ENNReal.ofReal u)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hu.1).ne'
          ENNReal.ofReal_ne_top, mul_one]
    _ ≤ 1 * (ENNReal.ofReal u)⁻¹ := by gcongr; exact hg.mul_ofReal_le_one hu
    _ = (ENNReal.ofReal u)⁻¹ := one_mul _

/-- Every p-to-e calibrator takes finite values (`< ⊤`) at every `u ∈ Set.Ioc (0 : ℝ) 1`. -/
lemma IsPToECalibrator.lt_top {g : ℝ → ℝ≥0∞} (hg : IsPToECalibrator g) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) : g u < ⊤ :=
  (hg.le_inv_ofReal hu).trans_lt (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hu.1))

/-- **Pointwise lower envelope for reciprocal calibrators**: for any reciprocal contour calibrator
`γ` and `u ∈ Set.Ioc (0 : ℝ) 1`, `ENNReal.ofReal u ≤ γ u`. -/
theorem IsReciprocalCalibrator.ofReal_le {γ : ℝ → ℝ≥0∞} (hγ : IsReciprocalCalibrator γ) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) : ENNReal.ofReal u ≤ γ u :=
  ENNReal.inv_le_inv.mp (hγ.isPToECalibrator_inv.le_inv_ofReal hu)

/-- The Lebesgue integral of `(ENNReal.ofReal u)⁻¹` over `Set.Ioo (0 : ℝ) 1` equals `⊤`. -/
theorem setLIntegral_inv_ofReal_Ioo : ∫⁻ u in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal u)⁻¹ = ⊤ := by
  by_contra hne_top
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := fun u hu ↦
      (Real.continuousAt_rpow_const u (-1) (Or.inl hu.1.ne')).continuousWithinAt
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ Real.rpow_nonneg hu.1.le _)]
    have heq : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-1 : ℝ)) =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal u)⁻¹ :=
      setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hu.1]
    exact heq ▸ lt_top_iff_ne_top.mpr hne_top
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff (t := (1 : ℝ)) zero_lt_one).mp hint]

/-- The naive reciprocal `fun u ↦ (ENNReal.ofReal u)⁻¹` is not a p-to-e calibrator. -/
theorem not_isPToECalibrator_inv_ofReal :
    ¬ IsPToECalibrator (fun u ↦ (ENNReal.ofReal u)⁻¹) := fun h ↦
  ENNReal.one_ne_top (top_le_iff.mp (setLIntegral_inv_ofReal_Ioo ▸ h.setLIntegral_Ioo_le_one))

/-- The identity `ENNReal.ofReal` is not a reciprocal contour calibrator. -/
theorem not_isReciprocalCalibrator_ofReal : ¬ IsReciprocalCalibrator ENNReal.ofReal :=
  isReciprocalCalibrator_iff_isPToECalibrator_inv.not.mpr not_isPToECalibrator_inv_ofReal

private lemma eq_of_isAdmissiblePToECalibrator_of_le {g f : ℝ → ℝ≥0∞}
    (hg : IsAdmissiblePToECalibrator g) (hf : IsPToECalibrator f)
    (hgf : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u ≤ f u) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = g u := fun u hu ↦ by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · exact le_antisymm (by rw [hg.apply_zero]; exact le_top) (hgf 0 hu)
  · refine le_antisymm ?_ (hgf u hu)
    by_contra hnot
    have hlt : g u < f u := lt_of_le_of_ne (hgf u hu) (fun h ↦ hnot h.symm.le)
    obtain ⟨c, hgc, hcf⟩ := exists_between hlt
    have hev : {x | g x < c} ∈ 𝓝[Set.Iic u] u :=
      (hg.continuousWithinAt ⟨hu_pos, hu.2⟩).eventually (Iio_mem_nhds hgc)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨r, hr_pos, hr_sub⟩ := hev
    let a : ℝ := max 0 (u - r / 2)
    have hau : a < u := max_lt hu_pos (sub_lt_self u (half_pos hr_pos))
    have ha0 : 0 ≤ a := le_max_left _ _
    let J : Set ℝ := Set.Ioo a u
    have hJ_sub : J ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨ha0.trans_lt hx.1, hx.2.trans_le hu.2⟩
    let η : ℝ≥0∞ := f u - c
    have hη_pos : 0 < η := tsub_pos_of_lt hcf
    have hgap : ∀ x ∈ J, g x + η ≤ f x := fun x hx ↦ by
      have hgx : g x < c := by
        refine hr_sub ⟨?_, hx.2.le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2.le)]
        have hx' : u - r / 2 < x := (le_max_right _ _).trans_lt hx.1
        linarith
      calc g x + η ≤ c + (f u - c) := add_le_add hgx.le le_rfl
        _ = f u := add_tsub_cancel_of_le hcf.le
        _ ≤ f x := hf.antitoneOn ⟨ha0.trans hx.1.le, hx.2.le.trans hu.2⟩ hu hx.2.le
    let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have hνJ_pos : 0 < ν J := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hJ_sub,
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hau)
    have hηJ_pos : 0 < η * ν J := ENNReal.mul_pos hη_pos.ne' hνJ_pos.ne'
    have hJ_le : (∫⁻ x in J, g x ∂ν) + η * ν J ≤ ∫⁻ x in J, f x ∂ν := by
      have hadd : (∫⁻ x in J, g x ∂ν) + η * ν J = ∫⁻ x in J, (g x + η) ∂ν := by
        rw [← setLIntegral_const J η,
          ← lintegral_add_right' _ aemeasurable_const]
      exact hadd ▸ setLIntegral_mono' measurableSet_Ioo hgap
    have hJc_le : ∫⁻ x in Jᶜ, g x ∂ν ≤ ∫⁻ x in Jᶜ, f x ∂ν := by
      rw [Measure.restrict_restrict measurableSet_Ioo.compl]
      exact setLIntegral_mono' (measurableSet_Ioo.compl.inter measurableSet_Ioo) fun x hx ↦
        hgf x ⟨hx.2.1.le, hx.2.2.le⟩
    have htot : (1 : ℝ≥0∞) + η * ν J ≤ 1 :=
      calc (1 : ℝ≥0∞) + η * ν J
          = ((∫⁻ x in J, g x ∂ν) + ∫⁻ x in Jᶜ, g x ∂ν) + η * ν J := by
            rw [lintegral_add_compl _ measurableSet_Ioo, hg.setLIntegral_Ioo_eq_one]
        _ = ((∫⁻ x in J, g x ∂ν) + η * ν J) + ∫⁻ x in Jᶜ, g x ∂ν := by ac_rfl
        _ ≤ (∫⁻ x in J, f x ∂ν) + ∫⁻ x in Jᶜ, f x ∂ν := add_le_add hJ_le hJc_le
        _ = ∫⁻ x, f x ∂ν := lintegral_add_compl _ measurableSet_Ioo
        _ ≤ 1 := hf.setLIntegral_Ioo_le_one
    exact (ENNReal.lt_add_right ENNReal.one_ne_top hηJ_pos.ne').not_ge htot

/-- **Vovk–Wang maximality characterization of admissible p-to-e calibrators**: a p-to-e calibrator
`g` is admissible if and only if it is pointwise maximal on `Set.Icc (0 : ℝ) 1` among all
p-to-e calibrators. -/
theorem isAdmissiblePToECalibrator_iff_maximal {g : ℝ → ℝ≥0∞} :
    IsAdmissiblePToECalibrator g ↔
      IsPToECalibrator g ∧
        ∀ f : ℝ → ℝ≥0∞, IsPToECalibrator f →
          (∀ u ∈ Set.Icc (0 : ℝ) 1, g u ≤ f u) → ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = g u := by
  refine ⟨fun hg ↦ ⟨hg.isPToECalibrator, fun f hf hgf ↦
      eq_of_isAdmissiblePToECalibrator_of_le hg hf hgf⟩, fun ⟨hg, hmax⟩ ↦ ?_⟩
  have h0 : g 0 = ⊤ := by
    let f₁ : ℝ → ℝ≥0∞ := fun x ↦ if x ≤ 0 then ⊤ else g x
    have hf₁_anti : AntitoneOn f₁ (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [f₁]
      · have hy_pos : 0 < y := hx_pos.trans_le hxy
        simp only [f₁, not_le.mpr hx_pos, not_le.mpr hy_pos, ↓reduceIte]
        exact hg.antitoneOn hx hy hxy
    have hf₁_int : ∫⁻ u in Set.Ioo (0 : ℝ) 1, f₁ u ≤ 1 := by
      have hcongr : EqOn f₁ g (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
        simp [f₁, not_le.mpr hu.1]
      exact (setLIntegral_congr_fun measurableSet_Ioo hcongr).trans_le hg.setLIntegral_Ioo_le_one
    have hgf₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u ≤ f₁ u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · simp [f₁]
      · simp [f₁, not_le.mpr hu_pos]
    have heq := hmax f₁ ⟨hf₁_anti, hf₁_int⟩ hgf₁ 0 ⟨le_rfl, zero_le_one⟩
    simpa [f₁] using heq.symm
  have hint_eq : ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u = 1 := by
    let I : ℝ≥0∞ := ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u
    let δ : ℝ≥0∞ := 1 - I
    let f₂ : ℝ → ℝ≥0∞ := fun x ↦ g x + δ
    have hf₂_anti : AntitoneOn f₂ (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
      dsimp only [f₂]; gcongr; exact hg.antitoneOn hx hy hxy
    have hf₂_int : ∫⁻ u in Set.Ioo (0 : ℝ) 1, f₂ u ≤ 1 := by
      change ∫⁻ u in Set.Ioo (0 : ℝ) 1, (g u + δ) ≤ 1
      rw [lintegral_add_right' _ aemeasurable_const,
        setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      exact (add_tsub_cancel_of_le hg.setLIntegral_Ioo_le_one).le
    have hgf₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u ≤ f₂ u := fun _ _ ↦ le_self_add
    have heq1 := hmax f₂ ⟨hf₂_anti, hf₂_int⟩ hgf₂ 1 ⟨zero_le_one, le_rfl⟩
    have hg1_ne_top : g 1 ≠ ⊤ := (hg.lt_top ⟨zero_lt_one, le_rfl⟩).ne
    have hδ0 : δ = 0 := (ENNReal.add_right_inj hg1_ne_top).mp (by simpa [f₂] using heq1)
    exact le_antisymm hg.setLIntegral_Ioo_le_one (tsub_eq_zero_iff_le.mp hδ0)
  have hlcont : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt g (Set.Iic u) u := by
    let L : ℝ → ℝ≥0∞ := fun x ↦ ⨅ s : Set.Ico (0 : ℝ) x, g s.val
    let f₃ : ℝ → ℝ≥0∞ := fun x ↦ if x ≤ 0 then ⊤ else if x ≤ 1 then L x else g x
    have hf₃_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : f₃ x = L x := by
      simp [f₃, not_le.mpr hx.1, hx.2]
    have h_le_L {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : g x ≤ L x :=
      le_iInf fun s ↦ hg.antitoneOn ⟨s.property.1, s.property.2.le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩
          s.property.2.le
    have hL_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : L y ≤ g x :=
      iInf_le (fun s : Set.Ico (0 : ℝ) y ↦ g s.val) ⟨x, hx.le, hxy⟩
    have hL_fin {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : L x < ⊤ :=
      (hL_lt (half_pos hx.1) (half_lt_self hx.1)).trans_lt
        (hg.lt_top ⟨half_pos hx.1, (half_lt_self hx.1).le.trans hx.2⟩)
    have hf₃_anti : AntitoneOn f₃ (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [f₃]
      · rcases eq_or_lt_of_le hxy with rfl | hxy_lt
        · exact le_rfl
        · rw [hf₃_Ioc ⟨hx_pos, hx.2⟩, hf₃_Ioc ⟨hx_pos.trans hxy_lt, hy.2⟩]
          exact (hL_lt hx_pos hxy_lt).trans (h_le_L ⟨hx_pos, hx.2⟩)
    have hD_count : {u ∈ Set.Ioo (0 : ℝ) 1 | g u < L u}.Countable := by
      let D := {u ∈ Set.Ioo (0 : ℝ) 1 | g u < L u}
      have hq : ∀ u : D, ∃ q : ℚ, (g u.val).toReal < (q : ℝ) ∧ (q : ℝ) < (L u.val).toReal :=
          fun u ↦ by
        have hlt_real : (g u.val).toReal < (L u.val).toReal :=
          (ENNReal.toReal_lt_toReal (hg.lt_top ⟨u.property.1.1, u.property.1.2.le⟩).ne
            (hL_fin ⟨u.property.1.1, u.property.1.2.le⟩).ne).mpr u.property.2
        exact exists_rat_btwn hlt_real
      choose q hq using hq
      have hq_inj : Function.Injective q := fun u v huv ↦ by
        by_contra hne
        have hq_eq : (q u : ℝ) = (q v : ℝ) := congrArg Rat.cast huv
        rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
        · have h1 : (q v : ℝ) < (L v.val).toReal := (hq v).2
          have h2 : (L v.val).toReal ≤ (g u.val).toReal :=
            ENNReal.toReal_mono (hg.lt_top ⟨u.property.1.1, u.property.1.2.le⟩).ne
                (hL_lt u.property.1.1 hlt)
          have h3 : (g u.val).toReal < (q u : ℝ) := (hq u).1
          linarith
        · have h1 : (q u : ℝ) < (L u.val).toReal := (hq u).2
          have h2 : (L u.val).toReal ≤ (g v.val).toReal :=
            ENNReal.toReal_mono (hg.lt_top ⟨v.property.1.1, v.property.1.2.le⟩).ne
                (hL_lt v.property.1.1 hlt)
          have h3 : (g v.val).toReal < (q v : ℝ) := (hq v).1
          linarith
      exact hq_inj.countable
    have hf₃_ae : f₃ =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
      have hnull : volume {u ∈ Set.Ioo (0 : ℝ) 1 | g u < L u} = 0 := hD_count.measure_zero volume
      have hnot_mem : ∀ᵐ u ∂volume, u ∉ {u ∈ Set.Ioo (0 : ℝ) 1 | g u < L u} := by
        rw [ae_iff]
        have hset : {u | ¬ u ∉ {u ∈ Set.Ioo (0 : ℝ) 1 | g u < L u}} =
            {u ∈ Set.Ioo (0 : ℝ) 1 | g u < L u} := by
          ext u; simp only [mem_ofPred_eq, mem_Ioo, not_not, and_assoc]
        rw [hset]
        exact hnull
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae hnot_mem] with u hu hnot
      rw [hf₃_Ioc ⟨hu.1, hu.2.le⟩]
      exact le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hu, hlt⟩) (h_le_L ⟨hu.1, hu.2.le⟩)
    have hf₃_int : ∫⁻ u in Set.Ioo (0 : ℝ) 1, f₃ u ≤ 1 :=
      (lintegral_congr_ae hf₃_ae).trans_le hg.setLIntegral_Ioo_le_one
    have hgf₃ : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u ≤ f₃ u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · simp [f₃]
      · rw [hf₃_Ioc ⟨hu_pos, hu.2⟩]; exact h_le_L ⟨hu_pos, hu.2⟩
    have heq := hmax f₃ ⟨hf₃_anti, hf₃_int⟩ hgf₃
    intro u hu
    have hgu_eq : g u = L u := (heq u ⟨hu.1.le, hu.2⟩).symm.trans (hf₃_Ioc hu)
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioc_mem_nhdsLE hu.1] with x hx
      exact ha.trans_le (hg.antitoneOn ⟨hx.1.le, hx.2.trans hu.2⟩ ⟨hu.1.le, hu.2⟩ hx.2)
    · rw [hgu_eq] at hb
      obtain ⟨s, hs_lt⟩ := iInf_lt_iff.mp hb
      filter_upwards [Ioc_mem_nhdsLE s.property.2] with x hx
      have hx_le : g x ≤ g s.val :=
        hg.antitoneOn ⟨s.property.1, s.property.2.le.trans hu.2⟩ ⟨s.property.1.trans hx.1.le,
            hx.2.trans hu.2⟩ hx.1.le
      exact hx_le.trans_lt hs_lt
  exact ⟨hg.antitoneOn, h0, hlcont, hint_eq⟩

/-- **Maximality/minimality characterization of admissible reciprocal calibrators**: a reciprocal
contour calibrator `γ` is admissible if and only if it is pointwise minimal on `Set.Icc (0 : ℝ) 1`
among all reciprocal contour calibrators. -/
theorem isAdmissibleReciprocalCalibrator_iff_minimal {γ : ℝ → ℝ≥0∞} :
    IsAdmissibleReciprocalCalibrator γ ↔
      IsReciprocalCalibrator γ ∧
        ∀ δ : ℝ → ℝ≥0∞, IsReciprocalCalibrator δ →
          (∀ u ∈ Set.Icc (0 : ℝ) 1, δ u ≤ γ u) → ∀ u ∈ Set.Icc (0 : ℝ) 1, δ u = γ u := by
  rw [isAdmissibleReciprocalCalibrator_iff_isAdmissiblePToECalibrator_inv,
    isAdmissiblePToECalibrator_iff_maximal, isReciprocalCalibrator_iff_isPToECalibrator_inv]
  constructor
  · rintro ⟨hγ, hmax⟩
    refine ⟨hγ, fun δ hδ hle u hu ↦ inv_inj.mp ?_⟩
    exact hmax _ hδ.isPToECalibrator_inv (fun v hv ↦ ENNReal.inv_le_inv.mpr (hle v hv)) u hu
  · rintro ⟨hγ, hmin⟩
    refine ⟨hγ, fun f hf hle u hu ↦ ?_⟩
    have hδ : IsReciprocalCalibrator (fun v ↦ (f v)⁻¹) :=
      isReciprocalCalibrator_iff_isPToECalibrator_inv.mpr (by simpa only [inv_inv] using hf)
    have hle' : ∀ v ∈ Set.Icc (0 : ℝ) 1, (f v)⁻¹ ≤ γ v := fun v hv ↦ by
      rw [← inv_inv (γ v), ENNReal.inv_le_inv]
      exact hle v hv
    simpa only [inv_inv] using congrArg Inv.inv (hmin _ hδ hle' u hu)

end CalibratorDefs

/-! ### Fundamental p-to-e calibration theorem -/

section CalibrationTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma lt_toReal_clamp_iff {g : ℝ → ℝ≥0∞} {t x : ℝ} (ht : 0 < t)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hne : g x ≠ ⊤) :
    t < (g (clampIccUnit x)).toReal ↔ ENNReal.ofReal t < g x := by
  rw [clampIccUnit_of_mem_Icc ⟨hx.1.le, hx.2⟩]
  exact ⟨fun h ↦ (ENNReal.ofReal_toReal hne) ▸ (ENNReal.ofReal_lt_ofReal_iff (ht.trans h)).mpr h,
    fun h ↦ (ENNReal.toReal_ofReal ht.le) ▸
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hne).mpr h⟩

/-- Composing a p-variable `p` under `P` with any function `g : ℝ → ℝ≥0∞` that is antitone on
`Set.Icc (0 : ℝ) 1` yields a `P`-almost everywhere measurable function `fun ω ↦ g (p ω)`. -/
theorem IsPVariable.aemeasurable_comp_of_antitoneOn {p : Ω → ℝ} (hp : IsPVariable p P)
    {g : ℝ → ℝ≥0∞} (hg : AntitoneOn g (Set.Icc 0 1)) : AEMeasurable (fun ω ↦ g (p ω)) P := by
  let G : ℝ → ℝ≥0∞ := fun x ↦ g (clampIccUnit x)
  have hG_anti : Antitone G := fun x y hxy ↦
    hg (clampIccUnit_mem_Icc x) (clampIccUnit_mem_Icc y) (monotone_clampIccUnit hxy)
  refine (hG_anti.measurable.comp_aemeasurable hp.aemeasurable).congr ?_
  filter_upwards [hp.ae_mem_Icc] with ω hω using congrArg g (clampIccUnit_of_mem_Icc hω)

/-- **General layer-cake p-to-e calibration inequality**: for any measure `P`, p-variable `p`
under `P`, and function `g : ℝ → ℝ≥0∞` antitone on `Set.Icc (0 : ℝ) 1`,
`∫⁻ ω, g (p ω) ∂P ≤ ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u`. -/
theorem IsPVariable.lintegral_comp_le_setLIntegral_Ioo {p : Ω → ℝ}
    (hp : IsPVariable p P) {g : ℝ → ℝ≥0∞} (hg : AntitoneOn g (Set.Icc 0 1)) :
    ∫⁻ ω, g (p ω) ∂P ≤ ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u := by
  rcases eq_or_ne (∫⁻ u in Set.Ioo (0 : ℝ) 1, g u) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  have hg_ne_top : ∀ u ∈ Set.Ioc (0 : ℝ) 1, g u ≠ ⊤ := fun u hu hgu ↦ by
    have hle := mul_ofReal_le_setLIntegral_Ioo_of_antitoneOn hg hu
    rw [hgu, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hu.1).ne'] at hle
    exact hfin (top_le_iff.mp hle)
  let G : ℝ → ℝ≥0∞ := fun x ↦ g (clampIccUnit x)
  have hG_meas : Measurable G := Antitone.measurable fun x y hxy ↦
    hg (clampIccUnit_mem_Icc x) (clampIccUnit_mem_Icc y) (monotone_clampIccUnit hxy)
  have hLHS : ∫⁻ ω, g (p ω) ∂P = ∫⁻ ω, ENNReal.ofReal ((G (p ω)).toReal) ∂P :=
    lintegral_congr_ae <| by
      filter_upwards [hp.ae_mem_Ioc] with ω hω
      dsimp only [G]
      rw [clampIccUnit_of_mem_Icc ⟨hω.1.le, hω.2⟩, ENNReal.ofReal_toReal (hg_ne_top (p ω) hω)]
  have hRHS : ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((G u).toReal) :=
    setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      dsimp only [G]
      rw [clampIccUnit_of_mem_Icc ⟨hu.1.le, hu.2.le⟩,
        ENNReal.ofReal_toReal (hg_ne_top u ⟨hu.1, hu.2.le⟩)]
  rw [hLHS, hRHS,
    lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (hG_meas.ennreal_toReal.comp_aemeasurable hp.aemeasurable),
    lintegral_eq_lintegral_meas_lt (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hG_meas.ennreal_toReal.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  let S : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 | ENNReal.ofReal t < g x}
  have hP_eq : P {ω | t < (G (p ω)).toReal} = P {ω | p ω ∈ S} := measure_congr <| by
    filter_upwards [hp.ae_mem_Ioc] with ω hω
    exact ⟨fun hlt ↦ ⟨hω, (lt_toReal_clamp_iff ht hω (hg_ne_top _ hω)).mp hlt⟩,
      fun ⟨_, hlt⟩ ↦ (lt_toReal_clamp_iff ht hω (hg_ne_top _ hω)).mpr hlt⟩
  have hvol_eq : (volume.restrict (Set.Ioo (0 : ℝ) 1)) {u | t < (G u).toReal} =
      volume {u ∈ Set.Ioo (0 : ℝ) 1 | ENNReal.ofReal t < g u} := by
    rw [Measure.restrict_apply' measurableSet_Ioo]; congr 1; ext u
    exact ⟨fun ⟨hl, hu⟩ ↦ ⟨hu, (lt_toReal_clamp_iff ht ⟨hu.1, hu.2.le⟩
        (hg_ne_top u ⟨hu.1, hu.2.le⟩)).mp hl⟩,
      fun ⟨hu, hl⟩ ↦ ⟨(lt_toReal_clamp_iff ht ⟨hu.1, hu.2.le⟩
        (hg_ne_top u ⟨hu.1, hu.2.le⟩)).mpr hl, hu⟩⟩
  rw [hP_eq, hvol_eq]
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · simp [hS_emp]
  · have hS_bdd : BddAbove S := ⟨1, fun _ hx ↦ hx.1.2⟩
    let s : ℝ := sSup S; have ⟨x₀, hx₀⟩ := hS_ne
    have hs_le_one : s ≤ 1 := csSup_le hS_ne fun _ hx ↦ hx.1.2
    calc P {ω | p ω ∈ S}
        ≤ P {ω | p ω ≤ s} := measure_mono fun _ hω ↦ le_csSup hS_bdd hω
      _ ≤ ENNReal.ofReal s := hp.measure_le (hx₀.1.1.trans_le (le_csSup hS_bdd hx₀)).le
      _ = volume (Set.Ioo (0 : ℝ) s) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume {u ∈ Set.Ioo (0 : ℝ) 1 | ENNReal.ofReal t < g u} := by
        refine measure_mono fun u hu ↦ ⟨⟨hu.1, hu.2.trans_le hs_le_one⟩, ?_⟩
        obtain ⟨x, hxS, hux⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hu.2
        exact hxS.2.trans_le (hg ⟨hu.1.le, hu.2.le.trans hs_le_one⟩ ⟨hxS.1.1.le, hxS.1.2⟩ hux.le)

/-- **Fundamental p-to-e calibration theorem (`ℝ≥0∞` form)**: if `p` is a p-variable under a
measure `P` and `g` is a p-to-e calibrator, then `∫⁻ ω, g (p ω) ∂P ≤ 1`. -/
theorem IsPVariable.lintegral_comp_le_one {p : Ω → ℝ}
    (hp : IsPVariable p P) {g : ℝ → ℝ≥0∞} (hg : IsPToECalibrator g) :
    ∫⁻ ω, g (p ω) ∂P ≤ 1 :=
  (hp.lintegral_comp_le_setLIntegral_Ioo hg.antitoneOn).trans hg.setLIntegral_Ioo_le_one

/-- **Fundamental p-to-e calibration theorem (real `IsEVariable` form)**: if `p` is a p-variable
under a measure `P` and `g` is a p-to-e calibrator, then `fun ω ↦ (g (p ω)).toReal` is an
e-variable under `P` unconditionally (since `g (p ω) < ⊤` holds `P`-almost everywhere). -/
theorem IsPVariable.isEVariable_toReal_comp {p : Ω → ℝ}
    (hp : IsPVariable p P) {g : ℝ → ℝ≥0∞} (hg : IsPToECalibrator g) :
    IsEVariable (fun ω ↦ (g (p ω)).toReal) P := by
  rw [isEVariable_iff]
  have hmeas : AEMeasurable (fun ω ↦ g (p ω)) P :=
    hp.aemeasurable_comp_of_antitoneOn hg.antitoneOn
  have hfin_ae : ∀ᵐ ω ∂P, g (p ω) < ⊤ := by
    filter_upwards [hp.ae_mem_Ioc] with ω hω using hg.lt_top hω
  have hlint : ∫⁻ ω, g (p ω) ∂P ≤ 1 := hp.lintegral_comp_le_one hg
  refine ⟨⟨hmeas.ennreal_toReal.aestronglyMeasurable, ?_⟩,
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans_lt
      (hlint.trans_lt ENNReal.one_lt_top)
  · rw [integral_toReal hmeas hfin_ae]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hlint).trans_eq ENNReal.toReal_one

/-- **Reciprocal contour calibration (`ℝ≥0∞` form)**: if `p` is a p-variable under a measure `P`
and `γ` is a reciprocal contour calibrator, then `∫⁻ ω, (γ (p ω))⁻¹ ∂P ≤ 1`. -/
theorem IsPVariable.lintegral_inv_comp_le_one {p : Ω → ℝ}
    (hp : IsPVariable p P) {γ : ℝ → ℝ≥0∞} (hγ : IsReciprocalCalibrator γ) :
    ∫⁻ ω, (γ (p ω))⁻¹ ∂P ≤ 1 := hp.lintegral_comp_le_one hγ.isPToECalibrator_inv

/-- **Reciprocal contour calibration (real `IsEVariable` form)**: if `p` is a p-variable under a
measure `P` and `γ` is a reciprocal contour calibrator, then `fun ω ↦ ((γ (p ω))⁻¹).toReal` is an
e-variable under `P`. -/
theorem IsPVariable.isEVariable_toReal_inv_comp {p : Ω → ℝ}
    (hp : IsPVariable p P) {γ : ℝ → ℝ≥0∞} (hγ : IsReciprocalCalibrator γ) :
    IsEVariable (fun ω ↦ ((γ (p ω))⁻¹).toReal) P :=
  hp.isEVariable_toReal_comp hγ.isPToECalibrator_inv

end CalibrationTheorem

/-! ### Non-vacuity and sharpness checks -/

section Witnesses

private noncomputable abbrev pvarCoin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

-- Nontrivial positive and negative witnesses for `IsPVariable` and calibration on `Bool`.
example :
    Nontrivial Bool ∧ ∃ (P : Measure Bool) (p₁ p₂ : Bool → ℝ) (g : ℝ → ℝ≥0∞),
      IsProbabilityMeasure P ∧ p₁ true ≠ p₁ false ∧ IsPVariable p₁ P ∧
      P.real {b | p₁ b ≤ 2⁻¹} = 2⁻¹ ∧ IsAdmissiblePToECalibrator g ∧
      IsEVariable (fun b ↦ (g (p₁ b)).toReal) P ∧
      (g (p₁ true)).toReal ≠ (g (p₁ false)).toReal ∧
      Measurable p₂ ∧ (∀ b, p₂ b ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ IsPVariable p₂ P := by
  let f : Bool → ℝ := fun b ↦ if b then 0 else 1
  let p₁ : Bool → ℝ := fun b ↦ pvarCoin.real {b' | f b' ≤ f b}
  let p₂ : Bool → ℝ := fun b ↦ if b then 4⁻¹ else 1
  let g : ℝ → ℝ≥0∞ := fun u ↦ if u ≤ 0 then ⊤ else if u ≤ 2⁻¹ then 2 else 0
  have hp₁ : IsPVariable p₁ pvarCoin := isPVariable_measureReal_le Measurable.of_discrete
  have hp₁_true : p₁ true = 2⁻¹ := by
    have hs : {b' : Bool | f b' ≤ f true} = {true} := by ext b'; cases b' <;> simp [f]
    simp [p₁, hs, pvarCoin]
  have hp₁_false : p₁ false = 1 := by
    have hs : {b' : Bool | f b' ≤ f false} = univ := by ext b'; cases b' <;> simp [f]
    simp [p₁, hs]
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := fun x _ y _ hxy ↦ by
    dsimp only [g]
    split_ifs <;> first | exact le_top | exact le_rfl | exact bot_le | linarith
  have hg_0 : g 0 = ⊤ := by simp [g]
  have hg_lcont : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt g (Set.Iic u) u := fun u hu ↦ by
    rcases le_or_gt u 2⁻¹ with hu2 | hu2
    · have heq : g =ᶠ[𝓝[Set.Iic u] u] fun _ ↦ (2 : ℝ≥0∞) := by
        filter_upwards [Ioc_mem_nhdsLE hu.1] with x hx
        simp [g, not_le.mpr hx.1, hx.2.trans hu2]
      exact continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [g, not_le.mpr hu.1, hu2])
    · have heq : g =ᶠ[𝓝[Set.Iic u] u] fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [Ioc_mem_nhdsLE hu2] with x hx
        have hx0 : 0 < x := lt_trans (by norm_num) hx.1
        simp [g, not_le.mpr hx0, not_le.mpr hx.1]
      exact continuousWithinAt_const.congr_of_eventuallyEq heq
        (by simp [g, not_le.mpr hu.1, not_le.mpr hu2])
  have hg_int : ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u = 1 := by
    have hcongr : EqOn g ((Set.Ioc (0 : ℝ) 2⁻¹).indicator (fun _ ↦ (2 : ℝ≥0∞)))
        (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
      by_cases hu2 : u ≤ 2⁻¹
      · rw [indicator_of_mem (⟨hu.1, hu2⟩ : u ∈ Set.Ioc 0 2⁻¹)]
        simp [g, not_le.mpr hu.1, hu2]
      · rw [indicator_of_notMem (fun (h : u ∈ Set.Ioc (0 : ℝ) 2⁻¹) ↦ hu2 h.2)]
        simp [g, not_le.mpr hu.1, hu2]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_indicator measurableSet_Ioc,
      setLIntegral_const,
      show Set.Ioc (0 : ℝ) 2⁻¹ ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 2⁻¹ by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, by linarith [h.2]⟩⟩,
      Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  have hg_adm : IsAdmissiblePToECalibrator g := ⟨hg_anti, hg_0, hg_lcont, hg_int⟩
  refine ⟨inferInstance, pvarCoin, p₁, p₂, g, inferInstance,
    by rw [hp₁_true, hp₁_false]; norm_num, hp₁, ?_, hg_adm,
    hp₁.isEVariable_toReal_comp hg_adm.isPToECalibrator, ?_,
    Measurable.of_discrete, fun b ↦ by cases b <;> norm_num [p₂], fun hp₂ ↦ ?_⟩
  · have hs : {b : Bool | p₁ b ≤ 2⁻¹} = {true} := by
      ext b; cases b <;> norm_num [hp₁_true, hp₁_false]
    simp [hs, pvarCoin]
  · rw [hp₁_true, hp₁_false]
    have hgt : g 2⁻¹ = 2 := by norm_num [g]
    have hgf : g 1 = 0 := by norm_num [g]
    rw [hgt, hgf]; norm_num
  · have hle := hp₂.measureReal_le (α := 4⁻¹) ⟨by norm_num, by norm_num⟩
    have hs : {b : Bool | p₂ b ≤ 4⁻¹} = {true} := by ext b; cases b <;> norm_num [p₂]
    rw [hs] at hle; simp [pvarCoin] at hle; norm_num at hle

-- Infinite-measure degeneracy is excluded: `p ≡ 0` is not a p-variable under `⊤ • δ_true`.
example : ¬ IsPVariable (fun _ : Bool ↦ (0 : ℝ)) ((⊤ : ℝ≥0∞) • Measure.dirac true) := fun h ↦ by
  have hle := h.measure_le_of_mem_Icc ⟨le_rfl, zero_le_one⟩
  simp at hle

-- Unit integral and antitonicity alone do not imply admissibility without `g 0 = ⊤` and
-- left-continuity: `2 • 1_{[0, 1/2)}` integrates to `1` but is not admissible.
example :
    let g₀ : ℝ → ℝ≥0∞ := (Set.Iio (2⁻¹ : ℝ)).indicator (fun _ ↦ 2)
    IsPToECalibrator g₀ ∧ ∫⁻ u in Set.Ioo (0 : ℝ) 1, g₀ u = 1 ∧
      ¬ IsAdmissiblePToECalibrator g₀ := by
  intro g₀
  have hg₀_anti : AntitoneOn g₀ (Set.Icc 0 1) := fun x _ y _ hxy ↦ by
    dsimp only [g₀]
    by_cases hy : y < 2⁻¹
    · rw [indicator_of_mem hy, indicator_of_mem (hxy.trans_lt hy)]
    · rw [indicator_of_notMem hy]; exact bot_le
  have hg₀_int : ∫⁻ u in Set.Ioo (0 : ℝ) 1, g₀ u = 1 := by
    dsimp only [g₀]
    rw [setLIntegral_indicator measurableSet_Iio, setLIntegral_const,
      show Set.Iio (2⁻¹ : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 2⁻¹ by
        ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith⟩⟩,
      Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  refine ⟨⟨hg₀_anti, hg₀_int.le⟩, hg₀_int, fun hadm ↦ ?_⟩
  have h0 : g₀ 0 = ⊤ := hadm.apply_zero
  simp [g₀] at h0

end Witnesses

end PaperLib.ProbabilityTheory
