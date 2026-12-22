module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Optimization.ChanceConstrained.WassersteinWorstCase
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Optimization.Conic.SimplexLinearProgramming
import Mathlib.Topology.Sion
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Worst-Case CVaR Duality Foundations under 1-Wasserstein Ambiguity Balls

Reusable foundations for distributionally robust Conditional Value-at-Risk ($\mathrm{CVaR}$)
constraints under 1-Wasserstein ambiguity balls:

1. **Shifted Rockafellar–Uryasev CVaR and Nemirovski–Shapiro approximation**:
   `ChanceConstrained.cvarShiftObj`, bridge to `ProbabilityTheory.rockafellarUryasevObj` and
   `ProbabilityTheory.rvExpectedShortfall`, `ChanceConstrained.IsMeasureCVaRFeasible`,
   `ChanceConstrained.IsDRCVaRFeasible`, and Nemirovski–Shapiro conservative approximation
   to `ChanceConstrained.IsMeasureJCCFeasible` and `ChanceConstrained.IsDRJCCFeasible`.
2. **Empirical Wasserstein ball finite-moment bridge and `PiLp` dual-norm attainment**:
   `ChanceConstrained.hasFiniteMoment_of_mem_empiricalWassersteinBall`,
   `ChanceConstrained.mem_empiricalWassersteinBall_iff_hasFiniteMoment`,
   `ChanceConstrained.integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall`,
   `ChanceConstrained.exists_piLp_norm_le_one_dotProduct_eq`, and
   `ChanceConstrained.isGreatest_dotProduct_closedBall_piLp`.
3. **Unbounded-support 1-Wasserstein worst-case CVaR duality**:
   `ChanceConstrained.isDRCVaRFeasible_univ_iff_exists_slack`.

## Main declarations

- `ChanceConstrained.cvarShiftObj`, `ChanceConstrained.cvarShiftObj_eq_rockafellarUryasevObj`,
  `ChanceConstrained.isLeast_range_cvarShiftObj`, `ChanceConstrained.IsMeasureCVaRFeasible`,
  `ChanceConstrained.IsDRCVaRFeasible`,
  `ChanceConstrained.measureJCC_real_of_isMeasureCVaRFeasible`,
  `ChanceConstrained.isMeasureJCCFeasible_fin_one_of_isMeasureCVaRFeasible`,
  `ChanceConstrained.drjcc_real_of_isDRCVaRFeasible`,
  `ChanceConstrained.isDRJCCFeasible_fin_one_of_isDRCVaRFeasible`.
- `ChanceConstrained.hasFiniteMoment_of_mem_empiricalWassersteinBall`,
  `ChanceConstrained.mem_empiricalWassersteinBall_iff_hasFiniteMoment`,
  `ChanceConstrained.integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall`,
  `ChanceConstrained.exists_piLp_norm_le_one_dotProduct_eq`,
  `ChanceConstrained.isGreatest_dotProduct_closedBall_piLp`.
- `ChanceConstrained.isDRCVaRFeasible_univ_iff_exists_slack`.

## References

* Kehan Long, Yinzhuang Yi, Jorge Cortes, Nikolay Atanasov, *Safe and Stable Control Synthesis
  for Uncertain System Models via Distributionally Robust Optimization*, arXiv:2210.01341 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ChanceConstrained

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Shifted Rockafellar–Uryasev CVaR and Nemirovski–Shapiro approximation -/

section ShiftedCVaR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Shifted Rockafellar–Uryasev CVaR objective `ε⁻¹ * ∫ ω, max (Q ω + t) 0 ∂P - t`, matching
the sign convention `t = -β` in Mohajerin Esfahani–Kuhn (2018) and `rockafellarUryasevObj`. -/
noncomputable def cvarShiftObj (P : Measure Ω) (Q : Ω → ℝ) (ε t : ℝ) : ℝ :=
  ε⁻¹ * (∫ ω, max (Q ω + t) 0 ∂P) - t

/-- Definitional unfolding of `ChanceConstrained.cvarShiftObj`. -/
theorem cvarShiftObj_def (P : Measure Ω) (Q : Ω → ℝ) (ε t : ℝ) :
    cvarShiftObj P Q ε t = ε⁻¹ * (∫ ω, max (Q ω + t) 0 ∂P) - t :=
  rfl

/-- Pointwise evaluation of `ChanceConstrained.cvarShiftObj`. -/
@[simp, grind =]
theorem cvarShiftObj_apply (P : Measure Ω) (Q : Ω → ℝ) (ε t : ℝ) :
    cvarShiftObj P Q ε t = ε⁻¹ * (∫ ω, max (Q ω + t) 0 ∂P) - t :=
  rfl

/-- Bridge connecting `ChanceConstrained.cvarShiftObj` to
`ProbabilityTheory.rockafellarUryasevObj`: for `AEMeasurable Q P`,
`cvarShiftObj P Q ε t = rockafellarUryasevObj (P.map Q) (1 - ε) (-t)`. -/
theorem cvarShiftObj_eq_rockafellarUryasevObj {P : Measure Ω} {Q : Ω → ℝ}
    (hQ : AEMeasurable Q P) (ε t : ℝ) :
    cvarShiftObj P Q ε t = ProbabilityTheory.rockafellarUryasevObj (P.map Q) (1 - ε) (-t) := by
  have hcont : Continuous fun x : ℝ ↦ max (x + t) 0 := by fun_prop
  rw [cvarShiftObj_apply, ProbabilityTheory.rockafellarUryasevObj_apply]
  have hint : ∫ y : ℝ, max (y + t) 0 ∂(P.map Q) = ∫ ω, max (Q ω + t) 0 ∂P :=
    integral_map hQ hcont.aestronglyMeasurable
  simp only [sub_neg_eq_add]
  rw [hint, sub_sub_cancel]
  ring

private lemma isProbabilityMeasure_map_of_aemeasurable {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQ : AEMeasurable Q P) : IsProbabilityMeasure (P.map Q) :=
  (Measure.isProbabilityMeasure_map_iff hQ).mpr ‹_›

private lemma integrable_id_map_of_integrable {P : Measure Ω} {Q : Ω → ℝ}
    (hQ : Integrable Q P) : Integrable id (P.map Q) :=
  (integrable_map_measure aestronglyMeasurable_id hQ.aemeasurable).mpr hQ

/-- **Rockafellar–Uryasev minimization theorem in shifted form**: under `[IsProbabilityMeasure P]`,
`Integrable Q P`, and `ε ∈ Set.Ioo (0 : ℝ) 1`, `ProbabilityTheory.rvExpectedShortfall P (1 - ε) Q`
is the least element of `Set.range (cvarShiftObj P Q ε)`, attained at
`t = -ProbabilityTheory.rvValueAtRisk P (1 - ε) Q`. -/
theorem isLeast_range_cvarShiftObj {P : Measure Ω} [IsProbabilityMeasure P] {Q : Ω → ℝ}
    (hQ : Integrable Q P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast (Set.range (cvarShiftObj P Q ε))
      (ProbabilityTheory.rvExpectedShortfall P (1 - ε) Q) := by
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  let _ := isProbabilityMeasure_map_of_aemeasurable hQ.aemeasurable
  have hid : Integrable id (P.map Q) := integrable_id_map_of_integrable hQ
  have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid h1ε
  have hrange : Set.range (cvarShiftObj P Q ε) =
      Set.range (ProbabilityTheory.rockafellarUryasevObj (P.map Q) (1 - ε)) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, (cvarShiftObj_eq_rockafellarUryasevObj hQ.aemeasurable ε t).symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨-u, ?_⟩
      rw [cvarShiftObj_eq_rockafellarUryasevObj hQ.aemeasurable ε (-u), neg_neg]
  rw [hrange]
  simpa [ProbabilityTheory.rvExpectedShortfall_apply] using hleast

/-- `cvarShiftObj P Q ε` attains `rvExpectedShortfall P (1 - ε) Q` at
`t = -rvValueAtRisk P (1 - ε) Q`. -/
theorem cvarShiftObj_neg_rvValueAtRisk {P : Measure Ω} [IsProbabilityMeasure P] {Q : Ω → ℝ}
    (hQ : Integrable Q P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    cvarShiftObj P Q ε (-ProbabilityTheory.rvValueAtRisk P (1 - ε) Q) =
      ProbabilityTheory.rvExpectedShortfall P (1 - ε) Q := by
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  let _ := isProbabilityMeasure_map_of_aemeasurable hQ.aemeasurable
  have hid : Integrable id (P.map Q) := integrable_id_map_of_integrable hQ
  rw [cvarShiftObj_eq_rockafellarUryasevObj hQ.aemeasurable, neg_neg,
    ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hid h1ε,
    ProbabilityTheory.rvExpectedShortfall_apply]

/-- Lower bound `rvExpectedShortfall P (1 - ε) Q ≤ cvarShiftObj P Q ε t` for every `t : ℝ`. -/
theorem rvExpectedShortfall_le_cvarShiftObj {P : Measure Ω} [IsProbabilityMeasure P] {Q : Ω → ℝ}
    (hQ : Integrable Q P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    ProbabilityTheory.rvExpectedShortfall P (1 - ε) Q ≤ cvarShiftObj P Q ε t :=
  (isLeast_range_cvarShiftObj hQ hε).2 ⟨t, rfl⟩

/-- Measure-theoretic CVaR feasibility: `Q` is `P`-integrable and `cvarShiftObj P Q ε t ≤ 0` for
some threshold `t : ℝ`. -/
def IsMeasureCVaRFeasible (P : Measure Ω) (Q : Ω → ℝ) (ε : ℝ) : Prop :=
  Integrable Q P ∧ ∃ t : ℝ, cvarShiftObj P Q ε t ≤ 0

/-- Definitional unfolding of `ChanceConstrained.IsMeasureCVaRFeasible`. -/
theorem isMeasureCVaRFeasible_def (P : Measure Ω) (Q : Ω → ℝ) (ε : ℝ) :
    IsMeasureCVaRFeasible P Q ε ↔ Integrable Q P ∧ ∃ t : ℝ, cvarShiftObj P Q ε t ≤ 0 :=
  Iff.rfl

/-- Characterization of `ChanceConstrained.IsMeasureCVaRFeasible`. -/
@[simp, grind =]
theorem isMeasureCVaRFeasible_iff {P : Measure Ω} {Q : Ω → ℝ} {ε : ℝ} :
    IsMeasureCVaRFeasible P Q ε ↔ Integrable Q P ∧ ∃ t : ℝ, cvarShiftObj P Q ε t ≤ 0 :=
  Iff.rfl

/-- Distributionally robust CVaR feasibility over an ambiguity set `D` of measures:
`IsMeasureCVaRFeasible P Q ε` for every `P ∈ D`. -/
def IsDRCVaRFeasible (D : Set (Measure Ω)) (Q : Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ P ∈ D, IsMeasureCVaRFeasible P Q ε

/-- Definitional unfolding of `ChanceConstrained.IsDRCVaRFeasible`. -/
theorem isDRCVaRFeasible_def (D : Set (Measure Ω)) (Q : Ω → ℝ) (ε : ℝ) :
    IsDRCVaRFeasible D Q ε ↔ ∀ P ∈ D, IsMeasureCVaRFeasible P Q ε :=
  Iff.rfl

/-- Characterization of `ChanceConstrained.IsDRCVaRFeasible`. -/
@[simp, grind =]
theorem isDRCVaRFeasible_iff {D : Set (Measure Ω)} {Q : Ω → ℝ} {ε : ℝ} :
    IsDRCVaRFeasible D Q ε ↔ ∀ P ∈ D, IsMeasureCVaRFeasible P Q ε :=
  Iff.rfl

/-- Equivalence between `IsMeasureCVaRFeasible` and `Integrable Q P ∧ rvExpectedShortfall ≤ 0`. -/
theorem isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsMeasureCVaRFeasible P Q ε ↔
      Integrable Q P ∧ ProbabilityTheory.rvExpectedShortfall P (1 - ε) Q ≤ 0 := by
  refine and_congr_right fun hQ ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    exact (rvExpectedShortfall_le_cvarShiftObj hQ hε t).trans ht
  · intro hES
    exact ⟨-ProbabilityTheory.rvValueAtRisk P (1 - ε) Q,
      (cvarShiftObj_neg_rvValueAtRisk hQ hε).trans_le hES⟩

/-- Equivalence between `IsMeasureCVaRFeasible` and `Integrable Q P ∧ sInf (Set.range ...) ≤ 0`. -/
theorem isMeasureCVaRFeasible_iff_sInf_le_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsMeasureCVaRFeasible P Q ε ↔
      Integrable Q P ∧ sInf (Set.range (cvarShiftObj P Q ε)) ≤ 0 := by
  rw [isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hε]
  exact and_congr_right fun hQ ↦ by rw [(isLeast_range_cvarShiftObj hQ hε).csInf_eq]

/-- `EReal` infimum characterization of `IsMeasureCVaRFeasible`:
`IsMeasureCVaRFeasible P Q ε ↔ Integrable Q P ∧ (⨅ t : ℝ, (cvarShiftObj P Q ε t : EReal)) ≤ 0`. -/
theorem isMeasureCVaRFeasible_iff_iInf_ereal_le_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsMeasureCVaRFeasible P Q ε ↔
      Integrable Q P ∧ (⨅ t : ℝ, (cvarShiftObj P Q ε t : EReal)) ≤ 0 := by
  rw [isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hε]
  refine and_congr_right fun hQ ↦ ?_
  have hleast := isLeast_range_cvarShiftObj hQ hε
  have hiInf : (⨅ t : ℝ, (cvarShiftObj P Q ε t : EReal)) =
      (ProbabilityTheory.rvExpectedShortfall P (1 - ε) Q : EReal) := by
    refine le_antisymm ?_ (le_iInf fun t ↦ EReal.coe_le_coe_iff.mpr (hleast.2 ⟨t, rfl⟩))
    exact iInf_le_of_le (-ProbabilityTheory.rvValueAtRisk P (1 - ε) Q)
      (le_of_eq (congrArg Real.toEReal (cvarShiftObj_neg_rvValueAtRisk hQ hε)))
  rw [hiInf, ← EReal.coe_zero, EReal.coe_le_coe_iff]

/-- Distributionally robust CVaR feasibility in `EReal` minimax form:
`IsDRCVaRFeasible D Q ε ↔ (∀ P ∈ D, Integrable Q P) ∧
  (⨆ P ∈ D, ⨅ t : ℝ, (cvarShiftObj P Q ε t : EReal)) ≤ 0`. -/
theorem isDRCVaRFeasible_iff_iSup_iInf_ereal_le_zero {D : Set (Measure Ω)}
    (hprob : ∀ P ∈ D, IsProbabilityMeasure P) {Q : Ω → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsDRCVaRFeasible D Q ε ↔
      (∀ P ∈ D, Integrable Q P) ∧
        (⨆ P ∈ D, ⨅ t : ℝ, (cvarShiftObj P Q ε t : EReal)) ≤ 0 := by
  rw [isDRCVaRFeasible_iff]
  constructor
  · intro h
    refine ⟨fun P hP ↦ (h P hP).1, iSup₂_le fun P hP ↦ ?_⟩
    have := hprob P hP
    exact ((isMeasureCVaRFeasible_iff_iInf_ereal_le_zero hε).mp (h P hP)).2
  · rintro ⟨hInt, hSup⟩ P hP
    have := hprob P hP
    exact (isMeasureCVaRFeasible_iff_iInf_ereal_le_zero hε).mpr
      ⟨hInt P hP, (le_biSup (fun P ↦ ⨅ t : ℝ, (cvarShiftObj P Q ε t : EReal)) hP).trans hSup⟩

/-- Distributionally robust CVaR feasibility in `EReal` supremum Expected Shortfall form. -/
theorem isDRCVaRFeasible_iff_iSup_rvExpectedShortfall_le_zero {D : Set (Measure Ω)}
    (hprob : ∀ P ∈ D, IsProbabilityMeasure P) {Q : Ω → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsDRCVaRFeasible D Q ε ↔
      (∀ P ∈ D, Integrable Q P) ∧
        (⨆ P ∈ D, (ProbabilityTheory.rvExpectedShortfall P (1 - ε) Q : EReal)) ≤ 0 := by
  rw [isDRCVaRFeasible_iff]
  constructor
  · intro h
    refine ⟨fun P hP ↦ (h P hP).1, iSup₂_le fun P hP ↦ ?_⟩
    have := hprob P hP
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact ((isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hε).mp (h P hP)).2
  · rintro ⟨hInt, hSup⟩ P hP
    have := hprob P hP
    refine (isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hε).mpr ⟨hInt P hP, ?_⟩
    have hle := (le_biSup
      (fun P ↦ (ProbabilityTheory.rvExpectedShortfall P (1 - ε) Q : EReal)) hP).trans hSup
    rwa [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle

/-- **Nemirovski–Shapiro conservative approximation (measure form)**: under
`[IsProbabilityMeasure P]` and `ε ∈ Set.Ioo (0 : ℝ) 1`, `IsMeasureCVaRFeasible P Q ε` implies
`1 - ε ≤ P.real {ω | Q ω ≤ 0}`. -/
theorem measureJCC_real_of_isMeasureCVaRFeasible {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h : IsMeasureCVaRFeasible P Q ε) : 1 - ε ≤ P.real {ω | Q ω ≤ 0} := by
  obtain ⟨hQ, hES⟩ := (isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hε).mp h
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  let _ := isProbabilityMeasure_map_of_aemeasurable hQ.aemeasurable
  have hVaR : ProbabilityTheory.rvValueAtRisk P (1 - ε) Q ≤ 0 := by
    rw [ProbabilityTheory.rvValueAtRisk_apply]
    rw [ProbabilityTheory.rvExpectedShortfall_apply] at hES
    exact (ProbabilityTheory.valueAtRisk_le_expectedShortfall
      (integrable_id_map_of_integrable hQ) h1ε).trans hES
  have hmem : (0 : ℝ) ∈ varLevelSet P Q ε := by
    rw [varLevelSet_eq_Ici_rvValueAtRisk hQ.aemeasurable hε]
    exact hVaR
  exact mem_varLevelSet_iff.mp hmem

/-- `Fin 1` bridge from `IsMeasureCVaRFeasible` to `ChanceConstrained.IsMeasureJCCFeasible`. -/
theorem isMeasureJCCFeasible_fin_one_of_isMeasureCVaRFeasible {X : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] (g : Fin 1 → X → Ω → ℝ) (x : X) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (h : IsMeasureCVaRFeasible P (fun ω ↦ g 0 x ω) ε) :
    IsMeasureJCCFeasible P g ε x := by
  rw [isMeasureJCCFeasible_fin_one_iff]
  exact measureJCC_real_of_isMeasureCVaRFeasible hε h

/-- **Nemirovski–Shapiro conservative approximation (distributionally robust form)**:
for any ambiguity set `D` of probability measures and `ε ∈ Set.Ioo (0 : ℝ) 1`,
`IsDRCVaRFeasible D Q ε` implies `1 - ε ≤ P.real {ω | Q ω ≤ 0}` for all `P ∈ D`. -/
theorem drjcc_real_of_isDRCVaRFeasible {D : Set (Measure Ω)}
    (hprob : ∀ P ∈ D, IsProbabilityMeasure P) {Q : Ω → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (h : IsDRCVaRFeasible D Q ε) :
    ∀ P ∈ D, 1 - ε ≤ P.real {ω | Q ω ≤ 0} := fun P hP ↦ by
  have := hprob P hP
  exact measureJCC_real_of_isMeasureCVaRFeasible hε (h P hP)

/-- `Fin 1` bridge from `IsDRCVaRFeasible` to `ChanceConstrained.IsDRJCCFeasible`. -/
theorem isDRJCCFeasible_fin_one_of_isDRCVaRFeasible {X : Type*} {D : Set (Measure Ω)}
    (hprob : ∀ P ∈ D, IsProbabilityMeasure P) (g : Fin 1 → X → Ω → ℝ) (x : X) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (h : IsDRCVaRFeasible D (fun ω ↦ g 0 x ω) ε) :
    IsDRJCCFeasible D g ε x := fun P hP ↦ by
  have := hprob P hP
  exact isMeasureJCCFeasible_fin_one_of_isMeasureCVaRFeasible g x hε (h P hP)

end ShiftedCVaR

/-! ### 2. Empirical Wasserstein ball finite-moment bridge and `PiLp` conjugate attainment -/

section EmpiricalMoment

/-- Every measure in `empiricalWassersteinBall p S ξ r` (`0 < N`) has finite `p`-moment
on any second-countable pseudometric space with open sets measurable. -/
theorem hasFiniteMoment_of_mem_empiricalWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {N : ℕ}
    (hN : 0 < N) {p : ℝ≥0∞} {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ}
    {P : Measure Ξ} (hP : P ∈ empiricalWassersteinBall p S ξ r) :
    TauCeti.HasFiniteMoment p P := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : IsProbabilityMeasure P := hP.1
  have hne : Nonempty Ξ := ⟨ξ ⟨0, hN⟩⟩
  have hemp_mom : TauCeti.HasFiniteMoment p
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) := by
    rw [empiricalFiniteMeasure_eq_finiteProbMeasure hN]
    exact MeasureTheory.hasFiniteMoment_finiteProbMeasure p ξ (fun _ ↦ (N : ℝ)⁻¹)
  rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    hemp_mom, TauCeti.wassersteinEDist_comm measurable_edist]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP.2.2

/-- Membership characterization for `empiricalWassersteinBall p S ξ r` (`0 < N`) making the
finite `p`-moment property explicit. -/
theorem mem_empiricalWassersteinBall_iff_hasFiniteMoment {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {N : ℕ}
    (hN : 0 < N) {p : ℝ≥0∞} {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ} {P : Measure Ξ} :
    P ∈ empiricalWassersteinBall p S ξ r ↔
      IsProbabilityMeasure P ∧ P Sᶜ = 0 ∧ TauCeti.HasFiniteMoment p P ∧
        TauCeti.wassersteinEDist p P
          (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ≤ ENNReal.ofReal r := by
  refine ⟨fun hP ↦ ⟨hP.1, hP.2.1, hasFiniteMoment_of_mem_empiricalWassersteinBall hN hP, hP.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- Every Lipschitz real function on `Ξ` is automatically integrable under every measure in
`empiricalWassersteinBall 1 S ξ r` when `0 < N`. -/
theorem integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall {Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] {N : ℕ} (hN : 0 < N) {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ}
    {P : Measure Ξ} (hP : P ∈ empiricalWassersteinBall 1 S ξ r) {K : ℝ≥0} {f : Ξ → ℝ}
    (hf : LipschitzWith K f) : Integrable f P :=
  let _ := hP.1
  (hasFiniteMoment_of_mem_empiricalWassersteinBall hN hP).integrable_of_lipschitzWith hf

/-- Empirical finite measures integrate every continuous real function. -/
lemma integrable_of_continuous_empirical {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] {N : ℕ} (hN : 0 < N) (ξ : Fin N → Ξ)
    {f : Ξ → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure (by simp [hN.ne'])

/-- Kantorovich–Rubinstein bound for any `K`-Lipschitz function between a measure in
`empiricalWassersteinBall 1 S ξ r` and the empirical measure. -/
lemma integral_sub_empirical_le_mul_of_lipschitzWith {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {N : ℕ}
    (hN : 0 < N) {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ} (hr : 0 ≤ r) {P : Measure Ξ}
    (hP : P ∈ empiricalWassersteinBall 1 S ξ r) {f : Ξ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    ∫ ζ, f ζ ∂P - ∫ ζ, f ζ ∂(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ≤
      (K : ℝ) * r := by
  have : IsProbabilityMeasure P := hP.1
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hfP : Integrable f P := integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hf
  let emp : Measure Ξ := (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ)
  have hfEmp : Integrable f emp := integrable_of_continuous_empirical hN ξ hf.continuous
  rcases eq_or_ne K 0 with rfl | hK0
  · have hconst : ∀ ζ₁ ζ₂, f ζ₁ = f ζ₂ := fun ζ₁ ζ₂ ↦ by
      have := hf.dist_le_mul ζ₁ ζ₂
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at this
      exact this
    let ζ0 := ξ ⟨0, hN⟩
    have hf_eq : f = fun _ ↦ f ζ0 := funext fun ζ ↦ hconst ζ ζ0
    have hintP : ∫ ζ, f ζ ∂P = f ζ0 := by rw [hf_eq, integral_const, probReal_univ, one_smul]
    have hintEmp : ∫ ζ, f ζ ∂emp = f ζ0 := by
      have : IsProbabilityMeasure emp :=
        TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure ξ
      rw [hf_eq, integral_const, probReal_univ, one_smul]
    rw [hintP, hintEmp, sub_self, NNReal.coe_zero, zero_mul]
  · have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    let f1 : Ξ → ℝ := fun ζ ↦ (K : ℝ)⁻¹ * f ζ
    have hf1_lip : LipschitzWith 1 f1 := by
      refine LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq,
        show f1 ζ₁ - f1 ζ₂ = (K : ℝ)⁻¹ * (f ζ₁ - f ζ₂) by dsimp only [f1]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
      have hdist := hf.dist_le_mul ζ₁ ζ₂
      rw [Real.dist_eq] at hdist
      exact (mul_le_mul_of_nonneg_left hdist (inv_pos.mpr hK_pos).le).trans_eq
        (inv_mul_cancel_left₀ hK_pos.ne' _)
    have hKR := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf1_lip
      (hfP.const_mul _) (hfEmp.const_mul _)).trans hP.2.2
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKR
    rw [ENNReal.toReal_ofReal hr] at hmono
    have hint1 : ∫ ζ, f1 ζ ∂P - ∫ ζ, f1 ζ ∂emp = (K : ℝ)⁻¹ * (∫ ζ, f ζ ∂P - ∫ ζ, f ζ ∂emp) := by
      simp only [f1, integral_const_mul]; ring
    rw [hint1] at hmono
    by_cases hsub : 0 ≤ ∫ ζ, f ζ ∂P - ∫ ζ, f ζ ∂emp
    · rw [ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr hK_pos).le hsub)] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono hK_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul
      linarith
    · exact ((not_le.mp hsub).le).trans (mul_nonneg K.coe_nonneg hr)

end EmpiricalMoment

section PiLpConjugateAttainment

/-- **Exact `PiLp` conjugate norm attainment**: for any `[Fintype ι]`, conjugate exponents
`[p.HolderConjugate q]`, and vector `a : ι → ℝ`, there exists `v : ι → ℝ` with
`‖WithLp.toLp p v‖ ≤ 1` and `v ⬝ᵥ a = ‖WithLp.toLp q a‖`. -/
theorem exists_piLp_norm_le_one_dotProduct_eq {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [p.HolderConjugate q] (a : ι → ℝ) :
    ∃ v : ι → ℝ, ‖WithLp.toLp p v‖ ≤ 1 ∧ v ⬝ᵥ a = ‖WithLp.toLp q a‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    refine ⟨worstCasePerturbationL1 (fun _ : Unit ↦ a) 1 () 0, ?_, ?_⟩
    · have hnorm := norm_toLp_one_worstCasePerturbationL1_sub_le (fun _ : Unit ↦ a)
        zero_le_one () (0 : ι → ℝ)
      simpa using hnorm
    · have heval := biaffineEval_worstCasePerturbationL1 (fun _ : Unit ↦ a) (fun _ : Unit ↦ 0)
        1 () (0 : ι → ℝ)
      simpa [biaffineEval_apply, biaffineDualUpper_apply] using heval
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
    refine ⟨worstCasePerturbationLInf (fun _ : Unit ↦ a) 1 () 0, ?_, ?_⟩
    · have hnorm := norm_toLp_top_worstCasePerturbationLInf_sub_le (fun _ : Unit ↦ a)
        zero_le_one () (0 : ι → ℝ)
      simpa using hnorm
    · have heval := biaffineEval_worstCasePerturbationLInf (fun _ : Unit ↦ a) (fun _ : Unit ↦ 0)
        1 () (0 : ι → ℝ)
      simpa [biaffineEval_apply, biaffineDualUpper_apply] using heval
  by_cases ha : a = 0
  · subst ha
    exact ⟨0, by simp, by simp⟩
  · have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1
    have hpqR : p.toReal.HolderConjugate q.toReal :=
      ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
    have hp_pos : 0 < p.toReal := hpqR.pos
    have hq_pos : 0 < q.toReal := hpqR.symm.pos
    set A : ℝ := ‖WithLp.toLp q a‖
    have hA_pos : 0 < A := by
      rw [norm_pos_iff]
      intro h0
      apply ha
      ext k
      have hk := congrArg (fun x : PiLp q (fun _ : ι ↦ ℝ) ↦ x k) h0
      simpa using hk
    let v : ι → ℝ := fun k ↦ A ^ (1 - q.toReal) * |a k| ^ (q.toReal - 1) * Real.sign (a k)
    refine ⟨v, ?_, ?_⟩
    · rw [PiLp.norm_eq_sum hp_pos]
      have hsum_q : ∑ k : ι, |a k| ^ q.toReal = A ^ q.toReal := by
        rw [show A = (∑ k : ι, |a k| ^ q.toReal) ^ (1 / q.toReal) by
          simpa [A, Real.norm_eq_abs] using PiLp.norm_eq_sum hq_pos (WithLp.toLp q a)]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg (a k)) _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hmul_p : (q.toReal - 1) * p.toReal = q.toReal := hpqR.symm.sub_one_mul_conj
      have hexp : (1 - q.toReal) * p.toReal = -q.toReal := by linarith
      have hterm : ∀ k : ι, ‖WithLp.toLp p v k‖ ^ p.toReal =
          A ^ (-q.toReal) * |a k| ^ q.toReal := fun k ↦ by
        simp only [Real.norm_eq_abs, v]
        by_cases hk : a k = 0
        · have hq1 : q.toReal - 1 ≠ 0 := hpqR.symm.sub_one_ne_zero
          simp [hk, Real.zero_rpow hq1, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne']
        · have hs : |Real.sign (a k)| = 1 := by
            rcases lt_trichotomy (a k) 0 with hlt | heq | hgt
            · simp [Real.sign_of_neg hlt]
            · exact (hk heq).elim
            · simp [Real.sign_of_pos hgt]
          rw [abs_mul, abs_mul, hs, mul_one,
            abs_of_nonneg (Real.rpow_nonneg hA_pos.le _),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul (abs_nonneg _), hexp, hmul_p]
      have hsum_eq : ∑ k : ι, ‖WithLp.toLp p v k‖ ^ p.toReal = 1 := by
        simp_rw [hterm, ← Finset.mul_sum, hsum_q, ← Real.rpow_add hA_pos, neg_add_cancel,
          Real.rpow_zero]
      rw [hsum_eq, Real.one_rpow]
    · have hsum_q : ∑ k : ι, |a k| ^ q.toReal = A ^ q.toReal := by
        rw [show A = (∑ k : ι, |a k| ^ q.toReal) ^ (1 / q.toReal) by
          simpa [A, Real.norm_eq_abs] using PiLp.norm_eq_sum hq_pos (WithLp.toLp q a)]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg (a k)) _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hterm : ∀ k : ι, v k * a k = A ^ (1 - q.toReal) * |a k| ^ q.toReal := fun k ↦ by
        dsimp only [v]
        have hsign : Real.sign (a k) * a k = |a k| := by
          rcases lt_trichotomy (a k) 0 with hlt | heq | hgt
          · simp [Real.sign_of_neg hlt, abs_of_neg hlt]
          · simp [heq]
          · simp [Real.sign_of_pos hgt, abs_of_pos hgt]
        calc A ^ (1 - q.toReal) * |a k| ^ (q.toReal - 1) * Real.sign (a k) * a k
            = A ^ (1 - q.toReal) * (|a k| ^ (q.toReal - 1) * (Real.sign (a k) * a k)) := by ring
          _ = A ^ (1 - q.toReal) * (|a k| ^ (q.toReal - 1) * |a k|) := by rw [hsign]
          _ = A ^ (1 - q.toReal) * |a k| ^ q.toReal := by
            by_cases hk : a k = 0
            · simp [hk, Real.zero_rpow hq_pos.ne']
            · have hk_pos : 0 < |a k| := abs_pos.mpr hk
              congr 1
              conv_rhs => rw [show q.toReal = (q.toReal - 1) + 1 by ring]
              rw [Real.rpow_add hk_pos, Real.rpow_one]
      rw [dotProduct]
      simp_rw [hterm, ← Finset.mul_sum, hsum_q, ← Real.rpow_add hA_pos]
      simp

/-- **Closed-ball dual-norm maximization**: for `0 ≤ β`, `[Fintype ι]`, `[p.HolderConjugate q]`,
and `u : ι → ℝ`, the maximum of `z ↦ (WithLp.ofLp z) ⬝ᵥ u` over `Metric.closedBall 0 β` in
`PiLp q (fun _ : ι ↦ ℝ)` is `β * ‖WithLp.toLp p u‖`. -/
theorem isGreatest_dotProduct_closedBall_piLp {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [p.HolderConjugate q] [Fact (1 ≤ q)] {β : ℝ} (hβ : 0 ≤ β) (u : ι → ℝ) :
    IsGreatest
      ((fun z : PiLp q (fun _ : ι ↦ ℝ) ↦ (WithLp.ofLp z) ⬝ᵥ u) '' Metric.closedBall 0 β)
      (β * ‖WithLp.toLp p u‖) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  obtain ⟨v, hv_norm, hv_dot⟩ := exists_piLp_norm_le_one_dotProduct_eq q p u
  refine ⟨⟨β • WithLp.toLp q v, ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hβ]
    exact mul_le_of_le_one_right hβ hv_norm
  · simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hv_dot]
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    calc (WithLp.ofLp z) ⬝ᵥ u ≤ |(WithLp.ofLp z) ⬝ᵥ u| := le_abs_self _
      _ ≤ ‖WithLp.toLp q (WithLp.ofLp z)‖ * ‖WithLp.toLp p u‖ :=
          abs_dotProduct_le_piLp_norm_mul q p (WithLp.ofLp z) u
      _ ≤ β * ‖WithLp.toLp p u‖ := by
          simpa using mul_le_mul_of_nonneg_right hz (PiLp.norm_nonneg' _)

end PiLpConjugateAttainment

/-! ### 3. Unbounded-support 1-Wasserstein worst-case CVaR duality -/

section UnboundedDuality

/-- The affine functional `ζ ↦ a ⬝ᵥ WithLp.ofLp ζ + b` on `PiLp p (ι → ℝ)` is Lipschitz with
constant `‖WithLp.toLp q a‖₊` for conjugate exponents `p, q`. -/
lemma lipschitzWith_affine_dotProduct {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (a : ι → ℝ) (b : ℝ) :
    LipschitzWith ‖WithLp.toLp q a‖₊
      (fun ζ : PiLp p (fun _ : ι ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + b) := by
  refine LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ ↦ ?_
  rw [Real.dist_eq]
  have hsub : (a ⬝ᵥ WithLp.ofLp ζ₁ + b) - (a ⬝ᵥ WithLp.ofLp ζ₂ + b) =
      (WithLp.ofLp (ζ₁ - ζ₂)) ⬝ᵥ a := by
    rw [WithLp.ofLp_sub, sub_dotProduct, dotProduct_comm a, dotProduct_comm a]
    ring
  rw [hsub, dotProduct_comm]
  have hle := abs_dotProduct_le_piLp_norm_mul p q (WithLp.ofLp (ζ₁ - ζ₂)) a
  rw [dotProduct_comm, mul_comm] at hle
  simpa [dist_eq_norm, coe_nnNorm] using hle

/-- The CVaR hinge `ζ ↦ max (a ⬝ᵥ WithLp.ofLp ζ + b + t) 0` on `PiLp p (ι → ℝ)` is Lipschitz
with constant `‖WithLp.toLp q a‖₊` for conjugate exponents `p, q`. -/
lemma lipschitzWith_max_affine_dotProduct {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (a : ι → ℝ) (b t : ℝ) :
    LipschitzWith ‖WithLp.toLp q a‖₊
      (fun ζ : PiLp p (fun _ : ι ↦ ℝ) ↦ max (a ⬝ᵥ WithLp.ofLp ζ + b + t) 0) := by
  simpa only [add_assoc] using
    (lipschitzWith_affine_dotProduct p q a (b + t)).max_const 0

private lemma exists_isMinOn_finite_cvar {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ tStar : ℝ, ∀ t : ℝ,
      (N : ℝ)⁻¹ * (∑ i : Fin N, max (g i + tStar) 0) - tStar * ε ≤
        (N : ℝ)⁻¹ * (∑ i : Fin N, max (g i + t) 0) - t * ε := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let f : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, max (g i + t) 0) - t * ε
  have hf_cont : Continuous f := by
    refine ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)).sub
      (continuous_id.mul continuous_const))
    fun_prop
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  have hm : ∀ i : Fin N, m ≤ g i := fun i ↦ Finset.inf'_le g (Finset.mem_univ i)
  have hlb_pos : ∀ t : ℝ, (1 - ε) * t + m ≤ f t := fun t ↦ by
    have hsum : (N : ℝ) * (m + t) ≤ ∑ i : Fin N, max (g i + t) 0 := by
      calc (N : ℝ) * (m + t) = ∑ _i : Fin N, (m + t) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i : Fin N, max (g i + t) 0 :=
            Finset.sum_le_sum fun i _ ↦ le_trans (by linarith [hm i]) (le_max_left _ _)
    have hmul : m + t ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, max (g i + t) 0 := by
      have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at this
    dsimp only [f]
    linarith
  have hlb_neg : ∀ t : ℝ, (-ε) * t ≤ f t := fun t ↦ by
    have hsum : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, max (g i + t) 0 :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    dsimp only [f]
    linarith
  set f0 : ℝ := f 0
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  set K : ℝ := max 1 (max ((f0 - m) / (1 - ε)) (f0 / ε))
  have hK_pos_bound : (f0 - m) / (1 - ε) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_neg_bound : f0 / ε ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨tStar, _, htStar⟩ := isCompact_Icc (a := -K) (b := K) |>.exists_isMinOn
    (⟨0, by have : 0 ≤ K := (zero_le_one.trans (le_max_left _ _)); constructor <;> linarith⟩ :
      (Set.Icc (-K) K).Nonempty)
    hf_cont.continuousOn
  refine ⟨tStar, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-K) K
  · exact htStar ht
  · have hmem0 : (0 : ℝ) ∈ Set.Icc (-K) K := by
      have : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
      exact ⟨by linarith, this⟩
    refine (htStar hmem0).trans ?_
    rcases not_and_or.mp ht with hlt | hgt
    · have ht_le : t ≤ -K := (not_le.mp hlt).le
      have h1 : f0 ≤ ε * K := ((div_le_iff₀ hε.1).mp hK_neg_bound).trans_eq (mul_comm K ε)
      have h2 : ε * K ≤ ε * (-t) := mul_le_mul_of_nonneg_left (by linarith) hε.1.le
      have h_eps : f0 ≤ (-ε) * t := (h1.trans h2).trans_eq (by ring)
      exact h_eps.trans (hlb_neg t)
    · have ht_ge : K ≤ t := (not_le.mp hgt).le
      have h1 : f0 - m ≤ (1 - ε) * K :=
        ((div_le_iff₀ h1ε_pos).mp hK_pos_bound).trans_eq (mul_comm K (1 - ε))
      have h2 : (1 - ε) * K ≤ (1 - ε) * t := mul_le_mul_of_nonneg_left ht_ge h1ε_pos.le
      have h_pos : f0 ≤ (1 - ε) * t + m := by linarith
      exact h_pos.trans (hlb_pos t)

/-- **Unbounded-support 1-Wasserstein worst-case CVaR duality**: for `Ξ = PiLp p (fun _ : ι ↦ ℝ)`
with `[Fintype ι]`, `[Fact (1 ≤ p)]`, `[p.HolderConjugate q]`, `0 < N`, `0 ≤ r`, and
`ε ∈ Set.Ioo (0 : ℝ) 1`, distributionally robust CVaR feasibility of `ζ ↦ a ⬝ᵥ WithLp.ofLp ζ + b`
over `empiricalWassersteinBall 1 Set.univ ξ r` is equivalent to existence of `(t, s)` with
`s ≥ 0`, `a ⬝ᵥ ξ i + b + t ≤ s i`, and `r * ‖WithLp.toLp q a‖ + N⁻¹ * ∑ i, s i - t * ε ≤ 0`. -/
theorem isDRCVaRFeasible_univ_iff_exists_slack {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [p.HolderConjugate q] {N : ℕ} (hN : 0 < N) (ξ : Fin N → PiLp p (fun _ : ι ↦ ℝ))
    (a : ι → ℝ) (b : ℝ) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsDRCVaRFeasible (empiricalWassersteinBall 1 Set.univ ξ r)
        (fun ζ : PiLp p (fun _ : ι ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + b) ε ↔
      ∃ (t : ℝ) (s : Fin N → ℝ), (∀ i, 0 ≤ s i) ∧
        (∀ i, a ⬝ᵥ WithLp.ofLp (ξ i) + b + t ≤ s i) ∧
        r * ‖WithLp.toLp q a‖ + (N : ℝ)⁻¹ * (∑ i : Fin N, s i) - t * ε ≤ 0 := by
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Q : PiLp p (fun _ : ι ↦ ℝ) → ℝ := fun ζ ↦ a ⬝ᵥ WithLp.ofLp ζ + b
  have hQ_lip : LipschitzWith ‖WithLp.toLp q a‖₊ Q :=
    lipschitzWith_affine_dotProduct p q a b
  constructor
  · intro hfeas
    let g : Fin N → ℝ := fun i ↦ Q (ξ i)
    obtain ⟨tStar, htStar⟩ := exists_isMinOn_finite_cvar hN g hε
    let s : Fin N → ℝ := fun i ↦ max (g i + tStar) 0
    set MStar : ℝ := (N : ℝ)⁻¹ * (∑ i : Fin N, s i) - tStar * ε
    refine ⟨tStar, s, fun i ↦ le_max_right _ _, fun i ↦ le_max_left _ _, ?_⟩
    by_cases hzero : r = 0 ∨ a = 0
    · have hzero_term : r * ‖WithLp.toLp q a‖ = 0 := by
        rcases hzero with rfl | rfl <;> simp
      rw [hzero_term, zero_add]
      let emp : Measure (PiLp p (fun _ : ι ↦ ℝ)) :=
        (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (PiLp p (fun _ : ι ↦ ℝ)))
      have hemp_mem : emp ∈ empiricalWassersteinBall 1 Set.univ ξ r :=
        empiricalMeasure_mem_empiricalWassersteinBall 1 Set.univ ξ r hN (fun _ ↦ Set.mem_univ _)
      obtain ⟨_, t₀, ht₀⟩ := hfeas emp hemp_mem
      have hint_emp : ∀ t : ℝ, ∫ ζ, max (Q ζ + t) 0 ∂emp =
          (N : ℝ)⁻¹ * ∑ i : Fin N, max (g i + t) 0 := fun t ↦ by
        have hcont : Continuous fun ζ : PiLp p (fun _ : ι ↦ ℝ) ↦ max (Q ζ + t) 0 :=
          (lipschitzWith_max_affine_dotProduct p q a b t).continuous
        rw [TauCeti.Probability.integral_empiricalFiniteMeasure hcont.stronglyMeasurable,
          Fintype.card_fin, smul_eq_mul]
      have hmul : (N : ℝ)⁻¹ * ∑ i : Fin N, max (g i + t₀) 0 - t₀ * ε ≤ 0 := by
        rw [cvarShiftObj_apply, hint_emp] at ht₀
        have hε_mul := mul_le_mul_of_nonneg_left ht₀ hε.1.le
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul, mul_zero] at hε_mul
        simpa [mul_comm t₀ ε] using hε_mul
      exact (htStar t₀).trans hmul
    · push Not at hzero
      obtain ⟨hr_pos, ha_ne⟩ := hzero
      have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr_pos)
      set A : ℝ := ‖WithLp.toLp q a‖
      have hA_pos : 0 < A := by
        rw [norm_pos_iff]
        intro h0
        apply ha_ne
        ext k
        have hk := congrArg (fun x : PiLp q (fun _ : ι ↦ ℝ) ↦ x k) h0
        simpa using hk
      obtain ⟨v, hv_norm, hv_dot⟩ := exists_piLp_norm_le_one_dotProduct_eq p q a
      have hK_bound : ∀ θ : ℝ, 0 < θ → θ < min (ε / 2) (1 / (2 * (N : ℝ))) →
          let i0 : Fin N := ⟨0, hN⟩
          let ζpert : PiLp p (fun _ : ι ↦ ℝ) := ξ i0 + (r / θ) • WithLp.toLp p v
          let w : Sum (Fin N) Unit → ℝ :=
            Sum.elim (fun i ↦ if i = i0 then (N : ℝ)⁻¹ - θ else (N : ℝ)⁻¹) (fun _ ↦ θ)
          let pts : Sum (Fin N) Unit → PiLp p (fun _ : ι ↦ ℝ) := Sum.elim ξ (fun _ ↦ ζpert)
          let Pθ : Measure (PiLp p (fun _ : ι ↦ ℝ)) := finiteProbMeasure pts w
          Pθ ∈ empiricalWassersteinBall 1 Set.univ ξ r := by
        intro θ hθ_pos hθ_lt i0 ζpert w pts Pθ
        have hθ_le_invN : θ ≤ (N : ℝ)⁻¹ := by
          have h1 : θ < 1 / (2 * (N : ℝ)) := lt_of_lt_of_le hθ_lt (min_le_right _ _)
          have h2 : 1 / (2 * (N : ℝ)) ≤ (N : ℝ)⁻¹ := by
            rw [one_div, inv_le_inv₀ (by positivity) hN_pos]
            linarith
          exact (h1.trans_le h2).le
        have hw : IsWeightVec w := by
          refine ⟨fun idx ↦ ?_, ?_⟩
          · cases idx with
            | inl i =>
              dsimp only [w, Sum.elim_inl]
              split_ifs
              · linarith
              · exact inv_nonneg.mpr hN_pos.le
            | inr u => exact hθ_pos.le
          · rw [Fintype.sum_sum_type]
            simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, PUnit.default_eq_unit,
              Finset.sum_singleton]
            have hsplit : ∑ i : Fin N, (if i = i0 then (N : ℝ)⁻¹ - θ else (N : ℝ)⁻¹) =
                (∑ _i : Fin N, (N : ℝ)⁻¹) - θ := by
              have hfun : ∀ i : Fin N, (if i = i0 then (N : ℝ)⁻¹ - θ else (N : ℝ)⁻¹) =
                  (N : ℝ)⁻¹ - (if i = i0 then θ else 0) := fun i ↦ by split_ifs <;> ring
              simp_rw [hfun, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ite_true]
            rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              mul_inv_cancel₀ hN_pos.ne']
            ring
        have hPθ_prob : IsProbabilityMeasure Pθ := isProbabilityMeasure_finiteProbMeasure pts hw
        let W : Sum (Fin N) Unit → Fin N → ℝ := fun idx j ↦ match idx with
          | Sum.inl i => if i = j then (if i = i0 then (N : ℝ)⁻¹ - θ else (N : ℝ)⁻¹) else 0
          | Sum.inr _ => if j = i0 then θ else 0
        have hW : IsDiscreteCoupling w (fun _ : Fin N ↦ (N : ℝ)⁻¹) W := by
          refine ⟨fun idx j ↦ ?_, fun idx ↦ ?_, fun j ↦ ?_⟩
          · cases idx with
            | inl i =>
              dsimp only [W]; split_ifs
              · linarith
              · exact inv_nonneg.mpr hN_pos.le
              · exact le_rfl
            | inr u =>
              dsimp only [W]; split_ifs
              · exact hθ_pos.le
              · exact le_rfl
          · cases idx with
            | inl i => simp [W, w]
            | inr u => simp [W, w]
          · rw [Fintype.sum_sum_type]
            simp only [W, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
            have hleft : ∑ i : Fin N,
                (if i = j then (if i = i0 then (N : ℝ)⁻¹ - θ else (N : ℝ)⁻¹) else 0) =
                if j = i0 then (N : ℝ)⁻¹ - θ else (N : ℝ)⁻¹ := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [hij]
              · intro hj; exact (hj (Finset.mem_univ j)).elim
            rw [hleft]
            split_ifs <;> ring
        refine ⟨hPθ_prob, by simp, ?_⟩
        rw [empiricalFiniteMeasure_eq_finiteProbMeasure hN]
        have hdist_le : TauCeti.wassersteinEDist 1 Pθ
            (finiteProbMeasure ξ (fun _ : Fin N ↦ (N : ℝ)⁻¹)) ^ (1 : ℝ≥0∞).toReal ≤
            ∑ idx : Sum (Fin N) Unit, ∑ j : Fin N,
              ENNReal.ofReal (W idx j) * edist (pts idx) (ξ j) ^ (1 : ℝ≥0∞).toReal :=
          wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
            one_ne_zero ENNReal.one_ne_top pts ξ hW
        simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hdist_le
        refine hdist_le.trans ?_
        rw [Fintype.sum_sum_type]
        have hleft0 : ∑ i : Fin N, ∑ j : Fin N,
            ENNReal.ofReal (W (Sum.inl i) j) * edist (pts (Sum.inl i)) (ξ j) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; simp [pts]
          · simp [W, hij]
        have hright_le : ∑ u : Unit, ∑ j : Fin N,
            ENNReal.ofReal (W (Sum.inr u) j) * edist (pts (Sum.inr u)) (ξ j) ≤
            ENNReal.ofReal r := by
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
          rw [Finset.sum_eq_single i0]
          · simp only [W, ite_true, pts, Sum.elim_inr, edist_dist]
            have hdist_pert : dist ζpert (ξ i0) ≤ r / θ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
                (div_nonneg hr hθ_pos.le)]
              calc (r / θ) * ‖WithLp.toLp p v‖ ≤ (r / θ) * 1 :=
                    mul_le_mul_of_nonneg_left hv_norm (div_nonneg hr hθ_pos.le)
                _ = r / θ := mul_one _
            rw [← ENNReal.ofReal_mul hθ_pos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left hdist_pert hθ_pos.le
            rwa [mul_div_cancel₀ _ hθ_pos.ne'] at this
          · intro j _ hj; simp [W, hj]
          · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
        rw [hleft0, zero_add]
        exact hright_le
      set m0 : ℝ := Finset.univ.inf' Finset.univ_nonempty g
      have hm0 : ∀ i : Fin N, m0 ≤ g i := fun i ↦ Finset.inf'_le g (Finset.mem_univ i)
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
      have hK_pos : 0 < max 1 (|m0| / (1 - ε)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set K1 : ℝ := max 1 (|m0| / (1 - ε))
      have hm0_le : -m0 ≤ (1 - ε) * K1 := by
        have h1 : |m0| / (1 - ε) ≤ K1 := le_max_right _ _
        have h2 : |m0| ≤ (1 - ε) * K1 :=
          ((div_le_iff₀ h1ε_pos).mp h1).trans_eq (mul_comm K1 (1 - ε))
        exact (neg_le_abs m0).trans h2
      have hmain : ∀ θ : ℝ, 0 < θ → θ < min (ε / 2) (1 / (2 * (N : ℝ))) →
          r * A + MStar ≤ θ * (|g ⟨0, hN⟩| + K1) := by
        intro θ hθ_pos hθ_lt
        have hθ_invN : θ ≤ (N : ℝ)⁻¹ := by
          have h1 : θ < 1 / (2 * (N : ℝ)) := lt_of_lt_of_le hθ_lt (min_le_right _ _)
          have h2 : 1 / (2 * (N : ℝ)) ≤ (N : ℝ)⁻¹ := by
            rw [one_div, inv_le_inv₀ (by positivity) hN_pos]
            linarith
          exact (h1.trans_le h2).le
        let i0 : Fin N := ⟨0, hN⟩
        let ζpert : PiLp p (fun _ : ι ↦ ℝ) := ξ i0 + (r / θ) • WithLp.toLp p v
        let w : Sum (Fin N) Unit → ℝ :=
          Sum.elim (fun i ↦ if i = i0 then (N : ℝ)⁻¹ - θ else (N : ℝ)⁻¹) (fun _ ↦ θ)
        let pts : Sum (Fin N) Unit → PiLp p (fun _ : ι ↦ ℝ) := Sum.elim ξ (fun _ ↦ ζpert)
        let Pθ : Measure (PiLp p (fun _ : ι ↦ ℝ)) := finiteProbMeasure pts w
        have hPθ_mem : Pθ ∈ empiricalWassersteinBall 1 Set.univ ξ r := hK_bound θ hθ_pos hθ_lt
        obtain ⟨_, tθ, htθ⟩ := hfeas Pθ hPθ_mem
        have hw_nonneg : ∀ idx, 0 ≤ w idx := fun idx ↦ by
          cases idx with
          | inl i =>
            dsimp only [w, Sum.elim_inl]
            split_ifs
            · linarith
            · exact inv_nonneg.mpr hN_pos.le
          | inr _ => exact hθ_pos.le
        have hint_Pθ : ∫ ζ, max (Q ζ + tθ) 0 ∂Pθ =
            (∑ i : Fin N, w (Sum.inl i) * max (g i + tθ) 0) +
              θ * max (Q ζpert + tθ) 0 := by
          rw [integral_finiteProbMeasure pts hw_nonneg, Fintype.sum_sum_type]
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, smul_eq_mul,
            pts, Sum.elim_inl, Sum.elim_inr, w, Sum.elim_inr]
          rfl
        have hQ_pert : Q ζpert = g i0 + r * A / θ := by
          have hdot : a ⬝ᵥ WithLp.ofLp ζpert = a ⬝ᵥ WithLp.ofLp (ξ i0) + (r / θ) * (v ⬝ᵥ a) := by
            rw [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
              smul_eq_mul, dotProduct_comm a v]
          rw [show Q ζpert = a ⬝ᵥ WithLp.ofLp ζpert + b by rfl, hdot, hv_dot]
          dsimp only [g, Q]
          ring
        have hPθ_le0 : (∑ i : Fin N, w (Sum.inl i) * max (g i + tθ) 0) +
            θ * max (Q ζpert + tθ) 0 - tθ * ε ≤ 0 := by
          rw [cvarShiftObj_apply, hint_Pθ] at htθ
          have hε_mul := mul_le_mul_of_nonneg_left htθ hε.1.le
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul, mul_zero] at hε_mul
          simpa [mul_comm tθ ε] using hε_mul
        have htθ_nonneg : 0 ≤ tθ := by
          have hsum_nn : 0 ≤ ∑ i : Fin N, w (Sum.inl i) * max (g i + tθ) 0 :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg (Sum.inl i)) (le_max_right _ _)
          have hq_nn : 0 ≤ θ * max (Q ζpert + tθ) 0 :=
            mul_nonneg hθ_pos.le (le_max_right _ _)
          have hmul_nn : 0 ≤ tθ * ε := by linarith
          exact nonneg_of_mul_nonneg_left hmul_nn hε.1
        have hw_sum : ∑ i : Fin N, w (Sum.inl i) = 1 - θ := by
          have hfun : ∀ i : Fin N, w (Sum.inl i) = (N : ℝ)⁻¹ - (if i = i0 then θ else 0) :=
            fun i ↦ by dsimp only [w, Sum.elim_inl]; split_ifs <;> ring
          simp_rw [hfun, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
        have htθ_le_K1 : tθ ≤ K1 := by
          by_contra hgt
          have ht_gt : K1 < tθ := lt_of_not_ge hgt
          have h1 : (1 - θ) * (m0 + tθ) ≤ ∑ i : Fin N, w (Sum.inl i) * max (g i + tθ) 0 := by
            rw [← hw_sum, Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (le_trans (by linarith [hm0 i]) (le_max_left _ _)) (hw_nonneg (Sum.inl i))
          have h2 : θ * (m0 + tθ) ≤ θ * max (Q ζpert + tθ) 0 := by
            refine mul_le_mul_of_nonneg_left ?_ hθ_pos.le
            have hm0_le_pert : m0 ≤ Q ζpert := by
              rw [hQ_pert]
              have hle_g : m0 ≤ g i0 := hm0 i0
              have hnonneg_rA : 0 ≤ r * A / θ := div_nonneg (mul_nonneg hr hA_pos.le) hθ_pos.le
              linarith
            exact le_trans (by linarith) (le_max_left _ _)
          have h3 : (1 - ε) * tθ + m0 ≤ 0 := by linarith
          have h4 : (1 - ε) * K1 < (1 - ε) * tθ := mul_lt_mul_of_pos_left ht_gt h1ε_pos
          linarith
        have hsum_split : ∑ i : Fin N, w (Sum.inl i) * max (g i + tθ) 0 =
            ((N : ℝ)⁻¹ * ∑ i : Fin N, max (g i + tθ) 0) - θ * max (g i0 + tθ) 0 := by
          have hdiff : ∀ i : Fin N, w (Sum.inl i) * max (g i + tθ) 0 =
              (N : ℝ)⁻¹ * max (g i + tθ) 0 - (if i = i0 then θ * max (g i0 + tθ) 0 else 0) := by
            intro i
            dsimp only [w, Sum.elim_inl]
            split_ifs with hi
            · subst hi; ring
            · ring
          simp_rw [hdiff, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        have hq_lb : r * A + θ * (g i0 + tθ) ≤ θ * max (Q ζpert + tθ) 0 := by
          have hle : Q ζpert + tθ ≤ max (Q ζpert + tθ) 0 := le_max_left _ _
          have hmul := mul_le_mul_of_nonneg_left hle hθ_pos.le
          have heq : θ * (Q ζpert + tθ) = r * A + θ * (g i0 + tθ) := by
            rw [hQ_pert]
            field_simp [hθ_pos.ne']
            ring
          linarith
        have hmax_i0_ub : max (g i0 + tθ) 0 - (g i0 + tθ) ≤ |g i0| + K1 := by
          have habs_g : -(g i0) ≤ |g i0| := neg_le_abs (g i0)
          rcases le_total (g i0 + tθ) 0 with hneg | hpos
          · rw [max_eq_right hneg, zero_sub]
            linarith
          · rw [max_eq_left hpos, sub_self]
            linarith [abs_nonneg (g i0), hK_pos]
        have hMStar_le : MStar ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, max (g i + tθ) 0) - tθ * ε :=
          htStar tθ
        linarith [mul_le_mul_of_nonneg_left hmax_i0_ub hθ_pos.le]
      by_contra hgt
      have hpos : 0 < r * A + MStar := lt_of_not_ge (by simpa [MStar, add_sub_assoc] using hgt)
      set B : ℝ := |g ⟨0, hN⟩| + K1 + 1
      have hB_pos : 0 < B := by positivity
      have hmin_pos : 0 < min (min (ε / 2) (1 / (2 * (N : ℝ)))) ((r * A + MStar) / (2 * B)) :=
        lt_min (lt_min (div_pos hε.1 two_pos) (one_div_pos.mpr (mul_pos two_pos hN_pos)))
          (div_pos hpos (mul_pos two_pos hB_pos))
      set θ : ℝ := min (min (ε / 2) (1 / (2 * (N : ℝ)))) ((r * A + MStar) / (2 * B)) / 2
      have hθ_pos : 0 < θ := div_pos hmin_pos two_pos
      have hθ_lt : θ < min (ε / 2) (1 / (2 * (N : ℝ))) :=
        (half_lt_self hmin_pos).trans_le (min_le_left _ _)
      have hθ_le_B : θ ≤ (r * A + MStar) / (2 * B) :=
        (half_le_self hmin_pos.le).trans (min_le_right _ _)
      have hbound := hmain θ hθ_pos hθ_lt
      have hmulB : θ * (|g ⟨0, hN⟩| + K1) < r * A + MStar := by
        have h1 : θ * (|g ⟨0, hN⟩| + K1) ≤ ((r * A + MStar) / (2 * B)) * B :=
          mul_le_mul hθ_le_B (by linarith) (by positivity) (hθ_pos.le.trans hθ_le_B)
        have h2 : ((r * A + MStar) / (2 * B)) * B = (r * A + MStar) / 2 := by
          field_simp [hB_pos.ne']
        linarith
      linarith
  · rintro ⟨t, s, hs0, hgs, hle⟩ P hP
    have hP_prob : IsProbabilityMeasure P := hP.1
    have hQ_int : Integrable Q P :=
      integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hQ_lip
    refine ⟨hQ_int, t, ?_⟩
    let ℓ : PiLp p (fun _ : ι ↦ ℝ) → ℝ := fun ζ ↦ max (Q ζ + t) 0
    have hℓ_lip : LipschitzWith ‖WithLp.toLp q a‖₊ ℓ :=
      lipschitzWith_max_affine_dotProduct p q a b t
    have hKR_real : ∫ ζ, ℓ ζ ∂P -
        ∫ ζ, ℓ ζ ∂(TauCeti.Probability.empiricalFiniteMeasure ξ :
          Measure (PiLp p (fun _ : ι ↦ ℝ))) ≤
        r * ‖WithLp.toLp q a‖ := by
      simpa [coe_nnNorm, mul_comm] using
        integral_sub_empirical_le_mul_of_lipschitzWith hN hr hP hℓ_lip
    have hemp_eval :
        ∫ ζ, ℓ ζ ∂(TauCeti.Probability.empiricalFiniteMeasure ξ :
          Measure (PiLp p (fun _ : ι ↦ ℝ))) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ (ξ i) := by
      rw [TauCeti.Probability.integral_empiricalFiniteMeasure hℓ_lip.continuous.stronglyMeasurable,
        Fintype.card_fin, smul_eq_mul]
    have hℓ_le_s : ∑ i : Fin N, ℓ (ξ i) ≤ ∑ i : Fin N, s i :=
      Finset.sum_le_sum fun i _ ↦ max_le (hgs i) (hs0 i)
    have hP_le : ∫ ζ, ℓ ζ ∂P ≤ r * ‖WithLp.toLp q a‖ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i := by
      have : (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ (ξ i) ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, s i :=
        mul_le_mul_of_nonneg_left hℓ_le_s (inv_nonneg.mpr hN_pos.le)
      linarith
    rw [cvarShiftObj_apply]
    have hε_le : ε⁻¹ * ∫ ζ, ℓ ζ ∂P ≤ t := by
      rw [inv_mul_le_iff₀ hε.1]
      linarith
    linarith

end UnboundedDuality

end ChanceConstrained
