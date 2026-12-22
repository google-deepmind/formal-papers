module

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Perturbed Risk Levels and Relative Variation Distance

Reusable theory for distributionally robust chance-constrained optimization via
**perturbed risk levels** (PRLs) and the **relative variation distance** (RVD):

1. **Violation events and violation probabilities**: `ChanceConstrained.violationEvent` and
   `ChanceConstrained.violationProb`, together with measurability, `[0, 1]` bounds, and the
   equivalence with `ChanceConstrained.IsMeasureJCCFeasible` for single-constraint JCCs (`Fin 1`).
2. **Perturbed risk levels (PRLs)**: `ChanceConstrained.prlSet`,
   `ChanceConstrained.perturbedRiskLevel`, and `ChanceConstrained.IsPerturbedRiskLevel`, with
   boundedness, zero/one membership, worst-case probability supremum bounds, and monotonicity.
3. **Relative variation distance (RVD)**: `ChanceConstrained.rvd`, domination characterizations
   (`ChanceConstrained.rvd_le_iff`, `ChanceConstrained.rvd_le_ofReal_iff`), absolute-continuity
   characterization, exact Radon–Nikodym essential-supremum formula, bridge to
   `InformationTheory.maxDiv` (`ChanceConstrained.rvd_eq_exp_maxDiv`), positive definiteness on
   probability measures (`ChanceConstrained.rvd_eq_one_iff`), density/differential formulas
   (`ChanceConstrained.rvd_withDensity_eq_essSup`,
   `ChanceConstrained.rvd_withDensity_eq_iSup_of_continuous`), and countable discrete formula.
4. **RVD ambiguity ball and exact PRL**: `ChanceConstrained.rvdAmbiguityBall`, membership and
   domination bounds, admissibility of `ε ↦ ε / M` (`ChanceConstrained.isPerturbedRiskLevel_rvd`),
   and exact optimality (`ChanceConstrained.isGreatest_prlSet_rvdAmbiguityBall` for atomless
   standard Borel probability measures,
   `ChanceConstrained.isGreatest_prlSet_rvdAmbiguityBall_of_nonAtomic` on general non-atomic
   probability spaces, and `ChanceConstrained.isGreatest_prlSet_one` at `ε = 1`).
5. **Distributionally robust violation & randomized guarantees**: one-level / DRJCC feasibility
   transfer (`ChanceConstrained.violationProb_le_of_isPerturbedRiskLevel`,
   `ChanceConstrained.isDRJCCFeasible_of_isMeasureJCCFeasible_prl`), two-level finite-sample
   tail probability transfer (`ChanceConstrained.prob_violationProb_gt_le_of_isPerturbedRiskLevel`),
   layer-cake expectation bound
   (`ChanceConstrained.integral_le_intervalIntegral_of_measureReal_gt_le`,
   `ChanceConstrained.expectedViolationProb_le_integral`), and integration-by-parts moment bound
   (`ChanceConstrained.intervalIntegral_eq_add_integral_mul_deriv`,
   `ChanceConstrained.expectedViolationProb_le_add_integral_deriv`).

## Main declarations

- `ChanceConstrained.violationEvent`, `ChanceConstrained.violationProb`,
  `ChanceConstrained.violationProb_le_iff_isMeasureJCCFeasible`.
- `ChanceConstrained.prlSet`, `ChanceConstrained.perturbedRiskLevel`,
  `ChanceConstrained.IsPerturbedRiskLevel`, `ChanceConstrained.isGreatest_prlSet_one`.
- `ChanceConstrained.rvd`, `ChanceConstrained.rvd_le_iff`, `ChanceConstrained.rvd_le_ofReal_iff`,
  `ChanceConstrained.rvd_eq_essSup_rnDeriv`, `ChanceConstrained.rvd_eq_exp_maxDiv`,
  `ChanceConstrained.rvd_eq_one_iff`, `ChanceConstrained.rvd_withDensity_le_of_forall_div_le`,
  `ChanceConstrained.rvd_withDensity_eq_essSup`,
  `ChanceConstrained.rvd_withDensity_eq_iSup_of_continuous`,
  `ChanceConstrained.rvd_eq_iSup_of_countable`.
- `ChanceConstrained.rvdAmbiguityBall`, `ChanceConstrained.isPerturbedRiskLevel_rvd`,
  `ChanceConstrained.isGreatest_prlSet_rvdAmbiguityBall`,
  `ChanceConstrained.perturbedRiskLevel_rvdAmbiguityBall`,
  `ChanceConstrained.isGreatest_prlSet_rvdAmbiguityBall_of_nonAtomic`.
- `ChanceConstrained.violationProb_le_of_isPerturbedRiskLevel`,
  `ChanceConstrained.isDRJCCFeasible_of_isMeasureJCCFeasible_prl`,
  `ChanceConstrained.prob_violationProb_gt_le_of_isPerturbedRiskLevel`,
  `ChanceConstrained.integral_le_intervalIntegral_of_measureReal_gt_le`,
  `ChanceConstrained.expectedViolationProb_le_integral`,
  `ChanceConstrained.intervalIntegral_eq_add_integral_mul_deriv`,
  `ChanceConstrained.expectedViolationProb_le_add_integral_deriv`.

## Implementation notes

On a general measurable space, `NullSingletonClass` alone (`∀ x, Phat {x} = 0`) does not preclude
`0`-`1` valued measures without intermediate-mass subsets (e.g. on the countable/cocountable
$\sigma$-algebra of an uncountable set). Accordingly, `isGreatest_prlSet_rvdAmbiguityBall` assumes
`[StandardBorelSpace Ξ] [NullSingletonClass Phat]` (applying Sierpiński's theorem via
`MeasureTheory.Measure.exists_subset_measure_eq_of_nullSingleton`), while
`isGreatest_prlSet_rvdAmbiguityBall_of_nonAtomic` establishes the same conclusion on an arbitrary
measurable space under genuine measure non-atomicity (via `MeasureTheory.NoAtoms` and
`MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ChanceConstrained

/-! ### 1. Violation events and violation probability -/

section ViolationEvent

variable {X Ξ : Type*}

/-- The constraint violation event `{δ : Ξ | 0 < g x δ}` for decision `x : X`. -/
def violationEvent (g : X → Ξ → ℝ) (x : X) : Set Ξ := {δ | 0 < g x δ}

theorem violationEvent_def (g : X → Ξ → ℝ) (x : X) :
    violationEvent g x = {δ | 0 < g x δ} := rfl

@[simp, grind =]
theorem mem_violationEvent_iff {g : X → Ξ → ℝ} {x : X} {δ : Ξ} :
    δ ∈ violationEvent g x ↔ 0 < g x δ := Iff.rfl

@[simp, grind =]
theorem compl_violationEvent (g : X → Ξ → ℝ) (x : X) :
    (violationEvent g x)ᶜ = {δ | g x δ ≤ 0} := by
  ext δ
  simp [not_lt]

/-- Complement of `violationEvent g x` coincides with `jointSatisfiedEvent` for `Fin 1`. -/
theorem jointSatisfiedEvent_fin_one_eq_compl_violationEvent (g : X → Ξ → ℝ) (x : X) :
    jointSatisfiedEvent (fun (_ : Fin 1) ↦ g) x = (violationEvent g x)ᶜ := by
  ext δ
  simp

/-- Measurability of `violationEvent g x` when `g x` is measurable. -/
theorem measurableSet_violationEvent [MeasurableSpace Ξ] (g : X → Ξ → ℝ) (x : X)
    (hg : Measurable (g x)) : MeasurableSet (violationEvent g x) :=
  measurableSet_lt measurable_const hg

/-- Real-valued probability of constraint violation `P.real {δ | 0 < g x δ}`. -/
noncomputable def violationProb [MeasurableSpace Ξ] (P : Measure Ξ) (g : X → Ξ → ℝ) (x : X) :
    ℝ :=
  P.real (violationEvent g x)

theorem violationProb_def [MeasurableSpace Ξ] (P : Measure Ξ) (g : X → Ξ → ℝ) (x : X) :
    violationProb P g x = P.real (violationEvent g x) := rfl

/-- Nonnegativity of `violationProb`. -/
theorem violationProb_nonneg [MeasurableSpace Ξ] (P : Measure Ξ) (g : X → Ξ → ℝ) (x : X) :
    0 ≤ violationProb P g x :=
  measureReal_nonneg

/-- Upper bound `violationProb P g x ≤ 1` for a probability measure `P`. -/
theorem violationProb_le_one [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (g : X → Ξ → ℝ) (x : X) : violationProb P g x ≤ 1 := by
  rw [violationProb_def]
  exact (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ

/-- Equivalence between `violationProb P g x ≤ ε` and single-constraint `IsMeasureJCCFeasible`. -/
theorem violationProb_le_iff_isMeasureJCCFeasible [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] (g : X → Ξ → ℝ) (ε : ℝ) (x : X)
    (hm : MeasurableSet (violationEvent g x)) :
    violationProb P g x ≤ ε ↔ IsMeasureJCCFeasible P (fun (_ : Fin 1) ↦ g) ε x := by
  rw [isMeasureJCCFeasible_fin_one_iff]
  have heq : {ξ | g x ξ ≤ 0} = (violationEvent g x)ᶜ := (compl_violationEvent g x).symm
  rw [heq, probReal_compl_eq_one_sub hm, violationProb_def]
  constructor <;> intro h <;> linarith

end ViolationEvent

/-! ### 2. Perturbed Risk Levels (PRLs) -/

section PerturbedRiskLevel

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The set of candidate perturbed risk levels `α ∈ [0, 1]` ensuring `P.real E ≤ ε` for all
`P ∈ A` whenever `E` is measurable with `Phat.real E ≤ α`. -/
def prlSet (A : Set (Measure Ξ)) (Phat : Measure Ξ) (ε : ℝ) : Set ℝ :=
  {α ∈ Set.Icc (0 : ℝ) 1 |
    ∀ E : Set Ξ, MeasurableSet E → Phat.real E ≤ α → ∀ P ∈ A, P.real E ≤ ε}

theorem prlSet_def (A : Set (Measure Ξ)) (Phat : Measure Ξ) (ε : ℝ) :
    prlSet A Phat ε =
      {α ∈ Set.Icc (0 : ℝ) 1 |
        ∀ E : Set Ξ, MeasurableSet E → Phat.real E ≤ α → ∀ P ∈ A, P.real E ≤ ε} := rfl

@[simp, grind =]
theorem mem_prlSet_iff {A : Set (Measure Ξ)} {Phat : Measure Ξ} {ε α : ℝ} :
    α ∈ prlSet A Phat ε ↔
      α ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ E : Set Ξ, MeasurableSet E → Phat.real E ≤ α → ∀ P ∈ A, P.real E ≤ ε := Iff.rfl

/-- `prlSet A Phat ε` is bounded above by `1`. -/
theorem bddAbove_prlSet (A : Set (Measure Ξ)) (Phat : Measure Ξ) (ε : ℝ) :
    BddAbove (prlSet A Phat ε) :=
  ⟨1, fun _ h ↦ h.1.2⟩

/-- `0` belongs to `prlSet A Phat ε` whenever `Phat` is finite, `0 ≤ ε`, and every `P ∈ A` is
absolutely continuous with respect to `Phat`. -/
theorem zero_mem_prlSet {A : Set (Measure Ξ)} {Phat : Measure Ξ} {ε : ℝ}
    (hAC : ∀ P ∈ A, P ≪ Phat) [IsFiniteMeasure Phat] (hε : 0 ≤ ε) :
    (0 : ℝ) ∈ prlSet A Phat ε := by
  refine ⟨⟨le_rfl, zero_le_one⟩, fun E _ hE P hP ↦ ?_⟩
  have hreal0 : Phat.real E = 0 := le_antisymm hE measureReal_nonneg
  have h0 : Phat E = 0 := (measureReal_eq_zero_iff (measure_ne_top Phat E)).mp hreal0
  have hP0 : P E = 0 := hAC P hP h0
  rw [Measure.real, hP0, ENNReal.toReal_zero]
  exact hε

/-- `1` belongs to `prlSet A Phat ε` whenever `1 ≤ ε` and every `P ∈ A` is a probability
measure. -/
theorem one_mem_prlSet {A : Set (Measure Ξ)} (Phat : Measure Ξ)
    (hprob : ∀ P ∈ A, IsProbabilityMeasure P) {ε : ℝ} (hε : 1 ≤ ε) :
    (1 : ℝ) ∈ prlSet A Phat ε := by
  refine ⟨⟨zero_le_one, le_rfl⟩, fun E _ _ P hP ↦ ?_⟩
  have _ : IsProbabilityMeasure P := hprob P hP
  exact ((measureReal_mono (subset_univ E) (measure_ne_top P _)).trans_eq probReal_univ).trans hε

/-- The optimal perturbed risk level `sSup (prlSet A Phat ε)`. -/
noncomputable def perturbedRiskLevel (A : Set (Measure Ξ)) (Phat : Measure Ξ) (ε : ℝ) : ℝ :=
  sSup (prlSet A Phat ε)

theorem perturbedRiskLevel_def (A : Set (Measure Ξ)) (Phat : Measure Ξ) (ε : ℝ) :
    perturbedRiskLevel A Phat ε = sSup (prlSet A Phat ε) := rfl

/-- Nonnegativity of `perturbedRiskLevel`. -/
theorem perturbedRiskLevel_nonneg (A : Set (Measure Ξ)) (Phat : Measure Ξ) (ε : ℝ) :
    0 ≤ perturbedRiskLevel A Phat ε :=
  Real.sSup_nonneg fun _ h ↦ h.1.1

/-- Upper bound `perturbedRiskLevel A Phat ε ≤ 1`. -/
theorem perturbedRiskLevel_le_one (A : Set (Measure Ξ)) (Phat : Measure Ξ) (ε : ℝ) :
    perturbedRiskLevel A Phat ε ≤ 1 :=
  Real.sSup_le (fun _ h ↦ h.1.2) zero_le_one

/-- Monotonicity of `perturbedRiskLevel` in the target risk budget `ε` (when `prlSet` is nonempty
at the smaller budget). -/
theorem perturbedRiskLevel_mono {A : Set (Measure Ξ)} {Phat : Measure Ξ} {ε₁ ε₂ : ℝ}
    (hne : (prlSet A Phat ε₁).Nonempty) (hε : ε₁ ≤ ε₂) :
    perturbedRiskLevel A Phat ε₁ ≤ perturbedRiskLevel A Phat ε₂ :=
  csSup_le_csSup (bddAbove_prlSet A Phat ε₂) hne fun _ hα ↦
    ⟨hα.1, fun E hEm hE P hP ↦ (hα.2 E hEm hE P hP).trans hε⟩

/-- Antitonicity of `perturbedRiskLevel` in the ambiguity set `A` (when `prlSet` is nonempty for
the larger ambiguity set). -/
theorem perturbedRiskLevel_antitone_set {A₁ A₂ : Set (Measure Ξ)} {Phat : Measure Ξ} {ε : ℝ}
    (hne : (prlSet A₂ Phat ε).Nonempty) (hsub : A₁ ⊆ A₂) :
    perturbedRiskLevel A₂ Phat ε ≤ perturbedRiskLevel A₁ Phat ε :=
  csSup_le_csSup (bddAbove_prlSet A₁ Phat ε) hne fun _ hα ↦
    ⟨hα.1, fun E hEm hE P hP ↦ hα.2 E hEm hE P (hsub hP)⟩

/-- At `ε = 1`, `1` is the greatest element of `prlSet A Phat 1` for any set `A` of probability
measures. -/
theorem isGreatest_prlSet_one {A : Set (Measure Ξ)} (Phat : Measure Ξ)
    (hprob : ∀ P ∈ A, IsProbabilityMeasure P) :
    IsGreatest (prlSet A Phat 1) 1 :=
  ⟨one_mem_prlSet Phat hprob le_rfl, fun _ hα ↦ hα.1.2⟩

/-- At `ε = 1`, `perturbedRiskLevel A Phat 1 = 1` for any set `A` of probability measures. -/
theorem perturbedRiskLevel_one {A : Set (Measure Ξ)} (Phat : Measure Ξ)
    (hprob : ∀ P ∈ A, IsProbabilityMeasure P) :
    perturbedRiskLevel A Phat 1 = 1 :=
  (isGreatest_prlSet_one Phat hprob).csSup_eq

/-- Predicate stating that `εhat : ℝ → ℝ` is an admissible perturbed risk level map for
ambiguity set `A` and nominal distribution `Phat`. -/
def IsPerturbedRiskLevel (A : Set (Measure Ξ)) (Phat : Measure Ξ) (εhat : ℝ → ℝ) : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) 1, εhat ε ∈ prlSet A Phat ε

theorem isPerturbedRiskLevel_def (A : Set (Measure Ξ)) (Phat : Measure Ξ) (εhat : ℝ → ℝ) :
    IsPerturbedRiskLevel A Phat εhat ↔ ∀ ε ∈ Set.Icc (0 : ℝ) 1, εhat ε ∈ prlSet A Phat ε := Iff.rfl

@[simp, grind =]
theorem isPerturbedRiskLevel_iff {A : Set (Measure Ξ)} {Phat : Measure Ξ} {εhat : ℝ → ℝ} :
    IsPerturbedRiskLevel A Phat εhat ↔ ∀ ε ∈ Set.Icc (0 : ℝ) 1, εhat ε ∈ prlSet A Phat ε := Iff.rfl

/-- An admissible PRL map maps `[0, 1]` into `[0, 1]`. -/
theorem IsPerturbedRiskLevel.mem_Icc {A : Set (Measure Ξ)} {Phat : Measure Ξ} {εhat : ℝ → ℝ}
    (h : IsPerturbedRiskLevel A Phat εhat) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    εhat ε ∈ Set.Icc (0 : ℝ) 1 :=
  (h ε hε).1

/-- Core event probability transfer from an admissible PRL map. -/
theorem IsPerturbedRiskLevel.measureReal_le {A : Set (Measure Ξ)} {Phat : Measure Ξ}
    {εhat : ℝ → ℝ} (h : IsPerturbedRiskLevel A Phat εhat) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    {E : Set Ξ} (hEm : MeasurableSet E) (hE : Phat.real E ≤ εhat ε) {P : Measure Ξ}
    (hP : P ∈ A) : P.real E ≤ ε :=
  (h ε hε).2 E hEm hE P hP

/-- Any admissible PRL map is pointwise bounded above on `[0, 1]` by `perturbedRiskLevel`. -/
theorem IsPerturbedRiskLevel.le_perturbedRiskLevel {A : Set (Measure Ξ)} {Phat : Measure Ξ}
    {εhat : ℝ → ℝ} (h : IsPerturbedRiskLevel A Phat εhat) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    εhat ε ≤ perturbedRiskLevel A Phat ε :=
  le_csSup (bddAbove_prlSet A Phat ε) (h ε hε)

/-- Supremum worst-case event probability bound matching the definition of a PRL when `A` is
nonempty. -/
theorem IsPerturbedRiskLevel.sSup_measureReal_le {A : Set (Measure Ξ)} {Phat : Measure Ξ}
    {εhat : ℝ → ℝ} (h : IsPerturbedRiskLevel A Phat εhat) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hAne : A.Nonempty) {E : Set Ξ} (hEm : MeasurableSet E) (hE : Phat.real E ≤ εhat ε) :
    sSup ((fun P : Measure Ξ ↦ P.real E) '' A) ≤ ε := by
  refine csSup_le (hAne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact h.measureReal_le hε hEm hE hP

end PerturbedRiskLevel

/-! ### 3. Relative Variation Distance (RVD) -/

section RelativeVariationDistance

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The **Relative Variation Distance** (RVD) between `P` and `Phat`:
`sInf {M : ℝ≥0∞ | ∀ E, MeasurableSet E → P E ≤ M * Phat E}`. -/
noncomputable def rvd (P Phat : Measure Ξ) : ℝ≥0∞ :=
  sInf {M : ℝ≥0∞ | ∀ E : Set Ξ, MeasurableSet E → P E ≤ M * Phat E}

theorem rvd_def (P Phat : Measure Ξ) :
    rvd P Phat = sInf {M : ℝ≥0∞ | ∀ E : Set Ξ, MeasurableSet E → P E ≤ M * Phat E} := rfl

/-- Finite RVD implies absolute continuity `P ≪ Phat`. -/
theorem absolutelyContinuous_of_rvd_ne_top {P Phat : Measure Ξ} (h : rvd P Phat ≠ ⊤) :
    P ≪ Phat := by
  refine Measure.AbsolutelyContinuous.mk fun E hEm h0 ↦ ?_
  have hne : {M : ℝ≥0∞ | ∀ s : Set Ξ, MeasurableSet s → P s ≤ M * Phat s}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact h (by rw [rvd_def, hempty, sInf_empty])
  obtain ⟨M, hM⟩ := hne
  have hle := hM E hEm
  rw [h0, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Failure of absolute continuity forces `rvd P Phat = ⊤`. -/
theorem rvd_eq_top_of_not_ac {P Phat : Measure Ξ} (h : ¬ P ≪ Phat) : rvd P Phat = ⊤ :=
  not_ne_iff.mp fun hne ↦ h (absolutelyContinuous_of_rvd_ne_top hne)

/-- Domination by the RVD on measurable sets when `Phat` is finite and `rvd P Phat ≠ ⊤`. -/
theorem measure_le_rvd_mul {P Phat : Measure Ξ} [IsFiniteMeasure Phat] (hrvd : rvd P Phat ≠ ⊤)
    {E : Set Ξ} (hE : MeasurableSet E) : P E ≤ rvd P Phat * Phat E := by
  have hne : {M : ℝ≥0∞ | ∀ s : Set Ξ, MeasurableSet s → P s ≤ M * Phat s}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hrvd (by rw [rvd_def, hempty, sInf_empty])
  by_cases h0 : Phat E = 0
  · obtain ⟨M, hM⟩ := hne
    have hPE : P E ≤ 0 := (hM E hE).trans_eq (by rw [h0, mul_zero])
    rw [nonpos_iff_eq_zero.mp hPE]
    exact zero_le
  · have hdiv : P E / Phat E ≤ rvd P Phat := by
      rw [rvd_def]
      exact le_sInf fun M hM ↦ ENNReal.div_le_of_le_mul (hM E hE)
    calc
      P E = (P E / Phat E) * Phat E := (ENNReal.div_mul_cancel h0 (measure_ne_top Phat E)).symm
      _ ≤ rvd P Phat * Phat E := by gcongr

/-- Domination by the RVD on measurable sets when `Phat` is finite and `P ≪ Phat`. -/
theorem measure_le_rvd_mul_of_ac {P Phat : Measure Ξ} [IsFiniteMeasure Phat] (hAC : P ≪ Phat)
    {E : Set Ξ} (hE : MeasurableSet E) : P E ≤ rvd P Phat * Phat E := by
  rcases eq_or_ne (rvd P Phat) ⊤ with htop | hne
  · by_cases h0 : Phat E = 0
    · rw [hAC h0]; exact zero_le
    · rw [htop, ENNReal.top_mul h0]; exact le_top
  · exact measure_le_rvd_mul hne hE

/-- Domination characterization of `rvd P Phat ≤ M` for `M ≠ ⊤` and finite `Phat`. -/
theorem rvd_le_iff {P Phat : Measure Ξ} [IsFiniteMeasure Phat] {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    rvd P Phat ≤ M ↔ P ≤ M • Phat := by
  refine ⟨fun hle ↦ ?_, fun hdom ↦ ?_⟩
  · have hrvd : rvd P Phat ≠ ⊤ := ne_top_of_le_ne_top hM hle
    rw [Measure.le_iff]
    intro E hE
    calc
      P E ≤ rvd P Phat * Phat E := measure_le_rvd_mul hrvd hE
      _ ≤ M * Phat E := by gcongr
      _ = (M • Phat) E := rfl
  · rw [rvd_def]
    exact sInf_le fun E _ ↦ hdom E

/-- Domination characterization of `rvd P Phat ≤ M` for all `M : ℝ≥0∞` when `P ≪ Phat` and `Phat`
is finite. -/
theorem rvd_le_iff_of_ac {P Phat : Measure Ξ} [IsFiniteMeasure Phat] (hAC : P ≪ Phat)
    (M : ℝ≥0∞) : rvd P Phat ≤ M ↔ P ≤ M • Phat := by
  rcases eq_or_ne M ⊤ with rfl | hM
  · refine ⟨fun _ ↦ ?_, fun _ ↦ le_top⟩
    rw [Measure.le_iff]
    intro E _
    by_cases h0 : Phat E = 0
    · rw [hAC h0]; exact zero_le
    · simp [smul_eq_mul, ENNReal.top_mul h0]
  · exact rvd_le_iff hM

/-- Real-threshold domination characterization
`rvd P Phat ≤ ENNReal.ofReal M ↔ P ≤ ENNReal.ofReal M • Phat` for finite `Phat`. -/
theorem rvd_le_ofReal_iff (P : Measure Ξ) {Phat : Measure Ξ} [IsFiniteMeasure Phat] (M : ℝ) :
    rvd P Phat ≤ ENNReal.ofReal M ↔ P ≤ ENNReal.ofReal M • Phat :=
  rvd_le_iff ENNReal.ofReal_ne_top

/-- Real-valued probability domination by `(rvd P Phat).toReal * Phat.real E` when `Phat` is
finite and `rvd P Phat ≠ ⊤`. -/
theorem measureReal_le_toReal_rvd_mul {P Phat : Measure Ξ} [IsFiniteMeasure Phat]
    (hrvd : rvd P Phat ≠ ⊤) {E : Set Ξ} (hE : MeasurableSet E) :
    P.real E ≤ (rvd P Phat).toReal * Phat.real E := by
  have hle : P E ≤ rvd P Phat * Phat E := measure_le_rvd_mul hrvd hE
  have hne : rvd P Phat * Phat E ≠ ⊤ := ENNReal.mul_ne_top hrvd (measure_ne_top Phat E)
  rw [Measure.real, Measure.real, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hne hle

/-- Self-RVD of a nonzero finite measure equals `1`. -/
@[simp, grind =]
theorem rvd_self (P : Measure Ξ) [IsFiniteMeasure P] [NeZero P] : rvd P P = 1 := by
  apply le_antisymm
  · rw [rvd_le_iff ENNReal.one_ne_top, one_smul]
  · rw [rvd_def]
    refine le_sInf fun M hM ↦ ?_
    have huniv : P Set.univ ≤ M * P Set.univ := hM Set.univ MeasurableSet.univ
    have hpos : P Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne P)
    have htop : P Set.univ ≠ ⊤ := measure_ne_top P Set.univ
    refine (ENNReal.mul_le_mul_iff_left hpos htop).mp ?_
    simpa only [one_mul] using huniv

/-- Lower bound `1 ≤ rvd P Phat` for probability measures `P, Phat`. -/
theorem one_le_rvd (P Phat : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Phat] :
    1 ≤ rvd P Phat := by
  rw [rvd_def]
  refine le_sInf fun M hM ↦ ?_
  simpa using hM Set.univ MeasurableSet.univ

/-- Exact Radon–Nikodym essential-supremum formula for `rvd` under `P ≪ Phat` when `P` is
$\sigma$-finite and `Phat` is finite. -/
theorem rvd_eq_essSup_rnDeriv {P Phat : Measure Ξ} [SigmaFinite P] [IsFiniteMeasure Phat]
    (hAC : P ≪ Phat) : rvd P Phat = essSup (P.rnDeriv Phat) Phat := by
  apply le_antisymm
  · rw [rvd_le_iff_of_ac hAC, Measure.le_iff]
    intro E hE
    calc
      P E = ∫⁻ x in E, P.rnDeriv Phat x ∂Phat := (Measure.setLIntegral_rnDeriv' hAC hE).symm
      _ ≤ ∫⁻ _ in E, essSup (P.rnDeriv Phat) Phat ∂Phat :=
        setLIntegral_mono_ae aemeasurable_const
          ((ENNReal.ae_le_essSup (P.rnDeriv Phat)).mono fun _ hx _ ↦ hx)
      _ = (essSup (P.rnDeriv Phat) Phat • Phat) E := by simp [smul_eq_mul]
  · rw [rvd_def]
    refine le_sInf fun M hM ↦ essSup_le_of_ae_le M ?_
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv P Phat)
      fun s hs _ ↦ ?_
    calc
      ∫⁻ x in s, P.rnDeriv Phat x ∂Phat ≤ P s := Measure.setLIntegral_rnDeriv_le s
      _ ≤ M * Phat s := hM s hs
      _ = ∫⁻ _ in s, M ∂Phat := by simp

/-- Bridge to `InformationTheory.maxDiv`: for probability measures `P, Phat`,
`rvd P Phat = EReal.exp (InformationTheory.maxDiv P Phat : EReal)`. -/
theorem rvd_eq_exp_maxDiv (P Phat : Measure Ξ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Phat] :
    rvd P Phat = EReal.exp (InformationTheory.maxDiv P Phat : EReal) := by
  by_cases hAC : P ≪ Phat
  · have hmax : InformationTheory.maxDiv P Phat =
        (ENNReal.log (essSup (P.rnDeriv Phat) Phat)).toENNReal :=
      InformationTheory.maxDiv_of_ac hAC
    have h1le : 1 ≤ essSup (P.rnDeriv Phat) Phat := by
      rw [← rvd_eq_essSup_rnDeriv hAC]
      exact one_le_rvd P Phat
    have hlog0 : 0 ≤ ENNReal.log (essSup (P.rnDeriv Phat) Phat) :=
      ENNReal.zero_le_log_iff.mpr h1le
    rw [rvd_eq_essSup_rnDeriv hAC, hmax, EReal.coe_toENNReal hlog0, ENNReal.exp_log]
  · rw [rvd_eq_top_of_not_ac hAC, InformationTheory.maxDiv_of_not_ac hAC, EReal.coe_ennreal_top,
      EReal.exp_top]

/-- Positive definiteness of `rvd` on probability measures: `rvd P Phat = 1 ↔ P = Phat`. -/
theorem rvd_eq_one_iff (P Phat : Measure Ξ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Phat] : rvd P Phat = 1 ↔ P = Phat := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ h ▸ rvd_self P⟩
  have hdom : P ≤ Phat := by
    have hle : rvd P Phat ≤ 1 := h1.le
    rw [rvd_le_iff ENNReal.one_ne_top, one_smul] at hle
    exact hle
  ext A hA
  apply le_antisymm (hdom A)
  by_contra hlt
  have hstrict : P A < Phat A := not_le.1 hlt
  have hcompl : P Aᶜ ≤ Phat Aᶜ := hdom Aᶜ
  have hsum : P A + P Aᶜ < Phat A + Phat Aᶜ :=
    ENNReal.add_lt_add_of_lt_of_le (measure_ne_top P Aᶜ) hstrict hcompl
  rw [measure_add_measure_compl hA, measure_add_measure_compl hA, measure_univ, measure_univ]
    at hsum
  exact lt_irrefl 1 hsum

/-- Upper bound on the RVD between measures with real densities bounded pointwise in ratio by `M`.
-/
theorem rvd_withDensity_le_of_forall_div_le (μ : Measure Ξ) {f fhat : Ξ → ℝ}
    (hfhat : ∀ x, 0 < fhat x) {M : ℝ} (hM : 0 ≤ M) (hle : ∀ x, f x / fhat x ≤ M) :
    rvd (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (fhat x)) ≤ ENNReal.ofReal M := by
  rw [rvd_def]
  refine sInf_le fun E hE ↦ ?_
  rw [withDensity_apply _ hE, withDensity_apply _ hE,
    ← lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' hE (ae_of_all _ fun x _ ↦ ?_)
  have hpt : f x ≤ M * fhat x := (div_le_iff₀ (hfhat x)).mp (hle x)
  calc
    ENNReal.ofReal (f x) ≤ ENNReal.ofReal (M * fhat x) := ENNReal.ofReal_le_ofReal hpt
    _ = ENNReal.ofReal M * ENNReal.ofReal (fhat x) := ENNReal.ofReal_mul hM

/-- General `withDensity` essential-supremum formula for `rvd` with respect to a $\sigma$-finite
reference measure `μ`. -/
theorem rvd_withDensity_eq_essSup {μ : Measure Ξ} [SigmaFinite μ] {f fhat : Ξ → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hfhat : AEMeasurable fhat μ) (hfhat0 : ∀ᵐ x ∂μ, fhat x ≠ 0)
    (hfhatTop : ∀ᵐ x ∂μ, fhat x ≠ ⊤) :
    rvd (μ.withDensity f) (μ.withDensity fhat) = essSup (fun x ↦ f x / fhat x) μ := by
  let S : ℝ≥0∞ := essSup (fun x ↦ f x / fhat x) μ
  apply le_antisymm
  · rw [rvd_def]
    refine sInf_le fun E hE ↦ ?_
    rw [withDensity_apply _ hE, withDensity_apply _ hE,
      ← lintegral_const_mul'' S hfhat.restrict]
    refine setLIntegral_mono_ae' hE ?_
    filter_upwards [ENNReal.ae_le_essSup (fun x ↦ f x / fhat x), hfhat0, hfhatTop]
      with x hx hx0 hxTop _
    calc
      f x = (f x / fhat x) * fhat x := (ENNReal.div_mul_cancel hx0 hxTop).symm
      _ ≤ S * fhat x := by gcongr
  · rw [rvd_def]
    refine le_sInf fun M hM ↦ ?_
    rcases eq_or_ne M ⊤ with rfl | hMtop
    · exact le_top
    · refine essSup_le_of_ae_le M ?_
      have hle : f ≤ᵐ[μ] fun x ↦ M * fhat x := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hf fun s hs _ ↦ ?_
        calc
          ∫⁻ x in s, f x ∂μ = (μ.withDensity f) s := (withDensity_apply _ hs).symm
          _ ≤ M * (μ.withDensity fhat) s := hM s hs
          _ = M * ∫⁻ x in s, fhat x ∂μ := by rw [withDensity_apply _ hs]
          _ = ∫⁻ x in s, M * fhat x ∂μ :=
            (lintegral_const_mul' M fhat hMtop).symm
      filter_upwards [hle] with x hx
      exact ENNReal.div_le_of_le_mul hx

/-- Essential-supremum formula for `rvd` between measures with real densities with respect to a
$\sigma$-finite reference measure `μ`. -/
theorem rvd_withDensity_ofReal_eq_essSup {μ : Measure Ξ} [SigmaFinite μ] {f fhat : Ξ → ℝ}
    (hf : AEMeasurable f μ) (hfhat : AEMeasurable fhat μ) (hfhat0 : ∀ᵐ x ∂μ, 0 < fhat x) :
    rvd (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (fhat x)) =
        essSup (fun x ↦ ENNReal.ofReal (f x / fhat x)) μ := by
  have h1 := rvd_withDensity_eq_essSup hf.ennreal_ofReal hfhat.ennreal_ofReal
    (hfhat0.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  refine h1.trans (essSup_congr_ae ?_)
  filter_upwards [hfhat0] with x hx
  exact (ENNReal.ofReal_div_of_pos hx).symm

/-- Continuous-density supremum formula for `rvd` on a topological space equipped with an
open-positive measure `μ`. -/
theorem rvd_withDensity_eq_iSup_of_continuous [TopologicalSpace Ξ] [OpensMeasurableSpace Ξ]
    (μ : Measure Ξ) [μ.IsOpenPosMeasure] {f fhat : Ξ → ℝ} (hf : Continuous f)
    (hfhat : Continuous fhat) (hfhat0 : ∀ x, 0 < fhat x)
    (hfin : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (fhat x))) :
    rvd (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (fhat x)) =
        ⨆ x : Ξ, ENNReal.ofReal (f x / fhat x) := by
  let P : Measure Ξ := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  let Phat : Measure Ξ := μ.withDensity fun x ↦ ENNReal.ofReal (fhat x)
  let S : ℝ≥0∞ := ⨆ x : Ξ, ENNReal.ofReal (f x / fhat x)
  apply le_antisymm
  · rw [rvd_def]
    refine sInf_le fun E hE ↦ ?_
    rw [withDensity_apply _ hE, withDensity_apply _ hE,
      ← lintegral_const_mul S (hfhat.measurable.ennreal_ofReal)]
    refine setLIntegral_mono_ae' hE (ae_of_all _ fun x _ ↦ ?_)
    have hdiv : ENNReal.ofReal (f x / fhat x) ≤ S :=
      le_iSup (fun y ↦ ENNReal.ofReal (f y / fhat y)) x
    calc
      ENNReal.ofReal (f x) = ENNReal.ofReal (f x / fhat x * fhat x) := by
        rw [div_mul_cancel₀ _ (hfhat0 x).ne']
      _ = ENNReal.ofReal (f x / fhat x) * ENNReal.ofReal (fhat x) := by
        rcases le_or_gt (f x) 0 with hfx | hfx
        · have hq : f x / fhat x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hfx (hfhat0 x).le
          simp [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hq (hfhat0 x).le),
            ENNReal.ofReal_eq_zero.mpr hq]
        · exact ENNReal.ofReal_mul (div_nonneg hfx.le (hfhat0 x).le)
      _ ≤ S * ENNReal.ofReal (fhat x) := by gcongr
  · refine iSup_le fun x₀ ↦ ?_
    rcases eq_or_ne (rvd P Phat) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · by_contra hlt
      push Not at hlt
      have hlt_real : (rvd P Phat).toReal < f x₀ / fhat x₀ := by
        have hpos : 0 < ENNReal.ofReal (f x₀ / fhat x₀) := lt_of_le_of_lt zero_le hlt
        have hpos_real : 0 < f x₀ / fhat x₀ := ENNReal.ofReal_pos.mp hpos
        rwa [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_lt_ofReal_iff hpos_real] at hlt
      obtain ⟨r, hr1, hr2⟩ := exists_between hlt_real
      let V : Set Ξ := {x : Ξ | r * fhat x < f x}
      have hVo : IsOpen V := isOpen_lt (continuous_const.mul hfhat) hf
      have hVne : V.Nonempty := ⟨x₀, (lt_div_iff₀ (hfhat0 x₀)).mp hr2⟩
      have hVm : MeasurableSet V := hVo.measurableSet
      have hμV : 0 < μ V := hVo.measure_pos μ hVne
      have hPhatV_pos : 0 < Phat V := by
        rw [pos_iff_ne_zero]
        intro hzero
        have hzero' : ∫⁻ x in V, ENNReal.ofReal (fhat x) ∂μ = 0 := by
          rwa [← withDensity_apply _ hVm]
        rw [lintegral_eq_zero_iff (hfhat.measurable.ennreal_ofReal)] at hzero'
        have hae : ∀ᵐ x ∂(μ.restrict V), False :=
          hzero'.mono fun x hx ↦ (ENNReal.ofReal_pos.mpr (hfhat0 x)).ne' hx
        have hμ0 : μ V = 0 := by
          simpa [Measure.restrict_apply_self] using ae_iff.mp hae
        exact hμV.ne' hμ0
      have hPhatV_ne_top : Phat V ≠ ⊤ := measure_ne_top Phat V
      have hPV_ge : ENNReal.ofReal r * Phat V ≤ P V := by
        rw [withDensity_apply _ hVm, withDensity_apply _ hVm,
          ← lintegral_const_mul' (ENNReal.ofReal r) _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' hVm (ae_of_all _ fun x hx ↦ ?_)
        have hr0 : 0 ≤ r := ENNReal.toReal_nonneg.trans hr1.le
        calc
          ENNReal.ofReal r * ENNReal.ofReal (fhat x) = ENNReal.ofReal (r * fhat x) :=
            (ENNReal.ofReal_mul hr0).symm
          _ ≤ ENNReal.ofReal (f x) := ENNReal.ofReal_le_ofReal hx.le
      have hPV_le : P V ≤ rvd P Phat * Phat V := measure_le_rvd_mul hne hVm
      have hr_le : ENNReal.ofReal r ≤ rvd P Phat :=
        (ENNReal.mul_le_mul_iff_left hPhatV_pos.ne' hPhatV_ne_top).mp (hPV_ge.trans hPV_le)
      have hr_gt : rvd P Phat < ENNReal.ofReal r := by
        have hr0 : 0 < r := ENNReal.toReal_nonneg.trans_lt hr1
        rwa [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_lt_ofReal_iff hr0]
      exact hr_gt.not_ge hr_le

/-- Countable discrete formula for `rvd`: on a countable measurable space with measurable
singletons, if `Phat` is finite and `∀ x, Phat {x} ≠ 0`, then
`rvd P Phat = ⨆ x, P {x} / Phat {x}`. -/
theorem rvd_eq_iSup_of_countable [Countable Ξ] [MeasurableSingletonClass Ξ]
    (P Phat : Measure Ξ) [IsFiniteMeasure Phat] (hpos : ∀ x : Ξ, Phat {x} ≠ 0) :
    rvd P Phat = ⨆ x : Ξ, P {x} / Phat {x} := by
  apply le_antisymm
  · rw [rvd_def]
    refine sInf_le fun E _ ↦ ?_
    calc
      P E = ∑' x : E, P {x.val} :=
        (tsum_measure_preimage_singleton (μ := P) E.to_countable
          (fun _ _ ↦ measurableSet_singleton _)).symm
      _ ≤ ∑' x : E, (⨆ y : Ξ, P {y} / Phat {y}) * Phat {x.val} := by
        refine tsum_le_tsum fun x ↦ ?_
        have hle := le_iSup (fun y : Ξ ↦ P {y} / Phat {y}) x.val
        calc
          P {x.val} = (P {x.val} / Phat {x.val}) * Phat {x.val} :=
            (ENNReal.div_mul_cancel (hpos x.val) (measure_ne_top Phat {x.val})).symm
          _ ≤ (⨆ y : Ξ, P {y} / Phat {y}) * Phat {x.val} := by gcongr
      _ = (⨆ y : Ξ, P {y} / Phat {y}) * ∑' x : E, Phat {x.val} := by
        rw [ENNReal.tsum_mul_left]
      _ = (⨆ y : Ξ, P {y} / Phat {y}) * Phat E := by
        congr 1
        exact tsum_measure_preimage_singleton (μ := Phat) E.to_countable
          (fun _ _ ↦ measurableSet_singleton _)
  · refine iSup_le fun x ↦ ?_
    rw [rvd_def]
    refine le_sInf fun M hM ↦ ?_
    exact ENNReal.div_le_of_le_mul (hM {x} (measurableSet_singleton x))

end RelativeVariationDistance

/-! ### 4. RVD Ambiguity Ball and Perturbed Risk Level -/

section RVDAmbiguityBall

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The **RVD ambiguity ball** of radius `M` centered at `Phat`: all probability measures `P`
satisfying `rvd P Phat ≤ ENNReal.ofReal M`. -/
def rvdAmbiguityBall (Phat : Measure Ξ) (M : ℝ) : Set (Measure Ξ) :=
  {P | IsProbabilityMeasure P ∧ rvd P Phat ≤ ENNReal.ofReal M}

theorem rvdAmbiguityBall_def (Phat : Measure Ξ) (M : ℝ) :
    rvdAmbiguityBall Phat M = {P | IsProbabilityMeasure P ∧ rvd P Phat ≤ ENNReal.ofReal M} := rfl

@[simp, grind =]
theorem mem_rvdAmbiguityBall_iff {Phat P : Measure Ξ} {M : ℝ} :
    P ∈ rvdAmbiguityBall Phat M ↔ IsProbabilityMeasure P ∧ rvd P Phat ≤ ENNReal.ofReal M :=
  Iff.rfl

/-- Nominal distribution `Phat` belongs to `rvdAmbiguityBall Phat M` whenever `1 ≤ M`. -/
theorem self_mem_rvdAmbiguityBall (Phat : Measure Ξ) [IsProbabilityMeasure Phat] {M : ℝ}
    (hM : 1 ≤ M) : Phat ∈ rvdAmbiguityBall Phat M := by
  refine ⟨inferInstance, ?_⟩
  rw [rvd_self]
  exact ENNReal.one_le_ofReal.mpr hM

/-- Event probability domination for members of `rvdAmbiguityBall Phat M`. -/
theorem measureReal_le_mul_of_mem_rvdAmbiguityBall {Phat P : Measure Ξ} [IsFiniteMeasure Phat]
    {M : ℝ} (hM : 0 ≤ M) (hP : P ∈ rvdAmbiguityBall Phat M) (E : Set Ξ) :
    P.real E ≤ M * Phat.real E := by
  have _ : IsProbabilityMeasure P := hP.1
  have hle : P ≤ ENNReal.ofReal M • Phat := (rvd_le_ofReal_iff P M).mp hP.2
  have hE_le : P E ≤ ENNReal.ofReal M * Phat E := hle E
  have hne : ENNReal.ofReal M * Phat E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Phat E)
  rw [Measure.real, Measure.real, ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hne hE_le

/-- The linear rescaling `ε ↦ ε / M` is an admissible perturbed risk level for
`rvdAmbiguityBall Phat M` whenever `1 ≤ M`. -/
theorem isPerturbedRiskLevel_rvd (Phat : Measure Ξ) [IsProbabilityMeasure Phat] {M : ℝ}
    (hM : 1 ≤ M) : IsPerturbedRiskLevel (rvdAmbiguityBall Phat M) Phat (fun ε ↦ ε / M) := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  intro ε hε
  refine ⟨⟨div_nonneg hε.1 hMpos.le, div_le_one_of_le₀ (hε.2.trans hM) hMpos.le⟩,
    fun E _ hE P hP ↦ ?_⟩
  calc
    P.real E ≤ M * Phat.real E :=
      measureReal_le_mul_of_mem_rvdAmbiguityBall hMpos.le hP E
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hE hMpos.le
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

private lemma rvdAmbiguityBall_witness_of_exists_measure_eq (Phat : Measure Ξ)
    [IsProbabilityMeasure Phat] {M ε α : ℝ} (hM : 1 ≤ M) (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    (hα : α ∈ prlSet (rvdAmbiguityBall Phat M) Phat ε) (hgt : ε / M < α)
    (hex : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ E : Set Ξ, MeasurableSet E ∧ Phat E = ENNReal.ofReal t) :
    False := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  let t : ℝ := min α ((ε + 1) / (2 * M))
  have hε_div_lt : ε / M < (ε + 1) / (2 * M) := by
    rw [div_lt_div_iff₀ hMpos (by positivity)]
    nlinarith [hε.2]
  have ht_gt : ε / M < t := lt_min hgt hε_div_lt
  have ht_pos : 0 < t := (div_nonneg hε.1 hMpos.le).trans_lt ht_gt
  have ht_le_α : t ≤ α := min_le_left _ _
  have hMt_lt_one : M * t < 1 := by
    have ht_le : t ≤ (ε + 1) / (2 * M) := min_le_right _ _
    have hMmul : M * t ≤ (ε + 1) / 2 := by
      calc
        M * t ≤ M * ((ε + 1) / (2 * M)) := mul_le_mul_of_nonneg_left ht_le hMpos.le
        _ = (ε + 1) / 2 := by field_simp [hMpos.ne']
    linarith [hε.2]
  have ht_lt_one : t < 1 := by nlinarith [ht_pos]
  obtain ⟨E, hEm, hPhatE⟩ := hex t ht_pos.le ht_lt_one.le
  have hPhat_real_E : Phat.real E = t := by
    rw [Measure.real, hPhatE, ENNReal.toReal_ofReal ht_pos.le]
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  have h1Mt_pos : 0 < 1 - M * t := sub_pos.mpr hMt_lt_one
  let c : ℝ := (1 - M * t) / (1 - t)
  have hc_nonneg : 0 ≤ c := div_nonneg h1Mt_pos.le h1t_pos.le
  have hc_le_M : c ≤ M := by
    rw [div_le_iff₀ h1t_pos]
    nlinarith
  classical
  let ρ : Ξ → ℝ := fun x ↦ if x ∈ E then M else c
  let P : Measure Ξ := Phat.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hPhat_compl : Phat Eᶜ = ENNReal.ofReal (1 - t) := by
    have hadd : Phat E + Phat Eᶜ = 1 := by
      rw [measure_add_measure_compl hEm, measure_univ]
    rw [hPhatE, add_comm] at hadd
    have h1 : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_add h1t_pos.le ht_pos.le, sub_add_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.trans h1.symm)
  have hPE : P E = ENNReal.ofReal (M * t) := by
    have hEq : Set.EqOn (fun x ↦ ENNReal.ofReal (ρ x)) (fun _ ↦ ENNReal.ofReal M) E :=
      fun x hx ↦ by simp [ρ, hx]
    rw [withDensity_apply _ hEm, setLIntegral_congr_fun hEm hEq, setLIntegral_const,
      hPhatE, ← ENNReal.ofReal_mul hMpos.le]
  have hPEc : P Eᶜ = ENNReal.ofReal (1 - M * t) := by
    have hEq : Set.EqOn (fun x ↦ ENNReal.ofReal (ρ x)) (fun _ ↦ ENNReal.ofReal c) Eᶜ :=
      fun x hx ↦ by dsimp only [ρ]; rw [ite_eq_right hx]
    rw [withDensity_apply _ hEm.compl, setLIntegral_congr_fun hEm.compl hEq, setLIntegral_const,
      hPhat_compl, ← ENNReal.ofReal_mul hc_nonneg]
    congr 1
    dsimp only [c]
    field_simp [h1t_pos.ne']
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [← measure_add_measure_compl hEm, hPE, hPEc,
      ← ENNReal.ofReal_add (mul_nonneg hMpos.le ht_pos.le) h1Mt_pos.le,
      add_sub_cancel, ENNReal.ofReal_one]
  have hP_rvd : rvd P Phat ≤ ENNReal.ofReal M := by
    rw [rvd_def]
    refine sInf_le fun F hF ↦ ?_
    rw [withDensity_apply _ hF]
    calc
      ∫⁻ x in F, ENNReal.ofReal (ρ x) ∂Phat ≤ ∫⁻ _ in F, ENNReal.ofReal M ∂Phat := by
        refine setLIntegral_mono_ae' hF (ae_of_all _ fun x _ ↦ ENNReal.ofReal_le_ofReal ?_)
        dsimp only [ρ]
        split_ifs
        · exact le_rfl
        · exact hc_le_M
      _ = ENNReal.ofReal M * Phat F := by simp
  have hP_mem : P ∈ rvdAmbiguityBall Phat M := ⟨hP_prob, hP_rvd⟩
  have hP_real_E : P.real E ≤ ε := hα.2 E hEm (hPhat_real_E.symm ▸ ht_le_α) P hP_mem
  have hP_real_E_eq : P.real E = M * t := by
    rw [Measure.real, hPE, ENNReal.toReal_ofReal (mul_nonneg hMpos.le ht_pos.le)]
  have hε_lt_Mt : ε < M * t := by
    calc
      ε = M * (ε / M) := (mul_div_cancel₀ ε hMpos.ne').symm
      _ < M * t := mul_lt_mul_of_pos_left ht_gt hMpos
  linarith

/-- Exact optimality of the RVD perturbed risk level `ε / M` for atomless standard Borel
probability measures and `ε ∈ [0, 1)`. -/
theorem isGreatest_prlSet_rvdAmbiguityBall (Phat : Measure Ξ) [IsProbabilityMeasure Phat]
    [StandardBorelSpace Ξ] [NullSingletonClass Phat] {M ε : ℝ} (hM : 1 ≤ M)
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest (prlSet (rvdAmbiguityBall Phat M) Phat ε) (ε / M) := by
  have hεIcc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  refine ⟨isPerturbedRiskLevel_rvd Phat hM ε hεIcc, fun α hα ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  refine rvdAmbiguityBall_witness_of_exists_measure_eq Phat hM hε hα hgt
    fun t ht0 ht1 ↦ ?_
  have hle : ENNReal.ofReal t ≤ Phat Set.univ := by
    rw [measure_univ]
    exact ENNReal.ofReal_le_one.mpr ht1
  obtain ⟨E, _, hEm, hPhatE⟩ :=
    Measure.exists_subset_measure_eq_of_nullSingleton Phat MeasurableSet.univ
      (measure_ne_top Phat _) hle
  exact ⟨E, hEm, hPhatE⟩

/-- Exact formula `perturbedRiskLevel (rvdAmbiguityBall Phat M) Phat ε = ε / M` for atomless
standard Borel probability measures and `ε ∈ [0, 1)`. -/
theorem perturbedRiskLevel_rvdAmbiguityBall (Phat : Measure Ξ) [IsProbabilityMeasure Phat]
    [StandardBorelSpace Ξ] [NullSingletonClass Phat] {M ε : ℝ} (hM : 1 ≤ M)
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    perturbedRiskLevel (rvdAmbiguityBall Phat M) Phat ε = ε / M :=
  (isGreatest_prlSet_rvdAmbiguityBall Phat hM hε).csSup_eq

/-- Exact optimality of `ε / M` for `rvdAmbiguityBall Phat M` on an arbitrary measurable space
when `Phat` is genuinely non-atomic and `ε ∈ [0, 1)`. -/
theorem isGreatest_prlSet_rvdAmbiguityBall_of_nonAtomic (Phat : Measure Ξ)
    [IsProbabilityMeasure Phat]
    (hnonatom : ∀ A : Set Ξ, MeasurableSet A → 0 < Phat A →
      ∃ B ⊆ A, MeasurableSet B ∧ 0 < Phat B ∧ Phat B < Phat A)
    {M ε : ℝ} (hM : 1 ≤ M) (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest (prlSet (rvdAmbiguityBall Phat M) Phat ε) (ε / M) := by
  have hεIcc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.le⟩
  refine ⟨isPerturbedRiskLevel_rvd Phat hM ε hεIcc, fun α hα ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  refine rvdAmbiguityBall_witness_of_exists_measure_eq Phat hM hε hα hgt
    fun t _ ht1 ↦ ?_
  have hle : ENNReal.ofReal t ≤ Phat Set.univ := by
    rw [measure_univ]
    exact ENNReal.ofReal_le_one.mpr ht1
  have : NoAtoms Phat := noAtoms_iff_forall_exists.mpr hnonatom
  obtain ⟨E, _, hEm, hPhatE⟩ :=
    NoAtoms.exists_measurable_subset_measure_eq MeasurableSet.univ hle
  exact ⟨E, hEm, hPhatE⟩

end RVDAmbiguityBall

/-! ### 5. Distributionally robust violation and randomized guarantees -/

section Guarantees

variable {X Ξ : Type*} [MeasurableSpace Ξ]

/-- **One-level PRL violation transfer**: if `εhat` is an admissible PRL for `(A, Phat)`, then
`violationProb Phat g x ≤ εhat ε` implies `violationProb P g x ≤ ε` for all `P ∈ A`. -/
theorem violationProb_le_of_isPerturbedRiskLevel {A : Set (Measure Ξ)} {Phat : Measure Ξ}
    {εhat : ℝ → ℝ} (hprl : IsPerturbedRiskLevel A Phat εhat) {g : X → Ξ → ℝ} {x : X} {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hm : MeasurableSet (violationEvent g x))
    (hviol : violationProb Phat g x ≤ εhat ε) :
    ∀ P ∈ A, violationProb P g x ≤ ε :=
  fun _ hP ↦ hprl.measureReal_le hε hm hviol hP

/-- Direct bridge to `IsDRJCCFeasible`: single-constraint measure-JCC feasibility under `Phat` at
risk level `εhat ε` implies `IsDRJCCFeasible A` at risk level `ε`. -/
theorem isDRJCCFeasible_of_isMeasureJCCFeasible_prl {A : Set (Measure Ξ)} {Phat : Measure Ξ}
    [IsProbabilityMeasure Phat] (hprob : ∀ P ∈ A, IsProbabilityMeasure P) {εhat : ℝ → ℝ}
    (hprl : IsPerturbedRiskLevel A Phat εhat) {g : X → Ξ → ℝ} {x : X} {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hm : MeasurableSet (violationEvent g x))
    (hfeas : IsMeasureJCCFeasible Phat (fun (_ : Fin 1) ↦ g) (εhat ε) x) :
    IsDRJCCFeasible A (fun (_ : Fin 1) ↦ g) ε x := by
  have hviol : violationProb Phat g x ≤ εhat ε :=
    (violationProb_le_iff_isMeasureJCCFeasible Phat g (εhat ε) x hm).mpr hfeas
  intro P hP
  have _ : IsProbabilityMeasure P := hprob P hP
  exact (violationProb_le_iff_isMeasureJCCFeasible P g ε x hm).mp
    (violationProb_le_of_isPerturbedRiskLevel hprl hε hm hviol P hP)

/-- **Two-level PRL finite-sample tail probability transfer**: under an admissible PRL `εhat`, a
nominal tail bound `(Phat^N).real {D | ε < violationProb Phat g (xHat D)} ≤ F ε` transfers to
`(Phat^N).real {D | ε < violationProb P g (xHat D)} ≤ F (εhat ε)` for every `P ∈ A`. -/
theorem prob_violationProb_gt_le_of_isPerturbedRiskLevel {N : ℕ} {A : Set (Measure Ξ)}
    {Phat : Measure Ξ} [IsProbabilityMeasure Phat] {εhat : ℝ → ℝ}
    (hprl : IsPerturbedRiskLevel A Phat εhat) {g : X → Ξ → ℝ} (xHat : (Fin N → Ξ) → X)
    {F : ℝ → ℝ}
    (hF : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      (Measure.pi fun _ : Fin N ↦ Phat).real {D | ε < violationProb Phat g (xHat D)} ≤ F ε)
    (hmeas : ∀ D, MeasurableSet (violationEvent g (xHat D))) {P : Measure Ξ} (hP : P ∈ A)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ Phat).real {D | ε < violationProb P g (xHat D)} ≤
      F (εhat ε) := by
  have hsub :
      {D | ε < violationProb P g (xHat D)} ⊆
        {D | εhat ε < violationProb Phat g (xHat D)} := by
    intro D hD
    by_contra hle
    simp only [Set.mem_ofPred_eq, not_lt] at hle
    exact hD.not_ge (violationProb_le_of_isPerturbedRiskLevel hprl hε (hmeas D) hle P hP)
  have hmono :
      (Measure.pi fun _ : Fin N ↦ Phat).real {D | ε < violationProb P g (xHat D)} ≤
        (Measure.pi fun _ : Fin N ↦ Phat).real {D | εhat ε < violationProb Phat g (xHat D)} :=
    measureReal_mono hsub (measure_ne_top _ _)
  exact hmono.trans (hF (εhat ε) (hprl.mem_Icc hε))

/-- **Layer-cake tail-bound expectation inequality**: if `V : Ω → ℝ` is measurable with values in
`[0, 1]` on a probability space `(Ω, μ)` and `μ.real {ω | ε < V ω} ≤ G ε` on `[0, 1]` for an
interval-integrable bound `G`, then `∫ ω, V ω ∂μ ≤ ∫ ε in (0 : ℝ)..1, G ε`. -/
theorem integral_le_intervalIntegral_of_measureReal_gt_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → ℝ} (hVmeas : Measurable V)
    (hV : ∀ ω, V ω ∈ Set.Icc (0 : ℝ) 1) {G : ℝ → ℝ} (hGint : IntervalIntegrable G volume 0 1)
    (hle : ∀ ε ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ε < V ω} ≤ G ε) :
    ∫ ω, V ω ∂μ ≤ ∫ ε in (0 : ℝ)..1, G ε := by
  have hVint : Integrable V μ :=
    Integrable.of_bound hVmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hV ω).1], (hV ω).2⟩)
  have hlayer : ∫ ω, V ω ∂μ = ∫ ε in Set.Ioi (0 : ℝ), μ.real {ω | ε < V ω} :=
    hVint.integral_eq_integral_meas_lt (ae_of_all _ fun ω ↦ (hV ω).1)
  have hcut :
      ∫ ε in Set.Ioi (0 : ℝ), μ.real {ω | ε < V ω} =
        ∫ ε in Set.Ioc (0 : ℝ) 1, μ.real {ω | ε < V ω} := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
      Ioc_subset_Ioi_self (Eventually.of_forall fun ε hε ↦ ?_)
    have hgt1 : 1 < ε := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hε
      exact hε.2 hε.1
    have hempty : {ω | ε < V ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hV ω).2.trans hgt1.le
    rw [hempty, measureReal_empty]
  have hanti : Antitone fun ε : ℝ ↦ μ.real {ω | ε < V ω} :=
    fun _ _ hab ↦ measureReal_mono (fun _ hω ↦ hab.trans_lt hω) (measure_ne_top μ _)
  have htail_int : IntervalIntegrable (fun ε ↦ μ.real {ω | ε < V ω}) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1 (ae_of_all _ fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨by linarith [measureReal_nonneg (μ := μ) (s := {ω | ε < V ω})], ?_⟩
    exact (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
  calc
    ∫ ω, V ω ∂μ = ∫ ε in Set.Ioc (0 : ℝ) 1, μ.real {ω | ε < V ω} := hlayer.trans hcut
    _ = ∫ ε in (0 : ℝ)..1, μ.real {ω | ε < V ω} :=
      (intervalIntegral.integral_of_le zero_le_one).symm
    _ ≤ ∫ ε in (0 : ℝ)..1, G ε := intervalIntegral.integral_mono_on zero_le_one htail_int hGint hle

/-- **One-level expected violation probability bound**: for any `P ∈ A` that is a probability
measure, the expected violation probability under `Phat^N` is bounded above by
`∫ ε in (0 : ℝ)..1, F (εhat ε)`. -/
theorem expectedViolationProb_le_integral {N : ℕ} {A : Set (Measure Ξ)} {Phat : Measure Ξ}
    [IsProbabilityMeasure Phat] {εhat : ℝ → ℝ} (hprl : IsPerturbedRiskLevel A Phat εhat)
    {g : X → Ξ → ℝ} (xHat : (Fin N → Ξ) → X) {F : ℝ → ℝ}
    (hF : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      (Measure.pi fun _ : Fin N ↦ Phat).real {D | ε < violationProb Phat g (xHat D)} ≤ F ε)
    (hmeas : ∀ D, MeasurableSet (violationEvent g (xHat D))) {P : Measure Ξ}
    [IsProbabilityMeasure P] (hP : P ∈ A)
    (hVmeas : Measurable fun D ↦ violationProb P g (xHat D))
    (hGint : IntervalIntegrable (fun ε ↦ F (εhat ε)) volume 0 1) :
    ∫ D, violationProb P g (xHat D) ∂(Measure.pi fun _ : Fin N ↦ Phat) ≤
      ∫ ε in (0 : ℝ)..1, F (εhat ε) :=
  integral_le_intervalIntegral_of_measureReal_gt_le (Measure.pi fun _ : Fin N ↦ Phat) hVmeas
    (fun D ↦ ⟨violationProb_nonneg P g (xHat D), violationProb_le_one P g (xHat D)⟩) hGint
    (fun _ hε ↦ prob_violationProb_gt_le_of_isPerturbedRiskLevel hprl xHat hF hmeas hP hε)

/-- **Integration-by-parts moment identity**: if `1 - G` has derivative `fhat` on `[0, 1]` with
`fhat` continuous on `[0, 1]`, then
`∫ ε in (0 : ℝ)..1, G ε = G 1 + ∫ ε in (0 : ℝ)..1, ε * fhat ε`. -/
theorem intervalIntegral_eq_add_integral_mul_deriv {G fhat : ℝ → ℝ}
    (hderiv : ∀ ε ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ 1 - G t) (fhat ε) ε)
    (hfhat : ContinuousOn fhat (Set.Icc (0 : ℝ) 1)) :
    ∫ ε in (0 : ℝ)..1, G ε = G 1 + ∫ ε in (0 : ℝ)..1, ε * fhat ε := by
  have hu : ∀ ε ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t) 1 ε :=
    fun ε _ ↦ hasDerivAt_id ε
  have hv : ∀ ε ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (-fhat ε) ε := by
    intro ε hε
    rw [Set.uIcc_of_le zero_le_one] at hε
    have hsub : HasDerivAt (fun t ↦ 1 - (1 - G t)) (0 - fhat ε) ε :=
      (hasDerivAt_const ε 1).sub (hderiv ε hε)
    simpa only [sub_sub_cancel, zero_sub] using hsub
  have hfhat_int : IntervalIntegrable fhat volume 0 1 :=
    hfhat.intervalIntegrable_of_Icc zero_le_one
  have hv' : IntervalIntegrable (fun ε ↦ -fhat ε) volume 0 1 := hfhat_int.neg
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv intervalIntegrable_const hv'
  have hmul :
      ∫ ε in (0 : ℝ)..1, ε * (-fhat ε) = -∫ ε in (0 : ℝ)..1, ε * fhat ε := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  have hGint : ∫ ε in (0 : ℝ)..1, (1 : ℝ) * G ε = ∫ ε in (0 : ℝ)..1, G ε := by
    simp_rw [one_mul]
  rw [hmul, hGint] at hibp
  linarith

/-- **One-level expected violation probability bound via integration by parts**: when
`ε ↦ 1 - F (εhat ε)` has continuous derivative `fhat` on `[0, 1]`,
`∫ D, violationProb P g (xHat D) ∂(Phat^N) ≤ F (εhat 1) + ∫ ε in (0 : ℝ)..1, ε * fhat ε`. -/
theorem expectedViolationProb_le_add_integral_deriv {N : ℕ} {A : Set (Measure Ξ)}
    {Phat : Measure Ξ} [IsProbabilityMeasure Phat] {εhat : ℝ → ℝ}
    (hprl : IsPerturbedRiskLevel A Phat εhat) {g : X → Ξ → ℝ} (xHat : (Fin N → Ξ) → X)
    {F fhat : ℝ → ℝ}
    (hF : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      (Measure.pi fun _ : Fin N ↦ Phat).real {D | ε < violationProb Phat g (xHat D)} ≤ F ε)
    (hmeas : ∀ D, MeasurableSet (violationEvent g (xHat D))) {P : Measure Ξ}
    [IsProbabilityMeasure P] (hP : P ∈ A)
    (hVmeas : Measurable fun D ↦ violationProb P g (xHat D))
    (hderiv : ∀ ε ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ 1 - F (εhat t)) (fhat ε) ε)
    (hfhat : ContinuousOn fhat (Set.Icc (0 : ℝ) 1)) :
    ∫ D, violationProb P g (xHat D) ∂(Measure.pi fun _ : Fin N ↦ Phat) ≤
      F (εhat 1) + ∫ ε in (0 : ℝ)..1, ε * fhat ε := by
  have hcont : ContinuousOn (fun ε ↦ F (εhat ε)) (Set.Icc (0 : ℝ) 1) := fun ε hε ↦ by
    have hc : ContinuousWithinAt (fun t ↦ 1 - F (εhat t)) (Set.Icc (0 : ℝ) 1) ε :=
      (hderiv ε hε).continuousAt.continuousWithinAt
    have hsub : ContinuousWithinAt (fun t ↦ 1 - (1 - F (εhat t))) (Set.Icc (0 : ℝ) 1) ε :=
      continuousWithinAt_const.sub hc
    simpa only [sub_sub_cancel] using hsub
  have hGint : IntervalIntegrable (fun ε ↦ F (εhat ε)) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  exact (expectedViolationProb_le_integral hprl xHat hF hmeas hP hVmeas hGint).trans_eq
    (intervalIntegral_eq_add_integral_mul_deriv hderiv hfhat)

end Guarantees

/-! ### 6. Nontrivial witnesses and sharpness checks -/

section Witnesses

/-- Non-degenerate real witness on `([0, 1], volume)`: the exact PRL for `rvdAmbiguityBall Phat 2`
at `ε = 1 / 4` equals `1 / 8`, and any threshold constraint with nominal violation `≤ 1 / 8`
achieves distributionally robust single-constraint JCC feasibility at `ε = 1 / 4`. -/
theorem exists_prl_rvd_real_witness :
    let Phat : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let g : ℝ → ℝ → ℝ := fun x δ ↦ δ - x
    IsProbabilityMeasure Phat ∧
      perturbedRiskLevel (rvdAmbiguityBall Phat 2) Phat (1 / 4) = 1 / 8 ∧
      IsDRJCCFeasible (rvdAmbiguityBall Phat 2) (fun (_ : Fin 1) ↦ g) (1 / 4) (7 / 8) ∧
      ¬ IsDRJCCFeasible (rvdAmbiguityBall Phat 2) (fun (_ : Fin 1) ↦ g) (1 / 4) (1 / 2) := by
  intro Phat g
  have hprob : IsProbabilityMeasure Phat :=
    ⟨by simp [Phat, Real.volume_Icc]⟩
  have hprl : perturbedRiskLevel (rvdAmbiguityBall Phat 2) Phat (1 / 4) = 1 / 8 := by
    have heq := perturbedRiskLevel_rvdAmbiguityBall Phat (M := 2) (ε := 1 / 4)
      (by norm_num) ⟨by norm_num, by norm_num⟩
    have h48 : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
    rwa [h48] at heq
  have hm_fun : ∀ x : ℝ, MeasurableSet (violationEvent g x) := fun x ↦
    measurableSet_violationEvent g x (measurable_id.sub measurable_const)
  have h78 : IsDRJCCFeasible (rvdAmbiguityBall Phat 2) (fun (_ : Fin 1) ↦ g) (1 / 4) (7 / 8) := by
    refine isDRJCCFeasible_of_isMeasureJCCFeasible_prl
      (fun _ hP ↦ (mem_rvdAmbiguityBall_iff.mp hP).1)
      (isPerturbedRiskLevel_rvd Phat (by norm_num)) ⟨by norm_num, by norm_num⟩ (hm_fun (7 / 8)) ?_
    rw [← violationProb_le_iff_isMeasureJCCFeasible Phat g ((1 / 4 : ℝ) / 2) (7 / 8)
      (hm_fun (7 / 8)), violationProb_def]
    have hset : violationEvent g (7 / 8) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (7 / 8 : ℝ) 1 := by
      ext δ
      simp [g, mem_Ioc, mem_Icc, sub_pos]
      grind
    rw [Measure.real, Measure.restrict_apply (hm_fun (7 / 8)), hset, Real.volume_Ioc]
    norm_num
  have hnot :
      ¬ IsDRJCCFeasible (rvdAmbiguityBall Phat 2) (fun (_ : Fin 1) ↦ g) (1 / 4) (1 / 2) := by
    intro hfeas
    have hPhat_feas := hfeas Phat (self_mem_rvdAmbiguityBall Phat (by norm_num))
    rw [← violationProb_le_iff_isMeasureJCCFeasible Phat g (1 / 4) (1 / 2) (hm_fun (1 / 2)),
      violationProb_def] at hPhat_feas
    have hset : violationEvent g (1 / 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2 : ℝ) 1 := by
      ext δ
      simp [g, mem_Ioc, mem_Icc, sub_pos]
      grind
    rw [Measure.real, Measure.restrict_apply (hm_fun (1 / 2)), hset, Real.volume_Ioc]
      at hPhat_feas
    norm_num at hPhat_feas
  exact ⟨hprob, hprl, h78, hnot⟩

/-- Discrete witness on `Bool`: with `Phat = (1 / 3) δ_true + (2 / 3) δ_false` (atomic),
`M = 2`, and `ε = 1 / 2`, we have
`1 / 3 ≤ perturbedRiskLevel (rvdAmbiguityBall Phat 2) Phat (1 / 2)`
while `ε / M = 1 / 4 < 1 / 3`, demonstrating that atomlessness is necessary in
`isGreatest_prlSet_rvdAmbiguityBall`. -/
theorem exists_atomic_prl_strict_gt_witness :
    let Phat : Measure Bool :=
      ENNReal.ofReal (1 / 3) • Measure.dirac true + ENNReal.ofReal (2 / 3) • Measure.dirac false
    IsProbabilityMeasure Phat ∧
      (1 / 4 : ℝ) < perturbedRiskLevel (rvdAmbiguityBall Phat 2) Phat (1 / 2) := by
  intro Phat
  have h13 : ENNReal.ofReal (1 / 3) + ENNReal.ofReal (2 / 3) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hprob : IsProbabilityMeasure Phat := ⟨by
    simp only [Phat, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ,
      indicator_univ, Pi.one_apply, mul_one]
    exact h13⟩
  have hmem : (1 / 4 : ℝ) < 7 / 24 := by norm_num
  have h724 : (7 / 24 : ℝ) ∈ prlSet (rvdAmbiguityBall Phat 2) Phat (1 / 2) := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun E _ hE P _ ↦ ?_⟩
    have hE_empty : E = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := ne_empty_iff_nonempty.mp hne
      have hb_ge : (1 / 3 : ℝ) ≤ Phat.real {b} := by
        cases b
        · simp only [Phat, Measure.real, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_singleton false), mem_singleton_iff,
            Bool.true_eq_false, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
            Pi.one_apply, mul_zero, mul_one, zero_add]
          rw [ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        · simp only [Phat, Measure.real, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_singleton true), mem_singleton_iff,
            Bool.false_eq_true, not_false_eq_true, indicator_of_mem, indicator_of_notMem,
            Pi.one_apply, mul_one, mul_zero, add_zero]
          rw [ENNReal.toReal_ofReal (by norm_num)]
      have hle : Phat.real {b} ≤ Phat.real E :=
        measureReal_mono (singleton_subset_iff.mpr hb) (measure_ne_top Phat E)
      linarith
    rw [hE_empty, measureReal_empty]
    norm_num
  exact ⟨hprob, hmem.trans_le (le_csSup (bddAbove_prlSet _ _ _) h724)⟩

/-- Continuous density witness on `ℝ` using `rvd_withDensity_eq_iSup_of_continuous` alongside a
mutually singular `rvd = ⊤` witness on `Bool`. -/
theorem exists_rvd_witness :
    (∃ μ : Measure ℝ, ∃ f fhat : ℝ → ℝ,
      Continuous f ∧ Continuous fhat ∧ (∀ x, 0 < fhat x) ∧
      IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (fhat x)) ∧
      rvd (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (fhat x)) = 2) ∧
    (∃ P Phat : Measure Bool, IsProbabilityMeasure P ∧ IsProbabilityMeasure Phat ∧
      rvd P Phat = ⊤) := by
  refine ⟨?_, ?_⟩
  · let fhat : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
    let f : ℝ → ℝ := fun x ↦ (1 + (1 + x ^ 2)⁻¹) * (1 + x ^ 2)⁻¹
    have hfhat_pos : ∀ x : ℝ, 0 < fhat x := fun x ↦ inv_pos.mpr (by positivity)
    have hfhat_cont : Continuous fhat :=
      Continuous.inv₀ (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity
    have hf_cont : Continuous f := (continuous_const.add hfhat_cont).mul hfhat_cont
    have hfin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (fhat x)) :=
      isFiniteMeasure_withDensity (Integrable.lintegral_lt_top integrable_inv_one_add_sq).ne
    have hrvd : rvd (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (fhat x)) = 2 := by
      rw [rvd_withDensity_eq_iSup_of_continuous volume hf_cont hfhat_cont hfhat_pos hfin]
      apply le_antisymm
      · refine iSup_le fun x ↦ ?_
        have hdiv : f x / fhat x = 1 + (1 + x ^ 2)⁻¹ :=
          mul_div_cancel_right₀ _ (hfhat_pos x).ne'
        rw [hdiv]
        have hle2 : 1 + (1 + x ^ 2)⁻¹ ≤ (2 : ℝ) := by
          have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
          have hinv : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
          linarith
        simpa using ENNReal.ofReal_le_ofReal hle2
      · refine le_iSup_of_le 0 ?_
        simp only [f, fhat]
        norm_num
    exact ⟨volume, f, fhat, hf_cont, hfhat_cont, hfhat_pos, hfin, hrvd⟩
  · refine ⟨Measure.dirac true, Measure.dirac false, inferInstance, inferInstance, ?_⟩
    refine rvd_eq_top_of_not_ac fun hAC ↦ ?_
    have h0 : (Measure.dirac false : Measure Bool) {true} = 0 := by simp
    have h1 := hAC h0
    simp at h1

end Witnesses

end ChanceConstrained
