module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Statistics.Classification.RocAuc
public import Mathlib.Probability.ConditionalProbability

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

/-!
# Inter-Rater Agreement, Cohen's Kappa, Youden's Index, and Total-Variation Bridges

Measure-theoretic inter-rater agreement, Cohen's $\kappa$, binary classification confusion
rates, Youden's $J$ statistic, and exact bridges to normalized total-variation distance
`ProbabilityTheory.probTvDist` and distributional ROC-AUC `ProbabilityTheory.distributionalAuc`:

1. **Observed agreement, chance agreement, and Cohen's $\kappa$**
   (`ProbabilityTheory.observedAgreement`, `ProbabilityTheory.chanceAgreement`,
   `ProbabilityTheory.cohenKappa`): diagonal probabilities under a joint measure `P` on `ι × ι`
   and the product of its marginals `P.fst.prod P.snd`, finite diagonal sum expansions, `[0, 1]`
   bounds, vanishing on product measures (`cohenKappa_prod`), and upper bound `cohenKappa_le_one`.
2. **Total-variation bounds for agreement and Cohen's $\kappa$**
   (`ProbabilityTheory.abs_observedAgreement_sub_chanceAgreement_le_probTvDist`,
   `ProbabilityTheory.one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist`,
   `ProbabilityTheory.abs_cohenKappa_le_probTvDist_div`): sharp non-asymptotic bounds comparing
   `|observedAgreement P - chanceAgreement P|` and `|cohenKappa P|` with
   `probTvDist P (P.fst.prod P.snd)` (along with half-scaled corollaries).
3. **Binary confusion rates, Youden's $J$, TV identity, and AUC bridge**
   (`ProbabilityTheory.binaryTpr`, `ProbabilityTheory.binaryTnr`, `ProbabilityTheory.binaryFpr`,
   `ProbabilityTheory.youdenJ`, `ProbabilityTheory.probTvDist_bool_prod_eq`,
   `ProbabilityTheory.probTvDist_bool_prod_eq_half_abs_youdenJ`,
   `ProbabilityTheory.distributionalAuc_boolCond_eq`): exact `Bool × Bool` confusion table
   identities, the exact `probTvDist` factorization `2 * P.fst.real {true} * P.fst.real {false} *
   |youdenJ P|`, the balanced specialization `|youdenJ P| / 2`, and the conditional-score AUC
   identity `distributionalAuc P₁ P₀ = (1 + youdenJ P) / 2`.

## Main declarations

- `ProbabilityTheory.observedAgreement`, `ProbabilityTheory.observedAgreement_def`,
  `ProbabilityTheory.observedAgreement_eq_sum`, `ProbabilityTheory.observedAgreement_mem_Icc`.
- `ProbabilityTheory.chanceAgreement`, `ProbabilityTheory.chanceAgreement_def`,
  `ProbabilityTheory.chanceAgreement_eq_sum`, `ProbabilityTheory.chanceAgreement_mem_Icc`.
- `ProbabilityTheory.cohenKappa`, `ProbabilityTheory.cohenKappa_def`,
  `ProbabilityTheory.cohenKappa_prod`, `ProbabilityTheory.cohenKappa_le_one`,
  `ProbabilityTheory.cohenKappa_eq_one_iff`.
- `ProbabilityTheory.abs_observedAgreement_sub_chanceAgreement_le_probTvDist`,
  `ProbabilityTheory.abs_observedAgreement_sub_chanceAgreement_div_two_le_probTvDist`,
  `ProbabilityTheory.one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist`,
  `ProbabilityTheory.half_mul_one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist`,
  `ProbabilityTheory.abs_cohenKappa_le_probTvDist_div`,
  `ProbabilityTheory.abs_cohenKappa_le_two_mul_probTvDist_div`.
- `ProbabilityTheory.binaryTpr`, `ProbabilityTheory.binaryTnr`, `ProbabilityTheory.binaryFpr`,
  `ProbabilityTheory.binaryFpr_eq_one_sub_binaryTnr`, `ProbabilityTheory.youdenJ`,
  `ProbabilityTheory.youdenJ_eq_binaryTpr_sub_binaryFpr`, `ProbabilityTheory.youdenJ_mem_Icc`,
  `ProbabilityTheory.youdenJ_prod`.
- `ProbabilityTheory.probTvDist_bool_prod_eq`,
  `ProbabilityTheory.abs_observedAgreement_sub_chanceAgreement_bool_eq`,
  `ProbabilityTheory.probTvDist_bool_prod_eq_half_abs_youdenJ`,
  `ProbabilityTheory.probTvDist_bool_prod_eq_half_youdenJ`,
  `ProbabilityTheory.distributionalAuc_boolCond_eq`,
  `ProbabilityTheory.youdenJ_eq_two_mul_distributionalAuc_boolCond_sub_half`.

## References

* Zachary Robertson, Sanmi Koyejo, *Let's Measure Information Step-by-Step: AI-Based Evaluation
  Beyond Vibes*, arXiv:2508.05469 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### Observed agreement, chance agreement, and Cohen's kappa -/

section AgreementAndKappa

variable {ι : Type*} [MeasurableSpace ι]

/-- Observed agreement probability `P.real {p : ι × ι | p.1 = p.2}` for a joint measure `P` on
`ι × ι`. -/
noncomputable def observedAgreement (P : Measure (ι × ι)) : ℝ :=
  P.real {p : ι × ι | p.1 = p.2}

/-- Unfolding formula for `observedAgreement`. -/
theorem observedAgreement_def (P : Measure (ι × ι)) :
    observedAgreement P = P.real {p : ι × ι | p.1 = p.2} := by
  rfl

/-- Observed agreement vanishes for the zero measure. -/
@[simp, grind =]
theorem observedAgreement_zero : observedAgreement (0 : Measure (ι × ι)) = 0 := by
  simp [observedAgreement_def]

/-- `observedAgreement` is nonnegative. -/
theorem observedAgreement_nonneg (P : Measure (ι × ι)) : 0 ≤ observedAgreement P :=
  measureReal_nonneg

/-- For a probability measure `P`, `observedAgreement P ≤ 1`. -/
theorem observedAgreement_le_one (P : Measure (ι × ι)) [IsProbabilityMeasure P] :
    observedAgreement P ≤ 1 := by
  rw [observedAgreement_def]
  exact measureReal_le_one

/-- For a probability measure `P`, `observedAgreement P ∈ [0, 1]`. -/
theorem observedAgreement_mem_Icc (P : Measure (ι × ι)) [IsProbabilityMeasure P] :
    observedAgreement P ∈ Set.Icc 0 1 :=
  ⟨observedAgreement_nonneg P, observedAgreement_le_one P⟩

/-- Chance agreement probability `(P.fst.prod P.snd).real {p : ι × ι | p.1 = p.2}` under the
independent product coupling of the marginals of `P`. -/
noncomputable def chanceAgreement (P : Measure (ι × ι)) : ℝ :=
  (P.fst.prod P.snd).real {p : ι × ι | p.1 = p.2}

/-- Unfolding formula for `chanceAgreement`. -/
theorem chanceAgreement_def (P : Measure (ι × ι)) :
    chanceAgreement P = (P.fst.prod P.snd).real {p : ι × ι | p.1 = p.2} := by
  rfl

/-- Chance agreement vanishes for the zero measure. -/
@[simp, grind =]
theorem chanceAgreement_zero : chanceAgreement (0 : Measure (ι × ι)) = 0 := by
  simp [chanceAgreement_def]

/-- Chance agreement equals observed agreement on any product of probability measures
`μ.prod ν`. -/
@[simp, grind =]
theorem chanceAgreement_prod (μ ν : Measure ι) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    chanceAgreement (μ.prod ν) = observedAgreement (μ.prod ν) := by
  rw [chanceAgreement_def, observedAgreement_def, Measure.fst_prod, Measure.snd_prod]

/-- `chanceAgreement` is nonnegative. -/
theorem chanceAgreement_nonneg (P : Measure (ι × ι)) : 0 ≤ chanceAgreement P :=
  measureReal_nonneg

/-- For a probability measure `P`, `chanceAgreement P ≤ 1`. -/
theorem chanceAgreement_le_one (P : Measure (ι × ι)) [IsProbabilityMeasure P] :
    chanceAgreement P ≤ 1 := by
  rw [chanceAgreement_def]
  exact measureReal_le_one

/-- For a probability measure `P`, `chanceAgreement P ∈ [0, 1]`. -/
theorem chanceAgreement_mem_Icc (P : Measure (ι × ι)) [IsProbabilityMeasure P] :
    chanceAgreement P ∈ Set.Icc 0 1 :=
  ⟨chanceAgreement_nonneg P, chanceAgreement_le_one P⟩

/-- Cohen's kappa coefficient `(observedAgreement P - chanceAgreement P) / (1 - chanceAgreement P)`
for a joint measure `P` on `ι × ι` (taking the value `0` when `chanceAgreement P = 1`). -/
noncomputable def cohenKappa (P : Measure (ι × ι)) : ℝ :=
  (observedAgreement P - chanceAgreement P) / (1 - chanceAgreement P)

/-- Unfolding formula for `cohenKappa`. -/
theorem cohenKappa_def (P : Measure (ι × ι)) :
    cohenKappa P = (observedAgreement P - chanceAgreement P) / (1 - chanceAgreement P) := by
  rfl

/-- Cohen's kappa vanishes for the zero measure. -/
@[simp, grind =]
theorem cohenKappa_zero : cohenKappa (0 : Measure (ι × ι)) = 0 := by
  simp [cohenKappa_def]

/-- Cohen's kappa vanishes on any product of two probability measures `μ.prod ν`. -/
@[simp, grind =]
theorem cohenKappa_prod (μ ν : Measure ι) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cohenKappa (μ.prod ν) = 0 := by
  rw [cohenKappa_def, chanceAgreement_prod, sub_self, zero_div]

/-- For a probability measure `P` with `chanceAgreement P < 1`, `cohenKappa P ≤ 1`. -/
theorem cohenKappa_le_one (P : Measure (ι × ι)) [IsProbabilityMeasure P]
    (h : chanceAgreement P < 1) : cohenKappa P ≤ 1 := by
  rw [cohenKappa_def, div_le_one (sub_pos.mpr h)]
  linarith [observedAgreement_le_one P]

/-- For a measure `P` with `chanceAgreement P < 1`, `cohenKappa P = 1` if and only if
`observedAgreement P = 1`. -/
theorem cohenKappa_eq_one_iff (P : Measure (ι × ι))
    (h : chanceAgreement P < 1) : cohenKappa P = 1 ↔ observedAgreement P = 1 := by
  rw [cohenKappa_def, div_eq_one_iff_eq (sub_pos.mpr h).ne']
  constructor <;> intro heq <;> linarith

end AgreementAndKappa

/-! ### Diagonal decompositions and total-variation bounds -/

section FiniteDiagonalSums

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma measureReal_diagonal_eq_sum (μ : Measure (ι × ι)) [IsFiniteMeasure μ] :
    μ.real {p : ι × ι | p.1 = p.2} = ∑ i : ι, μ.real {(i, i)} := by
  have hunion :
      {p : ι × ι | p.1 = p.2} =
        ⋃ i ∈ (Finset.univ : Finset ι), ({(i, i)} : Set (ι × ι)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) fun i ↦ ({(i, i)} : Set (ι × ι)) :=
    fun i _ j _ hij ↦ by simp [hij]
  have hmeas : ∀ i ∈ (Finset.univ : Finset ι), MeasurableSet ({(i, i)} : Set (ι × ι)) := by
    intro i _
    rw [← Set.singleton_prod_singleton]
    exact (measurableSet_singleton i).prod (measurableSet_singleton i)
  rw [hunion, measureReal_biUnion_finset hdisj hmeas]

/-- Diagonal sum formula for `observedAgreement` of a finite measure on `ι × ι`. -/
theorem observedAgreement_eq_sum (P : Measure (ι × ι)) [IsFiniteMeasure P] :
    observedAgreement P = ∑ i : ι, P.real {(i, i)} := by
  rw [observedAgreement_def, measureReal_diagonal_eq_sum]

/-- Diagonal product-marginal sum formula for `chanceAgreement` of a finite measure on `ι × ι`. -/
theorem chanceAgreement_eq_sum (P : Measure (ι × ι)) [IsFiniteMeasure P] :
    chanceAgreement P = ∑ i : ι, P.fst.real {i} * P.snd.real {i} := by
  rw [chanceAgreement_def, measureReal_diagonal_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod]

end FiniteDiagonalSums

section AgreementTvBounds

variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma measurableSet_diagonal_prod :
    MeasurableSet {p : ι × ι | p.1 = p.2} := by
  have heq : {p : ι × ι | p.1 = p.2} = ⋃ i : ι, ({i} ×ˢ {i} : Set (ι × ι)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (measurableSet_singleton i)

/-- Sharp total-variation bound for the discrepancy between observed and chance agreement:
`|observedAgreement P - chanceAgreement P| ≤ probTvDist P (P.fst.prod P.snd)`. -/
theorem abs_observedAgreement_sub_chanceAgreement_le_probTvDist (P : Measure (ι × ι))
    [IsProbabilityMeasure P] :
    |observedAgreement P - chanceAgreement P| ≤ probTvDist P (P.fst.prod P.snd) := by
  rw [observedAgreement_def, chanceAgreement_def]
  exact abs_measureReal_sub_le_probTvDist P (P.fst.prod P.snd) measurableSet_diagonal_prod

/-- Half-scaled total-variation bound for the discrepancy between observed and chance agreement:
`|observedAgreement P - chanceAgreement P| / 2 ≤ probTvDist P (P.fst.prod P.snd)`. -/
theorem abs_observedAgreement_sub_chanceAgreement_div_two_le_probTvDist (P : Measure (ι × ι))
    [IsProbabilityMeasure P] :
    |observedAgreement P - chanceAgreement P| / 2 ≤ probTvDist P (P.fst.prod P.snd) := by
  have h := abs_observedAgreement_sub_chanceAgreement_le_probTvDist P
  linarith [abs_nonneg (observedAgreement P - chanceAgreement P)]

/-- Total-variation bound for Cohen's kappa weighted by `1 - chanceAgreement P`:
`(1 - chanceAgreement P) * |cohenKappa P| ≤ probTvDist P (P.fst.prod P.snd)`. -/
theorem one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist (P : Measure (ι × ι))
    [IsProbabilityMeasure P] :
    (1 - chanceAgreement P) * |cohenKappa P| ≤ probTvDist P (P.fst.prod P.snd) := by
  by_cases h : chanceAgreement P = 1
  · simp [h, probTvDist_nonneg]
  · have hpos : 0 < 1 - chanceAgreement P :=
      sub_pos.mpr (lt_of_le_of_ne (chanceAgreement_le_one P) h)
    rw [cohenKappa_def, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
    exact abs_observedAgreement_sub_chanceAgreement_le_probTvDist P

/-- Half-scaled total-variation bound for Cohen's kappa weighted by `1 - chanceAgreement P`:
`(1 / 2) * (1 - chanceAgreement P) * |cohenKappa P| ≤ probTvDist P (P.fst.prod P.snd)`. -/
theorem half_mul_one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist (P : Measure (ι × ι))
    [IsProbabilityMeasure P] :
    (1 / 2 : ℝ) * (1 - chanceAgreement P) * |cohenKappa P| ≤ probTvDist P (P.fst.prod P.snd) := by
  have h1 := one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist P
  have hnn : 0 ≤ (1 - chanceAgreement P) * |cohenKappa P| :=
    mul_nonneg (sub_nonneg.mpr (chanceAgreement_le_one P)) (abs_nonneg _)
  rw [mul_assoc]
  linarith

/-- When `chanceAgreement P < 1`, Cohen's kappa is bounded in magnitude by
`probTvDist P (P.fst.prod P.snd) / (1 - chanceAgreement P)`. -/
theorem abs_cohenKappa_le_probTvDist_div (P : Measure (ι × ι)) [IsProbabilityMeasure P]
    (h : chanceAgreement P < 1) :
    |cohenKappa P| ≤ probTvDist P (P.fst.prod P.snd) / (1 - chanceAgreement P) := by
  rw [le_div_iff₀ (sub_pos.mpr h), mul_comm]
  exact one_sub_chanceAgreement_mul_abs_cohenKappa_le_probTvDist P

/-- When `chanceAgreement P < 1`, Cohen's kappa is bounded in magnitude by
`2 * probTvDist P (P.fst.prod P.snd) / (1 - chanceAgreement P)`. -/
theorem abs_cohenKappa_le_two_mul_probTvDist_div (P : Measure (ι × ι)) [IsProbabilityMeasure P]
    (h : chanceAgreement P < 1) :
    |cohenKappa P| ≤ 2 * probTvDist P (P.fst.prod P.snd) / (1 - chanceAgreement P) := by
  have h1 := abs_cohenKappa_le_probTvDist_div P h
  have hnn : 0 ≤ probTvDist P (P.fst.prod P.snd) / (1 - chanceAgreement P) :=
    div_nonneg (probTvDist_nonneg _ _) (sub_pos.mpr h).le
  have h2 : probTvDist P (P.fst.prod P.snd) / (1 - chanceAgreement P) ≤
      2 * probTvDist P (P.fst.prod P.snd) / (1 - chanceAgreement P) := by
    rw [mul_div_assoc]; linarith
  exact h1.trans h2

end AgreementTvBounds

/-! ### Binary confusion rates, Youden's J, TV identity, and AUC bridge -/

section BinaryClassification

/-- Binary true positive rate (sensitivity) of a joint measure `P` on `Bool × Bool`, where the
first coordinate is the ground-truth label and the second coordinate is the binary prediction. -/
noncomputable def binaryTpr (P : Measure (Bool × Bool)) : ℝ :=
  P.real {(true, true)} / P.fst.real {true}

/-- Unfolding formula for `binaryTpr`. -/
theorem binaryTpr_def (P : Measure (Bool × Bool)) :
    binaryTpr P = P.real {(true, true)} / P.fst.real {true} := by
  rfl

/-- Binary true negative rate (specificity) of a joint measure `P` on `Bool × Bool`. -/
noncomputable def binaryTnr (P : Measure (Bool × Bool)) : ℝ :=
  P.real {(false, false)} / P.fst.real {false}

/-- Unfolding formula for `binaryTnr`. -/
theorem binaryTnr_def (P : Measure (Bool × Bool)) :
    binaryTnr P = P.real {(false, false)} / P.fst.real {false} := by
  rfl

/-- Binary false positive rate (`1 - specificity`) of a joint measure `P` on `Bool × Bool`. -/
noncomputable def binaryFpr (P : Measure (Bool × Bool)) : ℝ :=
  P.real {(false, true)} / P.fst.real {false}

/-- Unfolding formula for `binaryFpr`. -/
theorem binaryFpr_def (P : Measure (Bool × Bool)) :
    binaryFpr P = P.real {(false, true)} / P.fst.real {false} := by
  rfl

/-- Youden's $J$ statistic `binaryTpr P + binaryTnr P - 1` of a joint measure `P` on
`Bool × Bool`. -/
noncomputable def youdenJ (P : Measure (Bool × Bool)) : ℝ :=
  binaryTpr P + binaryTnr P - 1

/-- Unfolding formula for `youdenJ`. -/
theorem youdenJ_def (P : Measure (Bool × Bool)) :
    youdenJ P = binaryTpr P + binaryTnr P - 1 := by
  rfl

private lemma bool_fst_preimage_eq (a : Bool) :
    Prod.fst ⁻¹' {a} = ({(a, true)} : Set (Bool × Bool)) ∪ {(a, false)} := by
  ext ⟨x, y⟩
  cases y <;> simp

private lemma bool_snd_preimage_eq (b : Bool) :
    Prod.snd ⁻¹' {b} = ({(true, b)} : Set (Bool × Bool)) ∪ {(false, b)} := by
  ext ⟨x, y⟩
  cases x <;> simp

private lemma bool_fst_apply_eq (P : Measure (Bool × Bool)) (a : Bool) :
    P.fst {a} = P {(a, true)} + P {(a, false)} := by
  rw [Measure.fst_apply (measurableSet_singleton a), bool_fst_preimage_eq a, measure_union]
  · simp
  · exact (measurableSet_singleton (a, false))

private lemma bool_fst_real_eq_of_ne_top (P : Measure (Bool × Bool)) (a : Bool)
    (hfin : P.fst {a} ≠ ∞) :
    P.fst.real {a} = P.real {(a, true)} + P.real {(a, false)} := by
  have hsum : P {(a, true)} + P {(a, false)} ≠ ∞ := (bool_fst_apply_eq P a) ▸ hfin
  rw [measureReal_def, bool_fst_apply_eq,
    ENNReal.toReal_add (ENNReal.add_ne_top.mp hsum).1 (ENNReal.add_ne_top.mp hsum).2]
  rfl

private lemma bool_snd_real_eq (P : Measure (Bool × Bool)) [IsFiniteMeasure P] (b : Bool) :
    P.snd.real {b} = P.real {(true, b)} + P.real {(false, b)} := by
  rw [measureReal_def, Measure.snd_apply (measurableSet_singleton b), bool_snd_preimage_eq b,
    measure_union (by simp) (measurableSet_singleton (false, b)),
    ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
  rfl

private lemma bool_singleton_div_fst_le_one (P : Measure (Bool × Bool)) (a b : Bool) :
    P.real {(a, b)} / P.fst.real {a} ≤ 1 := by
  by_cases h0 : P.fst.real {a} = 0
  · simp [h0]
  · have hfin : P.fst {a} ≠ ∞ := fun htop ↦ h0 (by simp [measureReal_def, htop])
    have hpos : 0 < P.fst.real {a} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos, bool_fst_real_eq_of_ne_top P a hfin]
    cases b <;> linarith [measureReal_nonneg (μ := P) (s := {(a, true)}),
      measureReal_nonneg (μ := P) (s := {(a, false)})]

/-- `binaryTpr` vanishes for the zero measure. -/
@[simp, grind =]
theorem binaryTpr_zero : binaryTpr (0 : Measure (Bool × Bool)) = 0 := by
  simp [binaryTpr_def]

/-- `binaryTpr` is nonnegative. -/
theorem binaryTpr_nonneg (P : Measure (Bool × Bool)) : 0 ≤ binaryTpr P := by
  rw [binaryTpr_def]; positivity

/-- `binaryTpr` is bounded above by `1`. -/
theorem binaryTpr_le_one (P : Measure (Bool × Bool)) : binaryTpr P ≤ 1 :=
  bool_singleton_div_fst_le_one P true true

/-- `binaryTpr` takes values in `[0, 1]`. -/
theorem binaryTpr_mem_Icc (P : Measure (Bool × Bool)) : binaryTpr P ∈ Set.Icc 0 1 :=
  ⟨binaryTpr_nonneg P, binaryTpr_le_one P⟩

/-- `binaryTnr` vanishes for the zero measure. -/
@[simp, grind =]
theorem binaryTnr_zero : binaryTnr (0 : Measure (Bool × Bool)) = 0 := by
  simp [binaryTnr_def]

/-- `binaryTnr` is nonnegative. -/
theorem binaryTnr_nonneg (P : Measure (Bool × Bool)) : 0 ≤ binaryTnr P := by
  rw [binaryTnr_def]; positivity

/-- `binaryTnr` is bounded above by `1`. -/
theorem binaryTnr_le_one (P : Measure (Bool × Bool)) : binaryTnr P ≤ 1 :=
  bool_singleton_div_fst_le_one P false false

/-- `binaryTnr` takes values in `[0, 1]`. -/
theorem binaryTnr_mem_Icc (P : Measure (Bool × Bool)) : binaryTnr P ∈ Set.Icc 0 1 :=
  ⟨binaryTnr_nonneg P, binaryTnr_le_one P⟩

/-- `binaryFpr` vanishes for the zero measure. -/
@[simp, grind =]
theorem binaryFpr_zero : binaryFpr (0 : Measure (Bool × Bool)) = 0 := by
  simp [binaryFpr_def]

/-- `binaryFpr` is nonnegative. -/
theorem binaryFpr_nonneg (P : Measure (Bool × Bool)) : 0 ≤ binaryFpr P := by
  rw [binaryFpr_def]; positivity

/-- `binaryFpr` is bounded above by `1`. -/
theorem binaryFpr_le_one (P : Measure (Bool × Bool)) : binaryFpr P ≤ 1 :=
  bool_singleton_div_fst_le_one P false true

/-- `binaryFpr` takes values in `[0, 1]`. -/
theorem binaryFpr_mem_Icc (P : Measure (Bool × Bool)) : binaryFpr P ∈ Set.Icc 0 1 :=
  ⟨binaryFpr_nonneg P, binaryFpr_le_one P⟩

/-- When `P.fst.real {false} ≠ 0`, `binaryFpr P = 1 - binaryTnr P`. -/
theorem binaryFpr_eq_one_sub_binaryTnr (P : Measure (Bool × Bool))
    (hfalse : P.fst.real {false} ≠ 0) :
    binaryFpr P = 1 - binaryTnr P := by
  have hfin : P.fst {false} ≠ ∞ := fun htop ↦ hfalse (by simp [measureReal_def, htop])
  have hsum := bool_fst_real_eq_of_ne_top P false hfin
  rw [binaryFpr_def, binaryTnr_def]
  field_simp [hfalse]
  linarith

/-- Youden's $J$ evaluates to `-1` for the zero measure. -/
@[simp, grind =]
theorem youdenJ_zero : youdenJ (0 : Measure (Bool × Bool)) = -1 := by
  simp [youdenJ_def]

/-- When `P.fst.real {false} ≠ 0`, Youden's $J$ equals `binaryTpr P - binaryFpr P`. -/
theorem youdenJ_eq_binaryTpr_sub_binaryFpr (P : Measure (Bool × Bool))
    (hfalse : P.fst.real {false} ≠ 0) :
    youdenJ P = binaryTpr P - binaryFpr P := by
  rw [youdenJ_def, binaryFpr_eq_one_sub_binaryTnr P hfalse]
  ring

/-- Youden's $J$ takes values in `[-1, 1]`. -/
theorem youdenJ_mem_Icc (P : Measure (Bool × Bool)) : youdenJ P ∈ Set.Icc (-1) 1 := by
  rw [youdenJ_def]
  refine ⟨?_, ?_⟩
  · linarith [binaryTpr_nonneg P, binaryTnr_nonneg P]
  · linarith [binaryTpr_le_one P, binaryTnr_le_one P]

private lemma bool_sum_measureReal (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {true} + μ.real {false} = 1 := by
  rw [← measureReal_union (by simp) (measurableSet_singleton false),
    show ({true} : Set Bool) ∪ {false} = Set.univ by ext x; cases x <;> simp,
    probReal_univ]

/-- Youden's $J$ vanishes on any product measure `μ.prod ν` on `Bool × Bool` whose ground-truth
marginal `μ` puts nonzero real mass on both `true` and `false` and `ν` is a probability measure. -/
theorem youdenJ_prod (μ ν : Measure Bool) [IsProbabilityMeasure ν]
    (htrue : μ.real {true} ≠ 0) (hfalse : μ.real {false} ≠ 0) :
    youdenJ (μ.prod ν) = 0 := by
  rw [youdenJ_def, binaryTpr_def, binaryTnr_def, Measure.fst_prod]
  rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    measureReal_prod_prod, measureReal_prod_prod,
    mul_div_cancel_left₀ _ htrue, mul_div_cancel_left₀ _ hfalse]
  linarith [bool_sum_measureReal ν]

/-- **Exact total-variation formula on binary confusion tables**: for any probability measure `P`
on `Bool × Bool` with nonzero ground-truth class marginals `P.fst.real {true} ≠ 0` and
`P.fst.real {false} ≠ 0`,
`probTvDist P (P.fst.prod P.snd) = 2 * P.fst.real {true} * P.fst.real {false} * |youdenJ P|`. -/
theorem probTvDist_bool_prod_eq (P : Measure (Bool × Bool)) [IsProbabilityMeasure P]
    (htrue : P.fst.real {true} ≠ 0) (hfalse : P.fst.real {false} ≠ 0) :
    probTvDist P (P.fst.prod P.snd) =
      2 * P.fst.real {true} * P.fst.real {false} * |youdenJ P| := by
  rw [InformationTheory.probTvDist_eq_half_sum_abs, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hf1 : P.fst.real {true} = P.real {(true, true)} + P.real {(true, false)} :=
    bool_fst_real_eq_of_ne_top P true (measure_ne_top _ _)
  have hf0 : P.fst.real {false} = P.real {(false, true)} + P.real {(false, false)} :=
    bool_fst_real_eq_of_ne_top P false (measure_ne_top _ _)
  have hs1 : P.snd.real {true} = P.real {(true, true)} + P.real {(false, true)} :=
    bool_snd_real_eq P true
  have hs0 : P.snd.real {false} = P.real {(true, false)} + P.real {(false, false)} :=
    bool_snd_real_eq P false
  have hfst : P.fst.real {true} + P.fst.real {false} = 1 := bool_sum_measureReal P.fst
  have hsnd : P.snd.real {true} + P.snd.real {false} = 1 := bool_sum_measureReal P.snd
  have hprod : ∀ a b : Bool,
      (P.fst.prod P.snd).real {(a, b)} = P.fst.real {a} * P.snd.real {b} := fun a b ↦ by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  simp only [hprod]
  set d : ℝ := P.fst.real {true} * P.fst.real {false} * youdenJ P
  have hd : P.real {(true, true)} - P.fst.real {true} * P.snd.real {true} = d := by
    dsimp only [d]
    rw [youdenJ_def, binaryTpr_def, binaryTnr_def]
    field_simp [htrue, hfalse]
    rw [hs1, show P.real {(false, true)} = P.fst.real {false} - P.real {(false, false)} by linarith,
      show P.fst.real {false} = 1 - P.fst.real {true} by linarith]
    ring
  have hd10 : P.real {(true, false)} - P.fst.real {true} * P.snd.real {false} = -d := by
    rw [← hd, show P.real {(true, false)} = P.fst.real {true} - P.real {(true, true)} by linarith,
      show P.snd.real {false} = 1 - P.snd.real {true} by linarith]
    ring
  have hd01 : P.real {(false, true)} - P.fst.real {false} * P.snd.real {true} = -d := by
    rw [← hd, show P.real {(false, true)} = P.snd.real {true} - P.real {(true, true)} by linarith,
      show P.fst.real {false} = 1 - P.fst.real {true} by linarith]
    ring
  have hd00 : P.real {(false, false)} - P.fst.real {false} * P.snd.real {false} = d := by
    rw [← hd,
      show P.real {(false, false)} = P.fst.real {false} - P.real {(false, true)} by linarith,
      show P.real {(false, true)} = P.snd.real {true} - P.real {(true, true)} by linarith,
      show P.snd.real {false} = 1 - P.snd.real {true} by linarith,
      show P.fst.real {false} = 1 - P.fst.real {true} by linarith]
    ring
  rw [hd, hd10, hd01, hd00, abs_neg]
  have habs_d : |d| = P.fst.real {true} * P.fst.real {false} * |youdenJ P| := by
    dsimp only [d]
    rw [abs_mul, abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
  rw [habs_d]
  ring

/-- On `Bool × Bool`, the agreement discrepancy `|observedAgreement P - chanceAgreement P|`
equals `probTvDist P (P.fst.prod P.snd)` exactly for every probability measure `P`. -/
theorem abs_observedAgreement_sub_chanceAgreement_bool_eq (P : Measure (Bool × Bool))
    [IsProbabilityMeasure P] :
    |observedAgreement P - chanceAgreement P| = probTvDist P (P.fst.prod P.snd) := by
  rw [observedAgreement_eq_sum, chanceAgreement_eq_sum,
    InformationTheory.probTvDist_eq_half_sum_abs, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hf1 : P.fst.real {true} = P.real {(true, true)} + P.real {(true, false)} :=
    bool_fst_real_eq_of_ne_top P true (measure_ne_top _ _)
  have hf0 : P.fst.real {false} = P.real {(false, true)} + P.real {(false, false)} :=
    bool_fst_real_eq_of_ne_top P false (measure_ne_top _ _)
  have hs1 : P.snd.real {true} = P.real {(true, true)} + P.real {(false, true)} :=
    bool_snd_real_eq P true
  have hs0 : P.snd.real {false} = P.real {(true, false)} + P.real {(false, false)} :=
    bool_snd_real_eq P false
  have hfst : P.fst.real {true} + P.fst.real {false} = 1 := bool_sum_measureReal P.fst
  have hsnd : P.snd.real {true} + P.snd.real {false} = 1 := bool_sum_measureReal P.snd
  have hprod : ∀ a b : Bool,
      (P.fst.prod P.snd).real {(a, b)} = P.fst.real {a} * P.snd.real {b} := fun a b ↦ by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  simp only [hprod]
  set d : ℝ := P.real {(true, true)} - P.fst.real {true} * P.snd.real {true}
  have hd10 : P.real {(true, false)} - P.fst.real {true} * P.snd.real {false} = -d := by
    dsimp only [d]
    rw [show P.real {(true, false)} = P.fst.real {true} - P.real {(true, true)} by linarith,
      show P.snd.real {false} = 1 - P.snd.real {true} by linarith]
    ring
  have hd01 : P.real {(false, true)} - P.fst.real {false} * P.snd.real {true} = -d := by
    dsimp only [d]
    rw [show P.real {(false, true)} = P.snd.real {true} - P.real {(true, true)} by linarith,
      show P.fst.real {false} = 1 - P.fst.real {true} by linarith]
    ring
  have hd00 : P.real {(false, false)} - P.fst.real {false} * P.snd.real {false} = d := by
    dsimp only [d]
    rw [show P.real {(false, false)} = P.fst.real {false} - P.real {(false, true)} by linarith,
      show P.real {(false, true)} = P.snd.real {true} - P.real {(true, true)} by linarith,
      show P.snd.real {false} = 1 - P.snd.real {true} by linarith,
      show P.fst.real {false} = 1 - P.fst.real {true} by linarith]
    ring
  rw [hd10, hd01, hd00, abs_neg]
  have hdiff :
      (P.real {(true, true)} + P.real {(false, false)}) -
          (P.fst.real {true} * P.snd.real {true} + P.fst.real {false} * P.snd.real {false}) =
        2 * d := by
    dsimp only [d]; linarith [hd00]
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Balanced-class specialization of `probTvDist_bool_prod_eq`: when `P.fst.real {true} = 1 / 2`,
`probTvDist P (P.fst.prod P.snd) = |youdenJ P| / 2`. -/
theorem probTvDist_bool_prod_eq_half_abs_youdenJ (P : Measure (Bool × Bool))
    [IsProbabilityMeasure P] (hbal : P.fst.real {true} = 1 / 2) :
    probTvDist P (P.fst.prod P.snd) = |youdenJ P| / 2 := by
  have hfst : P.fst.real {true} + P.fst.real {false} = 1 := bool_sum_measureReal P.fst
  have hf0 : P.fst.real {false} = 1 / 2 := by linarith
  have htrue : P.fst.real {true} ≠ 0 := by linarith
  have hfalse : P.fst.real {false} ≠ 0 := by linarith
  rw [probTvDist_bool_prod_eq P htrue hfalse, hbal, hf0]
  ring

/-- Nonnegative balanced-class specialization: when `P.fst.real {true} = 1 / 2` and
`0 ≤ youdenJ P`, `probTvDist P (P.fst.prod P.snd) = youdenJ P / 2`. -/
theorem probTvDist_bool_prod_eq_half_youdenJ (P : Measure (Bool × Bool))
    [IsProbabilityMeasure P] (hbal : P.fst.real {true} = 1 / 2) (hy : 0 ≤ youdenJ P) :
    probTvDist P (P.fst.prod P.snd) = youdenJ P / 2 := by
  rw [probTvDist_bool_prod_eq_half_abs_youdenJ P hbal, abs_of_nonneg hy]

private lemma cond_bool_singleton_real (P : Measure (Bool × Bool)) (c a b : Bool) :
    (P[|{p : Bool × Bool | p.1 = c}]).real {(a, b)} =
      if a = c then P.real {(c, b)} / P.fst.real {c} else 0 := by
  have hset : {p : Bool × Bool | p.1 = c} = Prod.fst ⁻¹' {c} := rfl
  have hm : MeasurableSet {p : Bool × Bool | p.1 = c} :=
    measurable_fst (measurableSet_singleton c)
  rw [measureReal_def, cond_apply hm]
  split_ifs with hac
  · subst hac
    have hinter : {p : Bool × Bool | p.1 = a} ∩ {(a, b)} = {(a, b)} := by
      ext ⟨x, y⟩; simp
    rw [hinter, hset, ← Measure.fst_apply (measurableSet_singleton a),
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    rfl
  · have hinter : {p : Bool × Bool | p.1 = c} ∩ {(a, b)} = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 _
      exact hac (h2 ▸ h1)
    rw [hinter, measure_empty, mul_zero, ENNReal.toReal_zero]

/-- **Binary conditional AUC bridge to Youden's $J$**: for any finite measure `P` on `Bool × Bool`
with `P.fst {true} ≠ 0` and `P.fst {false} ≠ 0`, pushing the conditional laws given ground truth
`true` and `false` forward by the binary prediction indicator `p ↦ if p.2 then (1 : ℝ) else 0`
yields `distributionalAuc P₁ P₀ = (1 + youdenJ P) / 2`. -/
theorem distributionalAuc_boolCond_eq (P : Measure (Bool × Bool)) [IsFiniteMeasure P]
    (htrue : P.fst {true} ≠ 0) (hfalse : P.fst {false} ≠ 0) :
    distributionalAuc
      ((P[|{p : Bool × Bool | p.1 = true}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0))
      ((P[|{p : Bool × Bool | p.1 = false}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0)) =
      (1 + youdenJ P) / 2 := by
  let score : Bool × Bool → ℝ := fun p ↦ if p.2 then (1 : ℝ) else 0
  have hscore : Measurable score :=
    Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const measurable_const
  let M₁ : Measure (Bool × Bool) := P[|{p : Bool × Bool | p.1 = true}]
  let M₀ : Measure (Bool × Bool) := P[|{p : Bool × Bool | p.1 = false}]
  have hm1 : P {p : Bool × Bool | p.1 = true} ≠ 0 := by
    rwa [show {p : Bool × Bool | p.1 = true} = Prod.fst ⁻¹' {true} from rfl,
      ← Measure.fst_apply (measurableSet_singleton true)]
  have hm0 : P {p : Bool × Bool | p.1 = false} ≠ 0 := by
    rwa [show {p : Bool × Bool | p.1 = false} = Prod.fst ⁻¹' {false} from rfl,
      ← Measure.fst_apply (measurableSet_singleton false)]
  have hprob1 : IsProbabilityMeasure M₁ := cond_isProbabilityMeasure hm1
  have hprob0 : IsProbabilityMeasure M₀ := cond_isProbabilityMeasure hm0
  change distributionalAuc (M₁.map score) (M₀.map score) = (1 + youdenJ P) / 2
  rw [distributionalAuc_def, Measure.map_prod_map M₁ M₀ hscore hscore,
    integral_map (hscore.prodMap hscore).aemeasurable measurable_rocIndicator.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, Fintype.sum_prod_type]
  have hprod' : ∀ x y : Bool × Bool,
      (M₁.prod M₀).real {(x, y)} = M₁.real {x} * M₀.real {y} := fun x y ↦ by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  simp only [hprod', Fintype.sum_bool, M₁, M₀, cond_bool_singleton_real, score,
    Prod.map_apply, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
    zero_mul, mul_zero, add_zero, zero_add]
  have hf1_ne : P.fst.real {true} ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨htrue, measure_ne_top P.fst _⟩
  have hf0_ne : P.fst.real {false} ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hfalse, measure_ne_top P.fst _⟩
  have hf1 : P.fst.real {true} = P.real {(true, true)} + P.real {(true, false)} :=
    bool_fst_real_eq_of_ne_top P true (measure_ne_top _ _)
  have hf0 : P.fst.real {false} = P.real {(false, true)} + P.real {(false, false)} :=
    bool_fst_real_eq_of_ne_top P false (measure_ne_top _ _)
  rw [rocIndicator_self (1 : ℝ), rocIndicator_of_lt (by norm_num : (0 : ℝ) < 1),
    rocIndicator_of_gt (by norm_num : (0 : ℝ) < 1), rocIndicator_self (0 : ℝ),
    youdenJ_def, binaryTpr_def, binaryTnr_def]
  field_simp [hf1_ne, hf0_ne]
  rw [hf1, hf0]
  ring

/-- Equivalent expression recovering Youden's $J$ from the conditional-score ROC-AUC:
`youdenJ P = 2 * (distributionalAuc P₁ P₀ - 1 / 2)`. -/
theorem youdenJ_eq_two_mul_distributionalAuc_boolCond_sub_half (P : Measure (Bool × Bool))
    [IsFiniteMeasure P] (htrue : P.fst {true} ≠ 0) (hfalse : P.fst {false} ≠ 0) :
    youdenJ P =
      2 * (distributionalAuc
        ((P[|{p : Bool × Bool | p.1 = true}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0))
        ((P[|{p : Bool × Bool | p.1 = false}]).map (fun p ↦ if p.2 then (1 : ℝ) else 0)) -
        1 / 2) := by
  rw [distributionalAuc_boolCond_eq P htrue hfalse]
  ring

end BinaryClassification

end ProbabilityTheory
