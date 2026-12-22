module

public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Entropy.FannesAudenaert
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Total Variation, Base-2 Mutual Information, and the Classical Substate Theorem

This module develops normalized total variation distance bridges on finite probability mass
functions (building on `InformationTheory.pmfTVDist`), base-2 mutual information
$I(A : B)_\mu$ (including its bridge to `PaperLib.InformationTheory.pmfMutualInfo`) and max-mutual
information $I_{\max}(A : B)_\mu$ on finite product spaces, and proves the Classical Substate
Theorem of Jain, Radhakrishnan, and Sen (2002) in Lean under standard Lean axioms.

## Main declarations

* Normalized total variation bridges on `PMF` (extending `InformationTheory.pmfTVDist`):
  `InformationTheory.pmfTVDist_eq_probTvDist`, `InformationTheory.abs_sum_sub_le_pmfTVDist`.
* Base-2 mutual information and Pinsker inequality on `PMF`:
  `InformationTheory.mutualInfoBits`, `InformationTheory.mutualInfoBits_def`,
  `InformationTheory.mutualInfoBits_nonneg`, `InformationTheory.mutualInfoBits_prod`,
  `InformationTheory.mutualInfoBits_eq_toReal_mutualInfo_div_log_two`,
  `InformationTheory.mutualInfoBits_eq_pmfMutualInfo_div_log_two`,
  `InformationTheory.pmfTVDist_prod_le_sqrt_half_mutualInfoBits`.
* Base-2 max-mutual information:
  `InformationTheory.maxMutualInfoBits`, `InformationTheory.maxMutualInfoBits_def`,
  `InformationTheory.maxMutualInfoBits_nonneg`, `InformationTheory.maxMutualInfoBits_prod`,
  `InformationTheory.toReal_le_two_rpow_maxMutualInfoBits_mul`,
  `InformationTheory.maxMutualInfoBits_le_iff`.
* Classical Substate Theorem and sharpness witness:
  `InformationTheory.exists_substate_pmf`, `InformationTheory.exists_substate_witness_bool`.

## References

* Zach Hunter, Aleksa Milojević, Benny Sudakov, Istvan Tomon, *Communication Complexity of
  Disjointness under Product Distributions*, arXiv:2603.19490 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace InformationTheory

/-! ### Normalized total variation distance bridges on finite probability mass functions -/

section PmfTotalVariation

variable {α : Type*} [Fintype α]

/-- On a finite measurable space with measurable singletons, `pmfTVDist μ ν` agrees with
`ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure`. -/
theorem pmfTVDist_eq_probTvDist [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : PMF α) :
    pmfTVDist μ ν = ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure := by
  rw [pmfTVDist_def, probTvDist_eq_half_sum_abs]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, measureReal_def,
    PMF.toMeasure_apply_singleton μ x (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton ν x (measurableSet_singleton x)]

/-- Event-probability difference bound: for any subset `S : Finset α`,
`|\sum_{x \in S} \mu(x) - \sum_{x \in S} \nu(x)| \le \mathrm{pmfTVDist}(\mu, \nu)`. -/
theorem abs_sum_sub_le_pmfTVDist (μ ν : PMF α) (S : Finset α) :
    |∑ x ∈ S, (μ x).toReal - ∑ x ∈ S, (ν x).toReal| ≤ pmfTVDist μ ν := by
  classical
  let d : α → ℝ := fun x ↦ (μ x).toReal - (ν x).toReal
  have hsum_all : ∑ x : α, d x = 0 := by
    simp only [d, Finset.sum_sub_distrib, μ.sum_toReal_eq_one, ν.sum_toReal_eq_one, sub_self]
  have hsplit : ∑ x ∈ S, d x + ∑ x ∈ Sᶜ, d x = 0 := by
    rw [Finset.sum_add_sum_compl, hsum_all]
  have hcompl : ∑ x ∈ Sᶜ, d x = -(∑ x ∈ S, d x) := eq_neg_of_add_eq_zero_right hsplit
  rw [← Finset.sum_sub_distrib, pmfTVDist_def]
  change |∑ x ∈ S, d x| ≤ (1 / 2 : ℝ) * ∑ x : α, |d x|
  have h2 : 2 * |∑ x ∈ S, d x| ≤ ∑ x : α, |d x| := by
    calc 2 * |∑ x ∈ S, d x|
        = |∑ x ∈ S, d x| + |∑ x ∈ Sᶜ, d x| := by rw [hcompl, abs_neg, two_mul]
      _ ≤ (∑ x ∈ S, |d x|) + (∑ x ∈ Sᶜ, |d x|) :=
          add_le_add (Finset.abs_sum_le_sum_abs d S) (Finset.abs_sum_le_sum_abs d Sᶜ)
      _ = ∑ x : α, |d x| := Finset.sum_add_sum_compl S (fun x ↦ |d x|)
  linarith

end PmfTotalVariation

/-! ### Base-2 mutual information on finite product spaces -/

section MutualInfoBits

private lemma map_fst_prod {α β : Type*} [Finite β] (μA : PMF α) (μB : PMF β) :
    (μA.prod μB).map Prod.fst = μA := by
  let _ : Fintype β := Fintype.ofFinite β
  ext a
  rw [PMF.map_fst_apply_fintype]
  simp only [PMF.prod_apply, ← Finset.mul_sum]
  rw [(tsum_fintype fun b ↦ μB b).symm.trans μB.tsum_coe, mul_one]

private lemma map_snd_prod {α β : Type*} [Finite α] (μA : PMF α) (μB : PMF β) :
    (μA.prod μB).map Prod.snd = μB := by
  let _ : Fintype α := Fintype.ofFinite α
  ext b
  rw [PMF.map_snd_apply_fintype]
  simp only [PMF.prod_apply, ← Finset.sum_mul]
  rw [(tsum_fintype fun a ↦ μA a).symm.trans μA.tsum_coe, one_mul]

private lemma toReal_le_map_fst {α β : Type*} [Finite β]
    (μ : PMF (α × β)) (a : α) (b : β) :
    (μ (a, b)).toReal ≤ (μ.map Prod.fst a).toReal := by
  let _ : Fintype β := Fintype.ofFinite β
  refine ENNReal.toReal_mono ((μ.map Prod.fst).apply_ne_top a) ?_
  rw [PMF.map_fst_apply_fintype]
  exact Finset.single_le_sum (fun b' _ ↦ zero_le (a := μ (a, b'))) (Finset.mem_univ b)

private lemma toReal_le_map_snd {α β : Type*} [Finite α]
    (μ : PMF (α × β)) (a : α) (b : β) :
    (μ (a, b)).toReal ≤ (μ.map Prod.snd b).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  refine ENNReal.toReal_mono ((μ.map Prod.snd).apply_ne_top b) ?_
  rw [PMF.map_snd_apply_fintype]
  exact Finset.single_le_sum (fun a' _ ↦ zero_le (a := μ (a', b))) (Finset.mem_univ a)

private lemma toReal_eq_zero_of_map_mul_eq_zero {α β : Type*} [Finite α] [Finite β]
    (μ : PMF (α × β)) (a : α) (b : β)
    (h : (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal = 0) :
    (μ (a, b)).toReal = 0 := by
  rcases mul_eq_zero.mp h with ha | hb
  · linarith [ENNReal.toReal_nonneg (a := μ (a, b)), toReal_le_map_fst μ a b]
  · linarith [ENNReal.toReal_nonneg (a := μ (a, b)), toReal_le_map_snd μ a b]

private lemma sum_prod_toReal_mul_eq_one {α β : Type*} [Fintype α] [Fintype β]
    (μA : PMF α) (μB : PMF β) :
    ∑ p : α × β, (μA p.1).toReal * (μB p.2).toReal = 1 := by
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum, μA.sum_toReal_eq_one,
    μB.sum_toReal_eq_one, one_mul]

private lemma toMeasure_prod {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μA : PMF α) (μB : PMF β) :
    (μA.prod μB).toMeasure = μA.toMeasure.prod μB.toMeasure := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  refine (Measure.prod_eq fun s t _ _ ↦ ?_).symm
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;>
    simp [Set.mem_prod, ha, hb, PMF.prod_apply]

/-- The base-2 **mutual information** $I(A : B)_\mu$ (in bits) of a joint probability mass function
$\mu$ on a finite product space $\alpha \times \beta$, defined by
$$I(A : B)_\mu = \sum_{a \in \alpha} \sum_{b \in \beta} \mu(a, b)
\log_2 \frac{\mu(a, b)}{\mu_A(a)\,\mu_B(b)},$$
with the standard $0 \log_2 0 = 0$ convention. -/
noncomputable def mutualInfoBits {α β : Type*} [Fintype α] [Fintype β] (μ : PMF (α × β)) : ℝ :=
  ∑ a : α, ∑ b : β, (μ (a, b)).toReal *
    Real.logb 2 ((μ (a, b)).toReal / ((μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal))

/-- Definitional unfolding of `mutualInfoBits`. -/
theorem mutualInfoBits_def {α β : Type*} [Fintype α] [Fintype β] (μ : PMF (α × β)) :
    mutualInfoBits μ = ∑ a : α, ∑ b : β, (μ (a, b)).toReal *
      Real.logb 2 ((μ (a, b)).toReal /
        ((μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal)) := by
  rfl

/-- Base-2 mutual information of an independent product `PMF` vanishes. -/
@[simp, grind =]
theorem mutualInfoBits_prod {α β : Type*} [Fintype α] [Fintype β] (μA : PMF α) (μB : PMF β) :
    mutualInfoBits (μA.prod μB) = 0 := by
  rw [mutualInfoBits_def, map_fst_prod, map_snd_prod]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  rw [PMF.prod_apply, ENNReal.toReal_mul]
  set x : ℝ := (μA a).toReal * (μB b).toReal
  by_cases hx : x = 0 <;> simp [hx]

/-- On finite measurable spaces with measurable singletons, `mutualInfoBits μ` equals
`(mutualInfo μ.toMeasure).toReal / Real.log 2`. -/
theorem mutualInfoBits_eq_toReal_mutualInfo_div_log_two {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : PMF (α × β)) :
    mutualInfoBits μ = (mutualInfo μ.toMeasure).toReal / Real.log 2 := by
  classical
  let μA : PMF α := μ.map Prod.fst
  let μB : PMF β := μ.map Prod.snd
  let P : Measure (α × β) := μ.toMeasure
  let Q : Measure (α × β) := μA.toMeasure.prod μB.toMeasure
  have hfst : μ.toMeasure.fst = μA.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map Prod.fst μ measurable_fst]
  have hsnd : μ.toMeasure.snd = μB.toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd μ measurable_snd]
  have hQ_sing (p : α × β) : Q {p} = μA p.1 * μB p.2 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton μA p.1 (measurableSet_singleton p.1),
      PMF.toMeasure_apply_singleton μB p.2 (measurableSet_singleton p.2)]
  have hP_sing (p : α × β) : P {p} = μ p :=
    PMF.toMeasure_apply_singleton μ p (measurableSet_singleton p)
  have hac : P ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ ?_
    change μ.toMeasure s = 0
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p ∈ s
    · have hQp0 : Q {p} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hp) hQs
      rw [hQ_sing] at hQp0
      have hμ0 : μ p = 0 := by
        rcases mul_eq_zero.mp hQp0 with ha | hb
        · refine le_antisymm ?_ zero_le
          calc μ p ≤ μA p.1 := by
                rw [PMF.map_fst_apply_fintype]
                exact Finset.single_le_sum (fun b' _ ↦ zero_le (a := μ (p.1, b')))
                  (Finset.mem_univ p.2)
            _ = 0 := ha
        · refine le_antisymm ?_ zero_le
          calc μ p ≤ μB p.2 := by
                rw [PMF.map_snd_apply_fintype]
                exact Finset.single_le_sum (fun a' _ ↦ zero_le (a := μ (a', p.2)))
                  (Finset.mem_univ p.1)
            _ = 0 := hb
      simp [hp, hμ0]
    · simp [hp]
  have hint : Integrable (llr P Q) P := Integrable.of_finite
  have hkl : mutualInfo μ.toMeasure = ENNReal.ofReal (∫ p, llr P Q p ∂P) := by
    rw [mutualInfo_def, hfst, hsnd]
    change klDiv P Q = ENNReal.ofReal (∫ p, llr P Q p ∂P)
    rw [klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ, add_sub_cancel_right]
  have hint_nonneg : 0 ≤ ∫ p, llr P Q p ∂P := by
    have h0 := integral_llr_add_sub_measure_univ_nonneg hac hint
    rwa [probReal_univ, probReal_univ, add_sub_cancel_right] at h0
  have hint_eq : ∫ p, llr P Q p ∂P =
      ∑ p : α × β, (μ p).toReal *
        Real.log ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)) := by
    rw [integral_fintype hint]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_eq_mul]
    by_cases hQp : Q {p} = 0
    · have hPp : P {p} = 0 := hac hQp
      have hP0 : P.real {p} = 0 := by rw [measureReal_def, hPp, ENNReal.toReal_zero]
      have hμ0 : (μ p).toReal = 0 := by rw [← hP_sing, ← measureReal_def, hP0]
      rw [hP0, hμ0, zero_mul, zero_mul]
    · rw [Measure.llr_eq_log_real_div_real_singleton P Q p hQp (measure_ne_top Q _)]
      have hPr : P.real {p} = (μ p).toReal := by rw [measureReal_def, hP_sing]
      have hQr : Q.real {p} = (μA p.1).toReal * (μB p.2).toReal := by
        rw [measureReal_def, hQ_sing, ENNReal.toReal_mul]
      rw [hPr, hQr]
  rw [hkl, ENNReal.toReal_ofReal hint_nonneg, hint_eq, mutualInfoBits_def,
    ← Fintype.sum_prod_type (f := fun p : α × β ↦
      (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal))),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.logb, ← mul_div_assoc]

/-- Base-2 mutual information equals natural-log mutual information `pmfMutualInfo μ` divided
by `Real.log 2`. -/
theorem mutualInfoBits_eq_pmfMutualInfo_div_log_two {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF (α × β)) :
    mutualInfoBits μ = PaperLib.InformationTheory.pmfMutualInfo μ / Real.log 2 := by
  rw [mutualInfoBits_def, PaperLib.InformationTheory.pmfMutualInfo_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Real.logb, ← mul_div_assoc]

/-- Base-2 mutual information is nonnegative on any finite product space. -/
@[simp]
theorem mutualInfoBits_nonneg {α β : Type*} [Fintype α] [Fintype β] (μ : PMF (α × β)) :
    0 ≤ mutualInfoBits μ := by
  let _ : MeasurableSpace α := ⊤
  have hMSCα : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  have hMSCβ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  rw [mutualInfoBits_eq_toReal_mutualInfo_div_log_two μ]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two)

/-- **Pinsker's inequality for base-2 mutual information on `PMF`**:
$\mathrm{pmfTVDist}(\mu, \mu_A \otimes \mu_B) \le \sqrt{\frac{\ln 2}{2} I(A : B)_\mu}$. -/
theorem pmfTVDist_prod_le_sqrt_half_mutualInfoBits {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF (α × β)) :
    pmfTVDist μ ((μ.map Prod.fst).prod (μ.map Prod.snd)) ≤
      √(Real.log 2 / 2 * mutualInfoBits μ) := by
  let _ : MeasurableSpace α := ⊤
  have hMSCα : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  have hMSCβ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let μA : PMF α := μ.map Prod.fst
  let μB : PMF β := μ.map Prod.snd
  have hfst : μ.toMeasure.fst = μA.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map Prod.fst μ measurable_fst]
  have hsnd : μ.toMeasure.snd = μB.toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd μ measurable_snd]
  have hprod : (μA.prod μB).toMeasure = μ.toMeasure.fst.prod μ.toMeasure.snd := by
    rw [toMeasure_prod, hfst, hsnd]
  have hfin : klDiv μ.toMeasure (μ.toMeasure.fst.prod μ.toMeasure.snd) ≠ ∞ := by
    rw [← hprod]
    refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ ?_) Integrable.of_finite
    change μ.toMeasure s = 0
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : p ∈ s
    · have hQp0 : (μA.prod μB).toMeasure {p} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hp) hQs
      rw [PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p), PMF.prod_apply] at hQp0
      have hμ0 : μ p = 0 := by
        rcases mul_eq_zero.mp hQp0 with ha | hb
        · refine le_antisymm ?_ zero_le
          calc μ p ≤ μA p.1 := by
                rw [PMF.map_fst_apply_fintype]
                exact Finset.single_le_sum (fun b' _ ↦ zero_le (a := μ (p.1, b')))
                  (Finset.mem_univ p.2)
            _ = 0 := ha
        · refine le_antisymm ?_ zero_le
          calc μ p ≤ μB p.2 := by
                rw [PMF.map_snd_apply_fintype]
                exact Finset.single_le_sum (fun a' _ ↦ zero_le (a := μ (a', p.2)))
                  (Finset.mem_univ p.1)
            _ = 0 := hb
      simp [hp, hμ0]
    · simp [hp]
  have hp := probTvDist_le_sqrt_half_klDiv hfin
  rw [pmfTVDist_eq_probTvDist, hprod]
  refine hp.trans_eq ?_
  congr 1
  rw [← mutualInfo_def, mutualInfoBits_eq_toReal_mutualInfo_div_log_two μ]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog]

end MutualInfoBits

/-! ### Base-2 max-mutual information on finite product spaces -/

section MaxMutualInfoBits

/-- The base-2 **max-mutual information** $I_{\max}(A : B)_\mu$ (in bits) of a joint probability
mass function $\mu$ on a finite product space $\alpha \times \beta$, defined as
$$I_{\max}(A : B)_\mu = \max_{(a, b) \in \alpha \times \beta}
\log_2 \frac{\mu(a, b)}{\mu_A(a)\,\mu_B(b)}.$$ -/
noncomputable def maxMutualInfoBits {α β : Type*} [Fintype α] [Fintype β] (μ : PMF (α × β)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨μ.support_nonempty.some⟩)
    (fun p : α × β ↦
      Real.logb 2 ((μ p).toReal / ((μ.map Prod.fst p.1).toReal * (μ.map Prod.snd p.2).toReal)))

/-- Definitional unfolding of `maxMutualInfoBits`. -/
theorem maxMutualInfoBits_def {α β : Type*} [Fintype α] [Fintype β] (μ : PMF (α × β)) :
    maxMutualInfoBits μ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨μ.support_nonempty.some⟩)
        (fun p : α × β ↦
          Real.logb 2 ((μ p).toReal /
            ((μ.map Prod.fst p.1).toReal * (μ.map Prod.snd p.2).toReal))) := by
  rfl

/-- Base-2 max-mutual information is nonnegative for every `PMF` on a finite product space. -/
@[simp]
theorem maxMutualInfoBits_nonneg {α β : Type*} [Fintype α] [Fintype β] (μ : PMF (α × β)) :
    0 ≤ maxMutualInfoBits μ := by
  classical
  let μA : PMF α := μ.map Prod.fst
  let μB : PMF β := μ.map Prod.snd
  let S : Finset (α × β) :=
    Finset.univ.filter (fun p : α × β ↦ 0 < (μA p.1).toReal * (μB p.2).toReal)
  have hsum_μ : ∑ p ∈ S, (μ p).toReal = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : α × β ↦ 0 < (μA p.1).toReal * (μB p.2).toReal) (fun p ↦ (μ p).toReal)
    have h0 : ∑ p ∈ Finset.univ.filter
        (fun p : α × β ↦ ¬ 0 < (μA p.1).toReal * (μB p.2).toReal), (μ p).toReal = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hnp : ¬ 0 < (μA p.1).toReal * (μB p.2).toReal := (Finset.mem_filter.mp hp).2
      have hmul0 : (μA p.1).toReal * (μB p.2).toReal = 0 :=
        le_antisymm (not_lt.mp hnp) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      exact toReal_eq_zero_of_map_mul_eq_zero μ p.1 p.2 hmul0
    rw [h0, add_zero, μ.sum_toReal_eq_one] at h
    exact h
  have hsum_prod : ∑ p ∈ S, (μA p.1).toReal * (μB p.2).toReal = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : α × β ↦ 0 < (μA p.1).toReal * (μB p.2).toReal)
      (fun p ↦ (μA p.1).toReal * (μB p.2).toReal)
    have h0 : ∑ p ∈ Finset.univ.filter
        (fun p : α × β ↦ ¬ 0 < (μA p.1).toReal * (μB p.2).toReal),
        (μA p.1).toReal * (μB p.2).toReal = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hnp : ¬ 0 < (μA p.1).toReal * (μB p.2).toReal := (Finset.mem_filter.mp hp).2
      exact le_antisymm (not_lt.mp hnp) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [h0, add_zero, sum_prod_toReal_mul_eq_one μA μB] at h
    exact h
  have hS_ne : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hS0
    rw [hS0, Finset.sum_empty] at hsum_μ
    exact zero_ne_one hsum_μ
  have hex : ∃ p ∈ S, (μA p.1).toReal * (μB p.2).toReal ≤ (μ p).toReal := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hS_ne hlt
    linarith
  obtain ⟨p, hpS, hp_ge⟩ := hex
  have hy_pos : 0 < (μA p.1).toReal * (μB p.2).toReal := (Finset.mem_filter.mp hpS).2
  have hratio : 1 ≤ (μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal) :=
    (one_le_div hy_pos).mpr hp_ge
  have hlog : 0 ≤ Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)) :=
    Real.logb_nonneg one_lt_two hratio
  rw [maxMutualInfoBits_def]
  exact hlog.trans (Finset.le_sup' (f := fun q : α × β ↦
    Real.logb 2 ((μ q).toReal / ((μ.map Prod.fst q.1).toReal * (μ.map Prod.snd q.2).toReal)))
    (Finset.mem_univ p))

/-- Base-2 max-mutual information of an independent product `PMF` vanishes. -/
@[simp, grind =]
theorem maxMutualInfoBits_prod {α β : Type*} [Fintype α] [Fintype β] (μA : PMF α) (μB : PMF β) :
    maxMutualInfoBits (μA.prod μB) = 0 := by
  rw [maxMutualInfoBits_def, map_fst_prod, map_snd_prod]
  let f : α × β → ℝ := fun p ↦
    Real.logb 2 (((μA.prod μB) p).toReal / ((μA p.1).toReal * (μB p.2).toReal))
  have hpt : ∀ p : α × β, f p = 0 := by
    intro p
    dsimp [f]
    rw [ENNReal.toReal_mul]
    set x : ℝ := (μA p.1).toReal * (μB p.2).toReal
    by_cases hx : x = 0 <;> simp [hx]
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ (hpt p).le) ?_
  exact (hpt (μA.prod μB).support_nonempty.some).ge.trans
    (Finset.le_sup' f (Finset.mem_univ (μA.prod μB).support_nonempty.some))

private lemma toReal_le_two_rpow_mul_of_logb_le {α β : Type*} [Finite α] [Finite β]
    (μ : PMF (α × β)) (a : α) (b : β) {M : ℝ}
    (h : Real.logb 2 ((μ (a, b)).toReal /
      ((μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal)) ≤ M) :
    (μ (a, b)).toReal ≤ (2 : ℝ) ^ M * (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal := by
  set x : ℝ := (μ (a, b)).toReal
  set y : ℝ := (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hy0 : 0 ≤ y := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rcases hy0.eq_or_lt with hy | hy
  · have hx : 0 = x := (toReal_eq_zero_of_map_mul_eq_zero μ a b hy.symm).symm
    rw [← hx]
    positivity
  · rcases hx0.eq_or_lt with hx | hx
    · rw [← hx]
      positivity
    · have hdiv : x / y ≤ (2 : ℝ) ^ M :=
        (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (div_pos hx hy)).mp h
      rw [div_le_iff₀ hy] at hdiv
      linarith [show (2 : ℝ) ^ M * y =
        (2 : ℝ) ^ M * (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal by ring]

/-- Pointwise upper bound on joint point masses in terms of the product of marginals and
`2 ^ maxMutualInfoBits μ`. -/
theorem toReal_le_two_rpow_maxMutualInfoBits_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF (α × β)) (a : α) (b : β) :
    (μ (a, b)).toReal ≤
      (2 : ℝ) ^ maxMutualInfoBits μ * (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal :=
  toReal_le_two_rpow_mul_of_logb_le μ a b
    (Finset.le_sup' (f := fun q : α × β ↦
      Real.logb 2 ((μ q).toReal / ((μ.map Prod.fst q.1).toReal * (μ.map Prod.snd q.2).toReal)))
      (Finset.mem_univ (a, b)))

/-- Characterization of `maxMutualInfoBits μ ≤ M` for `M ≥ 0` by pointwise product-marginal
domination. -/
theorem maxMutualInfoBits_le_iff {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF (α × β)) {M : ℝ} (hM : 0 ≤ M) :
    maxMutualInfoBits μ ≤ M ↔ ∀ a b,
      (μ (a, b)).toReal ≤ (2 : ℝ) ^ M * (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal := by
  refine ⟨fun hle a b ↦ toReal_le_two_rpow_mul_of_logb_le μ a b
    ((Finset.le_sup' (f := fun q : α × β ↦
      Real.logb 2 ((μ q).toReal / ((μ.map Prod.fst q.1).toReal * (μ.map Prod.snd q.2).toReal)))
      (Finset.mem_univ (a, b))).trans hle), fun hall ↦ ?_⟩
  rw [maxMutualInfoBits_def]
  refine Finset.sup'_le _ _ fun ⟨a, b⟩ _ ↦ ?_
  have hx0 : 0 ≤ (μ (a, b)).toReal := ENNReal.toReal_nonneg
  have hy0 : 0 ≤ (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rcases hx0.eq_or_lt with hx | hx
  · rw [← hx, zero_div, Real.logb_zero]
    exact hM
  · rcases hy0.eq_or_lt with hy | hy
    · rw [← hy, div_zero, Real.logb_zero]
      exact hM
    · rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (div_pos hx hy), div_le_iff₀ hy]
      calc (μ (a, b)).toReal
          ≤ (2 : ℝ) ^ M * (μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal := hall a b
        _ = (2 : ℝ) ^ M * ((μ.map Prod.fst a).toReal * (μ.map Prod.snd b).toReal) := by ring

end MaxMutualInfoBits

/-! ### Classical Substate Theorem of Jain, Radhakrishnan, and Sen -/

section SubstateTheorem

private lemma neg_inv_exp_mul_log_two_le_mul_logb_two {r : ℝ} (hr : 0 ≤ r) :
    -(Real.exp 1 * Real.log 2)⁻¹ ≤ r * Real.logb 2 r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, Left.neg_nonpos_iff, inv_nonneg]
    exact mul_nonneg (Real.exp_pos 1).le (Real.log_nonneg one_le_two)
  · have hkl : 0 ≤ klFun (Real.exp 1 * r) :=
      klFun_nonneg (mul_nonneg (Real.exp_pos 1).le hr.le)
    rw [klFun_apply, Real.log_mul (Real.exp_pos 1).ne' hr.ne', Real.log_exp] at hkl
    have h1 : -1 ≤ Real.exp 1 * (r * Real.log r) := by linarith
    have hexp_inv : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
    have hlog : -(Real.exp 1)⁻¹ ≤ r * Real.log r := by
      calc -(Real.exp 1)⁻¹ = (Real.exp 1)⁻¹ * (-1) := by ring
        _ ≤ (Real.exp 1)⁻¹ * (Real.exp 1 * (r * Real.log r)) :=
            mul_le_mul_of_nonneg_left h1 hexp_inv.le
        _ = r * Real.log r := by rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', one_mul]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, ← mul_div_assoc]
    calc -(Real.exp 1 * Real.log 2)⁻¹ = -(Real.exp 1)⁻¹ / Real.log 2 := by
          rw [mul_inv, neg_div, div_eq_mul_inv]
      _ ≤ (r * Real.log r) / Real.log 2 := div_le_div_of_nonneg_right hlog hlog2.le

private lemma exp_one_mul_log_two_gt : (1.86 : ℝ) < Real.exp 1 * Real.log 2 := by
  nlinarith [Real.exp_one_gt_d9, Real.log_two_gt_d9]

private lemma neg_one_le_mul_logb_two {r : ℝ} (hr : 0 ≤ r) : -1 ≤ r * Real.logb 2 r := by
  have h1 : (1 : ℝ) ≤ Real.exp 1 * Real.log 2 := by linarith [exp_one_mul_log_two_gt]
  have hinv : (Real.exp 1 * Real.log 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith [neg_inv_exp_mul_log_two_le_mul_logb_two hr]

/-- **Classical Substate Theorem** (Jain, Radhakrishnan, and Sen, 2002): for every joint
probability mass function $\mu$ on a finite product space $\alpha \times \beta$ with
$I(A : B)_\mu \le k$ and every $\varepsilon > 0$, there exists a joint probability mass function
$\nu$ on $\alpha \times \beta$ within normalized total variation distance $\varepsilon$ of $\mu$
whose max-mutual information satisfies
$$I_{\max}(A : B)_\nu \le \frac{4(k + 1)}{\varepsilon}.$$ -/
theorem exists_substate_pmf {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF (α × β)) {ε k : ℝ} (hε : 0 < ε) (hI : mutualInfoBits μ ≤ k) :
    ∃ ν : PMF (α × β), pmfTVDist μ ν ≤ ε ∧ maxMutualInfoBits ν ≤ 4 * (k + 1) / ε := by
  let μA : PMF α := μ.map Prod.fst
  let μB : PMF β := μ.map Prod.snd
  have hk0 : 0 ≤ k := (mutualInfoBits_nonneg μ).trans hI
  by_cases hε1 : 1 ≤ ε
  · refine ⟨μA.prod μB, (pmfTVDist_le_one μ _).trans hε1, ?_⟩
    rw [maxMutualInfoBits_prod]
    positivity
  push Not at hε1
  by_cases hk_small : k ≤ 2 * ε ^ 2
  · refine ⟨μA.prod μB, ?_, ?_⟩
    · have hlog2_lt : Real.log 2 < 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      have hpin := pmfTVDist_prod_le_sqrt_half_mutualInfoBits μ
      have hmul : Real.log 2 / 2 * mutualInfoBits μ ≤ ε ^ 2 := by
        nlinarith [mutualInfoBits_nonneg μ]
      calc pmfTVDist μ (μA.prod μB)
          ≤ √(Real.log 2 / 2 * mutualInfoBits μ) := hpin
        _ ≤ √(ε ^ 2) := Real.sqrt_le_sqrt hmul
        _ = ε := Real.sqrt_sq hε.le
    · rw [maxMutualInfoBits_prod]
      positivity
  push Not at hk_small
  classical
  let M : ℝ := 2 * (k + 1) / ε
  have hM_pos : 0 < M := by positivity
  let w : α × β → ℝ := fun p ↦ min (μ p).toReal ((2 : ℝ) ^ M * (μA p.1).toReal * (μB p.2).toReal)
  have hw_nonneg (p : α × β) : 0 ≤ w p := le_min ENNReal.toReal_nonneg (by positivity)
  have hw_le (p : α × β) : w p ≤ (μ p).toReal := min_le_left _ _
  let Z : ℝ := ∑ p : α × β, w p
  have hZ_le_one : Z ≤ 1 := (Finset.sum_le_sum fun p _ ↦ hw_le p).trans_eq μ.sum_toReal_eq_one
  let pred : α × β → Prop := fun p ↦ (μ p).toReal ≤ (2 : ℝ) ^ M * (μA p.1).toReal * (μB p.2).toReal
  have hgood_term : ∀ p ∈ Finset.univ.filter pred,
      -((μA p.1).toReal * (μB p.2).toReal) ≤
        (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)) := by
    intro p _
    set y : ℝ := (μA p.1).toReal * (μB p.2).toReal
    have hy0 : 0 ≤ y := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rcases hy0.eq_or_lt with hy | hy
    · have hμ0 : (μ p).toReal = 0 := toReal_eq_zero_of_map_mul_eq_zero μ p.1 p.2 hy.symm
      rw [← hy, hμ0, zero_mul, neg_zero]
    · have hr0 : 0 ≤ (μ p).toReal / y := div_nonneg ENNReal.toReal_nonneg hy.le
      calc -y = y * (-1) := by ring
        _ ≤ y * (((μ p).toReal / y) * Real.logb 2 ((μ p).toReal / y)) :=
            mul_le_mul_of_nonneg_left (neg_one_le_mul_logb_two hr0) hy.le
        _ = (μ p).toReal * Real.logb 2 ((μ p).toReal / y) := by
            rw [← mul_assoc, mul_div_cancel₀ _ hy.ne']
  have hbad_term : ∀ p ∈ Finset.univ.filter (fun p ↦ ¬ pred p),
      (μ p).toReal * M ≤
        (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)) := by
    intro p hp
    have hnot : ¬ (μ p).toReal ≤ (2 : ℝ) ^ M * (μA p.1).toReal * (μB p.2).toReal :=
      (Finset.mem_filter.mp hp).2
    have hlt : (2 : ℝ) ^ M * ((μA p.1).toReal * (μB p.2).toReal) < (μ p).toReal := by
      linarith [show (2 : ℝ) ^ M * (μA p.1).toReal * (μB p.2).toReal =
        (2 : ℝ) ^ M * ((μA p.1).toReal * (μB p.2).toReal) by ring]
    set y : ℝ := (μA p.1).toReal * (μB p.2).toReal
    have hy0 : 0 ≤ y := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hy : 0 < y := by
      rcases hy0.eq_or_lt with hy_eq | hy_lt
      · have hμ0 : (μ p).toReal = 0 := toReal_eq_zero_of_map_mul_eq_zero μ p.1 p.2 hy_eq.symm
        rw [← hy_eq, mul_zero, hμ0] at hlt
        exact absurd hlt (lt_irrefl 0)
      · exact hy_lt
    have hdiv_gt : (2 : ℝ) ^ M < (μ p).toReal / y := (lt_div_iff₀ hy).mpr hlt
    have hlog_ge : M ≤ Real.logb 2 ((μ p).toReal / y) := by
      calc M = Real.logb 2 ((2 : ℝ) ^ M) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
        _ ≤ Real.logb 2 ((μ p).toReal / y) :=
            Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) M)
              hdiv_gt.le
    exact mul_le_mul_of_nonneg_left hlog_ge ENNReal.toReal_nonneg
  have hbad_mass : 1 - Z ≤ ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ pred p), (μ p).toReal := by
    have h1 : 1 - Z = ∑ p : α × β, ((μ p).toReal - w p) := by
      rw [Finset.sum_sub_distrib, μ.sum_toReal_eq_one]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ pred (fun p ↦ (μ p).toReal - w p)]
    have h0 : ∑ p ∈ Finset.univ.filter pred, ((μ p).toReal - w p) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpG : (μ p).toReal ≤ (2 : ℝ) ^ M * (μA p.1).toReal * (μB p.2).toReal :=
        (Finset.mem_filter.mp hp).2
      simp [w, min_eq_left hpG]
    rw [h0, zero_add]
    exact Finset.sum_le_sum fun p _ ↦ sub_le_self _ (hw_nonneg p)
  have hMZ : M * (1 - Z) ≤ k + 1 := by
    have hI_split : mutualInfoBits μ =
        (∑ p ∈ Finset.univ.filter pred,
          (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal))) +
        (∑ p ∈ Finset.univ.filter (fun p ↦ ¬ pred p),
          (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal))) := by
      rw [mutualInfoBits_def, ← Fintype.sum_prod_type (f := fun p : α × β ↦
        (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)))]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ pred (fun p : α × β ↦
        (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)))).symm
    have hgood_sum : -1 ≤ ∑ p ∈ Finset.univ.filter pred,
        (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)) := by
      have hle1 : ∑ p ∈ Finset.univ.filter pred, (μA p.1).toReal * (μB p.2).toReal ≤ 1 := by
        calc ∑ p ∈ Finset.univ.filter pred, (μA p.1).toReal * (μB p.2).toReal
            ≤ ∑ p : α × β, (μA p.1).toReal * (μB p.2).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          _ = 1 := sum_prod_toReal_mul_eq_one μA μB
      have hneg : -(∑ p ∈ Finset.univ.filter pred, (μA p.1).toReal * (μB p.2).toReal) =
          ∑ p ∈ Finset.univ.filter pred, -((μA p.1).toReal * (μB p.2).toReal) :=
        (Finset.sum_neg_distrib (fun p : α × β ↦ (μA p.1).toReal * (μB p.2).toReal)).symm
      calc -1 ≤ -(∑ p ∈ Finset.univ.filter pred, (μA p.1).toReal * (μB p.2).toReal) :=
            neg_le_neg hle1
        _ = ∑ p ∈ Finset.univ.filter pred, -((μA p.1).toReal * (μB p.2).toReal) := hneg
        _ ≤ ∑ p ∈ Finset.univ.filter pred,
              (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)) :=
            Finset.sum_le_sum hgood_term
    have hbad_sum : M * (1 - Z) ≤ ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ pred p),
        (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)) := by
      calc M * (1 - Z) ≤ (∑ p ∈ Finset.univ.filter (fun p ↦ ¬ pred p), (μ p).toReal) * M := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hbad_mass hM_pos.le
        _ = ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ pred p), (μ p).toReal * M := Finset.sum_mul _ _ _
        _ ≤ ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ pred p),
              (μ p).toReal * Real.logb 2 ((μ p).toReal / ((μA p.1).toReal * (μB p.2).toReal)) :=
            Finset.sum_le_sum hbad_term
    linarith
  have h1Z : 1 - Z ≤ ε / 2 := by
    have hdiv : 1 - Z ≤ (k + 1) / M := (le_div_iff₀' hM_pos).mpr hMZ
    have hM_eq : (k + 1) / M = ε / 2 := by
      dsimp [M]
      field_simp [(by positivity : k + 1 ≠ 0), hε.ne']
    linarith
  have hZ_ge : 1 - ε / 2 ≤ Z := by linarith
  have hZ_pos : 0 < Z := by linarith
  let q : α × β → ℝ := fun p ↦
    (1 - ε / 2) * (w p / Z) + (ε / 2) * ((μA p.1).toReal * (μB p.2).toReal)
  have hq_nonneg (p : α × β) : 0 ≤ q p := by
    have h1e : 0 ≤ 1 - ε / 2 := by linarith
    have hwz : 0 ≤ w p / Z := div_nonneg (hw_nonneg p) hZ_pos.le
    have hab : 0 ≤ (μA p.1).toReal * (μB p.2).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    positivity
  have hq_sum : ∑ p : α × β, q p = 1 := by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      sum_prod_toReal_mul_eq_one μA μB]
    change (1 - ε / 2) * (Z / Z) + (ε / 2) * 1 = 1
    rw [div_self hZ_pos.ne']
    ring
  have hqENN_sum : ∑ p : α × β, ENNReal.ofReal (q p) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hq_nonneg p), hq_sum, ENNReal.ofReal_one]
  let ν : PMF (α × β) := PMF.ofFintype (fun p ↦ ENNReal.ofReal (q p)) hqENN_sum
  have hν_toReal (p : α × β) : (ν p).toReal = q p := by
    simp only [ν, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq_nonneg p)]
  refine ⟨ν, ?_, ?_⟩
  · -- Total variation bound: `pmfTVDist μ ν ≤ ε`
    have hw_tv : ∑ p : α × β, |(μ p).toReal - w p / Z| ≤ 2 * (1 - Z) := by
      have hpt (p : α × β) : |(μ p).toReal - w p / Z| ≤ ((μ p).toReal - w p) + (w p / Z - w p) := by
        have h1 : |(μ p).toReal - w p| = (μ p).toReal - w p :=
          abs_of_nonneg (sub_nonneg.mpr (hw_le p))
        have h2 : |w p - w p / Z| = w p / Z - w p := by
          rw [abs_of_nonpos]
          · ring
          · have hle : w p ≤ w p / Z := (le_div_iff₀ hZ_pos).mpr
              (mul_le_of_le_one_right (hw_nonneg p) hZ_le_one)
            linarith
        calc |(μ p).toReal - w p / Z|
            = |((μ p).toReal - w p) + (w p - w p / Z)| := by ring_nf
          _ ≤ |(μ p).toReal - w p| + |w p - w p / Z| := abs_add_le _ _
          _ = ((μ p).toReal - w p) + (w p / Z - w p) := by rw [h1, h2]
      calc ∑ p : α × β, |(μ p).toReal - w p / Z|
          ≤ ∑ p : α × β, (((μ p).toReal - w p) + (w p / Z - w p)) :=
            Finset.sum_le_sum fun p _ ↦ hpt p
        _ = (∑ p : α × β, (μ p).toReal - ∑ p : α × β, w p) +
              ((∑ p : α × β, w p) / Z - ∑ p : α × β, w p) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
        _ = (1 - Z) + (Z / Z - Z) := by rw [μ.sum_toReal_eq_one]
        _ = 2 * (1 - Z) := by rw [div_self hZ_pos.ne']; ring
    have h1e : 0 ≤ 1 - ε / 2 := by linarith
    have htv_le : pmfTVDist μ ν ≤
        (1 - ε / 2) * (1 - Z) + (ε / 2) * pmfTVDist μ (μA.prod μB) := by
      rw [pmfTVDist_def, pmfTVDist_def]
      have hsum_le : ∑ p : α × β, |(μ p).toReal - (ν p).toReal| ≤
          (1 - ε / 2) * ∑ p : α × β, |(μ p).toReal - w p / Z| +
          (ε / 2) * ∑ p : α × β, |(μ p).toReal - ((μA.prod μB) p).toReal| := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [hν_toReal p, PMF.prod_apply, ENNReal.toReal_mul]
        have hdecomp : (μ p).toReal - q p =
            (1 - ε / 2) * ((μ p).toReal - w p / Z) +
              (ε / 2) * ((μ p).toReal - (μA p.1).toReal * (μB p.2).toReal) := by
          dsimp [q]
          have hsum_id : (μ p).toReal = (1 - ε / 2) * (μ p).toReal + (ε / 2) * (μ p).toReal := by
            ring
          linarith
        rw [hdecomp]
        calc |(1 - ε / 2) * ((μ p).toReal - w p / Z) +
              (ε / 2) * ((μ p).toReal - (μA p.1).toReal * (μB p.2).toReal)|
            ≤ |(1 - ε / 2) * ((μ p).toReal - w p / Z)| +
                |(ε / 2) * ((μ p).toReal - (μA p.1).toReal * (μB p.2).toReal)| := abs_add_le _ _
          _ = (1 - ε / 2) * |(μ p).toReal - w p / Z| +
                (ε / 2) * |(μ p).toReal - (μA p.1).toReal * (μB p.2).toReal| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (a := 1 - ε / 2) h1e,
                abs_of_nonneg (a := ε / 2) (by positivity)]
      calc (1 / 2 : ℝ) * ∑ p : α × β, |(μ p).toReal - (ν p).toReal|
          ≤ (1 / 2 : ℝ) * ((1 - ε / 2) * ∑ p : α × β, |(μ p).toReal - w p / Z| +
              (ε / 2) * ∑ p : α × β, |(μ p).toReal - ((μA.prod μB) p).toReal|) :=
            mul_le_mul_of_nonneg_left hsum_le (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((1 - ε / 2) * (2 * (1 - Z)) +
              (ε / 2) * ∑ p : α × β, |(μ p).toReal - ((μA.prod μB) p).toReal|) := by
            gcongr
        _ = (1 - ε / 2) * (1 - Z) +
              (ε / 2) * ((1 / 2 : ℝ) * ∑ p : α × β, |(μ p).toReal - ((μA.prod μB) p).toReal|) := by
            ring
    have hprod_le : pmfTVDist μ (μA.prod μB) ≤ 1 := pmfTVDist_le_one μ _
    calc pmfTVDist μ ν
        ≤ (1 - ε / 2) * (1 - Z) + (ε / 2) * pmfTVDist μ (μA.prod μB) := htv_le
      _ ≤ (1 - ε / 2) * (ε / 2) + (ε / 2) * 1 := by gcongr
      _ ≤ ε := by nlinarith [sq_nonneg ε]
  · -- Max-mutual information bound: `maxMutualInfoBits ν ≤ 4 * (k + 1) / ε`
    have h4M : 4 * (k + 1) / ε = 2 * M := by dsimp [M]; ring
    rw [h4M, maxMutualInfoBits_le_iff ν (by positivity)]
    intro a b
    have hνA : (ε / 2) * (μA a).toReal ≤ (ν.map Prod.fst a).toReal := by
      rw [PMF.map_fst_apply_fintype ν a,
        ENNReal.toReal_sum (fun b' _ ↦ ν.apply_ne_top (a, b'))]
      calc (ε / 2) * (μA a).toReal
          = (ε / 2) * (μA a).toReal * ∑ b' : β, (μB b').toReal := by
            rw [μB.sum_toReal_eq_one, mul_one]
        _ = ∑ b' : β, (ε / 2) * ((μA a).toReal * (μB b').toReal) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ ↦ by ring
        _ ≤ ∑ b' : β, (ν (a, b')).toReal := by
            refine Finset.sum_le_sum fun b' _ ↦ ?_
            rw [hν_toReal (a, b')]
            dsimp [q]
            have h1e : 0 ≤ 1 - ε / 2 := by linarith
            have hwz : 0 ≤ w (a, b') / Z := div_nonneg (hw_nonneg (a, b')) hZ_pos.le
            linarith [mul_nonneg h1e hwz]
    have hνB : (ε / 2) * (μB b).toReal ≤ (ν.map Prod.snd b).toReal := by
      rw [PMF.map_snd_apply_fintype ν b,
        ENNReal.toReal_sum (fun a' _ ↦ ν.apply_ne_top (a', b))]
      calc (ε / 2) * (μB b).toReal
          = (ε / 2) * (∑ a' : α, (μA a').toReal) * (μB b).toReal := by
            rw [μA.sum_toReal_eq_one, mul_one]
        _ = ∑ a' : α, (ε / 2) * ((μA a').toReal * (μB b).toReal) := by
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        _ ≤ ∑ a' : α, (ν (a', b)).toReal := by
            refine Finset.sum_le_sum fun a' _ ↦ ?_
            rw [hν_toReal (a', b)]
            dsimp [q]
            have h1e : 0 ≤ 1 - ε / 2 := by linarith
            have hwz : 0 ≤ w (a', b) / Z := div_nonneg (hw_nonneg (a', b)) hZ_pos.le
            linarith [mul_nonneg h1e hwz]
    have hcoeff_le : (1 - ε / 2) / Z ≤ 1 := (div_le_one hZ_pos).mpr hZ_ge
    have hw_bound : w (a, b) ≤ (2 : ℝ) ^ M * (μA a).toReal * (μB b).toReal := min_le_right _ _
    have h2M_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ M := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hM_pos.le
    have hq_le : (ν (a, b)).toReal ≤ 2 * (2 : ℝ) ^ M * (μA a).toReal * (μB b).toReal := by
      rw [hν_toReal (a, b)]
      dsimp [q]
      have hab : 0 ≤ (μA a).toReal * (μB b).toReal :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have ht1 : (1 - ε / 2) * (w (a, b) / Z) ≤ (2 : ℝ) ^ M * (μA a).toReal * (μB b).toReal := by
        calc (1 - ε / 2) * (w (a, b) / Z)
            = ((1 - ε / 2) / Z) * w (a, b) := by ring
          _ ≤ 1 * ((2 : ℝ) ^ M * (μA a).toReal * (μB b).toReal) :=
              mul_le_mul hcoeff_le hw_bound (hw_nonneg (a, b)) zero_le_one
          _ = (2 : ℝ) ^ M * (μA a).toReal * (μB b).toReal := one_mul _
      have ht2 : (ε / 2) * ((μA a).toReal * (μB b).toReal) ≤
          (2 : ℝ) ^ M * (μA a).toReal * (μB b).toReal := by
        have he2 : ε / 2 ≤ (2 : ℝ) ^ M := by linarith
        calc (ε / 2) * ((μA a).toReal * (μB b).toReal)
            ≤ (2 : ℝ) ^ M * ((μA a).toReal * (μB b).toReal) :=
              mul_le_mul_of_nonneg_right he2 hab
          _ = (2 : ℝ) ^ M * (μA a).toReal * (μB b).toReal := by ring
      linarith
    have hmarg_prod : (ε ^ 2 / 4) * ((μA a).toReal * (μB b).toReal) ≤
        (ν.map Prod.fst a).toReal * (ν.map Prod.snd b).toReal := by
      calc (ε ^ 2 / 4) * ((μA a).toReal * (μB b).toReal)
          = ((ε / 2) * (μA a).toReal) * ((ε / 2) * (μB b).toReal) := by ring
        _ ≤ (ν.map Prod.fst a).toReal * (ν.map Prod.snd b).toReal :=
            mul_le_mul hνA hνB (by positivity) ENNReal.toReal_nonneg
    have hconst_le : 8 * (2 : ℝ) ^ M / ε ^ 2 ≤ (2 : ℝ) ^ (2 * M) := by
      have hexp_le : M + 3 + 2 * Real.logb 2 (1 / ε) ≤ 2 * M := by
        have hlog_inv : 2 * ε * Real.logb 2 (1 / ε) ≤ 2 * (Real.exp 1 * Real.log 2)⁻¹ := by
          rw [one_div, Real.logb_inv]
          have h := neg_inv_exp_mul_log_two_le_mul_logb_two hε.le
          linarith
        have hnum : 2 * (Real.exp 1 * Real.log 2)⁻¹ ≤ (1.09 : ℝ) := by
          have hexp_pos : 0 < Real.exp 1 * Real.log 2 :=
            mul_pos (Real.exp_pos 1) (Real.log_pos one_lt_two)
          rw [← div_eq_mul_inv, div_le_iff₀ hexp_pos]
          linarith [exp_one_mul_log_two_gt]
        have hquad : 3 * ε + 1.09 ≤ 4 * ε ^ 2 + 2 := by
          nlinarith [sq_nonneg (2 * ε - 3 / 4)]
        have hε_mul : ε * (3 + 2 * Real.logb 2 (1 / ε)) ≤ 2 * (k + 1) := by
          have h1 : ε * (3 + 2 * Real.logb 2 (1 / ε)) = 3 * ε + 2 * ε * Real.logb 2 (1 / ε) := by
            ring
          rw [h1]
          linarith
        have hdiv : 3 + 2 * Real.logb 2 (1 / ε) ≤ M := (le_div_iff₀' hε).mpr hε_mul
        linarith
      have hpow_eq : 8 * (2 : ℝ) ^ M / ε ^ 2 = (2 : ℝ) ^ (M + 3 + 2 * Real.logb 2 (1 / ε)) := by
        have h1ε : (2 : ℝ) ^ Real.logb 2 (1 / ε) = 1 / ε :=
          Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hε)
        have hsq : (2 : ℝ) ^ (2 * Real.logb 2 (1 / ε)) = (1 / ε) ^ 2 := by
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h1ε, Real.rpow_two]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          hsq]
        have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
        rw [h23]
        field_simp [hε.ne']
      rw [hpow_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hν_prod_nonneg : 0 ≤ (ν.map Prod.fst a).toReal * (ν.map Prod.snd b).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc (ν (a, b)).toReal
        ≤ 2 * (2 : ℝ) ^ M * (μA a).toReal * (μB b).toReal := hq_le
      _ = (8 * (2 : ℝ) ^ M / ε ^ 2) * ((ε ^ 2 / 4) * ((μA a).toReal * (μB b).toReal)) := by
          field_simp [hε.ne']; ring
      _ ≤ (8 * (2 : ℝ) ^ M / ε ^ 2) * ((ν.map Prod.fst a).toReal * (ν.map Prod.snd b).toReal) :=
          mul_le_mul_of_nonneg_left hmarg_prod (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * M) * ((ν.map Prod.fst a).toReal * (ν.map Prod.snd b).toReal) :=
          mul_le_mul_of_nonneg_right hconst_le hν_prod_nonneg
      _ = (2 : ℝ) ^ (2 * M) * (ν.map Prod.fst a).toReal * (ν.map Prod.snd b).toReal := by ring

end SubstateTheorem

/-! ### Non-vacuity and sharpness witnesses on `Bool × Bool` -/

section Witnesses

private noncomputable def diagonalBoolPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun p : Bool × Bool ↦ if p.1 = p.2 then (2⁻¹ : ℝ≥0∞) else 0) (by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp [ENNReal.inv_two_add_inv_two])

private lemma diagonalBoolPMF_toReal (a b : Bool) :
    (diagonalBoolPMF (a, b)).toReal = if a = b then (1 / 2 : ℝ) else 0 := by
  simp only [diagonalBoolPMF, PMF.ofFintype_apply]
  split_ifs <;> norm_num

private lemma diagonalBoolPMF_map_fst (a : Bool) :
    (diagonalBoolPMF.map Prod.fst a).toReal = 1 / 2 := by
  rw [PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum (fun b _ ↦ diagonalBoolPMF.apply_ne_top (a, b)), Fintype.sum_bool]
  cases a <;> simp [diagonalBoolPMF_toReal]

private lemma diagonalBoolPMF_map_snd (b : Bool) :
    (diagonalBoolPMF.map Prod.snd b).toReal = 1 / 2 := by
  rw [PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum (fun a _ ↦ diagonalBoolPMF.apply_ne_top (a, b)), Fintype.sum_bool]
  cases b <;> simp [diagonalBoolPMF_toReal]

private lemma bool_prod_tv_lower_bound {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 / 2 : ℝ) < |1 / 2 - p * q| + |1 / 2 - (1 - p) * (1 - q)| +
      p * (1 - q) + (1 - p) * q := by
  by_contra! hle
  set x : ℝ := p * q
  set y : ℝ := (1 - p) * (1 - q)
  have hx0 : 0 ≤ x := mul_nonneg hp0 hq0
  have hy0 : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)
  have hxy_sum : p * (1 - q) + (1 - p) * q = 1 - x - y := by dsimp [x, y]; ring
  have hxy_le : x + y ≤ 1 := by
    have hpos : 0 ≤ p * (1 - q) + (1 - p) * q :=
      add_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hq1)) (mul_nonneg (sub_nonneg.mpr hp1) hq0)
    linarith
  have hid : (p - q) ^ 2 = 1 + (x - y) ^ 2 - 2 * (x + y) := by dsimp [x, y]; ring
  have hsq : 0 ≤ 1 + (x - y) ^ 2 - 2 * (x + y) := by rw [← hid]; exact sq_nonneg (p - q)
  have hle' : |1 / 2 - x| + |1 / 2 - y| + (1 - x - y) ≤ 1 / 2 := by linarith
  by_cases hx : x ≤ 1 / 2 <;> by_cases hy : y ≤ 1 / 2
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hle'
    have hsum_ge : 3 / 4 ≤ x + y := by linarith
    have hx_ge : 1 / 4 ≤ x := by linarith
    have hy_ge : 1 / 4 ≤ y := by linarith
    nlinarith
  · push Not at hy
    rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)] at hle'
    have hx_ge : 1 / 4 ≤ x := by linarith
    have hy_le : y ≤ 3 / 4 := by linarith
    nlinarith
  · push Not at hx
    rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)] at hle'
    have hy_ge : 1 / 4 ≤ y := by linarith
    have hx_le : x ≤ 3 / 4 := by linarith
    nlinarith
  · push Not at hx hy
    linarith

/-- Non-vacuity and sharpness witness on `Bool × Bool`: the maximally correlated diagonal coupling
$\mu$ satisfies $I(A : B)_\mu = 1$ and $I_{\max}(A : B)_\mu = 1$, admits substate approximations
via `exists_substate_pmf`, and cannot be approximated within total variation distance $1 / 4$ by any
distribution $\nu$ with $I_{\max}(A : B)_\nu = 0$. -/
theorem exists_substate_witness_bool :
    ∃ μ : PMF (Bool × Bool),
      mutualInfoBits μ = 1 ∧
      maxMutualInfoBits μ = 1 ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ ν : PMF (Bool × Bool),
        pmfTVDist μ ν ≤ ε ∧ maxMutualInfoBits ν ≤ 4 * (mutualInfoBits μ + 1) / ε) ∧
      (∀ ν : PMF (Bool × Bool), pmfTVDist μ ν ≤ 1 / 4 → maxMutualInfoBits ν ≠ 0) := by
  refine ⟨diagonalBoolPMF, ?_, ?_, fun hε ↦ exists_substate_pmf diagonalBoolPMF hε le_rfl, ?_⟩
  · rw [mutualInfoBits_def, Fintype.sum_bool, Fintype.sum_bool]
    simp only [diagonalBoolPMF_toReal, diagonalBoolPMF_map_fst, diagonalBoolPMF_map_snd]
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  · rw [maxMutualInfoBits_def]
    let f : Bool × Bool → ℝ := fun p ↦ Real.logb 2 ((diagonalBoolPMF p).toReal /
      ((diagonalBoolPMF.map Prod.fst p.1).toReal * (diagonalBoolPMF.map Prod.snd p.2).toReal))
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
    have hpt : ∀ p : Bool × Bool, f p ≤ 1 := by
      rintro ⟨_ | _, _ | _⟩
      · dsimp [f]
        rw [diagonalBoolPMF_toReal, diagonalBoolPMF_map_fst, diagonalBoolPMF_map_snd]
        norm_num [hlog2]
      · dsimp [f]
        rw [diagonalBoolPMF_toReal, diagonalBoolPMF_map_fst, diagonalBoolPMF_map_snd]
        norm_num
      · dsimp [f]
        rw [diagonalBoolPMF_toReal, diagonalBoolPMF_map_fst, diagonalBoolPMF_map_snd]
        norm_num
      · dsimp [f]
        rw [diagonalBoolPMF_toReal, diagonalBoolPMF_map_fst, diagonalBoolPMF_map_snd]
        norm_num [hlog2]
    refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ hpt p) ?_
    have htt : f (true, true) = 1 := by
      dsimp [f]
      rw [diagonalBoolPMF_toReal, diagonalBoolPMF_map_fst, diagonalBoolPMF_map_snd]
      norm_num [hlog2]
    exact htt.ge.trans (Finset.le_sup' f (Finset.mem_univ (true, true)))
  · intro ν htv hmax
    have hle : ∀ p : Bool × Bool, (ν p).toReal ≤
        (ν.map Prod.fst p.1).toReal * (ν.map Prod.snd p.2).toReal := by
      rintro ⟨a, b⟩
      have h := toReal_le_two_rpow_maxMutualInfoBits_mul ν a b
      rw [hmax, Real.rpow_zero, one_mul] at h
      exact h
    have hsum_eq : ∑ p : Bool × Bool, (ν p).toReal =
        ∑ p : Bool × Bool, (ν.map Prod.fst p.1).toReal * (ν.map Prod.snd p.2).toReal := by
      rw [ν.sum_toReal_eq_one, sum_prod_toReal_mul_eq_one]
    have hprod_eq : ∀ p : Bool × Bool, (ν p).toReal =
        (ν.map Prod.fst p.1).toReal * (ν.map Prod.snd p.2).toReal :=
      fun p ↦ (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ hle q)).mp hsum_eq p (Finset.mem_univ p)
    let p : ℝ := (ν.map Prod.fst true).toReal
    let q : ℝ := (ν.map Prod.snd true).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    have hp_false : (ν.map Prod.fst false).toReal = 1 - p := by
      have h := (ν.map Prod.fst).sum_toReal_eq_one
      rw [Fintype.sum_bool] at h
      dsimp [p]
      linarith
    have hq_false : (ν.map Prod.snd false).toReal = 1 - q := by
      have h := (ν.map Prod.snd).sum_toReal_eq_one
      rw [Fintype.sum_bool] at h
      dsimp [q]
      linarith
    have hp1 : p ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := ν.map Prod.fst false)]
    have hq1 : q ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := ν.map Prod.snd false)]
    rw [pmfTVDist_def, Fintype.sum_prod_type] at htv
    simp only [Fintype.sum_bool, diagonalBoolPMF_toReal, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, hprod_eq, hp_false, hq_false] at htv
    dsimp only [p, q] at htv
    change (1 / 2 : ℝ) * ((|1 / 2 - p * q| + |0 - p * (1 - q)|) +
      (|0 - (1 - p) * q| + |1 / 2 - (1 - p) * (1 - q)|)) ≤ 1 / 4 at htv
    have h01 : |0 - p * (1 - q)| = p * (1 - q) := by
      rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hq1))]
    have h02 : |0 - (1 - p) * q| = (1 - p) * q := by
      rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hq0)]
    rw [h01, h02] at htv
    linarith [bool_prod_tv_lower_bound hp0 hp1 hq0 hq1]

end Witnesses

end InformationTheory
