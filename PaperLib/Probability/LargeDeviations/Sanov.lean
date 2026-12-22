module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Sanov's Large Deviation Theorem on Finite Alphabets via Csiszár's Method of Types
Csiszár's method of types and Sanov's large deviation theorem for empirical probability measures
of independent and identically distributed sequences on finite alphabet spaces.

## Main declarations
* `TauCeti.Probability.empiricalTypes`, `TauCeti.Probability.typeClass`,
  `TauCeti.Probability.finiteShannonEntropy`, `TauCeti.Probability.sanovRate`
* `TauCeti.Probability.ncard_empiricalTypes_bounds`,
  `TauCeti.Probability.pi_singleton_eq_zero_and_sanovRate_eq_top`,
  `TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate`,
  `TauCeti.Probability.log_pi_singleton_eq_neg_mul_entropy_add_sanovRate`
* `TauCeti.Probability.pi_typeClass_le_pi_typeClass_self`,
  `TauCeti.Probability.pi_typeClass_le_exp_neg_mul_sanovRate`,
  `TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass`,
  `TauCeti.Probability.log_pi_typeClass_bounds`
* `TauCeti.Probability.exists_empiricalTypes_absolutelyContinuous_l1_le`,
  `TauCeti.Probability.exists_empiricalTypes_tendsto_and_sanovRate`
* `TauCeti.Probability.isGoodRateFunction_sanovRate`,
  `TauCeti.Probability.map_empiricalMeasure_le_pow_mul_exp_neg_sInf`,
  `TauCeti.Probability.hasLDP_empiricalMeasure`, `TauCeti.Probability.boolBernoulliProbMeasure`,
  `TauCeti.Probability.sanovRate_boolBernoulliProbMeasure_pos_and_lt_top`,
  `TauCeti.Probability.sanovRate_boolBernoulliProbMeasure_zero_one`,
  `TauCeti.Probability.hasLDP_empiricalMeasure_pi_bool`

## References

* Nikita Polyanskii, Yihan Zhang, *Codes for the Z-channel*, arXiv:2105.01427 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set unitInterval
open scoped ENNReal NNReal
namespace TauCeti.Probability

/-! ### 1. Empirical types, type classes, Shannon entropy, and the Sanov rate functional -/

section EmpiricalTypes

/-- The set $\mathcal{P}_{n+1}(\alpha) \subseteq \mathcal{P}(\alpha)$ of $(n + 1)$-types on a
measurable space $\alpha$. -/
def empiricalTypes (α : Type*) [MeasurableSpace α] (n : ℕ) :
    Set (ProbabilityMeasure α) :=
  Set.range (empiricalMeasureOfFintype : (Fin (n + 1) → α) → ProbabilityMeasure α)

/-- Definitional expansion of `empiricalTypes`. -/
theorem empiricalTypes_def (α : Type*) [MeasurableSpace α] (n : ℕ) :
    empiricalTypes α n =
      Set.range (empiricalMeasureOfFintype : (Fin (n + 1) → α) → ProbabilityMeasure α) := rfl

variable {α : Type*} [MeasurableSpace α]

/-- Membership characterization of `empiricalTypes α n`. -/
@[simp, grind =] theorem mem_empiricalTypes_iff {n : ℕ} {ν : ProbabilityMeasure α} :
    ν ∈ empiricalTypes α n ↔ ∃ x : Fin (n + 1) → α, empiricalMeasureOfFintype x = ν := Iff.rfl

/-- Every empirical measure of an `(n + 1)`-tuple lies in `empiricalTypes α n`. -/
theorem empiricalMeasureOfFintype_mem_empiricalTypes (n : ℕ) (x : Fin (n + 1) → α) :
    empiricalMeasureOfFintype x ∈ empiricalTypes α n := ⟨x, rfl⟩

/-- The set `empiricalTypes α n` of `(n + 1)`-types on a finite space `α` is finite. -/
theorem finite_empiricalTypes [Finite α] (n : ℕ) : (empiricalTypes α n).Finite :=
  Set.finite_range _

/-- The set `empiricalTypes α n` of `(n + 1)`-types on a nonempty space `α` is nonempty. -/
theorem empiricalTypes_nonempty [Nonempty α] (n : ℕ) : (empiricalTypes α n).Nonempty :=
  Set.range_nonempty _

end EmpiricalTypes

section TypeClassAndRate
variable {α : Type*} [MeasurableSpace α]

/-- The type class $T_{n+1}(\nu) = \{x \in \alpha^{n+1} \mid \widehat{P}_x = \nu\}$. -/
def typeClass (n : ℕ) (ν : ProbabilityMeasure α) : Set (Fin (n + 1) → α) :=
  {x | empiricalMeasureOfFintype x = ν}

/-- Definitional expansion of `typeClass`. -/
theorem typeClass_def (n : ℕ) (ν : ProbabilityMeasure α) :
    typeClass n ν = {x | empiricalMeasureOfFintype x = ν} := rfl

/-- Membership characterization of `typeClass n ν`. -/
@[simp, grind =] theorem mem_typeClass_iff {n : ℕ} {ν : ProbabilityMeasure α}
    {x : Fin (n + 1) → α} : x ∈ typeClass n ν ↔ empiricalMeasureOfFintype x = ν := Iff.rfl

/-- The type class `typeClass n ν` is nonempty if and only if `ν` is an `(n + 1)`-type. -/
@[simp, grind =] theorem typeClass_nonempty_iff {n : ℕ}
    {ν : ProbabilityMeasure α} : (typeClass n ν).Nonempty ↔ ν ∈ empiricalTypes α n := Iff.rfl

/-- Distinct target measures determine disjoint type classes. -/
theorem disjoint_typeClass {n : ℕ} {ν τ : ProbabilityMeasure α} (h : ν ≠ τ) :
    Disjoint (typeClass n ν) (typeClass n τ) :=
  Set.disjoint_left.mpr fun _ hxν hxτ ↦ h (hxν.symm.trans hxτ)

/-- The Sanov rate functional $I_\mu(\nu) = D(\nu \Vert \mu)$ on `ProbabilityMeasure α`. -/
def sanovRate (μ ν : ProbabilityMeasure α) : ℝ≥0∞ := klDiv (ν : Measure α) (μ : Measure α)

/-- Definitional expansion of `sanovRate`. -/
@[grind =] theorem sanovRate_def (μ ν : ProbabilityMeasure α) :
    sanovRate μ ν = klDiv (ν : Measure α) (μ : Measure α) := rfl

/-- The Sanov rate of a probability measure relative to itself vanishes. -/
@[simp] theorem sanovRate_self (μ : ProbabilityMeasure α) : sanovRate μ μ = 0 :=
  klDiv_self (μ : Measure α)

/-- The Sanov rate `sanovRate μ ν` vanishes if and only if `ν = μ`. -/
@[simp, grind =] theorem sanovRate_eq_zero_iff {μ ν : ProbabilityMeasure α} :
    sanovRate μ ν = 0 ↔ ν = μ :=
  (klDiv_eq_zero_iff (μ := (ν : Measure α)) (ν := (μ : Measure α))).trans
    ProbabilityMeasure.toMeasure_injective.eq_iff

/-- When `ν` is not absolutely continuous with respect to `μ`, `sanovRate μ ν = ∞`. -/
theorem sanovRate_of_not_ac {μ ν : ProbabilityMeasure α}
    (h : ¬ ((ν : Measure α) ≪ (μ : Measure α))) : sanovRate μ ν = ∞ := klDiv_of_not_ac h

/-- Discrete Shannon entropy $H(\nu) = \sum_{a \in \alpha} -\nu(\{a\}) \log \nu(\{a\})$. -/
def finiteShannonEntropy [Fintype α] (ν : ProbabilityMeasure α) : ℝ :=
  ∑ a : α, Real.negMulLog ((ν : Measure α).real {a})

/-- Definitional expansion of `finiteShannonEntropy`. -/
theorem finiteShannonEntropy_def [Fintype α] (ν : ProbabilityMeasure α) :
    finiteShannonEntropy ν = ∑ a : α, Real.negMulLog ((ν : Measure α).real {a}) := rfl

/-- Shannon entropy of any probability measure on a finite measurable space is nonnegative. -/
theorem finiteShannonEntropy_nonneg [Fintype α]
    (ν : ProbabilityMeasure α) : 0 ≤ finiteShannonEntropy ν :=
  Finset.sum_nonneg fun a _ ↦ Real.negMulLog_nonneg measureReal_nonneg <| by
    rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]; exact_mod_cast ν.apply_le_one {a}

/-- The Shannon entropy of a Dirac probability measure on a finite measurable space is zero. -/
@[simp] theorem finiteShannonEntropy_dirac [Fintype α] [MeasurableSingletonClass α] (a₀ : α) :
    finiteShannonEntropy (Measure.dirac a₀).toProbabilityMeasure = 0 := by
  classical
  exact Finset.sum_eq_zero fun a _ ↦ by by_cases ha : a = a₀ <;> simp [measureReal_def, ha]

end TypeClassAndRate

/-! ### 2. Combinatorics, exact likelihood calculus, and type-class bounds -/

section ArithmeticHelpers

private lemma factorial_mul_pow_le_factorial_mul_pow (m k : ℕ) :
    m.factorial * m ^ k ≤ k.factorial * m ^ m := by
  rcases le_or_gt m k with hmk | hkm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    calc m.factorial * m ^ (m + d) = (m.factorial * m ^ d) * m ^ m := by rw [pow_add]; ring
      _ ≤ (m.factorial * (m + 1).ascFactorial d) * m ^ m := Nat.mul_le_mul_right _ <|
          Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ _) d).trans
            (Nat.pow_succ_le_ascFactorial (m + 1) d))
      _ = (m + d).factorial * m ^ m := by rw [Nat.factorial_mul_ascFactorial]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm.le
    calc (k + d).factorial * (k + d) ^ k
        = (k.factorial * (k + 1).ascFactorial d) * (k + d) ^ k := by
          rw [← Nat.factorial_mul_ascFactorial]
      _ ≤ (k.factorial * (k + d) ^ d) * (k + d) ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add k d))
      _ = k.factorial * (k + d) ^ (k + d) := by rw [mul_assoc, ← pow_add, add_comm d k]

private lemma exp_neg_mul_add_real (n : ℕ) (a b : ℝ) :
    EReal.exp (-((n + 1 : ℝ) : EReal) * ((a : EReal) + (b : EReal))) =
      EReal.exp (-((n + 1 : ℝ) : EReal) * (a : EReal)) *
        EReal.exp (-((n + 1 : ℝ) : EReal) * (b : EReal)) := by
  rw [show (-((n + 1 : ℝ) : EReal) * ((a : EReal) + (b : EReal))) =
      ((-(n + 1 : ℝ) * a + (-(n + 1 : ℝ) * b) : ℝ) : EReal) by
      rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul]; congr 1; ring,
    show (-((n + 1 : ℝ) : EReal) * (a : EReal)) = ((-(n + 1 : ℝ) * a : ℝ) : EReal) by
      rw [← EReal.coe_neg, ← EReal.coe_mul],
    show (-((n + 1 : ℝ) : EReal) * (b : EReal)) = ((-(n + 1 : ℝ) * b : ℝ) : EReal) by
      rw [← EReal.coe_neg, ← EReal.coe_mul],
    EReal.exp_coe, EReal.exp_coe, EReal.exp_coe, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

private lemma exp_neg_mul_top_eq_zero (n : ℕ) :
    EReal.exp (-((n + 1 : ℝ) : EReal) * (⊤ : EReal)) = 0 := by
  rw [EReal.mul_top_of_neg (by rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith)),
    EReal.exp_bot]

private lemma log_ennreal_add_two (n : ℕ) :
    ENNReal.log (n + 2 : ℝ≥0∞) = (Real.log ((n : ℝ) + 2) : EReal) := by
  have hbase : ((n + 2 : ℕ) : ℝ≥0∞) = (n + 2 : ℝ≥0∞) := by push_cast; rfl
  rw [ENNReal.log_pos_real (hbase ▸ Nat.cast_ne_zero.mpr (by omega))
    (hbase ▸ ENNReal.natCast_ne_top _), ← hbase, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_ofNat]

private lemma exists_tuple_with_counts {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {n : ℕ} (k : α → ℕ) (hk : ∑ a, k a = n) :
    ∃ x : Fin n → α, ∀ a, (Finset.univ.filter fun i ↦ x i = a).card = k a := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hm : (Fintype.card α : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let p : Convexity.StdSimplex ℝ≥0 α :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card α : ℝ≥0)⁻¹
      nonneg := fun _ ↦ bot_le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simp [hm] }
  have hpos : multinomialMeasure (Fintype.card (Fin n)) p {k} ≠ 0 := by
    simp only [Fintype.card_fin, multinomialMeasure_singleton, hk, ↓reduceIte,
      multinomialWeight_def, ne_eq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ k).ne')
      (Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (by simp [p, hm]))
  let S : Set (Fin n → α) :=
    (fun (x : Fin n → α) a ↦ (Finset.univ.filter fun j ↦ x j = a).card) ⁻¹' {k}
  rw [← map_card_filter_pi_categoricalMeasure (J := Fin n) p,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)] at hpos
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp fun (he : S = ∅) ↦
    hpos (by change (Measure.pi fun _ : Fin n ↦ categoricalMeasure p) S = 0; rw [he, measure_empty])
  exact ⟨x, fun a ↦ congrFun (Set.mem_singleton_iff.mp hx) a⟩

private lemma empiricalMeasureOfFintype_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {n : ℕ} (x : Fin (n + 1) → α) (a : α) :
    (empiricalMeasureOfFintype x : Measure α) {a} =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card : ℝ≥0∞) := by
  rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin]
  congr 1; rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]

private lemma empiricalMeasureOfFintype_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {n : ℕ} (x : Fin (n + 1) → α) (a : α) :
    (empiricalMeasureOfFintype x : Measure α).real {a} =
      ((n + 1 : ℝ))⁻¹ * ((Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card : ℝ) := by
  rw [measureReal_def, empiricalMeasureOfFintype_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]

private lemma pi_singleton_eq_prod_count {α : Type*} [Fintype α] [MeasurableSpace α]
    [DecidableEq α] (μ : ProbabilityMeasure α) {n : ℕ} (x : Fin (n + 1) → α) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) {x} =
      ∏ a : α, (μ : Measure α) {a} ^
        (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card := by
  rw [Measure.pi_singleton]
  conv_lhs => rw [show (Finset.univ : Finset (Fin (n + 1))) =
    Finset.univ.biUnion fun a : α ↦ Finset.univ.filter fun i ↦ x i = a by ext; simp]
  rw [Finset.prod_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i hia hib ↦
    hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)]
  exact Finset.prod_congr rfl fun a _ ↦
    (Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]).trans (by simp)

end ArithmeticHelpers

section LikelihoodHelpers
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
private lemma sum_real_mul_llr_eq_sum_log_div [Fintype α] {μ ν : ProbabilityMeasure α}
    (h : (ν : Measure α) ≪ (μ : Measure α)) :
    (∑ a : α, (ν : Measure α).real {a} * llr (ν : Measure α) (μ : Measure α) a) =
      ∑ a : α, (ν : Measure α).real {a} *
        Real.log ((ν : Measure α).real {a} / (μ : Measure α).real {a}) :=
  Finset.sum_congr rfl fun a _ ↦
    if hνa : (ν : Measure α) {a} = 0 then by simp [measureReal_def, hνa]
    else by rw [Measure.llr_eq_log_real_div_real_singleton _ _ a (fun h0 ↦ hνa (h h0))
      (measure_ne_top _ _)]

private lemma sanovRate_eq_ofReal_sum_of_ac [Fintype α] (μ ν : ProbabilityMeasure α)
    (h : (ν : Measure α) ≪ (μ : Measure α)) :
    sanovRate μ ν = ENNReal.ofReal (∑ a : α, (ν : Measure α).real {a} *
      Real.log ((ν : Measure α).real {a} / (μ : Measure α).real {a})) := by
  rw [sanovRate_def, klDiv_of_ac_of_integrable h Integrable.of_finite,
    integral_fintype (f := llr (ν : Measure α) (μ : Measure α)) (μ := (ν : Measure α))
      Integrable.of_finite]
  simpa only [probReal_univ, add_sub_cancel_right, smul_eq_mul] using
    congrArg ENNReal.ofReal (sum_real_mul_llr_eq_sum_log_div h)

private lemma sanovRate_lt_top_of_ac [Finite α] {μ ν : ProbabilityMeasure α}
    (h : (ν : Measure α) ≪ (μ : Measure α)) : sanovRate μ ν < ∞ := by
  cases nonempty_fintype α
  exact sanovRate_eq_ofReal_sum_of_ac μ ν h ▸ ENNReal.ofReal_lt_top

private lemma ac_iff_forall_singleton [Finite α] {μ ν : ProbabilityMeasure α} :
    (ν : Measure α) ≪ (μ : Measure α) ↔
      ∀ a : α, (μ : Measure α) {a} = 0 → (ν : Measure α) {a} = 0 := by
  refine ⟨fun h a ha ↦ h ha, fun h ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
  exact Finset.sum_eq_zero fun a ha ↦
    h a (measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp ha)) hs)

/-- Sample likelihood degeneracy off absolute continuity: when `widehat P_x` is not absolutely
continuous with respect to `μ`, `{x}` has product mass `0` and infinite Sanov rate. -/
theorem pi_singleton_eq_zero_and_sanovRate_eq_top [Finite α] (μ : ProbabilityMeasure α)
    {n : ℕ} {x : Fin (n + 1) → α}
    (h : ¬ ((empiricalMeasureOfFintype x : Measure α) ≪ (μ : Measure α))) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) {x} = 0 ∧
      sanovRate μ (empiricalMeasureOfFintype x) = ∞ := by
  classical
  refine ⟨?_, sanovRate_of_not_ac h⟩
  rw [ac_iff_forall_singleton] at h; push Not at h
  obtain ⟨a, hμa, hνa⟩ := h
  cases nonempty_fintype α
  rw [pi_singleton_eq_prod_count]
  exact Finset.prod_eq_zero (Finset.mem_univ a) <| by
    rw [hμa, zero_pow fun hc0 ↦ hνa (by rw [empiricalMeasureOfFintype_singleton, hc0]; simp)]

/-- Exact product sample likelihood under absolute continuity: when `widehat P_x ≪ μ`, the Sanov
rate is finite and singleton product mass equals `EReal.exp (-(n + 1) * (H + D))`. -/
theorem pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate [Fintype α] (μ : ProbabilityMeasure α)
    {n : ℕ} {x : Fin (n + 1) → α}
    (h : (empiricalMeasureOfFintype x : Measure α) ≪ (μ : Measure α)) :
    sanovRate μ (empiricalMeasureOfFintype x) < ∞ ∧
      Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) {x} =
        EReal.exp (-((n + 1 : ℝ) : EReal) *
          ((finiteShannonEntropy (empiricalMeasureOfFintype x) : EReal) +
            (sanovRate μ (empiricalMeasureOfFintype x) : EReal))) := by
  classical
  set ν := empiricalMeasureOfFintype x
  have hlt := sanovRate_lt_top_of_ac h
  refine ⟨hlt, ?_⟩
  set D := (sanovRate μ ν).toReal
  have hD_eq : D = ∑ a : α, (ν : Measure α).real {a} *
      Real.log ((ν : Measure α).real {a} / (μ : Measure α).real {a}) := by
    have hkl := integral_llr_add_sub_measure_univ_nonneg h Integrable.of_finite
    rw [integral_fintype (f := llr (ν : Measure α) (μ : Measure α)) (μ := (ν : Measure α))
      Integrable.of_finite] at hkl
    simp only [probReal_univ, add_sub_cancel_right, smul_eq_mul, sum_real_mul_llr_eq_sum_log_div h]
      at hkl
    dsimp only [D]; rw [sanovRate_eq_ofReal_sum_of_ac μ ν h, ENNReal.toReal_ofReal hkl]
  rw [(EReal.coe_ennreal_toReal hlt.ne).symm,
    show (-((n + 1 : ℝ) : EReal) * ((finiteShannonEntropy ν : EReal) + (D : EReal))) =
      ((-(n + 1 : ℝ) * (finiteShannonEntropy ν + D) : ℝ) : EReal) by
      rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul],
    EReal.exp_coe, pi_singleton_eq_prod_count,
    show (∏ a : α, (μ : Measure α) {a} ^
        (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card) =
      ENNReal.ofReal (∏ a : α, (μ : Measure α).real {a} ^
        (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card) by
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ pow_nonneg measureReal_nonneg _]
      exact Finset.prod_congr rfl fun a _ ↦ by
        rw [ENNReal.ofReal_pow measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]]
  congr 1
  have hμ_pos : ∀ a : α, (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card ≠ 0 →
      0 < (μ : Measure α).real {a} := fun a hc ↦
    ENNReal.toReal_pos (fun h0 ↦ mul_ne_zero (by simp) (Nat.cast_ne_zero.mpr hc) <|
      empiricalMeasureOfFintype_singleton x a ▸ h h0) (measure_ne_top _ _)
  have hpos_f : ∀ a : α, 0 < (μ : Measure α).real {a} ^
      (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card := fun a ↦
    if hc : (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card = 0 then by simp [hc]
    else pow_pos (hμ_pos a hc) _
  rw [← Real.exp_log (Finset.prod_pos fun a _ ↦ hpos_f a)]; congr 1
  rw [Real.log_prod fun a _ ↦ (hpos_f a).ne', finiteShannonEntropy_def, hD_eq,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hc : (Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card = 0
  · have hν0 : (ν : Measure α).real {a} = 0 := by
      rw [empiricalMeasureOfFintype_real_singleton, hc]; simp
    simp [hc, hν0]
  · have hνa_pos : 0 < (ν : Measure α).real {a} := by
      rw [empiricalMeasureOfFintype_real_singleton]
      exact mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))
    have hcard_eq : ((Finset.univ.filter fun i : Fin (n + 1) ↦ x i = a).card : ℝ) =
        (n + 1 : ℝ) * (ν : Measure α).real {a} := by
      rw [empiricalMeasureOfFintype_real_singleton]
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [Real.log_pow, hcard_eq, Real.negMulLog, Real.log_div hνa_pos.ne' (hμ_pos a hc).ne']; ring

/-- Unconditional logarithmic sample likelihood identity:
`ENNReal.log (μ^{⊗(n+1)} {x}) = -(n + 1) * (H(widehat P_x) + D(widehat P_x ‖ μ))`. -/
theorem log_pi_singleton_eq_neg_mul_entropy_add_sanovRate [Fintype α]
    (μ : ProbabilityMeasure α) {n : ℕ} (x : Fin (n + 1) → α) :
    ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) {x}) =
      -((n + 1 : ℝ) : EReal) *
        ((finiteShannonEntropy (empiricalMeasureOfFintype x) : EReal) +
          (sanovRate μ (empiricalMeasureOfFintype x) : EReal)) := by
  by_cases h : (empiricalMeasureOfFintype x : Measure α) ≪ (μ : Measure α)
  · rw [(pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate μ h).2, EReal.log_exp]
  · obtain ⟨h0, htop⟩ := pi_singleton_eq_zero_and_sanovRate_eq_top μ h
    rw [h0, htop, ENNReal.log_zero, EReal.coe_ennreal_top, EReal.coe_add_top,
      EReal.mul_top_of_neg (by rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith))]

private lemma pi_typeClass_eq_ncard_mul_exp [Fintype α] (μ ν : ProbabilityMeasure α) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (typeClass n ν) =
      ((typeClass n ν).ncard : ℝ≥0∞) *
        EReal.exp (-((n + 1 : ℝ) : EReal) *
          ((finiteShannonEntropy ν : EReal) + (sanovRate μ ν : EReal))) := by
  classical
  have hfin : (typeClass n ν).Finite := Set.toFinite _
  rw [show Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (typeClass n ν) =
      ∑ x ∈ hfin.toFinset, Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) {x} by
    conv_lhs => rw [← hfin.coe_toFinset, ← sum_measure_singleton]]
  by_cases hac : (ν : Measure α) ≪ (μ : Measure α)
  · have hterm : ∀ x ∈ hfin.toFinset,
        Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) {x} =
          EReal.exp (-((n + 1 : ℝ) : EReal) *
            ((finiteShannonEntropy ν : EReal) + (sanovRate μ ν : EReal))) := fun x hx ↦ by
      have hx_eq : empiricalMeasureOfFintype x = ν := hfin.mem_toFinset.mp hx
      subst hx_eq; exact (pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate μ hac).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card _ hfin]
  · have hterm : ∀ x ∈ hfin.toFinset,
        Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) {x} = 0 := fun x hx ↦
      (pi_singleton_eq_zero_and_sanovRate_eq_top μ ((hfin.mem_toFinset.mp hx).symm ▸ hac)).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, sanovRate_of_not_ac hac,
      EReal.coe_ennreal_top, EReal.coe_add_top, exp_neg_mul_top_eq_zero, mul_zero]

private lemma exists_count_quantization [Fintype α] (ν : ProbabilityMeasure α) (n : ℕ) :
    ∃ k : α → ℕ, (∑ a, k a = n + 1) ∧ (∀ a, (ν : Measure α) {a} = 0 → k a = 0) ∧
      ∀ a, |(k a : ℝ) - (n + 1 : ℝ) * (ν : Measure α).real {a}| ≤ 1 := by
  classical
  let p : α → ℝ := fun a ↦ (n + 1 : ℝ) * (ν : Measure α).real {a}
  have hp_nonneg : ∀ a, 0 ≤ p a := fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg
  have hp_sum : ∑ a, p a = n + 1 := by
    simp only [p, ← Finset.mul_sum]
    have h1 : ∑ a : α, (ν : Measure α) {a} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [show ∑ a : α, (ν : Measure α).real {a} = 1 by
      rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl,
      mul_one]
  let k0 : α → ℕ := fun a ↦ ⌊p a⌋₊
  have hk0_le : ∀ a, (k0 a : ℝ) ≤ p a := fun a ↦ Nat.floor_le (hp_nonneg a)
  have hp_lt : ∀ a, p a < (k0 a : ℝ) + 1 := fun a ↦ Nat.lt_floor_add_one (p a)
  have hk0_sum_le : ∑ a, k0 a ≤ n + 1 := by
    exact_mod_cast (by rw [Nat.cast_sum, ← hp_sum]; exact Finset.sum_le_sum fun a _ ↦ hk0_le a :
      ((∑ a, k0 a : ℕ) : ℝ) ≤ n + 1)
  let r : ℕ := (n + 1) - ∑ a, k0 a
  let F : Finset α := Finset.univ.filter fun a ↦ (k0 a : ℝ) < p a
  have hr_le : r ≤ F.card := by
    have hr_real : (r : ℝ) = ∑ a ∈ F, (p a - (k0 a : ℝ)) := by
      rw [Nat.cast_sub hk0_sum_le, Nat.cast_add, Nat.cast_one, Nat.cast_sum, ← hp_sum,
        ← Finset.sum_sub_distrib]
      refine (Finset.sum_subset (Finset.subset_univ F) fun a _ haF ↦ ?_).symm
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at haF
      linarith [hk0_le a]
    rcases F.eq_empty_or_nonempty with hF | hF
    · have hr0 : r = 0 := by exact_mod_cast (by simp [hr_real, hF] : (r : ℝ) = 0)
      omega
    · have hlt_card : (r : ℝ) < F.card :=
        hr_real.trans_lt <| (Finset.sum_lt_sum_of_nonempty hF fun a _ ↦
          show p a - (k0 a : ℝ) < 1 by linarith [hp_lt a]).trans_eq (by simp)
      exact (Nat.cast_lt.mp hlt_card).le
  obtain ⟨R, hRF, hRcard⟩ := Finset.exists_subset_card_eq hr_le
  refine ⟨fun a ↦ k0 a + if a ∈ R then 1 else 0, ?_, ?_, fun a ↦ ?_⟩
  · rw [Finset.sum_add_distrib, show (∑ a : α, if a ∈ R then 1 else 0) = R.card by simp, hRcard]
    omega
  · intro a ha0
    have hp0 : p a = 0 := by simp [p, measureReal_def, ha0]
    have hk0a : k0 a = 0 := by simp [k0, hp0]
    simp [hk0a, show a ∉ R from fun h ↦ by have haF := hRF h; simp [F, hk0a, hp0] at haF]
  · by_cases haR : a ∈ R <;> simp only [haR, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_zero]
    · exact abs_le.mpr ⟨by linarith [hp_lt a], by linarith [(Finset.mem_filter.mp (hRF haR)).2]⟩
    · exact abs_le.mpr ⟨by linarith [hp_lt a], by linarith [hk0_le a]⟩

end LikelihoodHelpers

section MethodOfTypesAndQuantization
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma exists_count_of_mem_empiricalTypes [Fintype α] [DecidableEq α] {n : ℕ}
    {ν : ProbabilityMeasure α} (hν : ν ∈ empiricalTypes α n) :
    ∃ k : α → ℕ, (∑ a, k a = n + 1) ∧
      (∀ a, (ν : Measure α) {a} = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (k a : ℝ≥0∞)) ∧
      ∀ x : Fin (n + 1) → α,
        x ∈ typeClass n ν ↔ ∀ a, (Finset.univ.filter fun i ↦ x i = a).card = k a := by
  rcases hν with ⟨x₀, rfl⟩
  refine ⟨fun a ↦ (Finset.univ.filter fun i : Fin (n + 1) ↦ x₀ i = a).card, ?_,
    empiricalMeasureOfFintype_singleton x₀, fun x ↦ ?_⟩
  · have hu : (Finset.univ.biUnion fun a : α ↦
        Finset.univ.filter fun i : Fin (n + 1) ↦ x₀ i = a) = Finset.univ := by ext i; simp
    have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint
        (fun a ↦ Finset.univ.filter fun i : Fin (n + 1) ↦ x₀ i = a) :=
      fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i hia hib ↦
        hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
    simpa [hu] using (Finset.card_biUnion hdisj).symm
  · rw [mem_typeClass_iff]
    refine ⟨fun hx a ↦ ?_, fun hk ↦ ProbabilityMeasure.toMeasure_injective <|
      Measure.ext_of_singleton fun a ↦ by
        rw [empiricalMeasureOfFintype_singleton, empiricalMeasureOfFintype_singleton, hk a]⟩
    have h1 : (empiricalMeasureOfFintype x : Measure α) {a} =
        (empiricalMeasureOfFintype x₀ : Measure α) {a} := by rw [hx]
    rw [empiricalMeasureOfFintype_singleton, empiricalMeasureOfFintype_singleton] at h1
    exact_mod_cast (ENNReal.mul_right_inj (by simp) (by simp)).mp h1

/-- Polynomial bound on the number of empirical types:
`1 ≤ (empiricalTypes α n).ncard ≤ (n + 2) ^ Fintype.card α`. -/
theorem ncard_empiricalTypes_bounds [Fintype α] [Nonempty α] (n : ℕ) :
    1 ≤ (empiricalTypes α n).ncard ∧ (empiricalTypes α n).ncard ≤ (n + 2) ^ Fintype.card α := by
  classical
  refine ⟨(empiricalTypes_nonempty (α := α) n).ncard_pos (finite_empiricalTypes n), ?_⟩
  let S := (finite_empiricalTypes (α := α) n).toFinset
  rw [Set.ncard_eq_toFinset_card _ (finite_empiricalTypes (α := α) n)]
  have hchoose : ∀ ν : S, ∃ f : α → Fin (n + 2),
      ∀ a, (ν.val : Measure α) {a} = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((f a : ℕ) : ℝ≥0∞) := by
    rintro ⟨ν, hνS⟩
    obtain ⟨k, hk_sum, hk_meas, -⟩ :=
      exists_count_of_mem_empiricalTypes ((finite_empiricalTypes n).mem_toFinset.mp hνS)
    refine ⟨fun a ↦ ⟨k a, ?_⟩, hk_meas⟩
    have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a) (f := k); omega
  choose Φ hΦ using hchoose
  simpa [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective Φ fun ν₁ ν₂ h12 ↦ Subtype.ext <|
      ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_singleton fun a ↦ by
        rw [hΦ ν₁ a, hΦ ν₂ a, congrFun h12 a]

/-- Mode maximality of empirical type classes: for `ν ∈ empiricalTypes α n` and any `τ`,
`ν^{⊗(n+1)} (typeClass n τ) ≤ ν^{⊗(n+1)} (typeClass n ν)`. -/
theorem pi_typeClass_le_pi_typeClass_self [Finite α] {n : ℕ} {ν : ProbabilityMeasure α}
    (hν : ν ∈ empiricalTypes α n) (τ : ProbabilityMeasure α) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (ν : Measure α)) (typeClass n τ) ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ (ν : Measure α)) (typeClass n ν) := by
  classical
  cases nonempty_fintype α
  by_cases hτ : τ ∈ empiricalTypes α n
  swap; · simp [Set.not_nonempty_iff_eq_empty.mp (mt typeClass_nonempty_iff.mp hτ)]
  obtain ⟨m, hm_sum, hm_meas, hm_iff⟩ := exists_count_of_mem_empiricalTypes hν
  obtain ⟨k, hk_sum, _, hk_iff⟩ := exists_count_of_mem_empiricalTypes hτ
  obtain ⟨p, hp⟩ := (ν : Measure α).exists_categoricalMeasure_eq
  have hmass_eq : ∀ (c : α → ℕ) (ρ : ProbabilityMeasure α), (∑ a, c a = n + 1) →
      (∀ x : Fin (n + 1) → α,
        x ∈ typeClass n ρ ↔ ∀ a, (Finset.univ.filter fun i ↦ x i = a).card = c a) →
      Measure.pi (fun _ : Fin (n + 1) ↦ (ν : Measure α)) (typeClass n ρ) =
        (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (n + 1) *
          ((Nat.multinomial Finset.univ c : ℝ≥0∞) * ∏ a : α, (m a : ℝ≥0∞) ^ c a) := by
    intro c ρ hc_sum hc_iff
    have happ :=
      congrArg (fun μ ↦ μ {c}) (map_card_filter_pi_categoricalMeasure (J := Fin (n + 1)) p)
    simp only [hp, Fintype.card_fin, multinomialMeasure_singleton, hc_sum, ↓reduceIte,
      multinomialWeight_def] at happ
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton c),
      show ((fun (x : Fin (n + 1) → α) a ↦ (Finset.univ.filter fun j ↦ x j = a).card) ⁻¹' {c}) =
        typeClass n ρ by ext x; simp [hc_iff x, funext_iff]] at happ
    rw [happ, (Finset.prod_congr rfl fun a _ ↦ by
      rw [← categoricalMeasure_singleton, hp, hm_meas a, mul_pow]).trans
      (by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hc_sum])]; ring
  rw [hmass_eq k τ hk_sum hk_iff, hmass_eq m ν hm_sum hm_iff]
  refine mul_le_mul_of_nonneg_left ?_ bot_le; norm_cast
  have hpos : 0 < (∏ a : α, (k a).factorial) * (∏ a : α, (m a).factorial) :=
    Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have hident : ∀ (u v : α → ℕ), ∑ a, u a = n + 1 →
      ((∏ a, (u a).factorial) * (∏ a, (v a).factorial)) *
        (Nat.multinomial Finset.univ u * ∏ a, m a ^ u a) =
        (n + 1).factorial * ∏ a, ((v a).factorial * m a ^ u a) := fun u v hu ↦ by
    rw [show ((∏ a, (u a).factorial) * (∏ a, (v a).factorial)) *
        (Nat.multinomial Finset.univ u * ∏ a, m a ^ u a) =
      ((∏ a, (u a).factorial) * Nat.multinomial Finset.univ u) *
        ((∏ a, (v a).factorial) * ∏ a, m a ^ u a) by ring,
      Nat.multinomial_spec, hu, Finset.prod_mul_distrib]
  rw [hident k m hk_sum, mul_comm (∏ a, (k a).factorial), hident m k hm_sum]
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun a _ ↦
    factorial_mul_pow_le_factorial_mul_pow (m a) (k a))

end MethodOfTypesAndQuantization

section TypeClassUpperBound
variable {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Sharp non-asymptotic type-class upper bound:
`Measure.pi (fun _ ↦ μ) (typeClass n ν) ≤ EReal.exp (-(n + 1) * sanovRate μ ν)`. -/
theorem pi_typeClass_le_exp_neg_mul_sanovRate (μ ν : ProbabilityMeasure α) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (typeClass n ν) ≤
      EReal.exp (-((n + 1 : ℝ) : EReal) * (sanovRate μ ν : EReal)) := by
  cases nonempty_fintype α
  by_cases hν : ν ∈ empiricalTypes α n
  swap; · simp [Set.not_nonempty_iff_eq_empty.mp (mt typeClass_nonempty_iff.mp hν)]
  by_cases hac : (ν : Measure α) ≪ (μ : Measure α)
  swap
  · rw [pi_typeClass_eq_ncard_mul_exp μ ν n, sanovRate_of_not_ac hac, EReal.coe_ennreal_top,
      EReal.coe_add_top, exp_neg_mul_top_eq_zero, mul_zero]
  have hself : ((typeClass n ν).ncard : ℝ≥0∞) *
      EReal.exp (-((n + 1 : ℝ) : EReal) * (finiteShannonEntropy ν : EReal)) ≤ 1 := by
    have h1 : Measure.pi (fun _ : Fin (n + 1) ↦ (ν : Measure α)) (typeClass n ν) ≤ 1 := prob_le_one
    rw [pi_typeClass_eq_ncard_mul_exp ν ν n, sanovRate_self] at h1; simpa using h1
  rw [pi_typeClass_eq_ncard_mul_exp μ ν n,
    (EReal.coe_ennreal_toReal (sanovRate_lt_top_of_ac hac).ne).symm,
    exp_neg_mul_add_real, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hself bot_le).trans_eq (one_mul _)

end TypeClassUpperBound

section TypeClassLowerAndQuantization
variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Sharp non-asymptotic type-class lower bound for `ν ∈ empiricalTypes α n`:
`(n + 2)^{-|α|} * EReal.exp (-(n + 1) * sanovRate μ ν) ≤ Measure.pi (fun _ ↦ μ) (typeClass n ν)`. -/
theorem inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass (μ : ProbabilityMeasure α) {n : ℕ}
    {ν : ProbabilityMeasure α} (hν : ν ∈ empiricalTypes α n) :
    (((n + 2 : ℝ≥0∞) ^ Fintype.card α)⁻¹) *
      EReal.exp (-((n + 1 : ℝ) : EReal) * (sanovRate μ ν : EReal)) ≤
        Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (typeClass n ν) := by
  classical
  by_cases hac : (ν : Measure α) ≪ (μ : Measure α)
  swap
  · rw [sanovRate_of_not_ac hac, EReal.coe_ennreal_top, exp_neg_mul_top_eq_zero, mul_zero]
    exact bot_le
  let S := (finite_empiricalTypes (α := α) n).toFinset
  have huniv : (Set.univ : Set (Fin (n + 1) → α)) = ⋃ τ ∈ S, typeClass n τ := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact ⟨empiricalMeasureOfFintype x, (finite_empiricalTypes n).mem_toFinset.mpr ⟨x, rfl⟩, rfl⟩
  have hcard_le : (S.card : ℝ≥0∞) ≤ (n + 2 : ℝ≥0∞) ^ Fintype.card α := by
    have hb := (ncard_empiricalTypes_bounds (α := α) n).2
    rw [Set.ncard_eq_toFinset_card _ (finite_empiricalTypes (α := α) n)] at hb; exact_mod_cast hb
  let mν := Measure.pi fun _ : Fin (n + 1) ↦ (ν : Measure α)
  have h1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℝ≥0∞) ^ Fintype.card α) * mν (typeClass n ν) := by
    rw [← measure_univ (μ := mν), huniv,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_typeClass hne) (fun _ _ ↦ .of_discrete)]
    exact (Finset.sum_le_sum fun τ _ ↦ pi_typeClass_le_pi_typeClass_self hν τ).trans <|
      (by simp : ∑ _τ ∈ S, mν (typeClass n ν) = (S.card : ℝ≥0∞) * mν (typeClass n ν)).trans_le
        (by gcongr)
  have hbase_eq : ((n + 2 : ℕ) : ℝ≥0∞) = (n + 2 : ℝ≥0∞) := by push_cast; rfl
  have hself_ge : ((n + 2 : ℝ≥0∞) ^ Fintype.card α)⁻¹ ≤
      ((typeClass n ν).ncard : ℝ≥0∞) *
        EReal.exp (-((n + 1 : ℝ) : EReal) * (finiteShannonEntropy ν : EReal)) := by
    rw [← (by simpa [mν] using pi_typeClass_eq_ncard_mul_exp ν ν n :
      mν (typeClass n ν) = ((typeClass n ν).ncard : ℝ≥0∞) *
        EReal.exp (-((n + 1 : ℝ) : EReal) * (finiteShannonEntropy ν : EReal)))]
    exact (mul_one (((n + 2 : ℝ≥0∞) ^ Fintype.card α)⁻¹)).symm.trans_le <|
      (mul_le_mul_of_nonneg_left h1 bot_le).trans_eq <| by
        rw [← mul_assoc, ENNReal.inv_mul_cancel
          (hbase_eq ▸ pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
          (hbase_eq ▸ ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), one_mul]
  rw [pi_typeClass_eq_ncard_mul_exp μ ν n,
    (EReal.coe_ennreal_toReal (sanovRate_lt_top_of_ac hac).ne).symm,
    exp_neg_mul_add_real, ← mul_assoc]
  gcongr

/-- Unconditional logarithmic type-class bounds for `ν ∈ empiricalTypes α n`:
`-|α| * log(n + 2) - (n + 1) * sanovRate μ ν ≤ log (μ^{⊗(n+1)}(typeClass n ν)) ≤
  -(n + 1) * sanovRate μ ν`. -/
theorem log_pi_typeClass_bounds (μ : ProbabilityMeasure α) {n : ℕ}
    {ν : ProbabilityMeasure α} (hν : ν ∈ empiricalTypes α n) :
    -((Fintype.card α : ℝ) : EReal) * ENNReal.log (n + 2 : ℝ≥0∞) +
      (-((n + 1 : ℝ) : EReal) * (sanovRate μ ν : EReal)) ≤
        ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (typeClass n ν)) ∧
      ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) (typeClass n ν)) ≤
        -((n + 1 : ℝ) : EReal) * (sanovRate μ ν : EReal) := by
  refine ⟨?_, by simpa only [EReal.log_exp] using
    ENNReal.log_monotone (pi_typeClass_le_exp_neg_mul_sanovRate μ ν n)⟩
  have hlow := ENNReal.log_monotone (inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass μ hν)
  rw [ENNReal.log_mul_add, ENNReal.log_inv, ENNReal.log_pow, EReal.log_exp] at hlow
  rwa [show -((Fintype.card α : ℕ) * ENNReal.log (n + 2 : ℝ≥0∞)) =
      -((Fintype.card α : ℝ) : EReal) * ENNReal.log (n + 2 : ℝ≥0∞) by
    rw [log_ennreal_add_two, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_neg,
      ← EReal.coe_neg, ← EReal.coe_mul, neg_mul]] at hlow

/-! ### 3. $\ell^1$ quantization density and weak / divergence approximation by types -/

/-- $\ell^1$ quantization density of empirical types: for every `ν : ProbabilityMeasure α` and `n`,
there exists `ν_n ∈ empiricalTypes α n` with `ν_n ≪ ν` and $\ell^1$ error `≤ |α| / (n + 1)`. -/
theorem exists_empiricalTypes_absolutelyContinuous_l1_le (ν : ProbabilityMeasure α) (n : ℕ) :
    ∃ ν_n ∈ empiricalTypes α n, (ν_n : Measure α) ≪ (ν : Measure α) ∧
      ∑ a : α, |(ν_n : Measure α).real {a} - (ν : Measure α).real {a}| ≤
        (Fintype.card α : ℝ) / (n + 1 : ℝ) := by
  classical
  obtain ⟨k, hk_sum, hk_zero, hk_err⟩ := exists_count_quantization ν n
  obtain ⟨x, hx⟩ := exists_tuple_with_counts k hk_sum
  refine ⟨empiricalMeasureOfFintype x, ⟨x, rfl⟩, ac_iff_forall_singleton.mpr fun a ha0 ↦ by
    rw [empiricalMeasureOfFintype_singleton, hx a, hk_zero a ha0]; simp, ?_⟩
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ) / (n + 1 : ℝ)) fun a _ ↦ ?_).trans_eq
    (by simp [div_eq_mul_inv])
  rw [show (empiricalMeasureOfFintype x : Measure α).real {a} - (ν : Measure α).real {a} =
      ((k a : ℝ) - (n + 1 : ℝ) * (ν : Measure α).real {a}) / (n + 1 : ℝ) by
    rw [empiricalMeasureOfFintype_real_singleton, hx a]
    have : (n + 1 : ℝ) ≠ 0 := hn_pos.ne'; field_simp, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right (hk_err a) hn_pos.le

end TypeClassLowerAndQuantization

section TopologicalApproximation
variable {α : Type*} [Finite α] [Nonempty α] [TopologicalSpace α] [DiscreteTopology α]
  [MeasurableSpace α] [BorelSpace α]

/-- Weak and relative-entropy approximation by empirical types: for every `ν : ProbabilityMeasure α`
on a nonempty finite discrete Borel space, there exists `ν_seq` with `ν_seq n ∈ empiricalTypes α n`,
`ν_seq n ≪ ν`, `ν_seq n → ν` weakly, and `sanovRate μ (ν_seq n) → sanovRate μ ν` for every `μ`. -/
theorem exists_empiricalTypes_tendsto_and_sanovRate (ν : ProbabilityMeasure α) :
    ∃ ν_seq : ℕ → ProbabilityMeasure α,
      (∀ n, ν_seq n ∈ empiricalTypes α n) ∧ (∀ n, (ν_seq n : Measure α) ≪ (ν : Measure α)) ∧
      Tendsto ν_seq atTop (𝓝 ν) ∧
      ∀ μ : ProbabilityMeasure α,
        Tendsto (fun n ↦ sanovRate μ (ν_seq n)) atTop (𝓝 (sanovRate μ ν)) := by
  cases nonempty_fintype α
  choose ν_seq hmem hac hl1 using fun n ↦ exists_empiricalTypes_absolutelyContinuous_l1_le ν n
  have hlim_atom : ∀ a : α,
      Tendsto (fun n ↦ (ν_seq n : Measure α).real {a}) atTop (𝓝 ((ν : Measure α).real {a})) := by
    intro a; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (Fintype.card α : ℝ) * (1 / (n + 1 : ℝ)))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs, show (Fintype.card α : ℝ) * (1 / (n + 1 : ℝ)) =
        (Fintype.card α : ℝ) / (n + 1 : ℝ) by ring]
      exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans (hl1 n)
    · rw [← mul_zero (Fintype.card α : ℝ)]
      exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨ν_seq, hmem, hac, ?_, fun μ ↦ ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hint : ∀ ρ : ProbabilityMeasure α,
        ∫ a, f a ∂(ρ : Measure α) = ∑ a : α, (ρ : Measure α).real {a} * f a := fun ρ ↦ by
      simpa [smul_eq_mul] using
        integral_fintype (μ := (ρ : Measure α)) (f := f) Integrable.of_finite
    simp_rw [hint]; exact tendsto_finsetSum _ fun a _ ↦ (hlim_atom a).mul_const (f a)
  · by_cases hac_μ : (ν : Measure α) ≪ (μ : Measure α)
    · have hfn : ∀ ρ : ProbabilityMeasure α, (ρ : Measure α) ≪ (μ : Measure α) →
          sanovRate μ ρ = ENNReal.ofReal
            (∑ a : α, ((ρ : Measure α).real {a} * Real.log ((ρ : Measure α).real {a}) -
              (ρ : Measure α).real {a} * Real.log ((μ : Measure α).real {a}))) := fun ρ hρ ↦ by
        rw [sanovRate_eq_ofReal_sum_of_ac μ ρ hρ]; congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hρa : (ρ : Measure α) {a} = 0
        · simp [measureReal_def, hρa]
        · have hρ_pos : (ρ : Measure α).real {a} ≠ 0 := by
            rw [measureReal_def]; exact (ENNReal.toReal_pos hρa (measure_ne_top _ _)).ne'
          have hμ_pos : (μ : Measure α).real {a} ≠ 0 := by
            rw [measureReal_def]
            exact (ENNReal.toReal_pos (fun h0 ↦ hρa (hρ h0)) (measure_ne_top _ _)).ne'
          rw [Real.log_div hρ_pos hμ_pos]; ring
      simp_rw [fun n ↦ hfn (ν_seq n) ((hac n).trans hac_μ), hfn ν hac_μ]
      exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_finsetSum _ fun a _ ↦
        (((Real.continuous_mul_log.tendsto _).comp (hlim_atom a)).sub ((hlim_atom a).mul_const _)))
    · obtain ⟨a₀, hμ0, hν0⟩ : ∃ a : α, (μ : Measure α) {a} = 0 ∧ (ν : Measure α) {a} ≠ 0 := by
        by_contra! hall; exact hac_μ (ac_iff_forall_singleton.mpr hall)
      have hev : ∀ᶠ n in atTop, sanovRate μ (ν_seq n) = ∞ := by
        filter_upwards [(tendsto_order.mp (hlim_atom a₀)).1 0
          (ENNReal.toReal_pos hν0 (measure_ne_top _ _))] with n hn
        exact sanovRate_of_not_ac fun hnc ↦ by simp [measureReal_def, hnc hμ0] at hn
      rw [sanovRate_of_not_ac hac_μ]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end TopologicalApproximation

/-! ### 4. Sanov's large deviation theorem and Bernoulli separation witnesses -/

section SanovTheorem

private lemma tendsto_inv_add_one_mul_log_add_two :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
    (by simpa [Real.rpow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1 one_ne_zero :
        Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp; ring
  refine (zero_mul (1 + 0 : ℝ) ▸ h1.mul h2).congr fun n ↦ ?_
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  have : (n + 2 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma map_empiricalMeasure_eq_map_pi {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α}
    {μ : ProbabilityMeasure α} (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (μ : Measure α) P) (n : ℕ) :
    P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map empiricalMeasureOfFintype := by
  have h_eq : (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ X i ω := funext fun ω ↦
    ProbabilityMeasure.toMeasure_injective <| by
      rw [empiricalMeasure_toMeasure, Function.comp_apply, empiricalMeasureOfFintype_toMeasure,
        Fintype.card_fin]
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω)) (n + 1)).symm
  have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
    measurable_empiricalMeasureOfFintype.aemeasurable hpi.aemeasurable, hpi.map_eq]

private lemma ereal_inv_mul_log_bound (c : ℝ) (n : ℕ) (s : ℝ≥0∞) :
    ((c * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) : ℝ) : EReal) + (-((s : EReal))) =
      (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ((c : EReal) * ENNReal.log (n + 2 : ℝ≥0∞) + (-((n + 1 : ℝ) : EReal) * (s : EReal))) := by
  have hspd : (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) = ((((n + 1 : ℝ))⁻¹ : ℝ) : EReal) := by
    push_cast; rfl
  rw [hspd, log_ennreal_add_two, ← EReal.coe_mul]
  rcases eq_top_or_lt_top s with rfl | hlt
  · rw [EReal.coe_ennreal_top,
      EReal.mul_top_of_neg (by rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith)),
      EReal.neg_top, EReal.add_bot, EReal.add_bot,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
  · rw [(EReal.coe_ennreal_toReal hlt.ne).symm,
      show ((c * Real.log ((n : ℝ) + 2) : ℝ) : EReal) +
        (-((n + 1 : ℝ) : EReal) * (s.toReal : EReal)) =
        ((c * Real.log ((n : ℝ) + 2) - (n + 1 : ℝ) * s.toReal : ℝ) : EReal) by
        rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring,
      show ((c * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) : ℝ) : EReal) + (-((s.toReal : EReal))) =
        ((c * (((n + 1 : ℝ))⁻¹ * Real.log ((n : ℝ) + 2)) - s.toReal : ℝ) : EReal) by
        rw [← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg],
      ← EReal.coe_mul]
    congr 1; have : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp

/-- Goodness of the Sanov relative-entropy rate functional: on any finite discrete Borel space `α`,
`sanovRate μ` is a good rate function on `ProbabilityMeasure α` (`IsGoodRateFunction`). -/
theorem isGoodRateFunction_sanovRate {α : Type*} [Finite α] [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α] (μ : ProbabilityMeasure α) :
    IsGoodRateFunction (sanovRate μ) :=
  isGoodRateFunction_of_lowerSemicontinuous <|
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk continuous_const)

/-- Universal non-asymptotic Sanov upper bound: for independent `X : ℕ → Ω → α` with common law
`μ`, every `n : ℕ`, and every `Γ : Set (ProbabilityMeasure α)` (not necessarily closed or
measurable), `(P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) Γ ≤
  (n + 2)^{|α|} * EReal.exp (-(n + 1) * sInf (sanovRate μ '' Γ))`. -/
theorem map_empiricalMeasure_le_pow_mul_exp_neg_sInf {α Ω : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → α} {μ : ProbabilityMeasure α}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure α) P)
    (n : ℕ) (Γ : Set (ProbabilityMeasure α)) :
    (P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) Γ ≤
      ((n + 2 : ℝ≥0∞) ^ Fintype.card α) *
        EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) := by
  classical
  let mμ := Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)
  let fn : (Fin (n + 1) → α) → ProbabilityMeasure α := empiricalMeasureOfFintype
  let M := mμ.map fn
  rw [map_empiricalMeasure_eq_map_pi hind hX n]
  let R := empiricalTypes α n
  have hR_fin : R.Finite := finite_empiricalTypes n
  have hsub_fin : (Γ ∩ R).Finite := hR_fin.subset inter_subset_right
  have hcompl0 : M Rᶜ = 0 := by
    rw [Measure.map_apply measurable_empiricalMeasureOfFintype hR_fin.measurableSet.compl,
      show fn ⁻¹' Rᶜ = ∅ by ext x; simp [fn, R], measure_empty]
  have hmap_le : M Γ ≤ ∑ τ ∈ hsub_fin.toFinset, mμ (typeClass n τ) :=
    ((measure_mono fun ν hν ↦ if hR : ν ∈ R then Or.inl ⟨hν, hR⟩ else Or.inr hR).trans
      (measure_union_le (Γ ∩ R) Rᶜ)).trans_eq <| by
        rw [hcompl0, add_zero,
          Measure.map_apply measurable_empiricalMeasureOfFintype hsub_fin.measurableSet,
          show fn ⁻¹' (Γ ∩ R) = ⋃ τ ∈ hsub_fin.toFinset, typeClass n τ by
            ext; simp [fn, typeClass_def],
          measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_typeClass hne)
            (fun _ _ ↦ .of_discrete)]
  have hcard_le : (hsub_fin.toFinset.card : ℝ≥0∞) ≤ (n + 2 : ℝ≥0∞) ^ Fintype.card α := by
    have h1 : hsub_fin.toFinset.card ≤ hR_fin.toFinset.card :=
      Finset.card_le_card fun τ hτ ↦ hR_fin.mem_toFinset.mpr (hsub_fin.mem_toFinset.mp hτ).2
    have h2 := (ncard_empiricalTypes_bounds (α := α) n).2
    rw [Set.ncard_eq_toFinset_card _ hR_fin] at h2; exact_mod_cast h1.trans h2
  let E := EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal))
  have hsum_le : ∑ τ ∈ hsub_fin.toFinset, mμ (typeClass n τ) ≤ ∑ _τ ∈ hsub_fin.toFinset, E :=
    Finset.sum_le_sum fun τ hτ ↦ (pi_typeClass_le_exp_neg_mul_sanovRate μ τ n).trans <|
      EReal.exp_monotone <| by
        have hinf : sInf (sanovRate μ '' Γ) ≤ sanovRate μ τ :=
          sInf_le ⟨τ, (hsub_fin.mem_toFinset.mp hτ).1, rfl⟩
        rw [mul_comm (-((n + 1 : ℝ) : EReal)), mul_comm (-((n + 1 : ℝ) : EReal))]
        exact EReal.mul_le_mul_of_nonpos_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf)
          (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
  exact (hmap_le.trans hsum_le).trans <| by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

/-- Sanov's large deviation theorem on finite alphabet spaces: for independent and identically
distributed `X : ℕ → Ω → α` with common law `μ` on a nonempty finite discrete Borel space `α`,
`P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)` satisfies the full large deviation principle
at speed `(n + 1)⁻¹` with good rate function `sanovRate μ`. -/
theorem hasLDP_empiricalMeasure {α Ω : Type*} [Finite α] [Nonempty α] [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → α} {μ : ProbabilityMeasure α}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure α) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) (sanovRate μ) := by
  cases nonempty_fintype α
  let err : ℕ → ℝ := fun n ↦ (Fintype.card α : ℝ) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ))
  have hpoly : Tendsto err atTop (𝓝 0) := by
    simpa [err, mul_zero] using tendsto_const_nhds.mul tendsto_inv_add_one_mul_log_add_two
  have hspd_nonneg : ∀ n : ℕ, (0 : EReal) ≤ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
    fun n ↦ EReal.coe_nonneg.mpr (((n + 1 : ℝ≥0))⁻¹).coe_nonneg
  refine ⟨(isGoodRateFunction_sanovRate μ).lowerSemicontinuous, fun G hG ↦ ?_, fun F _ ↦ ?_⟩
  · rw [EReal.neg_le, EReal.coe_ennreal_iInf]
    refine le_iInf fun ν ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun hνG ↦ EReal.neg_le.1 ?_
    obtain ⟨ν_seq, hmem, _, hweak, hrate⟩ := exists_empiricalTypes_tendsto_and_sanovRate ν
    have hev_le : ∀ᶠ n : ℕ in atTop,
        ((-err n : ℝ) : EReal) + (-((sanovRate μ (ν_seq n) : EReal))) ≤
          (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log ((P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) G) := by
      filter_upwards [hweak.eventually (hG.mem_nhds hνG)] with n hnG
      have hmeas_ge : Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α))
          (typeClass n (ν_seq n)) ≤
          (P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) G := by
        rw [map_empiricalMeasure_eq_map_pi hind hX n,
          Measure.map_apply measurable_empiricalMeasureOfFintype hG.measurableSet]
        exact measure_mono fun x hx ↦
          Set.mem_preimage.mpr (by rw [mem_typeClass_iff.mp hx]; exact hnG)
      have hlog_ge := (log_pi_typeClass_bounds μ (hmem n)).1.trans (ENNReal.log_monotone hmeas_ge)
      rw [show (-err n : ℝ) =
          (-(Fintype.card α : ℝ)) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) by
          dsimp only [err]; ring,
        ereal_inv_mul_log_bound (-(Fintype.card α : ℝ)) n (sanovRate μ (ν_seq n)),
        EReal.coe_neg]
      exact mul_le_mul_of_nonneg_left hlog_ge (hspd_nonneg n)
    have hlim_neg_err : liminf (fun n ↦ ((-err n : ℝ) : EReal)) atTop = 0 := by
      simpa using (EReal.tendsto_coe.2 hpoly.neg).liminf_eq
    have hlim_neg_rate : liminf (fun n ↦ -((sanovRate μ (ν_seq n) : EReal))) atTop =
        -((sanovRate μ ν : EReal)) :=
      (((continuous_neg.comp continuous_coe_ennreal_ereal).tendsto _).comp (hrate μ)).liminf_eq
    refine (by rw [hlim_neg_rate, hlim_neg_err, zero_add] :
      -((sanovRate μ ν : EReal)) =
        liminf (fun n ↦ ((-err n : ℝ) : EReal)) atTop +
          liminf (fun n ↦ -((sanovRate μ (ν_seq n) : EReal))) atTop).trans_le ?_
    exact EReal.le_liminf_add.trans (liminf_le_liminf hev_le)
  · have hpt : ∀ n : ℕ,
        (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log ((P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n)) F) ≤
        ((err n : ℝ) : EReal) + (-((⨅ ν ∈ F, sanovRate μ ν : ℝ≥0∞) : EReal)) := fun n ↦ by
      have hub := ENNReal.log_monotone (map_empiricalMeasure_le_pow_mul_exp_neg_sInf hind hX n F)
      rw [ENNReal.log_mul_add, ENNReal.log_pow, EReal.log_exp, sInf_image,
        ← EReal.coe_natCast] at hub
      exact (mul_le_mul_of_nonneg_left hub (hspd_nonneg n)).trans_eq
        (ereal_inv_mul_log_bound (Fintype.card α : ℝ) n (⨅ ν ∈ F, sanovRate μ ν)).symm
    exact (limsup_le_limsup (Eventually.of_forall hpt)).trans_eq
      ((limsup_coe_add_of_tendsto_zero hpoly _).trans (limsup_const _))

end SanovTheorem

section Witnesses

/-- Bernoulli probability measure `Ber(true, false, p)` on `Bool` for `p : unitInterval`. -/
def boolBernoulliProbMeasure (p : I) : ProbabilityMeasure Bool :=
  (bernoulliMeasure true false p).toProbabilityMeasure

/-- Definitional expansion of `boolBernoulliProbMeasure` as a `Measure Bool`. -/
theorem boolBernoulliProbMeasure_def (p : I) :
    (boolBernoulliProbMeasure p : Measure Bool) = bernoulliMeasure true false p := rfl

/-- Real mass of `{true}` under `boolBernoulliProbMeasure p` equals `p`. -/
theorem boolBernoulliProbMeasure_real_true (p : I) :
    (boolBernoulliProbMeasure p : Measure Bool).real {true} = p := by
  simp [boolBernoulliProbMeasure_def]

/-- Real mass of `{false}` under `boolBernoulliProbMeasure p` equals `1 - p`. -/
theorem boolBernoulliProbMeasure_real_false (p : I) :
    (boolBernoulliProbMeasure p : Measure Bool).real {false} = 1 - p := by
  simp [boolBernoulliProbMeasure_def]

/-- Distinct Bernoulli laws on `[Nontrivial Bool]` with interior reference parameter `0 < p < 1`
have strictly positive, finite Sanov rate
`0 < sanovRate (boolBernoulliProbMeasure p) (boolBernoulliProbMeasure q) < ∞`. -/
theorem sanovRate_boolBernoulliProbMeasure_pos_and_lt_top {p q : I} (hpq : p ≠ q)
    (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) :
    0 < sanovRate (boolBernoulliProbMeasure p) (boolBernoulliProbMeasure q) ∧
      sanovRate (boolBernoulliProbMeasure p) (boolBernoulliProbMeasure q) < ∞ := by
  have hpos : ∀ b : Bool, (boolBernoulliProbMeasure p : Measure Bool) {b} ≠ 0 := fun b h0 ↦ by
    have hr : (boolBernoulliProbMeasure p : Measure Bool).real {b} = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    cases b
    · rw [boolBernoulliProbMeasure_real_false] at hr; linarith
    · rw [boolBernoulliProbMeasure_real_true] at hr; linarith
  refine ⟨pos_iff_ne_zero.mpr fun hz ↦ hpq.symm ?_, ?_⟩
  · have ht : (boolBernoulliProbMeasure q : Measure Bool).real {true} =
        (boolBernoulliProbMeasure p : Measure Bool).real {true} :=
      congrArg (fun ν : ProbabilityMeasure Bool ↦ (ν : Measure Bool).real {true})
        (sanovRate_eq_zero_iff.mp hz)
    rw [boolBernoulliProbMeasure_real_true, boolBernoulliProbMeasure_real_true] at ht
    exact Subtype.ext ht
  · rw [sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hpos]; exact ENNReal.ofReal_lt_top

/-- Mutually singular Dirac Bernoulli laws `Ber(true, false, 0) = δ_false` and
`Ber(true, false, 1) = δ_true` on `[Nontrivial Bool]` have infinite Sanov rate. -/
@[simp] theorem sanovRate_boolBernoulliProbMeasure_zero_one :
    sanovRate (boolBernoulliProbMeasure 0) (boolBernoulliProbMeasure 1) = ∞ :=
  sanovRate_of_not_ac fun hac ↦ one_ne_zero <|
    (by simp [boolBernoulliProbMeasure_def] :
        (boolBernoulliProbMeasure 1 : Measure Bool) {true} = 1).symm.trans
      (hac (by simp [boolBernoulliProbMeasure_def] :
        (boolBernoulliProbMeasure 0 : Measure Bool) {true} = 0))

/-- Active domain-authentic witness of Sanov's large deviation principle on `[Nontrivial Bool]`
for canonical coordinate projections on the infinite product space `(ℕ → Bool, μ^ℕ)`. -/
theorem hasLDP_empiricalMeasure_pi_bool (μ : ProbabilityMeasure Bool) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Bool)).map
        (fun ω ↦ empiricalMeasure (fun k ↦ ω k) n))
      (sanovRate μ) :=
  hasLDP_empiricalMeasure (P := Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Bool))
    (X := fun k ω ↦ ω k) (iIndepFun_infinitePi (X := fun _ b ↦ b) fun _ ↦ measurable_id)
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (μ : Measure Bool)) k).hasLaw)

end Witnesses

end TauCeti.Probability
