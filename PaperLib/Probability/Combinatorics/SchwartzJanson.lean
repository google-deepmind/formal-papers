module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Schwartz–Vardy Janson Inequality, Inverse Binomial Moments, and Janson's Tail Bound

Reusable combinatorial-probability infrastructure for independent Boolean random variables,
Mathlib's `setBer(u, p)`, and `Bin(n, p)`:
1. Subset-containment indicators `subsetIndicator`, family counts `subsetCount`, overlap counts
   `overlapCount`, the conditioning bridge `setBer(u, p)[| {S | A ⊆ S}] = setBer(u, p).map (· ∪ A)`,
   and the Schwartz–Vardy (2011) Janson-type zero-tail bound both for arbitrary heterogeneous
   families of independent Boolean random variables (`iIndepFun`) with no positivity hypothesis on
   marginal probabilities and for `setBer(u, p)` over arbitrary index types $\iota$ and all
   $p \in [0, 1]$.
2. Binomial cardinality law for `S ↦ #(T.filter (· ∈ S))` and `S ↦ (S ∩ T).ncard` under
   `setBer(u, p)`, the Chao–Strawderman inverse moment identity
   $\mathbb{E}[(K + 1)^{-1}] = (1 - (1 - p)^{n + 1}) / (p(n + 1))$ ($p > 0$), antitonicity of
   $n \mapsto (1 - (1 - p)^n) / n$, and rational lower bounds $p / (1 + p x) \le (1 - (1 - p)^x)/x$.
3. Janson's binomial upper-tail bound $\mathbb{P}(K \ge n p + a) \le
   \exp(-(a^2 / (2 n p))(1 - a / (3 n p)))$ in additive and multiplicative forms, plus concrete
   `[Nontrivial]` witnesses for heterogeneous independent Booleans, `setBer(Fin 3, 1/2)`,
   `Bin(2, 1/2)`, and `Bin(4, 1/2)`.

## Main declarations

- `ProbabilityTheory.subsetIndicator`, `ProbabilityTheory.subsetCount`,
  `ProbabilityTheory.overlapCount`: containment indicators, family counts, and overlap counts.
- `ProbabilityTheory.cond_setBernoulli_subset_finset`,
  `ProbabilityTheory.integral_cond_setBernoulli_subset_finset`: set-Bernoulli conditioning bridge.
- `ProbabilityTheory.schwartz_janson_iIndepFun_le`,
  `ProbabilityTheory.schwartz_janson_iIndepFun_le_of_subset`,
  `ProbabilityTheory.schwartz_janson_union_le`, `ProbabilityTheory.schwartz_janson_le`,
  `ProbabilityTheory.schwartz_janson_le_of_subset`: heterogeneous and set-Bernoulli Schwartz–Vardy
  Janson-type inequalities.
- `ProbabilityTheory.hasLaw_ncard_inter_setBernoulli`,
  `ProbabilityTheory.hasLaw_card_filter_mem_setBernoulli`,
  `ProbabilityTheory.integral_inv_add_one_binomial`,
  `ProbabilityTheory.integral_inv_add_one_of_hasLaw_binomial`,
  `ProbabilityTheory.integral_inv_add_one_card_filter_setBernoulli`,
  `ProbabilityTheory.one_sub_pow_div_antitone_nat`,
  `ProbabilityTheory.one_sub_pow_div_mul_antitone_nat`,
  `ProbabilityTheory.div_one_add_mul_le_one_sub_pow_div`,
  `ProbabilityTheory.div_one_add_mul_le_one_sub_rpow_div`,
  `ProbabilityTheory.inv_one_add_mul_le_one_sub_pow_div_mul`,
  `ProbabilityTheory.sq_div_one_add_mul_le_mul_one_sub_pow_div`: binomial cardinality bridge,
  Chao–Strawderman inverse moment identity, antitonicity, and rational lower bounds.
- `ProbabilityTheory.binomial_real_ge_add_le_exp_janson`,
  `ProbabilityTheory.measureReal_ge_add_le_exp_janson_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_janson_of_hasLaw_binomial`: Janson's
  binomial upper-tail inequalities.
- `ProbabilityTheory.exists_nontrivial_schwartz_janson_iIndepFun_witness`,
  `ProbabilityTheory.exists_nontrivial_schwartz_janson_witness`,
  `ProbabilityTheory.exists_nontrivial_inv_add_one_binomial_witness`,
  `ProbabilityTheory.exists_nontrivial_janson_binomial_tail_witness`: concrete witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Subset-containment indicators, counts, and overlap counts -/

section SubsetIndicators

variable {ι : Type*}

/-- Real-valued indicator of the finite-subset containment event $A \subseteq S$. -/
noncomputable def subsetIndicator (A : Finset ι) (S : Set ι) : ℝ := by
  classical exact if (A : Set ι) ⊆ S then 1 else 0

/-- Definitional expansion of `subsetIndicator`. -/
theorem subsetIndicator_def (A : Finset ι) (S : Set ι) :
    subsetIndicator A S = by classical exact if (A : Set ι) ⊆ S then 1 else 0 := rfl

@[simp, grind =]
theorem subsetIndicator_of_subset {A : Finset ι} {S : Set ι} (h : (A : Set ι) ⊆ S) :
    subsetIndicator A S = 1 := by classical simp [subsetIndicator_def, h]

@[simp, grind =]
theorem subsetIndicator_of_not_subset {A : Finset ι} {S : Set ι} (h : ¬ (A : Set ι) ⊆ S) :
    subsetIndicator A S = 0 := by classical simp [subsetIndicator_def, h]

/-- For the empty finset, `subsetIndicator ∅ S = 1`. -/
@[grind =]
theorem subsetIndicator_empty (S : Set ι) :
    subsetIndicator (∅ : Finset ι) S = 1 := subsetIndicator_of_subset (by simp)

/-- `subsetIndicator A` agrees with the indicator of $\{S \mid A \subseteq S\}$. -/
theorem subsetIndicator_eq_indicator (A : Finset ι) :
    subsetIndicator A = {S : Set ι | (A : Set ι) ⊆ S}.indicator (1 : Set ι → ℝ) := by
  ext S; by_cases h : (A : Set ι) ⊆ S <;> simp [h]

/-- `subsetIndicator` is nonnegative. -/
theorem subsetIndicator_nonneg (A : Finset ι) (S : Set ι) : 0 ≤ subsetIndicator A S := by
  by_cases h : (A : Set ι) ⊆ S <;> simp [h]

/-- `subsetIndicator` is bounded above by $1$. -/
theorem subsetIndicator_le_one (A : Finset ι) (S : Set ι) : subsetIndicator A S ≤ 1 := by
  by_cases h : (A : Set ι) ⊆ S <;> simp [h]

/-- `subsetIndicator A` is monotone in $S$ under set inclusion. -/
theorem subsetIndicator_mono (A : Finset ι) : Monotone (subsetIndicator A) := fun S₁ S₂ hS ↦ by
  by_cases h1 : (A : Set ι) ⊆ S₁
  · simp [h1, h1.trans hS]
  · simp [h1, subsetIndicator_nonneg]

/-- `subsetIndicator A` is measurable on the cylinder $\sigma$-algebra of `Set ι`. -/
@[fun_prop]
theorem measurable_subsetIndicator (A : Finset ι) : Measurable (subsetIndicator A) :=
  subsetIndicator_eq_indicator A ▸ measurable_one.indicator (measurableSet_subset_finset A)

/-- Under `setBer(u, p)` with $A \subseteq u$, `subsetIndicator A` has expectation $p^{|A|}$. -/
theorem integral_subsetIndicator_setBernoulli {u : Set ι} (p : unitInterval)
    {A : Finset ι} (hAu : (A : Set ι) ⊆ u) :
    ∫ S, subsetIndicator A S ∂setBer(u, p) = (p : ℝ) ^ #A := by
  rw [subsetIndicator_eq_indicator, integral_indicator_one (measurableSet_subset_finset A),
    setBernoulli_real_subset_finset p hAu]

/-- Number of sets $A \in \mathcal{F}$ contained in $S$, valued in $\mathbb{R}$. -/
noncomputable def subsetCount (ℱ : Finset (Finset ι)) (S : Set ι) : ℝ :=
  ∑ A ∈ ℱ, subsetIndicator A S

/-- Definitional expansion of `subsetCount`. -/
theorem subsetCount_def (ℱ : Finset (Finset ι)) (S : Set ι) :
    subsetCount ℱ S = ∑ A ∈ ℱ, subsetIndicator A S := rfl

@[simp, grind =]
theorem subsetCount_empty (S : Set ι) :
    subsetCount (∅ : Finset (Finset ι)) S = 0 := by simp [subsetCount_def]

/-- `subsetCount` is nonnegative. -/
theorem subsetCount_nonneg (ℱ : Finset (Finset ι)) (S : Set ι) :
    0 ≤ subsetCount ℱ S := Finset.sum_nonneg fun A _ ↦ subsetIndicator_nonneg A S

/-- `subsetCount ℱ S = 0` holds iff no set $A \in \mathcal{F}$ is contained in $S$. -/
theorem subsetCount_eq_zero_iff (ℱ : Finset (Finset ι)) (S : Set ι) :
    subsetCount ℱ S = 0 ↔ ∀ A ∈ ℱ, ¬ (A : Set ι) ⊆ S := by
  rw [subsetCount_def, Finset.sum_eq_zero_iff_of_nonneg fun A _ ↦ subsetIndicator_nonneg A S]
  refine forall₂_congr fun A _ ↦ ?_
  by_cases h : (A : Set ι) ⊆ S <;> simp [h]

/-- `subsetCount` is monotone in the subset family $\mathcal{F}$. -/
theorem subsetCount_mono {ℱ₁ ℱ₂ : Finset (Finset ι)} (h : ℱ₁ ⊆ ℱ₂) (S : Set ι) :
    subsetCount ℱ₁ S ≤ subsetCount ℱ₂ S :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun A _ _ ↦ subsetIndicator_nonneg A S

/-- `subsetCount ℱ` is monotone in $S$ under set inclusion. -/
theorem subsetCount_mono_set (ℱ : Finset (Finset ι)) : Monotone (subsetCount ℱ) :=
  fun _ _ hS ↦ Finset.sum_le_sum fun A _ ↦ subsetIndicator_mono A hS

/-- `subsetCount ℱ` is measurable on `Set ι`. -/
@[fun_prop]
theorem measurable_subsetCount (ℱ : Finset (Finset ι)) : Measurable (subsetCount ℱ) :=
  Finset.measurable_sum ℱ fun A _ ↦ measurable_subsetIndicator A

/-- Number of sets $B \in \mathcal{F}$ intersecting $A$ and contained in $S$, valued in
$\mathbb{R}$. -/
noncomputable def overlapCount [DecidableEq ι]
    (ℱ : Finset (Finset ι)) (A : Finset ι) (S : Set ι) : ℝ :=
  ∑ B ∈ ℱ.filter (fun B ↦ ¬ Disjoint A B), subsetIndicator B S

/-- Definitional expansion of `overlapCount`. -/
theorem overlapCount_def [DecidableEq ι] (ℱ : Finset (Finset ι)) (A : Finset ι) (S : Set ι) :
    overlapCount ℱ A S = ∑ B ∈ ℱ.filter (fun B ↦ ¬ Disjoint A B), subsetIndicator B S := rfl

@[simp, grind =]
theorem overlapCount_empty [DecidableEq ι] (A : Finset ι) (S : Set ι) :
    overlapCount (∅ : Finset (Finset ι)) A S = 0 := by simp [overlapCount_def]

/-- `overlapCount` is nonnegative. -/
theorem overlapCount_nonneg [DecidableEq ι] (ℱ : Finset (Finset ι)) (A : Finset ι) (S : Set ι) :
    0 ≤ overlapCount ℱ A S := Finset.sum_nonneg fun B _ ↦ subsetIndicator_nonneg B S

/-- `overlapCount ℱ A` is monotone in $S$ under set inclusion. -/
theorem overlapCount_mono_set [DecidableEq ι] (ℱ : Finset (Finset ι)) (A : Finset ι) :
    Monotone (overlapCount ℱ A) :=
  fun _ _ hS ↦ Finset.sum_le_sum fun B _ ↦ subsetIndicator_mono B hS

/-- `overlapCount` is bounded above by `subsetCount`. -/
theorem overlapCount_le_subsetCount [DecidableEq ι]
    (ℱ : Finset (Finset ι)) (A : Finset ι) (S : Set ι) :
    overlapCount ℱ A S ≤ subsetCount ℱ S := subsetCount_mono (Finset.filter_subset _ ℱ) S

/-- If $A \in \mathcal{F}$ is nonempty and $A \subseteq S$, then $1 \le
\mathrm{overlapCount}\,\mathcal{F}\,A\,S$. -/
theorem one_le_overlapCount [DecidableEq ι] {ℱ : Finset (Finset ι)}
    {A : Finset ι} {S : Set ι} (hAℱ : A ∈ ℱ) (hAne : A.Nonempty) (hAS : (A : Set ι) ⊆ S) :
    1 ≤ overlapCount ℱ A S :=
  (subsetIndicator_of_subset hAS).symm.trans_le <| Finset.single_le_sum
    (fun B _ ↦ subsetIndicator_nonneg B S)
    (Finset.mem_filter.mpr ⟨hAℱ, fun hdj ↦ hAne.ne_empty (disjoint_self.mp hdj)⟩)

/-- `overlapCount ℱ A` is measurable on `Set ι`. -/
@[fun_prop]
theorem measurable_overlapCount [DecidableEq ι] (ℱ : Finset (Finset ι)) (A : Finset ι) :
    Measurable (overlapCount ℱ A) :=
  Finset.measurable_sum _ fun B _ ↦ measurable_subsetIndicator B

end SubsetIndicators

/-! ### 2. Set-Bernoulli conditioning bridge -/

section SetBernoulliConditioning

/-- Conditioning `setBer(u, p)` on $\{S \mid A \subseteq S\}$ (for $A \subseteq u$ and $p > 0$)
coincides with pushing `setBer(u, p)` forward along $S \mapsto S \cup A$. -/
theorem cond_setBernoulli_subset_finset {ι : Type*} {u : Set ι} (p : unitInterval)
    {A : Finset ι} (hAu : (A : Set ι) ⊆ u) (hp : 0 < (p : ℝ)) :
    (setBer(u, p))[| {S : Set ι | (A : Set ι) ⊆ S}] =
      (setBer(u, p)).map (fun S : Set ι ↦ S ∪ (A : Set ι)) := by
  let E : Set (Set ι) := {S : Set ι | (A : Set ι) ⊆ S}
  let φ : Set ι → Set ι := fun S ↦ S ∪ (A : Set ι)
  have hmE : MeasurableSet E := measurableSet_subset_finset A
  have hmφ : Measurable φ := measurable_id.union measurable_const
  have hp_ne : (toNNReal p : ℝ≥0∞) ≠ 0 := fun h0 ↦ hp.ne' <| by
    simpa [unitInterval.coe_toNNReal] using congrArg NNReal.toReal (ENNReal.coe_eq_zero.mp h0)
  have hE_ne0 : setBer(u, p) E ≠ 0 :=
    setBernoulli_subset_finset p hAu ▸ pow_ne_zero #A hp_ne
  ext T hmT; rw [cond_apply hmE, Measure.map_apply hmφ hmT]
  have hind := indepFun_inter_setBernoulli u p (disjoint_compl_right (a := (A : Set ι)))
  have hE_pre : (fun S : Set ι ↦ S ∩ (A : Set ι)) ⁻¹' E = E := by ext S; simp [E]
  have hT_pre : (fun S : Set ι ↦ S ∩ (A : Set ι)ᶜ) ⁻¹' (φ ⁻¹' T) = φ ⁻¹' T := by
    ext S; have hunion : S ∩ (A : Set ι)ᶜ ∪ (A : Set ι) = S ∪ (A : Set ι) := by
      ext x; by_cases hx : x ∈ (A : Set ι) <;> simp [hx]
    simp only [φ, Set.mem_preimage, hunion]
  have hinter : E ∩ T = ((fun S : Set ι ↦ S ∩ (A : Set ι)) ⁻¹' E) ∩
      ((fun S : Set ι ↦ S ∩ (A : Set ι)ᶜ) ⁻¹' (φ ⁻¹' T)) := by
    rw [hE_pre, hT_pre]; ext S
    simp only [E, φ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨hAS, hST⟩ ↦ ⟨hAS, by rwa [Set.union_eq_left.mpr hAS]⟩,
      fun ⟨hAS, hST⟩ ↦ ⟨hAS, by rwa [Set.union_eq_left.mpr hAS] at hST⟩⟩
  have hprob := hind.measure_inter_preimage_eq_mul E (φ ⁻¹' T) hmE (hmφ hmT)
  rw [← hinter, hE_pre, hT_pre] at hprob
  rw [hprob, ENNReal.inv_mul_cancel_left hE_ne0 (measure_ne_top _ _)]

/-- Integral form of `cond_setBernoulli_subset_finset`. -/
theorem integral_cond_setBernoulli_subset_finset {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Set ι} (p : unitInterval) {A : Finset ι}
    (hAu : (A : Set ι) ⊆ u) (hp : 0 < (p : ℝ)) {f : Set ι → E} (hf : StronglyMeasurable f) :
    ∫ S, f S ∂(setBer(u, p))[| {S : Set ι | (A : Set ι) ⊆ S}] =
      ∫ S, f (S ∪ (A : Set ι)) ∂setBer(u, p) := by
  have hm : Measurable (fun S : Set ι ↦ S ∪ (A : Set ι)) := measurable_id.union measurable_const
  rw [cond_setBernoulli_subset_finset p hAu hp,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]

end SetBernoulliConditioning

/-! ### 3. Schwartz–Vardy (2011) Janson-type zero-tail inequality -/

section SchwartzJansonInequality

private lemma hasDerivAt_one_sub_exp_neg_div {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x * c)) / c) (Real.exp (-t * c)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x * c) (-c) t := by
    simpa using ((hasDerivAt_id t).neg.mul_const c)
  have h2 := (by simpa [mul_comm] using h1.exp.const_sub 1 :
    HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x * c)) (-(-c * Real.exp (-t * c))) t).div_const c
  rwa [show -(-c * Real.exp (-t * c)) / c = Real.exp (-t * c) by field_simp [hc]] at h2

private def productWeight {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) (T : Finset V) : ℝ :=
  (∏ i ∈ T, p i) * (∏ i ∈ Tᶜ, (1 - p i))

private lemma productWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (T : Finset V) :
    0 ≤ productWeight p T :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ hp0 i)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hp1 i))

private lemma sum_productWeight {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    ∑ T : Finset V, productWeight p T = 1 := by
  have h := Finset.prod_add p (fun i ↦ 1 - p i) (Finset.univ : Finset V)
  have h1 : ∏ i ∈ (Finset.univ : Finset V), (p i + (1 - p i)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by ring
  rw [h1, Finset.powerset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun T _ ↦ by simp [productWeight, Finset.compl_eq_univ_sdiff]

private lemma sum_productWeight_subset_mul {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (A : Finset V) (f : Finset V → ℝ) :
    (∑ T : Finset V, if A ⊆ T then productWeight p T * f T else 0) =
      (∏ i ∈ A, p i) * ∑ T : Finset V, productWeight p T * f (T ∪ A) := by
  let wA : Finset V → ℝ := fun T₁ ↦ (∏ i ∈ T₁, p i) * (∏ i ∈ A \ T₁, (1 - p i))
  let wAc : Finset V → ℝ := fun T₂ ↦ (∏ i ∈ T₂, p i) * (∏ i ∈ Aᶜ \ T₂, (1 - p i))
  have hsplit : ∀ T₁ ∈ A.powerset, ∀ T₂ ∈ Aᶜ.powerset,
      productWeight p (T₁ ∪ T₂) = wA T₁ * wAc T₂ := by
    intro T₁ h1 T₂ h2
    have h1' : T₁ ⊆ A := Finset.mem_powerset.mp h1
    have h2' : T₂ ⊆ Aᶜ := Finset.mem_powerset.mp h2
    have hdj : Disjoint T₁ T₂ :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_compl.mp (h2' hx2)) (h1' hx1)
    have hcompl : (T₁ ∪ T₂)ᶜ = (A \ T₁) ∪ (Aᶜ \ T₂) := by
      ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
      by_cases hx : x ∈ A
      · simp only [hx, not_true_eq_false, false_and, or_false, true_and, and_iff_left_iff_imp]
        intro _ hx2; exact (Finset.mem_compl.mp (h2' hx2)) hx
      · simp only [hx, false_and, false_or, not_false_eq_true, true_and, and_iff_right_iff_imp]
        intro _ hx1; exact hx (h1' hx1)
    have hdj_c : Disjoint (A \ T₁) (Aᶜ \ T₂) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp hx2).1) (Finset.mem_sdiff.mp hx1).1
    simp only [productWeight, wA, wAc, Finset.prod_union hdj, hcompl, Finset.prod_union hdj_c]
    ring
  have hrhs_bij : ∑ T : Finset V, productWeight p T * f (T ∪ A) =
      ∑ x ∈ A.powerset ×ˢ Aᶜ.powerset, productWeight p (x.1 ∪ x.2) * f (x.1 ∪ x.2 ∪ A) := by
    refine (Finset.sum_bij (fun (x : Finset V × Finset V) _ ↦ x.1 ∪ x.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro x hx y hy hxy
      have hx1 : x.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hx).1
      have hx2 : x.2 ⊆ Aᶜ := Finset.mem_powerset.mp (Finset.mem_product.mp hx).2
      have hy1 : y.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hy).1
      have hy2 : y.2 ⊆ Aᶜ := Finset.mem_powerset.mp (Finset.mem_product.mp hy).2
      ext a
      · have hmem : a ∈ x.1 ∪ x.2 ↔ a ∈ y.1 ∪ y.2 := by rw [hxy]
        simp only [Finset.mem_union] at hmem
        exact ⟨fun ha ↦ (hmem.mp (Or.inl ha)).resolve_right fun ha2 ↦
            (Finset.mem_compl.mp (hy2 ha2)) (hx1 ha),
          fun ha ↦ (hmem.mpr (Or.inl ha)).resolve_right fun ha2 ↦
            (Finset.mem_compl.mp (hx2 ha2)) (hy1 ha)⟩
      · have hmem : a ∈ x.1 ∪ x.2 ↔ a ∈ y.1 ∪ y.2 := by rw [hxy]
        simp only [Finset.mem_union] at hmem
        exact ⟨fun ha ↦ (hmem.mp (Or.inr ha)).resolve_left fun ha1 ↦
            (Finset.mem_compl.mp (hx2 ha)) (hy1 ha1),
          fun ha ↦ (hmem.mpr (Or.inr ha)).resolve_left fun ha1 ↦
            (Finset.mem_compl.mp (hy2 ha)) (hx1 ha1)⟩
    · intro T _
      refine ⟨(T ∩ A, T \ A), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
      ext x; by_cases hx : x ∈ A <;> simp
  have hwA_sum : ∑ T₁ ∈ A.powerset, wA T₁ = 1 := by
    have h := Finset.prod_add p (fun i ↦ 1 - p i) A
    have h1 : ∏ i ∈ A, (p i + (1 - p i)) = 1 := Finset.prod_eq_one fun i _ ↦ by ring
    rw [h1] at h; exact h.symm
  have hrhs_eq : ∑ T : Finset V, productWeight p T * f (T ∪ A) =
      ∑ T₂ ∈ Aᶜ.powerset, wAc T₂ * f (A ∪ T₂) := by
    rw [hrhs_bij, Finset.sum_product]
    have hcongr : ∑ T₁ ∈ A.powerset, ∑ T₂ ∈ Aᶜ.powerset,
          productWeight p (T₁ ∪ T₂) * f (T₁ ∪ T₂ ∪ A) =
        ∑ T₁ ∈ A.powerset, wA T₁ * ∑ T₂ ∈ Aᶜ.powerset, wAc T₂ * f (A ∪ T₂) := by
      refine Finset.sum_congr rfl fun T₁ h1 ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ h2 ↦ ?_
      have hunion : T₁ ∪ T₂ ∪ A = A ∪ T₂ := by
        ext x; simp only [Finset.mem_union]
        exact ⟨fun h ↦ h.elim (fun h12 ↦ h12.elim (fun hx ↦ Or.inl (Finset.mem_powerset.mp h1 hx))
          Or.inr) Or.inl, fun h ↦ h.elim Or.inr (fun hx ↦ Or.inl (Or.inr hx))⟩
      rw [hunion, hsplit T₁ h1 T₂ h2, mul_assoc]
    rw [hcongr, ← Finset.sum_mul, hwA_sum, one_mul]
  have hlhs_eq : (∑ T : Finset V, if A ⊆ T then productWeight p T * f T else 0) =
      ∑ T₂ ∈ Aᶜ.powerset, productWeight p (A ∪ T₂) * f (A ∪ T₂) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun T₂ _ ↦ A ∪ T₂) (fun T₂ _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩) ?_ ?_
      (fun _ _ ↦ rfl)).symm
    · intro T₂ h2 T₂' h2' heq
      have h2sub : T₂ ⊆ Aᶜ := Finset.mem_powerset.mp h2
      have h2'sub : T₂' ⊆ Aᶜ := Finset.mem_powerset.mp h2'
      ext x
      have hmem : x ∈ A ∪ T₂ ↔ x ∈ A ∪ T₂' := by rw [heq]
      simp only [Finset.mem_union] at hmem
      exact ⟨fun hx ↦ (hmem.mp (Or.inr hx)).resolve_left (Finset.mem_compl.mp (h2sub hx)),
        fun hx ↦ (hmem.mpr (Or.inr hx)).resolve_left (Finset.mem_compl.mp (h2'sub hx))⟩
    · intro T hT
      have hAT : A ⊆ T := (Finset.mem_filter.mp hT).2
      refine ⟨T \ A, Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, Finset.union_sdiff_of_subset hAT⟩
  rw [hlhs_eq, hrhs_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T₂ h2 ↦ ?_
  have hw := hsplit A (Finset.mem_powerset.mpr (Finset.Subset.refl A)) T₂ h2
  simp only [wA, Finset.sdiff_self, Finset.prod_empty, mul_one] at hw
  rw [hw, mul_assoc]

private lemma isLogSupermodular_productWeight {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    IsLogSupermodular (productWeight p) := by
  refine ⟨productWeight_nonneg hp0 hp1, fun T₁ T₂ ↦ le_of_eq ?_⟩
  calc productWeight p T₁ * productWeight p T₂
      = ((∏ i ∈ T₁, p i) * (∏ i ∈ T₂, p i)) *
          ((∏ i ∈ T₁ᶜ, (1 - p i)) * (∏ i ∈ T₂ᶜ, (1 - p i))) := by
        simp only [productWeight]; ring
    _ = ((∏ i ∈ T₁ ∪ T₂, p i) * (∏ i ∈ T₁ ∩ T₂, p i)) *
          ((∏ i ∈ T₁ᶜ ∪ T₂ᶜ, (1 - p i)) * (∏ i ∈ T₁ᶜ ∩ T₂ᶜ, (1 - p i))) := by
        rw [Finset.prod_union_inter, Finset.prod_union_inter]
    _ = productWeight p (T₁ ⊔ T₂) * productWeight p (T₁ ⊓ T₂) := by
        simp only [productWeight, Finset.compl_union, Finset.compl_inter]; ring

private lemma fkg_productWeight_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {f g : Finset V → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∑ T : Finset V, productWeight p T * f T) * (∑ T : Finset V, productWeight p T * g T) ≤
      ∑ T : Finset V, productWeight p T * (f T * g T) := by
  have h := fkg_sum_monotone (isLogSupermodular_productWeight hp0 hp1)
    (fun _ _ hle ↦ neg_le_neg (hf hle)) (fun _ _ hle ↦ neg_le_neg (hg hle))
  rw [sum_productWeight p, one_mul] at h
  simpa [mul_neg, neg_mul, Finset.sum_neg_distrib] using h

private lemma schwartz_janson_productWeight_deriv_bound {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {ℱ : Finset (Finset V)} {t : ℝ} (ht : 0 ≤ t) :
    (∑ A ∈ ℱ, (∏ i ∈ A, p i) *
        ∑ T : Finset V, productWeight p T *
          Real.exp (-t * overlapCount ℱ A ((T ∪ A : Finset V) : Set V))) *
      (∑ T : Finset V, productWeight p T * Real.exp (-t * subsetCount ℱ (T : Set V))) ≤
      ∑ T : Finset V, productWeight p T *
        (subsetCount ℱ (T : Set V) * Real.exp (-t * subsetCount ℱ (T : Set V))) := by
  have hsplit : (∑ T : Finset V, productWeight p T *
        (subsetCount ℱ (T : Set V) * Real.exp (-t * subsetCount ℱ (T : Set V)))) =
      ∑ A ∈ ℱ, ∑ T : Finset V,
        if A ⊆ T then productWeight p T * Real.exp (-t * subsetCount ℱ (T : Set V)) else 0 := by
    calc (∑ T : Finset V, productWeight p T *
            (subsetCount ℱ (T : Set V) * Real.exp (-t * subsetCount ℱ (T : Set V))))
        = ∑ T : Finset V, ∑ A ∈ ℱ,
            productWeight p T * (subsetIndicator A (T : Set V) *
              Real.exp (-t * subsetCount ℱ (T : Set V))) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [subsetCount_def, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ A ∈ ℱ, ∑ T : Finset V,
            productWeight p T * (subsetIndicator A (T : Set V) *
              Real.exp (-t * subsetCount ℱ (T : Set V))) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases hAT : A ⊆ T
          · simp [hAT]
          · simp [hAT]
  rw [hsplit, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  rw [sum_productWeight_subset_mul p A (fun T ↦ Real.exp (-t * subsetCount ℱ (T : Set V))),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hp0 i)
  let Y : Finset V → ℝ := fun T ↦
    ∑ B ∈ ℱ.filter (fun B ↦ Disjoint A B), subsetIndicator B (T : Set V)
  have hXY : ∀ T : Finset V, subsetCount ℱ (T : Set V) = overlapCount ℱ A (T : Set V) + Y T := by
    intro T; rw [subsetCount_def, overlapCount_def]
    exact (Finset.sum_filter_add_sum_filter_not ℱ (fun B ↦ ¬ Disjoint A B) _).symm.trans
      (by congr 1; apply Finset.sum_congr _ (fun _ _ ↦ rfl); ext B; simp)
  have hY_union : ∀ T : Finset V, Y (T ∪ A) = Y T := fun T ↦
    Finset.sum_congr rfl fun B hB ↦ by
      have hdj := Finset.disjoint_coe.mpr (Finset.mem_filter.mp hB).2
      have hiff : (B : Set V) ⊆ (T : Set V) ∪ (A : Set V) ↔ (B : Set V) ⊆ (T : Set V) :=
        ⟨fun h x hx ↦ (h hx).resolve_right (Set.disjoint_right.mp hdj hx),
          fun h ↦ h.trans Set.subset_union_left⟩
      rw [Finset.coe_union]
      by_cases hBT : (B : Set V) ⊆ (T : Set V)
      · rw [subsetIndicator_of_subset (hiff.mpr hBT), subsetIndicator_of_subset hBT]
      · rw [subsetIndicator_of_not_subset (mt hiff.mp hBT), subsetIndicator_of_not_subset hBT]
  have hanti1 : Antitone (fun T : Finset V ↦
      Real.exp (-t * overlapCount ℱ A ((T ∪ A : Finset V) : Set V))) := fun T₁ T₂ hT ↦ by
    have hm := overlapCount_mono_set ℱ A
      (Finset.coe_subset.mpr (Finset.union_subset_union hT (Finset.Subset.refl A)))
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hanti2 : Antitone (fun T : Finset V ↦ Real.exp (-t * Y T)) := fun T₁ T₂ hT ↦ by
    have hm : Y T₁ ≤ Y T₂ :=
      Finset.sum_le_sum fun B _ ↦ subsetIndicator_mono B (Finset.coe_subset.mpr hT)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hψ_le_Y :
      (∑ T : Finset V, productWeight p T * Real.exp (-t * subsetCount ℱ (T : Set V))) ≤
        ∑ T : Finset V, productWeight p T * Real.exp (-t * Y T) :=
    Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hXY T, overlapCount_nonneg ℱ A (T : Set V)]))
      (productWeight_nonneg hp0 hp1 T)
  have hfac : (∑ T : Finset V, productWeight p T *
        Real.exp (-t * subsetCount ℱ ((T ∪ A : Finset V) : Set V))) =
      ∑ T : Finset V, productWeight p T *
        (Real.exp (-t * overlapCount ℱ A ((T ∪ A : Finset V) : Set V)) * Real.exp (-t * Y T)) :=
    Finset.sum_congr rfl fun T _ ↦ by
      rw [hXY (T ∪ A), hY_union T, mul_add, Real.exp_add]
  rw [hfac]
  exact (mul_le_mul_of_nonneg_left hψ_le_Y (Finset.sum_nonneg fun T _ ↦
      mul_nonneg (productWeight_nonneg hp0 hp1 T) (Real.exp_pos _).le)).trans
    (fkg_productWeight_antitone hp0 hp1 hanti1 hanti2)

private lemma schwartz_janson_productWeight_le {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {ℱ : Finset (Finset V)} (hA : ∀ A ∈ ℱ, A.Nonempty) :
    (∑ T : Finset V, if subsetCount ℱ (T : Set V) = 0 then productWeight p T else 0) ≤
      Real.exp (- ∑ A ∈ ℱ, (∏ i ∈ A, p i) *
        ∑ T : Finset V, productWeight p T *
          (overlapCount ℱ A ((T ∪ A : Finset V) : Set V))⁻¹) := by
  let ψ : ℝ → ℝ := fun t ↦
    ∑ T : Finset V, productWeight p T * Real.exp (-t * subsetCount ℱ (T : Set V))
  have hψ0 : ψ 0 = 1 := by simp [ψ, sum_productWeight]
  have hψ_pos : ∀ t : ℝ, 0 < ψ t := fun t ↦ by
    have hlow : ∀ T : Finset V,
        productWeight p T * Real.exp (-|t| * (#ℱ : ℝ)) ≤
          productWeight p T * Real.exp (-t * subsetCount ℱ (T : Set V)) := fun T ↦ by
      have hX_le : subsetCount ℱ (T : Set V) ≤ (#ℱ : ℝ) :=
        (Finset.sum_le_sum fun A _ ↦ subsetIndicator_le_one A (T : Set V)).trans (by simp)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [subsetCount_nonneg ℱ (T : Set V), le_abs_self t, abs_nonneg t]))
        (productWeight_nonneg hp0 hp1 T)
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset V))) fun T _ ↦ hlow T
    rw [← Finset.sum_mul, sum_productWeight, one_mul] at hle
    exact (Real.exp_pos _).trans_le hle
  have hprob_le_ψ : ∀ t : ℝ, 0 ≤ t →
      (∑ T : Finset V, if subsetCount ℱ (T : Set V) = 0 then productWeight p T else 0) ≤ ψ t := by
    intro t _
    refine Finset.sum_le_sum fun T _ ↦ ?_
    by_cases h0 : subsetCount ℱ (T : Set V) = 0
    · simp [h0]
    · simp [h0, mul_nonneg (productWeight_nonneg hp0 hp1 T) (Real.exp_pos _).le]
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      (- ∑ T : Finset V, productWeight p T *
        (subsetCount ℱ (T : Set V) * Real.exp (-t * subsetCount ℱ (T : Set V)))) t := fun t ↦ by
    convert (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset V))) fun T _ ↦
      ((by simpa using (hasDerivAt_id t).neg.mul_const (subsetCount ℱ (T : Set V)) :
        HasDerivAt (fun x : ℝ ↦ -x * subsetCount ℱ (T : Set V))
          (-subsetCount ℱ (T : Set V)) t).exp.const_mul (productWeight p T))) using 1
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let R : ℝ → ℝ := fun t ↦ ∑ A ∈ ℱ, (∏ i ∈ A, p i) *
    ∑ T : Finset V, productWeight p T *
      ((1 - Real.exp (-t * overlapCount ℱ A ((T ∪ A : Finset V) : Set V))) /
        overlapCount ℱ A ((T ∪ A : Finset V) : Set V))
  let g : ℝ → ℝ := fun t ↦ Real.log (ψ t) + R t
  have h1_le : ∀ A ∈ ℱ, ∀ T : Finset V, 1 ≤ overlapCount ℱ A ((T ∪ A : Finset V) : Set V) :=
    fun A hAℱ _ ↦ one_le_overlapCount hAℱ (hA A hAℱ)
      (by rw [Finset.coe_union]; exact Set.subset_union_right)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((- ∑ T : Finset V, productWeight p T *
          (subsetCount ℱ (T : Set V) * Real.exp (-t * subsetCount ℱ (T : Set V)))) / ψ t +
        ∑ A ∈ ℱ, (∏ i ∈ A, p i) * ∑ T : Finset V, productWeight p T *
          Real.exp (-t * overlapCount ℱ A ((T ∪ A : Finset V) : Set V))) t := fun t ↦ by
    have hR_deriv : HasDerivAt R
        (∑ A ∈ ℱ, (∏ i ∈ A, p i) * ∑ T : Finset V, productWeight p T *
          Real.exp (-t * overlapCount ℱ A ((T ∪ A : Finset V) : Set V))) t :=
      HasDerivAt.fun_sum (u := ℱ) fun A hAℱ ↦
        (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset V))) fun T _ ↦
          (hasDerivAt_one_sub_exp_neg_div
            (c := overlapCount ℱ A ((T ∪ A : Finset V) : Set V))
            (by linarith [h1_le A hAℱ T]) t).const_mul (productWeight p T)).const_mul
          (∏ i ∈ A, p i)
    exact ((hψ_deriv t).log (hψ_pos t).ne').add hR_deriv
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv, neg_div, neg_add_le_iff_le_add, add_zero, le_div_iff₀ (hψ_pos t)]
    exact schwartz_janson_productWeight_deriv_bound hp0 hp1 ht.le
  have hbound_T : ∀ T : ℝ, 0 ≤ T →
      (∑ S : Finset V, if subsetCount ℱ (S : Set V) = 0 then productWeight p S else 0) ≤
        Real.exp (-R T) := fun T hT ↦ by
    have hgT : g T ≤ g 0 := hg_anti Set.self_mem_Ici hT hT
    have hg0 : g 0 = 0 := by simp [g, R, hψ0]
    exact (hprob_le_ψ T hT).trans <| (Real.exp_log (hψ_pos T)).symm.trans_le <|
      Real.exp_le_exp.mpr (by dsimp only [g] at hgT; linarith)
  have hR_tend : Filter.Tendsto R Filter.atTop
      (nhds (∑ A ∈ ℱ, (∏ i ∈ A, p i) * ∑ T : Finset V, productWeight p T *
        (overlapCount ℱ A ((T ∪ A : Finset V) : Set V))⁻¹)) := by
    refine tendsto_finsetSum ℱ fun A hAℱ ↦ Filter.Tendsto.const_mul _ <|
      tendsto_finsetSum Finset.univ fun T _ ↦ Filter.Tendsto.const_mul _ ?_
    have hexp0 : Filter.Tendsto
        (fun x : ℝ ↦ Real.exp (-x * overlapCount ℱ A ((T ∪ A : Finset V) : Set V)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp <|
        (Filter.tendsto_neg_atTop_atBot.comp Filter.tendsto_id).atBot_mul_const
          (by linarith [h1_le A hAℱ T])
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div_const
      (overlapCount ℱ A ((T ∪ A : Finset V) : Set V))
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hR_tend.neg)
    (Filter.eventually_atTop.mpr ⟨0, hbound_T⟩)

/-- **General heterogeneous Schwartz–Vardy Janson-type inequality**: for any probability space
$(\Omega, \mu)$, any index type $\iota$, any family $\chi : \iota \to \Omega \to \mathrm{Bool}$ of
independent measurable Boolean random variables (with arbitrary marginal probabilities in $[0, 1]$,
without requiring positivity), and any finite family $\mathcal{F}$ of nonempty finite subsets of
$\iota$, writing $S_\chi(\omega) = \{i \mid \chi_i(\omega) = \mathrm{true}\}$,
$\mu(\{\omega \mid \mathrm{subsetCount}\,\mathcal{F}\,(S_\chi(\omega)) = 0\}) \le
\exp(-\sum_{A \in \mathcal{F}} \mu(A \subseteq S_\chi)
\mathbb{E}[(\mathrm{overlapCount}\,\mathcal{F}\,A\,S_\chi)^{-1} \mid A \subseteq S_\chi])$. -/
theorem schwartz_janson_iIndepFun_le {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {χ : ι → Ω → Bool}
    (hχ : ∀ i, Measurable (χ i)) (hind : iIndepFun χ μ)
    {ℱ : Finset (Finset ι)} (hA : ∀ A ∈ ℱ, A.Nonempty) :
    μ.real {ω | subsetCount ℱ {i | χ i ω = true} = 0} ≤
      Real.exp (- ∑ A ∈ ℱ, μ.real {ω | (A : Set ι) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A : Set ι) ⊆ {i | χ i ω = true}}])) := by
  let V := {x : ι // x ∈ ℱ.biUnion id}
  let _ : Fintype V := Finset.fintypeCoeSort (ℱ.biUnion id)
  let pre : Finset ι → Finset V := fun A ↦ A.preimage Subtype.val Subtype.val_injective.injOn
  let ℱ' : Finset (Finset V) := ℱ.image pre
  let χ' : V → Ω → Bool := fun i ↦ χ i.val
  let p : V → ℝ := fun i ↦ μ.real {ω | χ' i ω = true}
  have hp0 : ∀ i : V, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp1 : ∀ i : V, p i ≤ 1 := fun _ ↦
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hχ' : ∀ i : V, Measurable (χ' i) := fun i ↦ hχ i.val
  have hind' : iIndepFun χ' μ := hind.precomp Subtype.val_injective
  have hmemV : ∀ {A : Finset ι}, A ∈ ℱ → ∀ {x}, x ∈ A → x ∈ ℱ.biUnion id := fun {A} hAℱ _ hx ↦
    Finset.mem_biUnion.mpr ⟨A, hAℱ, hx⟩
  have hpre_inj : Set.InjOn pre (ℱ : Set (Finset ι)) := fun A₁ h₁ A₂ h₂ heq ↦ by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h1 : (⟨x, hmemV h₁ hx⟩ : V) ∈ pre A₁ := by simpa [pre] using hx
      rw [heq] at h1; simpa [pre] using h1
    · have h2 : (⟨x, hmemV h₂ hx⟩ : V) ∈ pre A₂ := by simpa [pre] using hx
      rw [← heq] at h2; simpa [pre] using h2
  have hdisj_iff : ∀ A ∈ ℱ, ∀ B ∈ ℱ, Disjoint (pre A) (pre B) ↔ Disjoint A B := fun A hAℱ _ _ ↦ by
    simp only [pre, Finset.disjoint_left, Finset.mem_preimage]
    exact ⟨fun h x hxA hxB ↦ h (a := ⟨x, hmemV hAℱ hxA⟩) hxA hxB, fun h x hxA hxB ↦ h hxA hxB⟩
  have hA' : ∀ B' ∈ ℱ', B'.Nonempty := fun B' hB' ↦ by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨x, hx⟩ := hA B hB
    exact ⟨⟨x, hmemV hB hx⟩, by simpa [pre] using hx⟩
  let cell : Finset V → Set Ω := fun T ↦ {ω | ∀ i : V, χ' i ω = decide (i ∈ T)}
  have hm_cell : ∀ T : Finset V, MeasurableSet (cell T) := fun T ↦ by
    have heq : cell T = ⋂ i ∈ (Finset.univ : Finset V), (χ' i) ⁻¹' {decide (i ∈ T)} := by
      ext ω; simp [cell]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun i _ ↦ (hχ' i) (measurableSet_singleton _)
  have hdj_cell : Set.PairwiseDisjoint (Set.univ : Set (Finset V)) cell := fun T₁ _ T₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne <| by
      ext i
      have hi : decide (i ∈ T₁) = decide (i ∈ T₂) := (h1 i).symm.trans (h2 i)
      simpa using hi
  have hcell_prob : ∀ T : Finset V, μ.real (cell T) = productWeight p T := fun T ↦ by
    have heq : cell T = ⋂ i ∈ (Finset.univ : Finset V), (χ' i) ⁻¹' {decide (i ∈ T)} := by
      ext ω; simp [cell]
    rw [measureReal_def, heq,
      hind'.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_prod, ← Finset.prod_mul_prod_compl T]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [p, measureReal_def, hi, Set.preimage]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi' : i ∉ T := Finset.mem_compl.mp hi
      have hcompl : (χ' i) ⁻¹' {decide (i ∈ T)} = ((χ' i) ⁻¹' {true})ᶜ := by
        ext ω; simp [hi']
      rw [← measureReal_def, hcompl, probReal_compl_eq_one_sub
        ((hχ' i) (measurableSet_singleton true))]
      rfl
  have hsub_on_cell : ∀ {B : Finset ι}, B ∈ ℱ → ∀ {T : Finset V} {ω : Ω}, ω ∈ cell T →
      ((B : Set ι) ⊆ {i | χ i ω = true} ↔ pre B ⊆ T) := fun {B} hB {T} {ω} hω ↦ by
    simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq, Finset.subset_iff, pre,
      Finset.mem_preimage]
    refine ⟨fun h x hxB ↦ ?_, fun h x hxB ↦ ?_⟩
    · have h1 := hω x
      have h2 := h x.val hxB
      simp only [χ'] at h1; rw [h2] at h1
      exact of_decide_eq_true h1.symm
    · have h1 := hω ⟨x, hmemV hB hxB⟩
      have h2 := h (x := ⟨x, hmemV hB hxB⟩) hxB
      simpa [χ', h2] using h1
  have hcount_on_cell : ∀ {T : Finset V} {ω : Ω}, ω ∈ cell T →
      subsetCount ℱ {i | χ i ω = true} = subsetCount ℱ' (T : Set V) := fun {T} {ω} hω ↦ by
    rw [subsetCount_def, subsetCount_def, Finset.sum_image hpre_inj]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hiff := hsub_on_cell hB hω
    by_cases hBT : pre B ⊆ T
    · rw [subsetIndicator_of_subset (hiff.mpr hBT),
        subsetIndicator_of_subset (Finset.coe_subset.mpr hBT)]
    · rw [subsetIndicator_of_not_subset (mt hiff.mp hBT),
        subsetIndicator_of_not_subset fun h ↦ hBT (Finset.coe_subset.mp h)]
  have hoverlap_on_cell : ∀ {A : Finset ι}, A ∈ ℱ → ∀ {T : Finset V} {ω : Ω}, ω ∈ cell T →
      overlapCount ℱ A {i | χ i ω = true} = overlapCount ℱ' (pre A) (T : Set V) :=
    fun {A} hAℱ {T} {ω} hω ↦ by
      rw [overlapCount_def, overlapCount_def, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_image hpre_inj]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hdj := hdisj_iff A hAℱ B hB
      have hiff := hsub_on_cell hB hω
      by_cases h1 : Disjoint A B
      · simp [h1, hdj.mpr h1]
      · simp only [h1, not_false_eq_true, ↓reduceIte, mt hdj.mp h1]
        by_cases hBT : pre B ⊆ T
        · rw [subsetIndicator_of_subset (hiff.mpr hBT),
            subsetIndicator_of_subset (Finset.coe_subset.mpr hBT)]
        · rw [subsetIndicator_of_not_subset (mt hiff.mp hBT),
            subsetIndicator_of_not_subset fun h ↦ hBT (Finset.coe_subset.mp h)]
  have hcover : ∀ ω : Ω, ∃ T : Finset V, ω ∈ cell T := fun ω ↦
    ⟨Finset.univ.filter (fun i : V ↦ χ' i ω = true), fun i ↦ by
      by_cases hi : χ' i ω = true <;> simp [hi]⟩
  have hlhs : μ.real {ω | subsetCount ℱ {i | χ i ω = true} = 0} =
      ∑ T : Finset V, if subsetCount ℱ' (T : Set V) = 0 then productWeight p T else 0 := by
    let S₀ : Finset (Finset V) := Finset.univ.filter (fun T ↦ subsetCount ℱ' (T : Set V) = 0)
    have hset : {ω | subsetCount ℱ {i | χ i ω = true} = 0} = ⋃ T ∈ S₀, cell T := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S₀, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun h0 ↦ ?_, fun ⟨T, hT, hω⟩ ↦ (hcount_on_cell hω).trans hT⟩
      obtain ⟨T, hω⟩ := hcover ω
      exact ⟨T, (hcount_on_cell hω).symm.trans h0, hω⟩
    rw [hset, measureReal_biUnion_finset (hdj_cell.subset (Set.subset_univ _))
      (fun T _ ↦ hm_cell T), Finset.sum_filter]
    exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp [hcell_prob]
  have hrhs : (∑ A ∈ ℱ, μ.real {ω | (A : Set ι) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A : Set ι) ⊆ {i | χ i ω = true}}])) =
      ∑ A' ∈ ℱ', (∏ i ∈ A', p i) * ∑ T : Finset V, productWeight p T *
        (overlapCount ℱ' A' ((T ∪ A' : Finset V) : Set V))⁻¹ := by
    rw [Finset.sum_image hpre_inj]
    refine Finset.sum_congr rfl fun A hAℱ ↦ ?_
    let E : Set Ω := {ω | (A : Set ι) ⊆ {i | χ i ω = true}}
    let S_A : Finset (Finset V) := Finset.univ.filter (fun T ↦ pre A ⊆ T)
    have hE_eq : E = ⋃ T ∈ S_A, cell T := by
      ext ω; simp only [E, S_A, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun hAE ↦ ?_, fun ⟨T, hAT, hω⟩ ↦ (hsub_on_cell hAℱ hω).mpr hAT⟩
      obtain ⟨T, hω⟩ := hcover ω
      exact ⟨T, (hsub_on_cell hAℱ hω).mp hAE, hω⟩
    have hE_prob : μ.real E = ∏ i ∈ pre A, p i := by
      rw [hE_eq, measureReal_biUnion_finset (hdj_cell.subset (Set.subset_univ _))
        (fun T _ ↦ hm_cell T), Finset.sum_filter]
      have h1 := sum_productWeight_subset_mul p (pre A) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, sum_productWeight] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp [hcell_prob]
    by_cases hE0 : μ.real E = 0
    · rw [hE0, zero_mul, ← hE_prob, hE0, zero_mul]
    · have hcond_mul : μ.real E * ∫ ω, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂(μ[| E]) =
          ∫ ω in E, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂μ := by
        rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
          smul_eq_mul, mul_inv_cancel_left₀ hE0]
      rw [hcond_mul, hE_eq, integral_biUnion_finset S_A (fun T _ ↦ hm_cell T)
        (hdj_cell.subset (Set.subset_univ _)) (fun T _ ↦ ?_)]
      · have hsum_T : (∑ T ∈ S_A, ∫ ω in cell T, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂μ) =
            ∑ T : Finset V, if pre A ⊆ T then
              productWeight p T * (overlapCount ℱ' (pre A) (T : Set V))⁻¹ else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          split_ifs with hAT
          · have hcongr : Set.EqOn (fun ω ↦ (overlapCount ℱ A {i | χ i ω = true})⁻¹)
                (fun _ ↦ (overlapCount ℱ' (pre A) (T : Set V))⁻¹) (cell T) := fun ω hω ↦
              congrArg Inv.inv (hoverlap_on_cell hAℱ hω)
            rw [setIntegral_congr_fun (hm_cell T) hcongr, setIntegral_const, smul_eq_mul,
              hcell_prob]
          · rfl
        rw [hsum_T, sum_productWeight_subset_mul p (pre A)
          (fun T ↦ (overlapCount ℱ' (pre A) (T : Set V))⁻¹)]
      · have hcongr : Set.EqOn (fun ω ↦ (overlapCount ℱ A {i | χ i ω = true})⁻¹)
            (fun _ ↦ (overlapCount ℱ' (pre A) (T : Set V))⁻¹) (cell T) := fun ω hω ↦
          congrArg Inv.inv (hoverlap_on_cell hAℱ hω)
        exact (integrableOn_const (hs := measure_ne_top _ _)).congr_fun hcongr.symm (hm_cell T)
  rw [hlhs, hrhs]
  exact schwartz_janson_productWeight_le hp0 hp1 hA'

/-- **Subfamily restriction of the heterogeneous Schwartz–Vardy Janson inequality**: for any
subfamily $\mathcal{F}' \subseteq \mathcal{F}$ of nonempty finite subsets of $\iota$, the zero-count
probability for $\mathcal{F}$ is bounded by the Schwartz–Vardy exponential for $\mathcal{F}'$. -/
theorem schwartz_janson_iIndepFun_le_of_subset {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {χ : ι → Ω → Bool}
    (hχ : ∀ i, Measurable (χ i)) (hind : iIndepFun χ μ)
    {ℱ ℱ' : Finset (Finset ι)} (hsub : ℱ' ⊆ ℱ) (hA : ∀ A ∈ ℱ', A.Nonempty) :
    μ.real {ω | subsetCount ℱ {i | χ i ω = true} = 0} ≤
      Real.exp (- ∑ A ∈ ℱ', μ.real {ω | (A : Set ι) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ' A {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A : Set ι) ⊆ {i | χ i ω = true}}])) := by
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
    (schwartz_janson_iIndepFun_le hχ hind hA)
  simp only [Set.mem_ofPred_eq, subsetCount_eq_zero_iff] at hω ⊢
  exact fun A hA' ↦ hω A (hsub hA')

private lemma measurable_decide_mem {ι : Type*} (i : ι) :
    Measurable (fun S : Set ι ↦ by classical exact decide (i ∈ S)) := by
  classical
  intro s _
  have hpre : (fun S : Set ι ↦ decide (i ∈ S)) ⁻¹' s =
      (if true ∈ s then {S : Set ι | i ∈ S} else ∅) ∪
        (if false ∈ s then {S : Set ι | i ∉ S} else ∅) := by
    ext S; by_cases hi : i ∈ S <;> simp [hi]
  have h1 : MeasurableSet (if true ∈ s then {S : Set ι | i ∈ S} else ∅) := by
    split_ifs <;> [exact measurableSet_mem i; exact MeasurableSet.empty]
  have h2 : MeasurableSet (if false ∈ s then {S : Set ι | i ∉ S} else ∅) := by
    split_ifs <;> [exact measurableSet_notMem i; exact MeasurableSet.empty]
  rw [hpre]
  exact h1.union h2

private lemma iIndepFun_decide_mem_setBernoulli {ι : Type*} (u : Set ι) (p : unitInterval) :
    iIndepFun (fun i (S : Set ι) ↦ by classical exact decide (i ∈ S)) setBer(u, p) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro K sets _
  let t : ι → Set Prop := fun i ↦ {b : Prop | decide b ∈ sets i}
  have heq : (fun q : ι → Prop ↦ {j | q j}) ⁻¹'
      (⋂ i ∈ K, (fun S : Set ι ↦ decide (i ∈ S)) ⁻¹' sets i) = (K : Set ι).pi t := by
    ext q; simp [t]
  rw [setBernoulli_apply', heq,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsingle : (fun q : ι → Prop ↦ {j | q j}) ⁻¹'
      ((fun S : Set ι ↦ decide (i ∈ S)) ⁻¹' sets i) = (({i} : Finset ι) : Set ι).pi t := by
    ext q; simp [t]
  rw [setBernoulli_apply', hsingle,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp

/-- **Schwartz–Vardy Janson-type inequality** over an arbitrary index type $\iota$: for any
finite family $\mathcal{F}$ of nonempty finite subsets of $u \subseteq \iota$ and any
$p \in [0, 1]$,
$\mathbb{P}_{u, p}(\mathrm{subsetCount}\,\mathcal{F}\,S = 0) \le
\exp(-\sum_{A \in \mathcal{F}} p^{|A|}
\mathbb{E}_{u, p}[(\mathrm{overlapCount}\,\mathcal{F}\,A\,S)^{-1} \mid A \subseteq S])$. -/
theorem schwartz_janson_le {ι : Type*} [DecidableEq ι] {u : Set ι} (p : unitInterval)
    {ℱ : Finset (Finset ι)} (hAu : ∀ A ∈ ℱ, (A : Set ι) ⊆ u)
    (hA : ∀ A ∈ ℱ, A.Nonempty) :
    (setBer(u, p)).real {S : Set ι | subsetCount ℱ S = 0} ≤
      Real.exp (- ∑ A ∈ ℱ, (p : ℝ) ^ #A *
        ∫ S, (overlapCount ℱ A S)⁻¹ ∂(setBer(u, p))[| {S : Set ι | (A : Set ι) ⊆ S}]) := by
  classical
  have h := schwartz_janson_iIndepFun_le (μ := setBer(u, p))
    (χ := fun i (S : Set ι) ↦ decide (i ∈ S))
    (fun i ↦ measurable_decide_mem i) (iIndepFun_decide_mem_setBernoulli u p) hA
  have hS : ∀ S : Set ι, {i : ι | decide (i ∈ S) = true} = S := fun S ↦ by ext i; simp
  simp only [hS] at h
  have hsum : (∑ A ∈ ℱ, (setBer(u, p)).real {S : Set ι | (A : Set ι) ⊆ S} *
        ∫ S, (overlapCount ℱ A S)⁻¹ ∂(setBer(u, p))[| {S : Set ι | (A : Set ι) ⊆ S}]) =
      ∑ A ∈ ℱ, (p : ℝ) ^ #A *
        ∫ S, (overlapCount ℱ A S)⁻¹ ∂(setBer(u, p))[| {S : Set ι | (A : Set ι) ⊆ S}] :=
    Finset.sum_congr rfl fun A hAℱ ↦ by rw [setBernoulli_real_subset_finset p (hAu A hAℱ)]
  rwa [hsum] at h

/-- **Schwartz–Vardy Janson-type inequality (unconditioned union form)** over an arbitrary index
type $\iota$: for any finite family $\mathcal{F}$ of nonempty finite subsets of $u \subseteq \iota$
and any $p \in [0, 1]$,
$\mathbb{P}_{u, p}(X = 0) \le \exp(-\sum_{A \in \mathcal{F}} p^{|A|}
\mathbb{E}_{u, p}[\mathrm{overlapCount}(\mathcal{F}, A, S \cup A)^{-1}])$. -/
theorem schwartz_janson_union_le {ι : Type*} [DecidableEq ι] {u : Set ι} (p : unitInterval)
    {ℱ : Finset (Finset ι)} (hAu : ∀ A ∈ ℱ, (A : Set ι) ⊆ u)
    (hA : ∀ A ∈ ℱ, A.Nonempty) :
    (setBer(u, p)).real {S : Set ι | subsetCount ℱ S = 0} ≤
      Real.exp (- ∑ A ∈ ℱ, (p : ℝ) ^ #A *
        ∫ S, (overlapCount ℱ A (S ∪ (A : Set ι)))⁻¹ ∂setBer(u, p)) := by
  by_cases hp : 0 < (p : ℝ)
  · have heq : (∑ A ∈ ℱ, (p : ℝ) ^ #A *
          ∫ S, (overlapCount ℱ A S)⁻¹ ∂(setBer(u, p))[| {S : Set ι | (A : Set ι) ⊆ S}]) =
        ∑ A ∈ ℱ, (p : ℝ) ^ #A *
          ∫ S, (overlapCount ℱ A (S ∪ (A : Set ι)))⁻¹ ∂setBer(u, p) :=
      Finset.sum_congr rfl fun A hAℱ ↦ congrArg _ <|
        integral_cond_setBernoulli_subset_finset p (hAu A hAℱ) hp
          (f := fun S ↦ (overlapCount ℱ A S)⁻¹) (measurable_overlapCount ℱ A).inv.stronglyMeasurable
    exact heq ▸ schwartz_janson_le p hAu hA
  · have hp0 : (p : ℝ) = 0 := le_antisymm (not_lt.mp hp) p.property.1
    have hsum0 : (∑ A ∈ ℱ, (p : ℝ) ^ #A *
        ∫ S, (overlapCount ℱ A (S ∪ (A : Set ι)))⁻¹ ∂setBer(u, p)) = 0 :=
      Finset.sum_eq_zero fun A hAℱ ↦ by rw [hp0, zero_pow (hA A hAℱ).card_pos.ne', zero_mul]
    rw [hsum0, neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-- **Subfamily restriction of the Schwartz–Vardy Janson inequality**: for any subfamily
$\mathcal{F}' \subseteq \mathcal{F}$ of nonempty finite subsets of $u \subseteq \iota$ and any
$p \in [0, 1]$, $\mathbb{P}_{u, p}(\mathrm{subsetCount}\,\mathcal{F}\,S = 0)$ is bounded by the
Schwartz–Vardy exponential for $\mathcal{F}'$. -/
theorem schwartz_janson_le_of_subset {ι : Type*} [DecidableEq ι] {u : Set ι} (p : unitInterval)
    {ℱ ℱ' : Finset (Finset ι)} (hsub : ℱ' ⊆ ℱ)
    (hAu : ∀ A ∈ ℱ', (A : Set ι) ⊆ u) (hA : ∀ A ∈ ℱ', A.Nonempty) :
    (setBer(u, p)).real {S : Set ι | subsetCount ℱ S = 0} ≤
      Real.exp (- ∑ A ∈ ℱ', (p : ℝ) ^ #A *
        ∫ S, (overlapCount ℱ' A S)⁻¹ ∂(setBer(u, p))[| {S : Set ι | (A : Set ι) ⊆ S}]) := by
  refine (measureReal_mono (fun S hS ↦ ?_) (measure_ne_top _ _)).trans
    (schwartz_janson_le p hAu hA)
  simp only [Set.mem_ofPred_eq, subsetCount_eq_zero_iff] at hS ⊢
  exact fun A hA' ↦ hS A (hsub hA')

end SchwartzJansonInequality

/-! ### 4. Set-Bernoulli binomial bridge and Chao–Strawderman inverse moment -/

section ChaoStrawdermanInverseMoment

/-- Under `setBer(u, p)`, for any finite subset $T \subseteq u$, the intersection cardinality
$S \mapsto |S \cap T|$ has law `Bin(#T, p)`. -/
theorem hasLaw_ncard_inter_setBernoulli {ι : Type*} {u : Set ι} (p : unitInterval)
    {T : Finset ι} (hTu : (T : Set ι) ⊆ u) :
    HasLaw (fun S : Set ι ↦ (S ∩ (T : Set ι)).ncard) Bin(#T, p) setBer(u, p) := by
  let _ : Fintype T := inferInstance
  let g : Set ι → Set T := Set.preimage (Subtype.val : T → ι)
  have hgu : Subtype.val ⁻¹' u = (Set.univ : Set T) := by ext ⟨x, hx⟩; simp [hTu hx]
  have hmap_g : (setBer(u, p)).map g = setBer((Set.univ : Set T), p) := by
    rw [map_preimage_setBernoulli_of_injective Subtype.val_injective u p, hgu]
  have hcomp : (fun S : Set ι ↦ (S ∩ (T : Set ι)).ncard) = Set.ncard ∘ g := by
    ext S; change (S ∩ (T : Set ι)).ncard = (g S).ncard
    have himg : Subtype.val '' (g S) = S ∩ (T : Set ι) := by ext x; simp [g, And.comm]
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hm_ncard : Measurable (Set.ncard : Set T → ℕ) := measurable_of_countable _
  have hm_g : Measurable g := measurable_preimage_set Subtype.val
  refine ⟨hcomp ▸ (hm_ncard.comp hm_g).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map hm_ncard hm_g, hmap_g]
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [map_ncard_setBernoulli_singleton Set.finite_univ p k, binomial_singleton, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Under `setBer(u, p)`, for any finite subset $T \subseteq u$, the filtered cardinality
$S \mapsto |\{x \in T \mid x \in S\}|$ has law `Bin(#T, p)`. -/
theorem hasLaw_card_filter_mem_setBernoulli {ι : Type*} {u : Set ι} (p : unitInterval)
    {T : Finset ι} (hTu : (T : Set ι) ⊆ u) :
    HasLaw (fun S : Set ι ↦ by classical exact #(T.filter (· ∈ S))) Bin(#T, p) setBer(u, p) := by
  have heq : (fun S : Set ι ↦ by classical exact #(T.filter (· ∈ S))) =
      fun S : Set ι ↦ (S ∩ (T : Set ι)).ncard := by
    classical ext S; rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [And.comm]
  exact heq ▸ hasLaw_ncard_inter_setBernoulli p hTu

/-- **Chao–Strawderman inverse binomial moment identity**: for $n \in \mathbb{N}$ and
$p \in (0, 1]$,
$\int (k + 1)^{-1} \, d\mathrm{Bin}(n, p)(k) = (1 - (1 - p)^{n + 1}) / (p(n + 1))$. -/
theorem integral_inv_add_one_binomial (n : ℕ) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂Bin(n, p) =
      (1 - (1 - (p : ℝ)) ^ (n + 1)) / ((p : ℝ) * ((n : ℝ) + 1)) := by
  have hden : (p : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hden, integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) • ((k : ℝ) + 1)⁻¹ *
          ((p : ℝ) * ((n : ℝ) + 1)) =
        (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℝ) := by
    intro k _
    have habs : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [smul_eq_mul, Nat.reduceSubDiff]; push_cast at habs
    have hstep : (n.choose k : ℝ) * ((n : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ =
        ((n + 1).choose (k + 1) : ℝ) := by
      rw [mul_comm (n.choose k : ℝ), habs]; field_simp [hk1]
    calc (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * ((k : ℝ) + 1)⁻¹ *
            ((p : ℝ) * ((n : ℝ) + 1))
        = ((n.choose k : ℝ) * ((n : ℝ) + 1) * ((k : ℝ) + 1)⁻¹) *
            ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - k) := by ring
      _ = (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k) * ((n + 1).choose (k + 1) : ℝ) := by
            rw [hstep, pow_succ]; ring
  rw [Finset.sum_congr rfl hterm]
  have hbinom := add_pow (p : ℝ) (1 - (p : ℝ)) (n + 1)
  rw [show ((p : ℝ) + (1 - (p : ℝ))) ^ (n + 1) = 1 by ring_nf, Finset.sum_range_succ'] at hbinom
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one] at hbinom
  linarith

/-- Chao–Strawderman inverse moment identity for any random variable $X$ with law
`Bin(n, p)` ($p > 0$). -/
theorem integral_inv_add_one_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (hp : 0 < (p : ℝ)) :
    ∫ ω, ((X ω : ℝ) + 1)⁻¹ ∂P =
      (1 - (1 - (p : ℝ)) ^ (n + 1)) / ((p : ℝ) * ((n : ℝ) + 1)) := by
  rw [← integral_inv_add_one_binomial n hp, ← hX.map_eq,
    integral_map hX.aemeasurable
      (by rw [hX.map_eq]; exact (integrable_binomial _).aestronglyMeasurable)]

/-- Chao–Strawderman inverse moment identity for $S \mapsto |\{x \in T \mid x \in S\}|$ under
`setBer(u, p)` ($T \subseteq u$, $p > 0$). -/
theorem integral_inv_add_one_card_filter_setBernoulli {ι : Type*} {u : Set ι}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {T : Finset ι} (hTu : (T : Set ι) ⊆ u) :
    ∫ S, (((by classical exact #(T.filter (· ∈ S)) : ℕ) : ℝ) + 1)⁻¹ ∂setBer(u, p) =
      (1 - (1 - (p : ℝ)) ^ (#T + 1)) / ((p : ℝ) * ((#T : ℝ) + 1)) :=
  integral_inv_add_one_of_hasLaw_binomial (hasLaw_card_filter_mem_setBernoulli p hTu) hp

private lemma one_sub_pow_mul_one_add_mul_le_one {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n * (1 + (n : ℝ) * p) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hstep : (1 - p) ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * p) =
        (1 - p) ^ n * (1 + (n : ℝ) * p) - (1 - p) ^ n * (p ^ 2 * ((n : ℝ) + 1)) := by
      push_cast; rw [pow_succ]; ring
    linarith [show 0 ≤ (1 - p) ^ n * (p ^ 2 * ((n : ℝ) + 1)) by positivity]

/-- For $p \le 1$, the sequence $n \mapsto (1 - (1 - p)^n) / n$ is antitone on
$\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem one_sub_pow_div_antitone_nat {p : ℝ} (hp1 : p ≤ 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (1 - (1 - p) ^ n) / (n : ℝ) ≤ (1 - (1 - p) ^ m) / (m : ℝ) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    refine le_trans ?_ ih
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmk))
    rw [Nat.succ_eq_add_one, div_le_div_iff₀ (by positivity) hk_pos]
    have hkey := one_sub_pow_mul_one_add_mul_le_one hp1 k
    push_cast
    have hid : (1 - (1 - p) ^ k) * ((k : ℝ) + 1) - (1 - (1 - p) ^ (k + 1)) * (k : ℝ) =
        1 - (1 - p) ^ k * (1 + (k : ℝ) * p) := by rw [pow_succ]; ring
    linarith

/-- For $p \in (0, 1]$, the sequence $n \mapsto (1 - (1 - p)^n) / (p n)$ is antitone on
$\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem one_sub_pow_div_mul_antitone_nat {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (1 - (1 - p) ^ n) / (p * (n : ℝ)) ≤ (1 - (1 - p) ^ m) / (p * (m : ℝ)) := by
  rw [← div_div, ← div_div, div_right_comm _ p, div_right_comm _ p]
  exact div_le_div_of_nonneg_right (one_sub_pow_div_antitone_nat hp1 hm hmn) hp0.le

/-- Rational lower bound for natural exponents: for $p \in [0, 1]$ and $n \ge 1$,
$p / (1 + p n) \le (1 - (1 - p)^n) / n$. -/
theorem div_one_add_mul_le_one_sub_pow_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    p / (1 + p * (n : ℝ)) ≤ (1 - (1 - p) ^ n) / (n : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hn)]
  nlinarith [one_sub_pow_mul_one_add_mul_le_one hp1 n]

/-- Rational lower bound for real exponents: for $p \in [0, 1]$ and $x > 0$,
$p / (1 + p x) \le (1 - (1 - p)^x) / x$. -/
theorem div_one_add_mul_le_one_sub_rpow_div {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 < x) :
    p / (1 + p * x) ≤ (1 - (1 - p) ^ x) / x := by
  have hden_pos : 0 < 1 + p * x := by positivity
  rw [div_le_div_iff₀ hden_pos hx]
  have hprod_le : (1 - p) ^ x * (1 + p * x) ≤ 1 := by
    by_cases hp_eq : p = 1
    · subst hp_eq; simp [Real.zero_rpow hx.ne']
    · have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_eq)
      have h1 : (1 - p) ^ x ≤ Real.exp (-p * x) :=
        (Real.rpow_le_rpow h1p_pos.le (by linarith [Real.add_one_le_exp (-p)]) hx.le).trans_eq
          (Real.exp_mul (-p) x).symm
      calc (1 - p) ^ x * (1 + p * x) ≤ Real.exp (-p * x) * Real.exp (p * x) :=
            mul_le_mul h1 (by linarith [Real.add_one_le_exp (p * x)]) hden_pos.le
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- Inverse-moment rational lower bound: for $p \in (0, 1]$ and $n \ge 1$,
$(1 + p n)^{-1} \le (1 - (1 - p)^n) / (p n)$. -/
theorem inv_one_add_mul_le_one_sub_pow_div_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 + p * (n : ℝ))⁻¹ ≤ (1 - (1 - p) ^ n) / (p * (n : ℝ)) := by
  have h := div_le_div_of_nonneg_right (div_one_add_mul_le_one_sub_pow_div hp0.le hp1 hn) hp0.le
  have hlhs : p / (1 + p * (n : ℝ)) / p = (1 + p * (n : ℝ))⁻¹ := by field_simp [hp0.ne']
  have hrhs : (1 - (1 - p) ^ n) / (n : ℝ) / p = (1 - (1 - p) ^ n) / (p * (n : ℝ)) := by
    rw [div_div, mul_comm (n : ℝ) p]
  rwa [hlhs, hrhs] at h

/-- Quadratic-prefactor rational lower bound: for $p \in [0, 1]$ and $n \ge 1$,
$p^2 / (1 + p n) \le p (1 - (1 - p)^n) / n$. -/
theorem sq_div_one_add_mul_le_mul_one_sub_pow_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    p ^ 2 / (1 + p * (n : ℝ)) ≤ p * (1 - (1 - p) ^ n) / (n : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (div_one_add_mul_le_one_sub_pow_div hp0 hp1 hn) hp0
  have hlhs : p * (p / (1 + p * (n : ℝ))) = p ^ 2 / (1 + p * (n : ℝ)) := by ring
  have hrhs : p * ((1 - (1 - p) ^ n) / (n : ℝ)) = p * (1 - (1 - p) ^ n) / (n : ℝ) := by ring
  rwa [hlhs, hrhs] at h

end ChaoStrawdermanInverseMoment

/-! ### 5. Janson (2016) binomial upper-tail inequality -/

section JansonBinomialTail

private lemma janson_rate_le_chernoff_rate {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) :
    -m * δ ^ 2 / (2 + 2 * δ / 3) ≤ -(1 / 2) * δ ^ 2 * m * (1 - δ / 3) := by
  rw [div_le_iff₀ (by positivity)]
  have hdiff : -(1 / 2) * δ ^ 2 * m * (1 - δ / 3) * (2 + 2 * δ / 3) - (-m * δ ^ 2) =
      m * δ ^ 4 / 9 := by ring
  linarith [show 0 ≤ m * δ ^ 4 / 9 by positivity]

/-- **Janson's binomial upper-tail inequality (multiplicative form)** for any random variable $X$
with law `Bin(n, p)` and any $\gamma \ge 0$:
$P((1 + \gamma) n p \le X) \le \exp(-\frac{1}{2} \gamma^2 n p (1 - \gamma / 3))$. -/
theorem measureReal_ge_one_add_mul_le_exp_janson_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    {γ : ℝ} (hX : HasLaw X Bin(n, p) P) (hγ : 0 ≤ γ) :
    P.real {ω | (1 + γ) * ((n : ℝ) * (p : ℝ)) ≤ (X ω : ℝ)} ≤
      Real.exp (-(1 / 2) * γ ^ 2 * ((n : ℝ) * (p : ℝ)) * (1 - γ / 3)) := by
  have hch := measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hX hγ
  rw [mul_comm (p : ℝ) (n : ℝ)] at hch
  exact hch.trans (Real.exp_le_exp.mpr
    (janson_rate_le_chernoff_rate (mul_nonneg (Nat.cast_nonneg n) p.property.1) hγ))

/-- **Janson's binomial upper-tail inequality (additive form)** on `Bin(n, p)`: for $a \ge 0$ and
$n p > 0$,
$\mathrm{Bin}(n, p)(\{k \mid n p + a \le k\}) \le
\exp(-(a^2 / (2 n p))(1 - a / (3 n p)))$. -/
theorem binomial_real_ge_add_le_exp_janson (n : ℕ) (p : unitInterval) {a : ℝ}
    (ha : 0 ≤ a) (hnp : 0 < (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) + a ≤ (k : ℝ)} ≤
      Real.exp (-(a ^ 2 / (2 * ((n : ℝ) * (p : ℝ)))) *
        (1 - a / (3 * ((n : ℝ) * (p : ℝ))))) := by
  set m : ℝ := (n : ℝ) * (p : ℝ)
  set γ : ℝ := a / m
  have hset : {k : ℕ | m + a ≤ (k : ℝ)} = {k : ℕ | (1 + γ) * m ≤ (k : ℝ)} := by
    ext k; have hmul : (1 + γ) * m = m + a := by dsimp only [γ]; field_simp [hnp.ne']
    rw [hmul]
  have hexp : -(1 / 2) * γ ^ 2 * m * (1 - γ / 3) =
      -(a ^ 2 / (2 * m)) * (1 - a / (3 * m)) := by dsimp only [γ]; field_simp [hnp.ne']
  rw [hset, ← hexp]
  exact measureReal_ge_one_add_mul_le_exp_janson_of_hasLaw_binomial HasLaw.id (div_nonneg ha hnp.le)

/-- **Janson's binomial upper-tail inequality (additive form)** for any random variable $X$ with
law `Bin(n, p)` ($a \ge 0$, $n p > 0$). -/
theorem measureReal_ge_add_le_exp_janson_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    {a : ℝ} (hX : HasLaw X Bin(n, p) P) (ha : 0 ≤ a) (hnp : 0 < (n : ℝ) * (p : ℝ)) :
    P.real {ω | (n : ℝ) * (p : ℝ) + a ≤ (X ω : ℝ)} ≤
      Real.exp (-(a ^ 2 / (2 * ((n : ℝ) * (p : ℝ)))) *
        (1 - a / (3 * ((n : ℝ) * (p : ℝ))))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (n : ℝ) * (p : ℝ) + a ≤ (k : ℝ)) .of_discrete]
  exact binomial_real_ge_add_le_exp_janson n p ha hnp

end JansonBinomialTail

/-! ### 6. Concrete `[Nontrivial]` witnesses -/

section NonVacuityWitnesses

/-- Concrete `[Nontrivial]` heterogeneous witness for `schwartz_janson_iIndepFun_le` on
`Ω = Fin 3 → Bool` with independent coordinate marginals $p_0 = 1/2$, $p_1 = 1/3$, and $p_2 = 0$
(including a zero-probability coordinate) and overlapping family
$\mathcal{F} = \{\{0\}, \{0, 1\}, \{1, 2\}\}$: the zero-count probability is $1/2$, the
Schwartz–Vardy exponent sum is $1/2$, and $1/2 \le e^{-1/2} < 1$. -/
theorem exists_nontrivial_schwartz_janson_iIndepFun_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (χ : Fin 3 → Ω → Bool) (ℱ : Finset (Finset (Fin 3))),
      (∀ i, Measurable (χ i)) ∧ iIndepFun χ μ ∧ (∀ A ∈ ℱ, A.Nonempty) ∧
      μ.real {ω | χ 0 ω = true} = 1 / 2 ∧
      μ.real {ω | χ 1 ω = true} = 1 / 3 ∧
      μ.real {ω | χ 2 ω = true} = 0 ∧
      μ.real {ω | subsetCount ℱ {i | χ i ω = true} = 0} = 1 / 2 ∧
      (∑ A ∈ ℱ, μ.real {ω | (A : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A : Set (Fin 3)) ⊆ {i | χ i ω = true}}])) = 1 / 2 ∧
      Real.exp (- ∑ A ∈ ℱ, μ.real {ω | (A : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A : Set (Fin 3)) ⊆ {i | χ i ω = true}}])) < 1 := by
  classical
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 0]
  have hp01 : ∀ i : Fin 3, 0 ≤ p i ∧ p i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [p]
  let ν : Fin 3 → Measure Bool := fun i ↦
    ENNReal.ofReal (p i) • Measure.dirac true + ENNReal.ofReal (1 - p i) • Measure.dirac false
  have hν_prob : ∀ i : Fin 3, IsProbabilityMeasure (ν i) := fun i ↦ ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (hp01 i).1 (sub_nonneg.mpr (hp01 i).2)]
    norm_num⟩
  let μ : Measure (Fin 3 → Bool) := Measure.pi ν
  have hμ_prob : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure ν
  let χ : Fin 3 → (Fin 3 → Bool) → Bool := fun i ω ↦ ω i
  let A₀ : Finset (Fin 3) := {0}
  let A₁ : Finset (Fin 3) := {0, 1}
  let A₂ : Finset (Fin 3) := {1, 2}
  let ℱ : Finset (Finset (Fin 3)) := {A₀, A₁, A₂}
  have hχ : ∀ i : Fin 3, Measurable (χ i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun χ μ := iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hne_all : ∀ A ∈ ℱ, A.Nonempty := fun A hA ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ⟨0, by decide⟩
    · rcases Finset.mem_insert.mp hA with rfl | hA
      · exact ⟨0, by decide⟩
      · rw [Finset.mem_singleton.mp hA]; exact ⟨1, by decide⟩
  have hsing : ∀ ω : Fin 3 → Bool,
      μ.real {ω} = ∏ i : Fin 3, (if ω i then p i else 1 - p i) := fun ω ↦ by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases ω i <;>
      simp [ν, ENNReal.toReal_ofReal (hp01 i).1, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp01 i).2)]
  have hsum_fin3 : ∀ g : (Fin 3 → Bool) → ℝ,
      ∑ ω : Fin 3 → Bool, g ω =
        ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, g ![b₀, b₁, b₂] := fun g ↦ by
    let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun ω ↦ (ω 0, ω 1, ω 2)
        invFun := fun b ↦ ![b.1, b.2.1, b.2.2]
        left_inv := fun ω ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun b ↦ g ![b.1, b.2.1, b.2.2]) fun ω ↦ by
      congr 1; exact (e.left_inv ω).symm]
    simp only [Fintype.sum_prod_type]
  have hreal_sum : ∀ s : Set (Fin 3 → Bool),
      μ.real s = ∑ ω : Fin 3 → Bool, if ω ∈ s then μ.real {ω} else 0 := fun s ↦ by
    rw [← integral_indicator_one (MeasurableSet.of_discrete (s := s)),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ s <;> simp [hω, measureReal_def, smul_eq_mul]
  have hcond_sum : ∀ (E : Set (Fin 3 → Bool)) (f : (Fin 3 → Bool) → ℝ),
      μ.real E * ∫ ω, f ω ∂(μ[| E]) =
        ∑ ω : Fin 3 → Bool, if ω ∈ E then μ.real {ω} * f ω else 0 := fun E f ↦ by
    by_cases hE0 : μ.real E = 0
    · rw [hE0, zero_mul]
      refine (Finset.sum_eq_zero fun ω _ ↦ ?_).symm
      split_ifs with hω
      · have hle : μ.real {ω} ≤ μ.real E :=
          measureReal_mono (Set.singleton_subset_iff.mpr hω) (measure_ne_top _ _)
        rw [le_antisymm (hle.trans_eq hE0) measureReal_nonneg, zero_mul]
      · rfl
    · rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
        smul_eq_mul, mul_inv_cancel_left₀ hE0,
        ← integral_indicator (MeasurableSet.of_discrete (s := E)),
        integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : ω ∈ E <;> simp [hω, measureReal_def, smul_eq_mul]
  have hmarg : ∀ i : Fin 3, μ.real {ω | χ i ω = true} = p i := fun i ↦ by
    rw [hreal_sum, hsum_fin3]
    fin_cases i <;>
      simp [χ, hsing, Fin.prod_univ_three, p] <;> norm_num
  have hzero : μ.real {ω | subsetCount ℱ {i | χ i ω = true} = 0} = 1 / 2 := by
    rw [hreal_sum, hsum_fin3]
    simp [χ, hsing, Fin.prod_univ_three, p, ℱ, A₀, A₁, A₂, subsetCount_eq_zero_iff,
      Set.subset_def]
    norm_num
  have hA01 : A₀ ≠ A₁ := by decide
  have hA02 : A₀ ≠ A₂ := by decide
  have hA12 : A₁ ≠ A₂ := by decide
  have hsum_exp : (∑ A ∈ ℱ, μ.real {ω | (A : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A : Set (Fin 3)) ⊆ {i | χ i ω = true}}])) = 1 / 2 := by
    have h012 : (∑ A ∈ ℱ, μ.real {ω | (A : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
          ∫ ω, (overlapCount ℱ A {i | χ i ω = true})⁻¹ ∂(μ[|
            {ω | (A : Set (Fin 3)) ⊆ {i | χ i ω = true}}])) =
        (μ.real {ω | (A₀ : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
          ∫ ω, (overlapCount ℱ A₀ {i | χ i ω = true})⁻¹ ∂(μ[|
            {ω | (A₀ : Set (Fin 3)) ⊆ {i | χ i ω = true}}])) +
        (μ.real {ω | (A₁ : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
          ∫ ω, (overlapCount ℱ A₁ {i | χ i ω = true})⁻¹ ∂(μ[|
            {ω | (A₁ : Set (Fin 3)) ⊆ {i | χ i ω = true}}])) +
        (μ.real {ω | (A₂ : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
          ∫ ω, (overlapCount ℱ A₂ {i | χ i ω = true})⁻¹ ∂(μ[|
            {ω | (A₂ : Set (Fin 3)) ⊆ {i | χ i ω = true}}])) := by
      simp [ℱ, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hA01, hA02, hA12,
        add_assoc]
    have hov0_tf : overlapCount ℱ A₀ {i | χ i ![true, false, false] = true} = 1 := by
      rw [overlapCount_def, show ℱ.filter (fun B ↦ ¬ Disjoint A₀ B) = {A₀, A₁} by decide,
        Finset.sum_pair hA01]
      rw [subsetIndicator_of_subset (by simp [A₀, χ, Set.subset_def]),
        subsetIndicator_of_not_subset (by simp [A₁, χ, Set.subset_def])]
      norm_num
    have hov0_tt : overlapCount ℱ A₀ {i | χ i ![true, true, false] = true} = 2 := by
      rw [overlapCount_def, show ℱ.filter (fun B ↦ ¬ Disjoint A₀ B) = {A₀, A₁} by decide,
        Finset.sum_pair hA01]
      rw [subsetIndicator_of_subset (by simp [A₀, χ, Set.subset_def]),
        subsetIndicator_of_subset (by simp [A₁, χ, Set.subset_def])]
      norm_num
    have hov1_tt : overlapCount ℱ A₁ {i | χ i ![true, true, false] = true} = 2 := by
      rw [overlapCount_def, show ℱ.filter (fun B ↦ ¬ Disjoint A₁ B) = {A₀, A₁, A₂} by decide,
        Finset.sum_insert (by simp [hA01, hA02]), Finset.sum_pair hA12]
      rw [subsetIndicator_of_subset (by simp [A₀, χ, Set.subset_def]),
        subsetIndicator_of_subset (by simp [A₁, χ, Set.subset_def]),
        subsetIndicator_of_not_subset (by simp [A₂, χ, Set.subset_def])]
      norm_num
    have hterm0 : μ.real {ω | (A₀ : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ A₀ {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A₀ : Set (Fin 3)) ⊆ {i | χ i ω = true}}]) = 5 / 12 := by
      rw [hcond_sum, hsum_fin3]
      simp [χ, hsing, Fin.prod_univ_three, p, A₀, Set.subset_def, hov0_tf, hov0_tt]
      norm_num
    have hterm1 : μ.real {ω | (A₁ : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ A₁ {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A₁ : Set (Fin 3)) ⊆ {i | χ i ω = true}}]) = 1 / 12 := by
      rw [hcond_sum, hsum_fin3]
      simp [χ, hsing, Fin.prod_univ_three, p, A₁, Set.subset_def, hov1_tt]
      norm_num
    have hterm2 : μ.real {ω | (A₂ : Set (Fin 3)) ⊆ {i | χ i ω = true}} *
        ∫ ω, (overlapCount ℱ A₂ {i | χ i ω = true})⁻¹ ∂(μ[|
          {ω | (A₂ : Set (Fin 3)) ⊆ {i | χ i ω = true}}]) = 0 := by
      rw [hcond_sum, hsum_fin3]
      simp [χ, hsing, Fin.prod_univ_three, p, A₂, Set.subset_def]
    rw [h012, hterm0, hterm1, hterm2]; norm_num
  exact ⟨Fin 3 → Bool, inferInstance, inferInstance, μ, hμ_prob, χ, ℱ,
    hχ, hind, hne_all, hmarg 0, hmarg 1, hmarg 2, hzero, hsum_exp,
    by rw [hsum_exp, Real.exp_lt_one_iff]; norm_num⟩

/-- Concrete `[Nontrivial]` witness for `schwartz_janson_le` on `Fin 3` at $p = 1/2$ with
overlapping family $\mathcal{F} = \{\{0, 1\}, \{1, 2\}\}$: the zero-count probability is $5/8$,
the Schwartz–Vardy exponent sum is $3/8$, and $5/8 \le e^{-3/8} < 1$. -/
theorem exists_nontrivial_schwartz_janson_witness :
    ∃ (p : unitInterval) (ℱ : Finset (Finset (Fin 3))),
      0 < (p : ℝ) ∧ (∀ A ∈ ℱ, A.Nonempty) ∧
      (setBer((Set.univ : Set (Fin 3)), p)).real {S : Set (Fin 3) | subsetCount ℱ S = 0} = 5 / 8 ∧
      (∑ A ∈ ℱ, (p : ℝ) ^ #A *
        ∫ S, (overlapCount ℱ A S)⁻¹ ∂(setBer((Set.univ : Set (Fin 3)), p))[|
          {S : Set (Fin 3) | (A : Set (Fin 3)) ⊆ S}]) = 3 / 8 ∧
      Real.exp (- ∑ A ∈ ℱ, (p : ℝ) ^ #A *
        ∫ S, (overlapCount ℱ A S)⁻¹ ∂(setBer((Set.univ : Set (Fin 3)), p))[|
          {S : Set (Fin 3) | (A : Set (Fin 3)) ⊆ S}]) < 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A₀ : Finset (Fin 3) := {0, 1}
  let A₁ : Finset (Fin 3) := {1, 2}
  let ℱ : Finset (Finset (Fin 3)) := {A₀, A₁}
  have hne : A₀ ≠ A₁ := by decide
  have hhp : 0 < (half : ℝ) := by norm_num [half]
  have hne_all : ∀ A ∈ ℱ, A.Nonempty := fun A hA ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ⟨0, by decide⟩
    · rw [Finset.mem_singleton.mp hA]; exact ⟨1, by decide⟩
  have hprob : (setBer((Set.univ : Set (Fin 3)), half)).real
      {S : Set (Fin 3) | subsetCount ℱ S = 0} = 5 / 8 := by
    let E₀ : Set (Set (Fin 3)) := {S | (A₀ : Set (Fin 3)) ⊆ S}
    let E₁ : Set (Set (Fin 3)) := {S | (A₁ : Set (Fin 3)) ⊆ S}
    have hset : {S : Set (Fin 3) | subsetCount ℱ S = 0} = (E₀ ∪ E₁)ᶜ := by
      ext S
      simp only [Set.mem_ofPred_eq, subsetCount_eq_zero_iff, Set.mem_compl_iff, Set.mem_union,
        E₀, E₁, ℱ, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h hU ↦ hU.elim (h A₀ (Or.inl rfl)) (h A₁ (Or.inr rfl)),
        fun h A hA ↦ hA.elim (fun h0 ↦ h0 ▸ fun hs ↦ h (Or.inl hs))
          (fun h1 ↦ h1 ▸ fun hs ↦ h (Or.inr hs))⟩
    have hE₀₁ : E₀ ∩ E₁ = {S : Set (Fin 3) | ((A₀ ∪ A₁ : Finset (Fin 3)) : Set (Fin 3)) ⊆ S} := by
      ext S; simp [E₀, E₁, Finset.coe_union]
    have hinc := measureReal_union_add_inter (μ := setBer((Set.univ : Set (Fin 3)), half))
      (s := E₀) (measurableSet_subset_finset A₁)
    have hp₀ : (setBer((Set.univ : Set (Fin 3)), half)).real E₀ = 1 / 4 := by
      rw [setBernoulli_real_subset_finset half (Set.subset_univ _), show #A₀ = 2 by decide]
      norm_num [half]
    have hp₁ : (setBer((Set.univ : Set (Fin 3)), half)).real E₁ = 1 / 4 := by
      rw [setBernoulli_real_subset_finset half (Set.subset_univ _), show #A₁ = 2 by decide]
      norm_num [half]
    have hp₀₁ : (setBer((Set.univ : Set (Fin 3)), half)).real (E₀ ∩ E₁) = 1 / 8 := by
      rw [hE₀₁, setBernoulli_real_subset_finset half (Set.subset_univ _),
        show #(A₀ ∪ A₁) = 3 by decide]; norm_num [half]
    rw [hset, probReal_compl_eq_one_sub
      ((measurableSet_subset_finset A₀).union (measurableSet_subset_finset A₁))]; linarith
  have hfilt : ∀ A ∈ ℱ, ℱ.filter (fun B ↦ ¬ Disjoint A B) = ℱ := fun A hA ↦
    Finset.filter_true_of_mem fun B hB ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
      · decide
      · rw [Finset.mem_singleton.mp hB]; decide
      · rw [Finset.mem_singleton.mp hA]; decide
      · rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]; decide
  have hint_side : ∀ (A B : Finset (Fin 3)) (i : Fin 3), A ∈ ℱ → ℱ = {A, B} → A ≠ B →
      (∀ S : Set (Fin 3), (B : Set (Fin 3)) ⊆ S ∪ (A : Set (Fin 3)) ↔
        (({i} : Finset (Fin 3)) : Set (Fin 3)) ⊆ S) →
      ∫ S, (overlapCount ℱ A S)⁻¹ ∂(setBer((Set.univ : Set (Fin 3)), half))[|
        {S : Set (Fin 3) | (A : Set (Fin 3)) ⊆ S}] = 3 / 4 := by
    intro A B i hAℱ hℱeq hAB hiff
    rw [integral_cond_setBernoulli_subset_finset half (Set.subset_univ _) hhp
      (f := fun S ↦ (overlapCount ℱ A S)⁻¹) (measurable_overlapCount ℱ A).inv.stronglyMeasurable]
    have hpt : (fun S : Set (Fin 3) ↦ (overlapCount ℱ A (S ∪ (A : Set (Fin 3))))⁻¹) =
        fun S ↦ (1 : ℝ) - (1 / 2 : ℝ) * subsetIndicator {i} S := by
      ext S; rw [overlapCount_def, hfilt A hAℱ, hℱeq, Finset.sum_pair hAB,
        subsetIndicator_of_subset Set.subset_union_right]
      by_cases hi : (({i} : Finset (Fin 3)) : Set (Fin 3)) ⊆ S
      · rw [subsetIndicator_of_subset ((hiff S).mpr hi), subsetIndicator_of_subset hi]; norm_num
      · rw [subsetIndicator_of_not_subset (mt (hiff S).mp hi),
          subsetIndicator_of_not_subset hi]; norm_num
    rw [hpt, integral_sub (integrable_const _) Integrable.of_finite, integral_const_mul,
      integral_subsetIndicator_setBernoulli half (Set.subset_univ _)]
    simp [probReal_univ, half]; norm_num
  have hint₀ := hint_side A₀ A₁ 2 (Finset.mem_insert_self _ _) rfl hne fun S ↦ by
    simp only [A₀, A₁, Finset.coe_insert, Finset.coe_singleton, Set.subset_def,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    exact ⟨fun h x hx ↦ hx ▸ (h 2 (Or.inr rfl)).resolve_right (by decide),
      fun h x hx ↦ hx.elim (fun hx ↦ hx ▸ Or.inr (Or.inr rfl)) (fun hx ↦ hx ▸ Or.inl (h 2 rfl))⟩
  have hint₁ := hint_side A₁ A₀ 0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Finset.pair_comm A₀ A₁) hne.symm fun S ↦ by
      simp only [A₀, A₁, Finset.coe_insert, Finset.coe_singleton, Set.subset_def,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
      exact ⟨fun h x hx ↦ hx ▸ (h 0 (Or.inl rfl)).resolve_right (by decide),
        fun h x hx ↦ hx.elim (fun hx ↦ hx ▸ Or.inl (h 0 rfl)) (fun hx ↦ hx ▸ Or.inr (Or.inl rfl))⟩
  have hsum : (∑ A ∈ ℱ, (half : ℝ) ^ #A *
      ∫ S, (overlapCount ℱ A S)⁻¹ ∂(setBer((Set.univ : Set (Fin 3)), half))[|
        {S : Set (Fin 3) | (A : Set (Fin 3)) ⊆ S}]) = 3 / 8 := by
    rw [Finset.sum_pair hne, hint₀, hint₁, show #A₀ = 2 by decide, show #A₁ = 2 by decide]
    norm_num [half]
  exact ⟨half, ℱ, hhp, hne_all, hprob, hsum, by rw [hsum, Real.exp_lt_one_iff]; norm_num⟩

/-- Concrete `[Nontrivial]` witness for `integral_inv_add_one_binomial` at $n = 2$, $p = 1/2$:
$\mathbb{E}[(K + 1)^{-1}] = 7 / 12$, strictly exceeding the rational lower bound $2 / 5$. -/
theorem exists_nontrivial_inv_add_one_binomial_witness :
    ∃ (n : ℕ) (p : unitInterval), 0 < (p : ℝ) ∧
      ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂Bin(n, p) = 7 / 12 ∧
      (1 + (p : ℝ) * ((n : ℝ) + 1))⁻¹ < ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂Bin(n, p) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhp : 0 < (half : ℝ) := by norm_num [half]
  have hint : ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂Bin(2, half) = 7 / 12 := by
    rw [integral_inv_add_one_binomial 2 hhp]; norm_num [half]
  exact ⟨2, half, hhp, hint, by rw [hint]; norm_num [half]⟩

/-- Concrete `[Nontrivial]` witness for `binomial_real_ge_add_le_exp_janson` at $n = 4$, $p = 1/2$,
$a = 1$: $n p = 2 > 0$, $\mathrm{Bin}(4, 1/2)(\{k \mid 3 \le k\}) = 5 / 16$, and Janson's upper
bound equals $e^{-5/24} < 1$. -/
theorem exists_nontrivial_janson_binomial_tail_witness :
    ∃ (n : ℕ) (p : unitInterval) (a : ℝ), 0 ≤ a ∧ 0 < (n : ℝ) * (p : ℝ) ∧
      Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) + a ≤ (k : ℝ)} = 5 / 16 ∧
      Real.exp (-(a ^ 2 / (2 * ((n : ℝ) * (p : ℝ)))) *
        (1 - a / (3 * ((n : ℝ) * (p : ℝ))))) < 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨4, half, 1, zero_le_one, by norm_num [half], ?_,
    by rw [Real.exp_lt_one_iff]; norm_num [half]⟩
  have hset : {k : ℕ | ((4 : ℕ) : ℝ) * (half : ℝ) + 1 ≤ (k : ℝ)} = (Set.Iic 2)ᶜ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, half]
    constructor <;> intro hk
    · intro hle; have h1 : (k : ℝ) ≤ 2 := by exact_mod_cast hle
      have h2 : (3 : ℝ) ≤ (k : ℝ) := by linarith
      linarith
    · have h1 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
      linarith
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, binomial_real_Iic_eq_sum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [half, Nat.choose]

end NonVacuityWitnesses

end ProbabilityTheory
