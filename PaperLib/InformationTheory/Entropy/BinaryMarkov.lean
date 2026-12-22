module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Base-2 Entropy Calculus, Uniform Sinkhorn Scaling, and the Markov Binary Entropy Inequality

Base-2 Shannon, conditional, and binary entropy API built on top of
`PaperLib.InformationTheory.Entropy.Conditional`, uniform-marginal Sinkhorn scaling via
`TauCeti.Data.Matrix.Scaling.Basic`, analytic binary-entropy estimates, and the three-term binary
Markov-chain entropy inequality (`InformationTheory.entropy_ineq_markov_binary`).

## Main declarations

* **Base-2 entropy API (`InformationTheory`)**:
  * `InformationTheory.binEntropyTwo`, `InformationTheory.binEntropyTwo_def`,
    `InformationTheory.binEntropyTwo_zero`, `InformationTheory.binEntropyTwo_one`,
    `InformationTheory.binEntropyTwo_two_inv`, `InformationTheory.binEntropyTwo_symm`,
    `InformationTheory.binEntropyTwo_nonneg`, `InformationTheory.binEntropyTwo_eq_neg_mul_logb`,
    `InformationTheory.continuousOn_binEntropyTwo`, `InformationTheory.concaveOn_binEntropyTwo`,
    `InformationTheory.binEntropyTwo_le_one`, `InformationTheory.binEntropyTwo_le_tangent`.
  * `InformationTheory.shannonEntropyRVTwo`, `InformationTheory.shannonEntropyRVTwo_def`,
    `InformationTheory.shannonEntropyRVTwo_nonneg`,
    `InformationTheory.shannonEntropyRVTwo_const`,
    `InformationTheory.shannonEntropyRVTwo_comp_equiv`,
    `InformationTheory.shannonEntropyRVTwo_eq_sum`,
    `InformationTheory.shannonEntropyRVTwo_le_logb_card`,
    `InformationTheory.shannonEntropyRVTwo_eq_logb_card_of_uniform`,
    `InformationTheory.shannonEntropyRVTwo_comp_le`,
    `InformationTheory.shannonEntropyRVTwo_bool_eq_binEntropyTwo`,
    `InformationTheory.shannonEntropyRVTwo_prod_eq_right`,
    `InformationTheory.shannonEntropyRVTwo_prod_eq_left`,
    `InformationTheory.shannonEntropyRVTwo_prod_le_add`,
    `InformationTheory.shannonEntropyRVTwo_prod_eq_add_of_indepFun`,
    `InformationTheory.shannonEntropyRVTwo_pi_fin`,
    `InformationTheory.shannonEntropyRVTwo_pi_fin_le_sum`.
  * `InformationTheory.condEntropyRVTwo`, `InformationTheory.condEntropyRVTwo_def`,
    `InformationTheory.condEntropyRVTwo_nonneg`,
    `InformationTheory.condEntropyRVTwo_comp_equiv_left`,
    `InformationTheory.condEntropyRVTwo_comp_equiv_right`,
    `InformationTheory.condEntropyRVTwo_const_left`,
    `InformationTheory.condEntropyRVTwo_const_right`,
    `InformationTheory.condEntropyRVTwo_prod_left`,
    `InformationTheory.condEntropyRVTwo_prod_right_le`,
    `InformationTheory.condEntropyRVTwo_prod_left_le`,
    `InformationTheory.condEntropyRVTwo_le_shannonEntropyRVTwo`,
    `InformationTheory.condEntropyRVTwo_comp_self`,
    `InformationTheory.condEntropyRVTwo_le_comp_right`,
    `InformationTheory.condEntropyRVTwo_eq_shannonEntropyRVTwo_of_indepFun`,
    `InformationTheory.condEntropyRVTwo_eq_zero_iff_measureReal`,
    `InformationTheory.condEntropyRVTwo_eq_zero_of_determined`,
    `InformationTheory.condEntropyRVTwo_eq_zero_of_det`,
    `InformationTheory.condEntropyRVTwo_fun_of_indepFun`,
    `InformationTheory.condEntropyRVTwo_prod_eq_add_of_condMutualInfo_eq_zero`,
    `InformationTheory.condEntropyRVTwo_pi_fin`,
    `InformationTheory.condEntropyRVTwo_pi_fin_le_sum`.
  * `InformationTheory.mutualInfoRVTwo`, `InformationTheory.mutualInfoRVTwo_def`,
    `InformationTheory.mutualInfoRVTwo_nonneg`, `InformationTheory.mutualInfoRVTwo_comm`,
    `InformationTheory.mutualInfoRVTwo_eq_sub`,
    `InformationTheory.mutualInfoRVTwo_eq_add_sub_joint`,
    `InformationTheory.mutualInfoRVTwo_eq_zero_iff_indepFun`.
* **Uniform-marginal Sinkhorn scaling (`Matrix`)**:
  * `Matrix.sinkhorn_uniform_marginals`.
* **Analytic binary entropy estimates (`InformationTheory`)**:
  * `InformationTheory.binEntropy_add_mul_log_three_sub_two_mul_le_zero`,
    `InformationTheory.binEntropy_sub_log_two_mul_le_log_three_halves`.
* **Binary Markov-chain entropy inequality (`InformationTheory`)**:
  * `InformationTheory.entropy_ineq_markov_binary`,
    `InformationTheory.entropy_ineq_markov_binary_of_pos`.

## References

* Simone Costa, *An Improved Upper Bound for Recovering Pairs*, arXiv:2610.03851 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Base-2 binary, Shannon, conditional entropy, and mutual information API -/

section BaseTwoEntropy

variable {Ω α β γ : Type*}

/-- Base-2 binary entropy $h_2(p) = h_{\mathrm{bin}}(p) / \ln 2$, coinciding with
`InformationTheory.realBinaryEntropyBits`. -/
abbrev binEntropyTwo : ℝ → ℝ := realBinaryEntropyBits

/-- Definitional unfolding of `binEntropyTwo`. -/
theorem binEntropyTwo_def (p : ℝ) : binEntropyTwo p = Real.binEntropy p / Real.log 2 := by rfl

/-- `binEntropyTwo 0 = 0`. -/
theorem binEntropyTwo_zero : binEntropyTwo 0 = 0 := realBinaryEntropyBits_zero

/-- `binEntropyTwo 1 = 0`. -/
theorem binEntropyTwo_one : binEntropyTwo 1 = 0 := realBinaryEntropyBits_one

/-- `binEntropyTwo 2⁻¹ = 1`. -/
@[simp]
theorem binEntropyTwo_two_inv : binEntropyTwo 2⁻¹ = 1 := by
  simpa only [one_div] using realBinaryEntropyBits_half

/-- Reflection symmetry `binEntropyTwo (1 - p) = binEntropyTwo p`. -/
theorem binEntropyTwo_symm (p : ℝ) : binEntropyTwo (1 - p) = binEntropyTwo p :=
  realBinaryEntropyBits_one_sub p

/-- Base-2 binary entropy is nonnegative on `[0, 1]`. -/
theorem binEntropyTwo_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ binEntropyTwo p :=
  realBinaryEntropyBits_nonneg hp₀ hp₁

/-- Explicit base-2 logarithm formula for `binEntropyTwo p` on `(0, 1)`. -/
theorem binEntropyTwo_eq_neg_mul_logb {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    binEntropyTwo p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  rw [binEntropyTwo_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog, neg_mul_comm p, neg_mul_comm (1 - p), ← Real.log_inv p,
    ← Real.log_inv (1 - p), inv_eq_one_div p, inv_eq_one_div (1 - p),
    Real.log_div one_ne_zero hp0.ne', Real.log_div one_ne_zero hp1.ne', Real.log_one,
    Real.logb, Real.logb]
  ring

/-- Continuity of `binEntropyTwo` on `[0, 1]`. -/
theorem continuousOn_binEntropyTwo : ContinuousOn binEntropyTwo (Set.Icc 0 1) :=
  continuousOn_realBinaryEntropyBits_Icc

/-- Concavity of `binEntropyTwo` on `[0, 1]`. -/
theorem concaveOn_binEntropyTwo : ConcaveOn ℝ (Set.Icc 0 1) binEntropyTwo :=
  strictConcaveOn_realBinaryEntropyBits.concaveOn

/-- Upper bound `binEntropyTwo p ≤ 1` for `p ∈ [0, 1]`. -/
theorem binEntropyTwo_le_one {p : ℝ} (_hp : p ∈ Set.Icc 0 1) : binEntropyTwo p ≤ 1 :=
  realBinaryEntropyBits_le_one p

/-- Concave tangent upper bound
`binEntropyTwo z ≤ -Real.logb 2 (1 - t) + z * Real.logb 2 ((1 - t) / t)`
for `t ∈ (0, 1)` and `z ∈ [0, 1]`. -/
theorem binEntropyTwo_le_tangent {t z : ℝ} (ht : t ∈ Set.Ioo 0 1) (hz : z ∈ Set.Icc 0 1) :
    binEntropyTwo z ≤ -Real.logb 2 (1 - t) + z * Real.logb 2 ((1 - t) / t) := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · rw [binEntropyTwo_zero, zero_mul, add_zero]
    have hlog : Real.log (1 - t) ≤ 0 := Real.log_nonpos ht1.le (by linarith)
    have hdiv : Real.logb 2 (1 - t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hlog2.le
    linarith
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · rw [binEntropyTwo_one, one_mul, Real.logb_div ht1.ne' ht0.ne']
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2.le
    have hdiv : Real.logb 2 t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hlog2.le
    linarith
  have hz1' : 0 < 1 - z := sub_pos.mpr hz1
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht0 hz0)) hz0.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht1 hz1')) hz1'.le
  rw [Real.log_div ht0.ne' hz0.ne'] at h1
  rw [Real.log_div ht1.ne' hz1'.ne'] at h2
  have hsum : z * (t / z - 1) + (1 - z) * ((1 - t) / (1 - z) - 1) = 0 := by
    field_simp [hz0.ne', hz1'.ne']; ring
  have hineq : -z * Real.log z - (1 - z) * Real.log (1 - z) ≤
      -z * Real.log t - (1 - z) * Real.log (1 - t) := by linarith
  have hdiv := div_le_div_of_nonneg_right hineq hlog2.le
  rw [binEntropyTwo_eq_neg_mul_logb ⟨hz0, hz1⟩, Real.logb_div ht1.ne' ht0.ne',
    Real.logb, Real.logb, Real.logb, Real.logb]
  linarith [show (-z * Real.log z - (1 - z) * Real.log (1 - z)) / Real.log 2 =
      -z * (Real.log z / Real.log 2) - (1 - z) * (Real.log (1 - z) / Real.log 2) by ring,
    show (-z * Real.log t - (1 - z) * Real.log (1 - t)) / Real.log 2 =
      -(Real.log (1 - t) / Real.log 2) +
        z * (Real.log (1 - t) / Real.log 2 - Real.log t / Real.log 2) by ring]

/-- Base-2 Shannon entropy $H_2(X) = H_{\mathbb{R}}(X_\# P) / \ln 2$ of a random variable `X`
into a finite measurable space `α` under `P`. -/
def shannonEntropyRVTwo [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (X : Ω → α) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal X P / Real.log 2

/-- Definitional unfolding of `shannonEntropyRVTwo`. -/
theorem shannonEntropyRVTwo_def [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (X : Ω → α) (P : Measure Ω) :
    shannonEntropyRVTwo X P = shannonEntropyRVReal X P / Real.log 2 := by rfl

/-- Base-2 Shannon entropy of a random variable under a probability measure is nonnegative. -/
theorem shannonEntropyRVTwo_nonneg [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (X : Ω → α) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ shannonEntropyRVTwo X P := by
  rw [shannonEntropyRVTwo_def, shannonEntropyRVReal_def]
  exact div_nonneg (shannonEntropyReal_nonneg _) (Real.log_pos one_lt_two).le

/-- Base-2 Shannon entropy of a constant random variable vanishes. -/
@[simp]
theorem shannonEntropyRVTwo_const [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (c : α) (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyRVTwo (fun _ : Ω ↦ c) P = 0 := by
  simp [shannonEntropyRVTwo_def]

/-- Invariance of `shannonEntropyRVTwo` under post-composition with a measurable equivalence. -/
theorem shannonEntropyRVTwo_comp_equiv [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (e : α ≃ᵐ β)
    {X : Ω → α} {P : Measure Ω} (hX : AEMeasurable X P) :
    shannonEntropyRVTwo (e ∘ X) P = shannonEntropyRVTwo X P := by
  rw [shannonEntropyRVTwo_def, shannonEntropyRVTwo_def, shannonEntropyRVReal_comp_equiv e hX]

/-- Explicit mass-function sum formula `H_2(X) = ∑ x, -P(X = x) log₂ P(X = x)` for
`shannonEntropyRVTwo`. -/
theorem shannonEntropyRVTwo_eq_sum [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {X : Ω → α} {P : Measure Ω} (hX : AEMeasurable X P) :
    shannonEntropyRVTwo X P =
      ∑ x : α, -(P.real {ω | X ω = x}) * Real.logb 2 (P.real {ω | X ω = x}) := by
  rw [shannonEntropyRVTwo_def, shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmap : (P.map X).real {x} = P.real {ω | X ω = x} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x),
      Measure.real]
    rfl
  rw [hmap, Real.negMulLog, Real.logb]
  ring

/-- Cardinality bound `H_2(X) ≤ Real.logb 2 (Fintype.card α)`. -/
theorem shannonEntropyRVTwo_le_logb_card [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (X : Ω → α) (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyRVTwo X P ≤ Real.logb 2 (Fintype.card α) := by
  rw [shannonEntropyRVTwo_def, Real.logb]
  exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card (P.map X))
    (Real.log_pos one_lt_two).le

/-- Base-2 Shannon entropy of a uniformly distributed random variable on `α` equals
$\log_2 |\alpha|$. -/
theorem shannonEntropyRVTwo_eq_logb_card_of_uniform [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hunif : ∀ x : α, (P.map X) {x} = (Fintype.card α : ℝ≥0∞)⁻¹) :
    shannonEntropyRVTwo X P = Real.logb 2 (Fintype.card α) := by
  rw [shannonEntropyRVTwo_def, shannonEntropyRVReal_def,
    (shannonEntropyReal_eq_log_card_iff (P.map X)).2 hunif, Real.logb]

/-- Post-processing contraction `H_2(f ∘ X) ≤ H_2(X)` for measurable `f`. -/
theorem shannonEntropyRVTwo_comp_le [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {f : α → β} (hf : Measurable f) :
    shannonEntropyRVTwo (f ∘ X) P ≤ shannonEntropyRVTwo X P :=
  div_le_div_of_nonneg_right (shannonEntropyRVReal_comp_le hX hf) (Real.log_pos one_lt_two).le

/-- A Boolean random variable `X : Ω → Bool` has base-2 entropy `binEntropyTwo (P(X = true))`. -/
theorem shannonEntropyRVTwo_bool_eq_binEntropyTwo [MeasurableSpace Ω] {X : Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    shannonEntropyRVTwo X P = binEntropyTwo (P.real {ω | X ω = true}) := by
  have ht : (P.map X).real {true} = P.real {ω | X ω = true} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton true),
      Measure.real]
    rfl
  have hsum : (P.map X).real {true} + (P.map X).real {false} = 1 := by
    have hu : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    have hd : Disjoint ({true} : Set Bool) {false} := by simp
    have h1 := probReal_univ (μ := P.map X)
    rw [hu, measureReal_union hd (measurableSet_singleton false)] at h1
    exact h1
  have hf : (P.map X).real {false} = 1 - P.real {ω | X ω = true} := by linarith
  rw [shannonEntropyRVTwo_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
    Fintype.sum_bool, ht, hf, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← binEntropyTwo_def]

/-- Base-2 conditional Shannon entropy $H_2(U \mid V) = H_{\mathbb{R}}(U \mid V) / \ln 2$. -/
def condEntropyRVTwo [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (U : Ω → α) (V : Ω → β) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

/-- Definitional unfolding of `condEntropyRVTwo`. -/
theorem condEntropyRVTwo_def [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (U : Ω → α) (V : Ω → β) (P : Measure Ω) :
    condEntropyRVTwo U V P = condEntropyRVReal U V P / Real.log 2 := by rfl

/-- Base-2 conditional Shannon entropy under a probability measure is nonnegative. -/
theorem condEntropyRVTwo_nonneg [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ condEntropyRVTwo U V P :=
  div_nonneg (condEntropyRVReal_nonneg U V P) (Real.log_pos one_lt_two).le

/-- Invariance of `condEntropyRVTwo` under measurable equivalences on the first argument. -/
theorem condEntropyRVTwo_comp_equiv_left [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [Fintype γ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (e : α ≃ᵐ γ) {U : Ω → α}
    {V : Ω → β} {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVTwo (e ∘ U) V P = condEntropyRVTwo U V P := by
  rw [condEntropyRVTwo_def, condEntropyRVTwo_def, condEntropyRVReal_comp_equiv_left e hU hV]

/-- Invariance of `condEntropyRVTwo` under measurable equivalences on the conditioning argument. -/
theorem condEntropyRVTwo_comp_equiv_right [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (e : β ≃ᵐ γ) {U : Ω → α}
    {V : Ω → β} {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVTwo U (e ∘ V) P = condEntropyRVTwo U V P := by
  rw [condEntropyRVTwo_def, condEntropyRVTwo_def, condEntropyRVReal_comp_equiv_right e hU hV]

/-- Base-2 conditional entropy of a constant random variable vanishes. -/
@[simp]
theorem condEntropyRVTwo_const_left [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (c : α) {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropyRVTwo (fun _ : Ω ↦ c) V P = 0 := by
  simp [condEntropyRVTwo_def, condEntropyRVReal_const_left c hV]

/-- Conditioning on a constant leaves base-2 entropy unchanged. -/
@[simp]
theorem condEntropyRVTwo_const_right [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} (c : β) {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    condEntropyRVTwo U (fun _ : Ω ↦ c) P = shannonEntropyRVTwo U P := by
  simp [condEntropyRVTwo_def, shannonEntropyRVTwo_def, condEntropyRVReal_const_right c hU]

/-- Base-2 binary chain rule conditioning on the second variable. -/
theorem shannonEntropyRVTwo_prod_eq_right [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVTwo (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVTwo V P + condEntropyRVTwo U V P := by
  rw [shannonEntropyRVTwo_def, shannonEntropyRVTwo_def, condEntropyRVTwo_def,
    shannonEntropyRVReal_prod_eq_right hU hV, add_div]

/-- Base-2 binary chain rule conditioning on the first variable. -/
theorem shannonEntropyRVTwo_prod_eq_left [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVTwo (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVTwo U P + condEntropyRVTwo V U P := by
  rw [shannonEntropyRVTwo_def, shannonEntropyRVTwo_def, condEntropyRVTwo_def,
    shannonEntropyRVReal_prod_eq_left hU hV, add_div]

/-- Subadditivity `H_2(U, V) ≤ H_2(U) + H_2(V)` of base-2 joint entropy. -/
theorem shannonEntropyRVTwo_prod_le_add [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVTwo (fun ω ↦ (U ω, V ω)) P ≤
      shannonEntropyRVTwo U P + shannonEntropyRVTwo V P := by
  rw [shannonEntropyRVTwo_def, shannonEntropyRVTwo_def, shannonEntropyRVTwo_def, ← add_div]
  exact div_le_div_of_nonneg_right (shannonEntropyRVReal_prod_le_add hU hV)
    (Real.log_pos one_lt_two).le

/-- Base-2 `m`-tuple chain rule `H_2(U_0, ..., U_{m-1}) = ∑ k, H_2(U_k | U_0, ..., U_{k-1})`. -/
theorem shannonEntropyRVTwo_pi_fin {m : ℕ} {δ : Fin m → Type*} [∀ k, Fintype (δ k)]
    [∀ k, MeasurableSpace (δ k)] [∀ k, MeasurableSingletonClass (δ k)] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ k : Fin m, Ω → δ k}
    (hU : ∀ k, AEMeasurable (U k) P) :
    shannonEntropyRVTwo (fun ω (k : Fin m) ↦ U k ω) P = ∑ k : Fin m,
      condEntropyRVTwo (U k) (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) P := by
  rw [shannonEntropyRVTwo_def, shannonEntropyRVReal_pi_fin hU, Finset.sum_div]
  rfl

/-- Base-2 conditional chain rule for a pair conditioned on `W`. -/
theorem condEntropyRVTwo_prod_left [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVTwo (fun ω ↦ (U ω, V ω)) W P =
      condEntropyRVTwo V W P + condEntropyRVTwo U (fun ω ↦ (V ω, W ω)) P := by
  rw [condEntropyRVTwo_def, condEntropyRVTwo_def, condEntropyRVTwo_def,
    condEntropyRVReal_prod_left hU hV hW, add_div]

/-- Adding an observation cannot increase base-2 conditional entropy. -/
theorem condEntropyRVTwo_prod_right_le [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVTwo U (fun ω ↦ (V ω, W ω)) P ≤ condEntropyRVTwo U W P := by
  rw [condEntropyRVTwo_def, condEntropyRVTwo_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_prod_right_le hU hV hW)
    (Real.log_pos one_lt_two).le

/-- Conditioning reduces entropy: `H_2(U | V, W) ≤ H_2(U | V)`. -/
theorem condEntropyRVTwo_prod_left_le [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVTwo U (fun ω ↦ (V ω, W ω)) P ≤ condEntropyRVTwo U V P := by
  have hswap : condEntropyRVTwo U (fun ω ↦ (V ω, W ω)) P =
      condEntropyRVTwo U (fun ω ↦ (W ω, V ω)) P := by
    change condEntropyRVTwo U (MeasurableEquiv.prodComm ∘ fun ω ↦ (W ω, V ω)) P = _
    exact condEntropyRVTwo_comp_equiv_right MeasurableEquiv.prodComm hU (hW.prodMk hV)
  rw [hswap]
  exact condEntropyRVTwo_prod_right_le hU hW hV

/-- Conditioning reduces entropy: `H_2(U | V) ≤ H_2(U)`. -/
theorem condEntropyRVTwo_le_shannonEntropyRVTwo [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVTwo U V P ≤ shannonEntropyRVTwo U P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV)
    (Real.log_pos one_lt_two).le

/-- Deterministic function of the conditioning variable has zero base-2 conditional entropy. -/
@[simp] theorem condEntropyRVTwo_comp_self [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {g : β → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : Measurable g) (hV : AEMeasurable V P) :
    condEntropyRVTwo (g ∘ V) V P = 0 := by
  rw [condEntropyRVTwo_def, condEntropyRVReal_comp_self hg hV, zero_div]

/-- Base-2 conditional data-processing inequality along any measurable map `h : β → γ`. -/
theorem condEntropyRVTwo_le_comp_right [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {h : β → γ} (hh : Measurable h) :
    condEntropyRVTwo U V P ≤ condEntropyRVTwo U (h ∘ V) P := by
  rw [condEntropyRVTwo_def, condEntropyRVTwo_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh)
    (Real.log_pos one_lt_two).le

/-- When `U ⟂ᵢ[P] V`, conditioning `U` on `V` leaves its entropy unchanged:
`H_2(U | V) = H_2(U)`. -/
theorem condEntropyRVTwo_eq_shannonEntropyRVTwo_of_indepFun [MeasurableSpace Ω] [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hind : U ⟂ᵢ[P] V) :
    condEntropyRVTwo U V P = shannonEntropyRVTwo U P := by
  rw [condEntropyRVTwo_def, shannonEntropyRVTwo_def,
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff hU hV).mpr hind]

/-- Additivity of joint entropy `H_2(U, V) = H_2(U) + H_2(V)` for independent variables. -/
theorem shannonEntropyRVTwo_prod_eq_add_of_indepFun [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hind : U ⟂ᵢ[P] V) :
    shannonEntropyRVTwo (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVTwo U P + shannonEntropyRVTwo V P := by
  rw [shannonEntropyRVTwo_prod_eq_left hU hV,
    condEntropyRVTwo_eq_shannonEntropyRVTwo_of_indepFun hV hU hind.symm]

/-- Event-probability characterization of `condEntropyRVTwo U V P = 0`. -/
theorem condEntropyRVTwo_eq_zero_iff_measureReal [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVTwo U V P = 0 ↔ ∀ y : β, P.real (V ⁻¹' {y}) ≠ 0 →
      ∃ x : α, P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = P.real (V ⁻¹' {y}) := by
  rw [condEntropyRVTwo_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    condEntropyRVReal_eq_zero_iff_measureReal hU hV]

/-- If `U` is almost surely determined by `V` via `U ω = f (V ω)`, then `H_2(U | V) = 0`. -/
theorem condEntropyRVTwo_eq_zero_of_determined [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {f : β → α}
    (hdet : ∀ᵐ ω ∂P, U ω = f (V ω)) :
    condEntropyRVTwo U V P = 0 := by
  rw [condEntropyRVTwo_eq_zero_iff_measureReal hU hV]
  intro y _
  refine ⟨f y, ?_⟩
  have hae : (U ⁻¹' {f y} ∩ V ⁻¹' {y} : Set Ω) =ᵐ[P] V ⁻¹' {y} := by
    filter_upwards [hdet] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun hy ↦ ⟨by rw [hω, hy], hy⟩⟩
  rw [Measure.real, Measure.real, measure_congr hae]

/-- If `U` is pointwise determined by `V` (`V ω₁ = V ω₂ → U ω₁ = U ω₂`), then `H_2(U | V) = 0`. -/
theorem condEntropyRVTwo_eq_zero_of_det [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hUV : ∀ ω₁ ω₂, V ω₁ = V ω₂ → U ω₁ = U ω₂) :
    condEntropyRVTwo U V P = 0 := by
  rw [condEntropyRVTwo_eq_zero_iff_measureReal hU hV]
  intro y hy
  have hne : (V ⁻¹' {y}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hy (by simp [hempty])
  obtain ⟨ω₀, hω₀⟩ := hne
  refine ⟨U ω₀, ?_⟩
  congr 1; ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, and_iff_right_iff_imp]
  intro hVω
  exact hUV ω ω₀ (hVω.trans hω₀.symm)

/-- Fiber expansion of conditional entropy under independence: if `U ⟂ᵢ[P] V`, then
`H_2(φ(U, V) | V) = ∑ y, P(V = y) H_2(φ(U, y))`. -/
theorem condEntropyRVTwo_fun_of_indepFun {δ : Type*} [MeasurableSpace Ω] [MeasurableSpace δ]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → δ} {V : Ω → β} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hind : U ⟂ᵢ[P] V) (φ : δ → β → γ) (hφ : Measurable (Function.uncurry φ)) :
    condEntropyRVTwo (fun ω ↦ φ (U ω) (V ω)) V P =
      ∑ y : β, P.real {ω | V ω = y} * shannonEntropyRVTwo (fun ω ↦ φ (U ω) y) P := by
  have hUV : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hU.prodMk hV
  have hZ : AEMeasurable (fun ω ↦ φ (U ω) (V ω)) P := hφ.comp_aemeasurable hUV
  set ρ := P.map fun ω ↦ (φ (U ω) (V ω), V ω)
  have hsnd_eq : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hZ hV
  have hsnd : ∀ y : β, ρ.snd.real {y} = P.real {ω | V ω = y} := fun y ↦ by
    rw [hsnd_eq, Measure.real, Measure.map_apply_of_aemeasurable hV (measurableSet_singleton y),
      Measure.real]
    rfl
  have hjoint : ∀ (g : γ) (y : β),
      ρ.real {(g, y)} = P.real {ω | φ (U ω) y = g} * P.real {ω | V ω = y} := fun g y ↦ by
    have hφy : Measurable (fun x : δ ↦ φ x y) := hφ.comp (measurable_id.prodMk measurable_const)
    have hpre : (fun ω ↦ (φ (U ω) (V ω), V ω)) ⁻¹' {(g, y)} =
        (U ⁻¹' ((fun x ↦ φ x y) ⁻¹' {g})) ∩ (V ⁻¹' {y}) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hZ.prodMk hV) (measurableSet_singleton _),
      hpre, hind.measure_inter_preimage_eq_mul ((fun x ↦ φ x y) ⁻¹' {g}) {y}
        (hφy (measurableSet_singleton g)) (measurableSet_singleton y),
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    rfl
  rw [condEntropyRVTwo_def, condEntropyRVReal_def, condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hφy : AEMeasurable (fun ω ↦ φ (U ω) y) P :=
    (hφ.comp (measurable_id.prodMk measurable_const)).comp_aemeasurable hU
  rw [shannonEntropyRVTwo_eq_sum hφy, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [hsnd y, hjoint g y]
  by_cases hy : P.real {ω | V ω = y} = 0
  · simp [hy]
  · by_cases hg : P.real {ω | φ (U ω) y = g} = 0
    · simp [hg]
    · rw [Real.log_div hy (mul_ne_zero hg hy), Real.log_mul hg hy, Real.logb]
      ring

/-- Vanishing conditional mutual information yields additivity of base-2 conditional entropy. -/
theorem condEntropyRVTwo_prod_eq_add_of_condMutualInfo_eq_zero [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    (h0 : condMutualInfoRVReal U V W P = 0) :
    condEntropyRVTwo (fun ω ↦ (U ω, V ω)) W P =
      condEntropyRVTwo U W P + condEntropyRVTwo V W P := by
  rw [condMutualInfoRVReal_def, sub_eq_zero] at h0
  rw [condEntropyRVTwo_def, condEntropyRVTwo_def, condEntropyRVTwo_def, ← h0, add_div]

/-- Subadditivity of base-2 Shannon entropy across finite `Fin n` coordinates. -/
theorem shannonEntropyRVTwo_pi_fin_le_sum {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [MeasurableSpace Ω] {M : Ω → ∀ i : Fin n, α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : ∀ i, AEMeasurable (fun ω ↦ M ω i) P) :
    shannonEntropyRVTwo M P ≤ ∑ i : Fin n, shannonEntropyRVTwo (fun ω ↦ M ω i) P := by
  rw [shannonEntropyRVTwo_def,
    show shannonEntropyRVReal M P = shannonEntropyRVReal (fun ω (i : Fin n) ↦ M ω i) P from rfl,
    shannonEntropyRVReal_pi_fin hM]
  simp_rw [shannonEntropyRVTwo_def, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_)
    (Real.log_pos one_lt_two).le
  exact condEntropyRVReal_le_shannonEntropyRVReal (hM k)
    (AEMeasurable.of_eval fun j ↦ hM ⟨j.val, j.isLt.trans k.isLt⟩)

private theorem condEntropyRVReal_pi_fin {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [MeasurableSpace Ω] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {M : Ω → ∀ i : Fin n, α i} {X : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : ∀ i, AEMeasurable (fun ω ↦ M ω i) P) (hX : AEMeasurable X P) :
    condEntropyRVReal M X P = ∑ i : Fin n,
      condEntropyRVReal (fun ω ↦ M ω i)
        (fun ω ↦ (X ω, fun j : Fin i.val ↦ M ω ⟨j.val, j.isLt.trans i.isLt⟩)) P := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      show M = fun _ ↦ (default : ∀ i : Fin 0, α i) from funext fun _ ↦ Unique.eq_default _,
      condEntropyRVReal_const_left _ hX]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    let M' : Ω → ∀ j : Fin m, α j.castSucc := fun ω j ↦ M ω j.castSucc
    have hM' : ∀ j : Fin m, AEMeasurable (fun ω ↦ M' ω j) P := fun j ↦ hM j.castSucc
    have hcomp : (fun ω ↦ (M ω (Fin.last m), M' ω)) = e ∘ M := by
      funext ω; ext1 <;> rfl
    have hswap : condEntropyRVReal (fun ω ↦ M ω (Fin.last m)) (fun ω ↦ (M' ω, X ω)) P =
        condEntropyRVReal (fun ω ↦ M ω (Fin.last m)) (fun ω ↦ (X ω, M' ω)) P := by
      change condEntropyRVReal (fun ω ↦ M ω (Fin.last m))
        (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, M' ω)) P = _
      exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
        (hM (Fin.last m)) (hX.prodMk (AEMeasurable.of_eval hM'))
    rw [← condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hM) hX, ← hcomp,
      condEntropyRVReal_prod_left (hM (Fin.last m)) (AEMeasurable.of_eval hM') hX,
      ih hM', hswap, Fin.sum_univ_castSucc]
    rfl

/-- $n$-variable conditional chain rule for base-2 conditional Shannon entropy. -/
theorem condEntropyRVTwo_pi_fin {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [MeasurableSpace Ω] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {M : Ω → ∀ i : Fin n, α i} {X : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : ∀ i, AEMeasurable (fun ω ↦ M ω i) P) (hX : AEMeasurable X P) :
    condEntropyRVTwo M X P = ∑ i : Fin n,
      condEntropyRVTwo (fun ω ↦ M ω i)
        (fun ω ↦ (X ω, fun j : Fin i.val ↦ M ω ⟨j.val, j.isLt.trans i.isLt⟩)) P := by
  rw [condEntropyRVTwo_def, condEntropyRVReal_pi_fin hM hX, Finset.sum_div]
  simp_rw [condEntropyRVTwo_def]

/-- Dropping past `U` coordinates and future `M` coordinates from the conditioning context
yields the coordinatewise upper bound on $H_2(U \mid X, M)$. -/
theorem condEntropyRVTwo_pi_fin_le_sum {n : ℕ} {α β : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    [MeasurableSpace Ω] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → ∀ i : Fin n, α i} {M : Ω → ∀ i : Fin n, β i} {X : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (fun ω ↦ U ω i) P)
    (hM : ∀ i, AEMeasurable (fun ω ↦ M ω i) P)
    (hX : AEMeasurable X P) :
    condEntropyRVTwo U (fun ω ↦ (X ω, M ω)) P ≤ ∑ i : Fin n,
      condEntropyRVTwo (fun ω ↦ U ω i)
        (fun ω ↦ ((X ω, fun j : Fin i.val ↦ M ω ⟨j.val, j.isLt.trans i.isLt⟩), M ω i)) P := by
  rw [condEntropyRVTwo_pi_fin hU (hX.prodMk (AEMeasurable.of_eval hM))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let proj : (γ × (∀ k : Fin n, β k)) × (∀ j : Fin i.val, α ⟨j.val, j.isLt.trans i.isLt⟩) →
      (γ × (∀ j : Fin i.val, β ⟨j.val, j.isLt.trans i.isLt⟩)) × β i :=
    fun z ↦ ((z.1.1, fun j : Fin i.val ↦ z.1.2 ⟨j.val, j.isLt.trans i.isLt⟩), z.1.2 i)
  have hproj : Measurable proj := by
    refine Measurable.prodMk (Measurable.prodMk (measurable_fst.comp measurable_fst) ?_)
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    exact measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  have hcomp :
      proj ∘ (fun ω ↦ ((X ω, M ω), fun j : Fin i.val ↦ U ω ⟨j.val, j.isLt.trans i.isLt⟩)) =
      fun ω ↦ ((X ω, fun j : Fin i.val ↦ M ω ⟨j.val, j.isLt.trans i.isLt⟩), M ω i) := rfl
  rw [← hcomp]
  exact condEntropyRVTwo_le_comp_right (hU i)
    ((hX.prodMk (AEMeasurable.of_eval hM)).prodMk
      (AEMeasurable.of_eval fun j ↦ hU ⟨j.val, j.isLt.trans i.isLt⟩)) hproj

/-- Base-2 mutual information $I_2(U; V) = I(U; V)_{\mathrm{toReal}} / \ln 2$. -/
def mutualInfoRVTwo [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoRVTwo`. -/
theorem mutualInfoRVTwo_def [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) :
    mutualInfoRVTwo U V P = (mutualInfoRV U V P).toReal / Real.log 2 := by rfl

/-- Nonnegativity `0 ≤ I_2(U; V)` of base-2 mutual information. -/
theorem mutualInfoRVTwo_nonneg [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) : 0 ≤ mutualInfoRVTwo U V P := by
  rw [mutualInfoRVTwo_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Symmetry `I_2(U; V) = I_2(V; U)` of base-2 mutual information. -/
theorem mutualInfoRVTwo_comm [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVTwo U V P = mutualInfoRVTwo V U P := by
  rw [mutualInfoRVTwo_def, mutualInfoRVTwo_def, mutualInfoRV_comm hU hV]

/-- Difference identity `I_2(U; V) = H_2(U) - H_2(U | V)` on finite measurable spaces. -/
theorem mutualInfoRVTwo_eq_sub [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVTwo U V P = shannonEntropyRVTwo U P - condEntropyRVTwo U V P := by
  rw [mutualInfoRVTwo_def, shannonEntropyRVTwo_def, condEntropyRVTwo_def, ← sub_div,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV]

/-- Joint-entropy identity `I_2(U; V) = H_2(U) + H_2(V) - H_2(U, V)`. -/
theorem mutualInfoRVTwo_eq_add_sub_joint [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVTwo U V P =
      shannonEntropyRVTwo U P + shannonEntropyRVTwo V P -
        shannonEntropyRVTwo (fun ω ↦ (U ω, V ω)) P := by
  rw [mutualInfoRVTwo_eq_sub hU hV, shannonEntropyRVTwo_prod_eq_right hU hV]
  ring

/-- Vanishing base-2 mutual information characterizes independence on finite spaces:
`I_2(U; V) = 0 ↔ U ⟂ᵢ[P] V`. -/
theorem mutualInfoRVTwo_eq_zero_iff_indepFun [MeasurableSpace Ω] [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVTwo U V P = 0 ↔ U ⟂ᵢ[P] V := by
  rw [mutualInfoRVTwo_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfoRV_ne_top_of_fintype U V P),
    mutualInfoRV_eq_zero_iff_indepFun hU hV]

end BaseTwoEntropy

end InformationTheory

/-! ### Uniform-marginal Sinkhorn scaling -/

namespace Matrix

/-- **Sinkhorn scaling for uniform marginals**: every entrywise positive real matrix on nonempty
finite index types `ι` and `κ` can be diagonally scaled by strictly positive row and column
weights `r, s` so that every row sum equals `|ι|⁻¹` and every column sum equals `|κ|⁻¹`. -/
theorem sinkhorn_uniform_marginals {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (K : Matrix ι κ ℝ) (hK : ∀ i j, 0 < K i j) :
    ∃ (r : ι → ℝ) (s : κ → ℝ),
      (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧
        (∀ i, ∑ j, K i j * r i * s j = (Fintype.card ι : ℝ)⁻¹) ∧
        (∀ j, ∑ i, K i j * r i * s j = (Fintype.card κ : ℝ)⁻¹) := by
  have hi0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hk0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have ha : ∀ _ : ι, (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hb : ∀ _ : κ, (0 : ℝ) < (Fintype.card κ : ℝ)⁻¹ :=
    fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hmass : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = ∑ _ : κ, (Fintype.card κ : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hi0,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk0]
  obtain ⟨r, s, hr, hs, hrow, hcol⟩ := exists_sinkhorn_scaling hK ha hb hmass
  refine ⟨r, s, hr, hs, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa only [mul_comm (K i _) (r i)] using hrow i
  · simpa only [mul_comm (K _ j) (r _)] using hcol j

end Matrix

namespace InformationTheory

/-! ### Analytic binary entropy estimates -/

section AnalyticLemmas

private def gAux (x : ℝ) : ℝ :=
  Real.binEntropy x + x * Real.log 3 - 2 * Real.binEntropy (2 * x / 3)

private def gAuxDeriv (x : ℝ) : ℝ :=
  Real.log (1 - x) - Real.log x + Real.log 3 -
    (4 / 3) * (Real.log (1 - 2 * x / 3) - Real.log (2 * x / 3))

private def gAuxDeriv2 (x : ℝ) : ℝ :=
  (1 - 2 * x) / (x * (1 - x) * (3 - 2 * x))

private lemma hasDerivAt_gAux {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt gAux (gAuxDeriv x) x := by
  have h1 : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x :=
    Real.hasDerivAt_binEntropy hx0.ne' hx1.ne
  have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.log 3) (Real.log 3) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log 3)
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / 3) (2 / 3) x := by
    have : (fun t : ℝ ↦ 2 * t / 3) = fun t ↦ (2 / 3) * t := by ext t; ring
    rw [this]; simpa using (hasDerivAt_id x).const_mul (2 / 3 : ℝ)
  have hbin2 : HasDerivAt Real.binEntropy
      (Real.log (1 - 2 * x / 3) - Real.log (2 * x / 3)) (2 * x / 3) :=
    Real.hasDerivAt_binEntropy (by linarith) (by linarith)
  have h3 : HasDerivAt (fun t ↦ 2 * Real.binEntropy (2 * t / 3))
      (2 * ((Real.log (1 - 2 * x / 3) - Real.log (2 * x / 3)) * (2 / 3))) x :=
    (hbin2.comp x hlin).const_mul 2
  refine ((h1.add h2).sub h3).congr_deriv ?_
  dsimp only [gAuxDeriv]; ring

private lemma hasDerivAt_gAuxDeriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt gAuxDeriv (gAuxDeriv2 x) x := by
  have h1x : 1 - x ≠ 0 := by linarith
  have h2x3 : 2 * x / 3 ≠ 0 := by linarith
  have h12x3 : 1 - 2 * x / 3 ≠ 0 := by linarith
  have h32x : 3 - 2 * x ≠ 0 := by linarith
  have d1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - x)) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    refine ((Real.hasDerivAt_log h1x).comp x hsub).congr_deriv ?_
    ring
  have d2 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx0.ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / 3) (2 / 3) x := by
    have : (fun t : ℝ ↦ 2 * t / 3) = fun t ↦ (2 / 3) * t := by ext t; ring
    rw [this]; simpa using (hasDerivAt_id x).const_mul (2 / 3 : ℝ)
  have d3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - 2 * t / 3))
      ((-2 / 3) / (1 - 2 * x / 3)) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t / 3) (-(2 / 3)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hlin
    refine ((Real.hasDerivAt_log h12x3).comp x hsub).congr_deriv ?_
    ring
  have d4 : HasDerivAt (fun t : ℝ ↦ Real.log (2 * t / 3)) ((2 / 3) / (2 * x / 3)) x := by
    refine ((Real.hasDerivAt_log h2x3).comp x hlin).congr_deriv ?_
    ring
  have d123 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) - Real.log t + Real.log 3)
      ((-1) / (1 - x) - x⁻¹) x := by
    simpa using (d1.fun_sub d2).add_const (Real.log 3)
  have d34 :
      HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℝ) * (Real.log (1 - 2 * t / 3) - Real.log (2 * t / 3)))
        ((4 / 3) * ((-2 / 3) / (1 - 2 * x / 3) - (2 / 3) / (2 * x / 3))) x :=
    (d3.fun_sub d4).const_mul (4 / 3)
  refine (d123.fun_sub d34).congr_deriv ?_
  dsimp only [gAuxDeriv2]
  have hxne : x ≠ 0 := hx0.ne'
  have h3x2 : 3 - x * 2 ≠ 0 := by linarith
  field_simp
  ring

private lemma binEntropy_eq_formula (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

private lemma binEntropy_one_third :
    Real.binEntropy (1 / 3 : ℝ) = Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
  rw [binEntropy_eq_formula,
    show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  ring

private lemma gAux_half_le_zero : gAux (1 / 2) ≤ 0 := by
  have hpow : (2 : ℝ) ^ 14 ≤ (3 : ℝ) ^ 9 := by norm_num
  have hlog : (14 : ℝ) * Real.log 2 ≤ 9 * Real.log 3 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hpow
  have heval : gAux (1 / 2) = (7 / 3 : ℝ) * Real.log 2 - (3 / 2) * Real.log 3 := by
    rw [gAux, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv,
      show 2 * (2⁻¹ : ℝ) / 3 = 1 / 3 by norm_num, binEntropy_one_third]
    ring
  linarith

private lemma gAux_three_fourths : gAux (3 / 4) = 0 := by
  have hbin34 : Real.binEntropy (3 / 4 : ℝ) = 2 * Real.log 2 - (3 / 4) * Real.log 3 := by
    rw [binEntropy_eq_formula, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num]
    simp only [Real.log_pow]
    norm_num
    ring
  rw [gAux, hbin34, show 2 * (3 / 4 : ℝ) / 3 = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  ring

private lemma gAuxDeriv_three_fourths : gAuxDeriv (3 / 4) = 0 := by
  rw [gAuxDeriv, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
    show 2 * (3 / 4 : ℝ) / 3 = 1 / 2 by norm_num,
    show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  ring

/-- Analytic inequality for binary entropy:
$h_{\mathrm{bin}}(x) + x \ln 3 - 2\,h_{\mathrm{bin}}(2x/3) \le 0$ for all $x \in [0, 1]$. -/
theorem binEntropy_add_mul_log_three_sub_two_mul_le_zero {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy x + x * Real.log 3 - 2 * Real.binEntropy (2 * x / 3) ≤ 0 := by
  change gAux x ≤ 0
  have hg_cont : Continuous gAux := by unfold gAux; fun_prop
  rcases le_or_gt x (1 / 2) with hx_half | hx_half
  · have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) gAux := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (f' := gAuxDeriv) (f'' := gAuxDeriv2)
        (convex_Icc 0 (1 / 2)) hg_cont.continuousOn (fun y hy ↦ ?_) (fun y hy ↦ ?_)
        (fun y hy ↦ ?_)
      · rw [interior_Icc] at hy
        exact (hasDerivAt_gAux hy.1 (hy.2.trans (by norm_num))).hasDerivWithinAt
      · rw [interior_Icc] at hy
        exact (hasDerivAt_gAuxDeriv hy.1 (hy.2.trans (by norm_num))).hasDerivWithinAt
      · rw [interior_Icc] at hy
        dsimp only [gAuxDeriv2]
        have h1 : 0 ≤ 1 - 2 * y := by linarith [hy.2]
        have h2 : 0 < y * (1 - y) * (3 - 2 * y) :=
          mul_pos (mul_pos hy.1 (by linarith [hy.2])) (by linarith [hy.2])
        exact div_nonneg h1 h2.le
    have hcombo := hconv.2 (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
      (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2))
      (by linarith : 0 ≤ 1 - 2 * x) (by linarith [hx.1] : 0 ≤ 2 * x) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hcombo
    have hmid : (2 * x) * (1 / 2 : ℝ) = x := by ring
    rw [hmid] at hcombo
    have hg0 : gAux 0 = 0 := by simp [gAux]
    rw [hg0, mul_zero, zero_add] at hcombo
    exact hcombo.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) gAux_half_le_zero)
  · have hanti_deriv : AntitoneOn gAuxDeriv (Set.Ioo (1 / 2 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo (1 / 2) 1) ?_ ?_ ?_
      · exact fun y hy ↦
          (hasDerivAt_gAuxDeriv (by linarith [hy.1]) hy.2).continuousAt.continuousWithinAt
      · rw [interior_Ioo]
        exact fun y hy ↦
          (hasDerivAt_gAuxDeriv (by linarith [hy.1]) hy.2).differentiableAt.differentiableWithinAt
      · rw [interior_Ioo]
        intro y hy
        rw [(hasDerivAt_gAuxDeriv (by linarith [hy.1]) hy.2).deriv]
        dsimp only [gAuxDeriv2]
        have h1 : 1 - 2 * y ≤ 0 := by linarith [hy.1]
        have h2 : 0 < y * (1 - y) * (3 - 2 * y) :=
          mul_pos (mul_pos (by linarith [hy.1]) (by linarith [hy.2])) (by linarith [hy.2])
        exact div_nonpos_of_nonpos_of_nonneg h1 h2.le
    rcases le_or_gt x (3 / 4) with hx34 | hx34
    · have hmono : MonotoneOn gAux (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) (3 / 4)) hg_cont.continuousOn ?_ ?_
        · rw [interior_Icc]
          exact fun y hy ↦
            (hasDerivAt_gAux (by linarith [hy.1])
              (by linarith [hy.2])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro y hy
          rw [(hasDerivAt_gAux (by linarith [hy.1]) (by linarith [hy.2])).deriv,
            ← gAuxDeriv_three_fourths]
          exact hanti_deriv ⟨hy.1, by linarith [hy.2]⟩ ⟨by norm_num, by norm_num⟩ hy.2.le
      have hle := hmono ⟨hx_half.le, hx34⟩ ⟨by norm_num, le_rfl⟩ hx34
      rwa [gAux_three_fourths] at hle
    · have hanti : AntitoneOn gAux (Set.Icc (3 / 4 : ℝ) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (3 / 4) 1) hg_cont.continuousOn ?_ ?_
        · rw [interior_Icc]
          exact fun y hy ↦
            (hasDerivAt_gAux (by linarith [hy.1]) hy.2).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro y hy
          rw [(hasDerivAt_gAux (by linarith [hy.1]) hy.2).deriv, ← gAuxDeriv_three_fourths]
          exact hanti_deriv ⟨by norm_num, by norm_num⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1.le
      have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨hx34.le, hx.2⟩ hx34.le
      rwa [gAux_three_fourths] at hle

/-- Analytic upper bound for binary entropy minus $x \ln 2$:
$h_{\mathrm{bin}}(x) - x \ln 2 \le \ln(3/2)$ for all $x \in [0, 1]$. -/
theorem binEntropy_sub_log_two_mul_le_log_three_halves {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy x - x * Real.log 2 ≤ Real.log (3 / 2) := by
  have hlog32 : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
  rcases hx.1.eq_or_lt with rfl | hx0
  · simpa using hlog32
  rcases hx.2.eq_or_lt with rfl | hx1
  · simp only [Real.binEntropy_one, zero_sub, one_mul]
    linarith [Real.log_pos one_lt_two, hlog32]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 3) hx0)) hx0.le
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2 / 3) h1x)) h1x.le
  have hid1 : x * ((1 / 3 : ℝ) / x - 1) = 1 / 3 - x := by
    have := hx0.ne'; field_simp
  have hid2 : (1 - x) * ((2 / 3 : ℝ) / (1 - x) - 1) = 2 / 3 - (1 - x) := by
    have := h1x.ne'; field_simp
  have hidL : x * Real.log ((1 / 3 : ℝ) / x) + (1 - x) * Real.log ((2 / 3 : ℝ) / (1 - x)) =
      Real.binEntropy x - x * Real.log 2 - Real.log (3 / 2) := by
    rw [binEntropy_eq_formula,
      Real.log_div (by norm_num) hx0.ne', Real.log_div (by norm_num) h1x.ne',
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  linarith

end AnalyticLemmas

/-! ### Binary Markov-chain entropy inequality -/

section MarkovBinaryInequality

private lemma finTwo_preimage_partition {Ω : Type*} (B : Ω → Fin 2) :
    Disjoint (B ⁻¹' {0}) (B ⁻¹' {1}) ∧ (B ⁻¹' {0}) ∪ (B ⁻¹' {1}) = Set.univ := by
  refine ⟨Set.disjoint_left.mpr fun ω h0 h1 ↦ ?_, Set.eq_univ_of_forall fun ω ↦ ?_⟩
  · simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  · have hlt : (B ω).val = 0 ∨ (B ω).val = 1 := by omega
    rcases hlt with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h

private lemma measureReal_inter_finTwo_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {B : Ω → Fin 2} (hB : Measurable B) {S : Set Ω} (hS : MeasurableSet S) :
    P.real (B ⁻¹' {0} ∩ S) + P.real (B ⁻¹' {1} ∩ S) = P.real S := by
  have hpart := finTwo_preimage_partition B
  have hdisj : Disjoint (B ⁻¹' {0} ∩ S) (B ⁻¹' {1} ∩ S) :=
    hpart.1.mono inter_subset_left inter_subset_left
  have hunion : (B ⁻¹' {0} ∩ S) ∪ (B ⁻¹' {1} ∩ S) = S := by
    rw [← Set.union_inter_distrib_right, hpart.2, Set.univ_inter]
  rw [← measureReal_union hdisj ((hB (measurableSet_singleton 1)).inter hS), hunion]

private lemma measureReal_eq_sum_inter_fiber {Ω ρ : Type*} [MeasurableSpace Ω] [Fintype ρ]
    [MeasurableSpace ρ] [MeasurableSingletonClass ρ] (P : Measure Ω) [IsFiniteMeasure P]
    {R : Ω → ρ} (hR : Measurable R) {S : Set Ω} (hS : MeasurableSet S) :
    P.real S = ∑ r : ρ, P.real (S ∩ R ⁻¹' {r}) := by
  have hdisj : ((Finset.univ : Finset ρ) : Set ρ).PairwiseDisjoint fun r ↦ S ∩ R ⁻¹' {r} := by
    intro r₁ _ r₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (by simpa only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] using
        h1.2.symm.trans h2.2)
  have hunion : (⋃ r ∈ (Finset.univ : Finset ρ), S ∩ R ⁻¹' {r}) = S := by
    ext ω; simp
  have hmeas : ∀ r ∈ (Finset.univ : Finset ρ), MeasurableSet (S ∩ R ⁻¹' {r}) :=
    fun r _ ↦ hS.inter (hR (measurableSet_singleton r))
  conv_lhs => rw [← hunion]
  rw [measureReal_biUnion_finset hdisj hmeas]

private lemma shannonEntropyRVReal_finTwo {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {B : Ω → Fin 2} (hB : Measurable B) :
    shannonEntropyRVReal B P = Real.binEntropy (P.real (B ⁻¹' {0})) := by
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fin.sum_univ_two,
    map_measureReal_apply hB (measurableSet_singleton 0),
    map_measureReal_apply hB (measurableSet_singleton 1)]
  have hsum : P.real (B ⁻¹' {0}) + P.real (B ⁻¹' {1}) = 1 := by
    simpa [probReal_univ] using measureReal_inter_finTwo_add P hB MeasurableSet.univ
  rw [show P.real (B ⁻¹' {1}) = 1 - P.real (B ⁻¹' {0}) by linarith,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma condEntropyRVReal_finTwo {Ω γ : Type*} [MeasurableSpace Ω] [Fintype γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (P : Measure Ω) [IsProbabilityMeasure P]
    {B : Ω → Fin 2} {Z : Ω → γ} (hB : Measurable B) (hZ : Measurable Z) :
    condEntropyRVReal B Z P = ∑ z : γ, P.real (Z ⁻¹' {z}) *
      Real.binEntropy (P.real (B ⁻¹' {0} ∩ Z ⁻¹' {z}) / P.real (Z ⁻¹' {z})) := by
  let ρ := P.map fun ω ↦ (B ω, Z ω)
  have hsnd : ∀ z : γ, ρ.snd.real {z} = P.real (Z ⁻¹' {z}) := fun z ↦ by
    rw [Measure.snd_map_prodMk₀ hB.aemeasurable hZ.aemeasurable,
      map_measureReal_apply hZ (measurableSet_singleton z)]
  have hjoint : ∀ (b : Fin 2) (z : γ), ρ.real {(b, z)} = P.real (B ⁻¹' {b} ∩ Z ⁻¹' {z}) := by
    intro b z
    rw [map_measureReal_apply (hB.prodMk hZ) (measurableSet_singleton (b, z))]
    congr 2; ext ω; simp [Prod.ext_iff]
  rw [condEntropyRVReal_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Fin.sum_univ_two, hsnd z, hjoint 0 z, hjoint 1 z]
  set c : ℝ := P.real (Z ⁻¹' {z})
  set u : ℝ := P.real (B ⁻¹' {0} ∩ Z ⁻¹' {z})
  set v : ℝ := P.real (B ⁻¹' {1} ∩ Z ⁻¹' {z})
  have huv : u + v = c := measureReal_inter_finTwo_add P hB (hZ (measurableSet_singleton z))
  have hc_nn : 0 ≤ c := measureReal_nonneg
  have hu_nn : 0 ≤ u := measureReal_nonneg
  have hv_nn : 0 ≤ v := measureReal_nonneg
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have hc0' : c = 0 := hc0.symm
    have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hc0', hu0, hv0]
  · have hterm : ∀ t : ℝ, t * Real.log (c / t) = c * Real.negMulLog (t / c) := fun t ↦ by
      by_cases ht : t = 0
      · simp [ht]
      · rw [Real.negMulLog, Real.log_div hc_pos.ne' ht, Real.log_div ht hc_pos.ne']
        have := hc_pos.ne'; field_simp; ring
    have hvc : v / c = 1 - u / c := by
      have huv_ne : u + v ≠ 0 := huv.symm ▸ hc_pos.ne'
      rw [← huv]; field_simp; ring
    rw [hterm u, hterm v, ← mul_add, hvc, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma markov_joint_U1 {Ω ρ : Type*} [MeasurableSpace Ω] [MeasurableSpace ρ]
    [MeasurableSingletonClass ρ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M U : Ω → Fin 2} {R : Ω → ρ} (hM : Measurable M) (hU : Measurable U) (hR : Measurable R)
    (hU1 : P (U ⁻¹' {1}) ≠ 0 → P[M ⁻¹' {1} | U ⁻¹' {1}] = 1)
    (hMarkov : ∀ (m u : Fin 2) (r : ρ), P (U ⁻¹' {u} ∩ R ⁻¹' {r}) ≠ 0 →
      P[M ⁻¹' {m} | U ⁻¹' {u} ∩ R ⁻¹' {r}] = P[M ⁻¹' {m} | U ⁻¹' {u}]) (r : ρ) :
    P.real (M ⁻¹' {0} ∩ (U ⁻¹' {1} ∩ R ⁻¹' {r})) = 0 ∧
      P.real (M ⁻¹' {1} ∩ (U ⁻¹' {1} ∩ R ⁻¹' {r})) = P.real (U ⁻¹' {1} ∩ R ⁻¹' {r}) := by
  have hS : MeasurableSet (U ⁻¹' {1} ∩ R ⁻¹' {r}) :=
    (hU (measurableSet_singleton 1)).inter (hR (measurableSet_singleton r))
  by_cases hUR : P (U ⁻¹' {1} ∩ R ⁻¹' {r}) = 0
  · have hm0 : P (M ⁻¹' {0} ∩ (U ⁻¹' {1} ∩ R ⁻¹' {r})) = 0 :=
      measure_mono_null inter_subset_right hUR
    have hm1 : P (M ⁻¹' {1} ∩ (U ⁻¹' {1} ∩ R ⁻¹' {r})) = 0 :=
      measure_mono_null inter_subset_right hUR
    simp [Measure.real, hUR, hm0, hm1]
  · have hU1_ne : P (U ⁻¹' {1}) ≠ 0 := fun h0 ↦
      hUR (measure_mono_null inter_subset_left h0)
    have hcond1 : P[M ⁻¹' {1} | U ⁻¹' {1} ∩ R ⁻¹' {r}] = 1 :=
      (hMarkov 1 1 r hUR).trans (hU1 hU1_ne)
    have hinter1 : P (M ⁻¹' {1} ∩ (U ⁻¹' {1} ∩ R ⁻¹' {r})) = P (U ⁻¹' {1} ∩ R ⁻¹' {r}) := by
      have hmul := ProbabilityTheory.cond_mul_eq_inter hS (M ⁻¹' {1}) P
      rw [hcond1, one_mul] at hmul
      rw [Set.inter_comm (M ⁻¹' {1}), ← hmul]
    have hreal1 : P.real (M ⁻¹' {1} ∩ (U ⁻¹' {1} ∩ R ⁻¹' {r})) =
        P.real (U ⁻¹' {1} ∩ R ⁻¹' {r}) := by simp [Measure.real, hinter1]
    have hsum := measureReal_inter_finTwo_add P hM hS
    exact ⟨by linarith, hreal1⟩

private lemma markov_joint_U0 {Ω ρ : Type*} [MeasurableSpace Ω] [MeasurableSpace ρ]
    [MeasurableSingletonClass ρ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M U : Ω → Fin 2} {R : Ω → ρ} (hM : Measurable M) (hU : Measurable U) (hR : Measurable R)
    (hU0 : P (U ⁻¹' {0}) ≠ 0 → P[M ⁻¹' {1} | U ⁻¹' {0}] = (3 : ℝ≥0∞)⁻¹)
    (hMarkov : ∀ (m u : Fin 2) (r : ρ), P (U ⁻¹' {u} ∩ R ⁻¹' {r}) ≠ 0 →
      P[M ⁻¹' {m} | U ⁻¹' {u} ∩ R ⁻¹' {r}] = P[M ⁻¹' {m} | U ⁻¹' {u}]) (r : ρ) :
    P.real (M ⁻¹' {0} ∩ (U ⁻¹' {0} ∩ R ⁻¹' {r})) =
        (2 / 3 : ℝ) * P.real (U ⁻¹' {0} ∩ R ⁻¹' {r}) ∧
      P.real (M ⁻¹' {1} ∩ (U ⁻¹' {0} ∩ R ⁻¹' {r})) =
        (1 / 3 : ℝ) * P.real (U ⁻¹' {0} ∩ R ⁻¹' {r}) := by
  have hS : MeasurableSet (U ⁻¹' {0} ∩ R ⁻¹' {r}) :=
    (hU (measurableSet_singleton 0)).inter (hR (measurableSet_singleton r))
  by_cases hUR : P (U ⁻¹' {0} ∩ R ⁻¹' {r}) = 0
  · have hm0 : P (M ⁻¹' {0} ∩ (U ⁻¹' {0} ∩ R ⁻¹' {r})) = 0 :=
      measure_mono_null inter_subset_right hUR
    have hm1 : P (M ⁻¹' {1} ∩ (U ⁻¹' {0} ∩ R ⁻¹' {r})) = 0 :=
      measure_mono_null inter_subset_right hUR
    simp [Measure.real, hUR, hm0, hm1]
  · have hU0_ne : P (U ⁻¹' {0}) ≠ 0 := fun h0 ↦
      hUR (measure_mono_null inter_subset_left h0)
    have hcond1 : P[M ⁻¹' {1} | U ⁻¹' {0} ∩ R ⁻¹' {r}] = (3 : ℝ≥0∞)⁻¹ :=
      (hMarkov 1 0 r hUR).trans (hU0 hU0_ne)
    have hinter1 : P (M ⁻¹' {1} ∩ (U ⁻¹' {0} ∩ R ⁻¹' {r})) =
        (3 : ℝ≥0∞)⁻¹ * P (U ⁻¹' {0} ∩ R ⁻¹' {r}) := by
      have hmul := ProbabilityTheory.cond_mul_eq_inter hS (M ⁻¹' {1}) P
      rw [hcond1] at hmul
      rw [Set.inter_comm (M ⁻¹' {1}), ← hmul]
    have hreal1 : P.real (M ⁻¹' {1} ∩ (U ⁻¹' {0} ∩ R ⁻¹' {r})) =
        (1 / 3 : ℝ) * P.real (U ⁻¹' {0} ∩ R ⁻¹' {r}) := by
      rw [Measure.real, hinter1, ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp [Measure.real, one_div]
    have hsum := measureReal_inter_finTwo_add P hM hS
    exact ⟨by linarith, hreal1⟩

/-- **Markov binary entropy inequality**: if $M, U \in \{0, 1\}$ and a finite random variable $R$
form a Markov chain $R \to U \to M$ with $\mathbb{P}[M = 1 \mid U = 1] = 1$ (when
$\mathbb{P}[U = 1] > 0$) and $\mathbb{P}[M = 1 \mid U = 0] = 1/3$ (when $\mathbb{P}[U = 0] > 0$),
then $H_2(M) - H_2(M \mid R) + H_2(U \mid R, M) \le \log_2(3/2)$. -/
theorem entropy_ineq_markov_binary {Ω ρ : Type*} [Fintype ρ] [MeasurableSpace ρ]
    [MeasurableSingletonClass ρ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M U : Ω → Fin 2} {R : Ω → ρ} (hM : Measurable M) (hU : Measurable U) (hR : Measurable R)
    (hU1 : P (U ⁻¹' {1}) ≠ 0 → P[M ⁻¹' {1} | U ⁻¹' {1}] = 1)
    (hU0 : P (U ⁻¹' {0}) ≠ 0 → P[M ⁻¹' {1} | U ⁻¹' {0}] = (3 : ℝ≥0∞)⁻¹)
    (hMarkov : ∀ (m u : Fin 2) (r : ρ), P (U ⁻¹' {u} ∩ R ⁻¹' {r}) ≠ 0 →
      P[M ⁻¹' {m} | U ⁻¹' {u} ∩ R ⁻¹' {r}] = P[M ⁻¹' {m} | U ⁻¹' {u}]) :
    shannonEntropyRVTwo M P - condEntropyRVTwo M R P +
        condEntropyRVTwo U (fun ω ↦ (R ω, M ω)) P ≤ Real.logb 2 (3 / 2) := by
  have hchain1 :=
    condEntropyRVReal_prod_left (P := P) hU.aemeasurable hM.aemeasurable hR.aemeasurable
  have hchain2 :=
    condEntropyRVReal_prod_left (P := P) hM.aemeasurable hU.aemeasurable hR.aemeasurable
  have heq_left : condEntropyRVReal (fun ω ↦ (M ω, U ω)) R P =
      condEntropyRVReal (fun ω ↦ (U ω, M ω)) R P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, M ω)) R P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      (hU.prodMk hM).aemeasurable hR.aemeasurable
  have heq_right : condEntropyRVReal U (fun ω ↦ (M ω, R ω)) P =
      condEntropyRVReal U (fun ω ↦ (R ω, M ω)) P := by
    change condEntropyRVReal U (MeasurableEquiv.prodComm ∘ fun ω ↦ (R ω, M ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
      hU.aemeasurable (hR.prodMk hM).aemeasurable
  have hU_cond : condEntropyRVReal U (fun ω ↦ (R ω, M ω)) P =
      condEntropyRVReal M (fun ω ↦ (U ω, R ω)) P + condEntropyRVReal U R P -
        condEntropyRVReal M R P := by linarith
  let p : ρ → ℝ := fun r ↦ P.real (R ⁻¹' {r})
  let a : ρ → ℝ := fun r ↦ if p r = 0 then 0 else P.real (U ⁻¹' {0} ∩ R ⁻¹' {r}) / p r
  have hp_nn : ∀ r, 0 ≤ p r := fun r ↦ measureReal_nonneg
  have hp_sum : ∑ r : ρ, p r = 1 := by
    simpa [p, probReal_univ] using (measureReal_eq_sum_inter_fiber P hR MeasurableSet.univ).symm
  have ha_mem : ∀ r, a r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ by
    dsimp only [a]; split_ifs with hp0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hp_pos : 0 < p r := lt_of_le_of_ne (hp_nn r) (Ne.symm hp0)
      have hle : P.real (U ⁻¹' {0} ∩ R ⁻¹' {r}) ≤ p r :=
        measureReal_mono Set.inter_subset_right
      exact ⟨div_nonneg measureReal_nonneg hp_pos.le, (div_le_one hp_pos).mpr hle⟩
  have hUR0_eq : ∀ r, P.real (U ⁻¹' {0} ∩ R ⁻¹' {r}) = p r * a r := fun r ↦ by
    dsimp only [a]; split_ifs with hp0
    · have hle : P.real (U ⁻¹' {0} ∩ R ⁻¹' {r}) ≤ 0 :=
        (measureReal_mono (μ := P) Set.inter_subset_right).trans_eq hp0
      rw [hp0, zero_mul]
      exact le_antisymm hle measureReal_nonneg
    · exact (mul_div_cancel₀ _ hp0).symm
  have hM0_fiber : ∀ r, P.real (M ⁻¹' {0} ∩ R ⁻¹' {r}) = p r * (2 * a r / 3) := fun r ↦ by
    have hm_sum := measureReal_inter_finTwo_add P hU
      ((hM (measurableSet_singleton 0)).inter (hR (measurableSet_singleton r)))
    have h0' : U ⁻¹' {0} ∩ (M ⁻¹' {0} ∩ R ⁻¹' {r}) =
        M ⁻¹' {0} ∩ (U ⁻¹' {0} ∩ R ⁻¹' {r}) := Set.inter_left_comm _ _ _
    have h1' : U ⁻¹' {1} ∩ (M ⁻¹' {0} ∩ R ⁻¹' {r}) =
        M ⁻¹' {0} ∩ (U ⁻¹' {1} ∩ R ⁻¹' {r}) := Set.inter_left_comm _ _ _
    have hU0_j := (markov_joint_U0 hM hU hR hU0 hMarkov r).1
    have hU1_j := (markov_joint_U1 hM hU hR hU1 hMarkov r).1
    rw [h0', h1', hU0_j, hU1_j, hUR0_eq r] at hm_sum
    linarith
  have hM0_total : P.real (M ⁻¹' {0}) = ∑ r : ρ, p r * (2 * a r / 3) := by
    rw [measureReal_eq_sum_inter_fiber P hR (hM (measurableSet_singleton 0))]
    exact Finset.sum_congr rfl fun r _ ↦ hM0_fiber r
  have hHM : shannonEntropyRVReal M P = Real.binEntropy (∑ r : ρ, p r * (2 * a r / 3)) := by
    rw [shannonEntropyRVReal_finTwo P hM, hM0_total]
  have hHUR : condEntropyRVReal U R P = ∑ r : ρ, p r * Real.binEntropy (a r) := by
    rw [condEntropyRVReal_finTwo P hU hR]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [p, a]; split_ifs with hp0 <;> simp [hp0]
  have hHMR : condEntropyRVReal M R P = ∑ r : ρ, p r * Real.binEntropy (2 * a r / 3) := by
    rw [condEntropyRVReal_finTwo P hM hR]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hM0_fiber r]
    by_cases hp0 : p r = 0
    · simp [hp0]
    · simp [p, hp0]
  have hHM_UR : condEntropyRVReal M (fun ω ↦ (U ω, R ω)) P =
      ∑ r : ρ, p r * (a r * (Real.log 3 - (2 / 3 : ℝ) * Real.log 2)) := by
    rw [condEntropyRVReal_finTwo P hM (hU.prodMk hR), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.sum_univ_two]
    have hpre0 : (fun ω ↦ (U ω, R ω)) ⁻¹' {(0, r)} = U ⁻¹' {0} ∩ R ⁻¹' {r} := by
      ext ω; simp [Prod.ext_iff]
    have hpre1 : (fun ω ↦ (U ω, R ω)) ⁻¹' {(1, r)} = U ⁻¹' {1} ∩ R ⁻¹' {r} := by
      ext ω; simp [Prod.ext_iff]
    rw [hpre0, hpre1, (markov_joint_U1 hM hU hR hU1 hMarkov r).1, zero_div, Real.binEntropy_zero,
      mul_zero, add_zero, (markov_joint_U0 hM hU hR hU0 hMarkov r).1, hUR0_eq r]
    by_cases hpa : p r * a r = 0
    · simp [← mul_assoc, hpa]
    · rw [show (2 / 3 : ℝ) * (p r * a r) / (p r * a r) = 2 / 3 by
          rw [mul_div_cancel_right₀ _ hpa],
        show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, Real.binEntropy_one_sub,
        binEntropy_one_third]
      ring
  have hsum_nonpos : ∑ r : ρ, p r * (Real.binEntropy (a r) + a r * Real.log 3 -
      2 * Real.binEntropy (2 * a r / 3)) ≤ 0 := by
    refine Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hp_nn r) ?_
    exact binEntropy_add_mul_log_three_sub_two_mul_le_zero (ha_mem r)
  have hx0_mem : (∑ r : ρ, p r * (2 * a r / 3)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun r _ ↦ mul_nonneg (hp_nn r) (by linarith [(ha_mem r).1]), ?_⟩
    calc ∑ r : ρ, p r * (2 * a r / 3)
        ≤ ∑ r : ρ, p r * 1 := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (by linarith [(ha_mem r).2]) (hp_nn r)
      _ = 1 := by simp [hp_sum]
  have htop_bound := binEntropy_sub_log_two_mul_le_log_three_halves hx0_mem
  have hsum_eq : (∑ r : ρ, p r * Real.binEntropy (a r)) +
      (∑ r : ρ, p r * (a r * (Real.log 3 - (2 / 3 : ℝ) * Real.log 2))) -
      2 * (∑ r : ρ, p r * Real.binEntropy (2 * a r / 3)) +
      (∑ r : ρ, p r * (2 * a r / 3)) * Real.log 2 =
      ∑ r : ρ, p r * (Real.binEntropy (a r) + a r * Real.log 3 -
        2 * Real.binEntropy (2 * a r / 3)) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hnat_bound : shannonEntropyRVReal M P - condEntropyRVReal M R P +
      condEntropyRVReal U (fun ω ↦ (R ω, M ω)) P ≤ Real.log (3 / 2) := by
    linarith [hU_cond, hHM, hHUR, hHMR, hHM_UR, hsum_eq, hsum_nonpos, htop_bound]
  rw [shannonEntropyRVTwo_def, condEntropyRVTwo_def, condEntropyRVTwo_def, Real.logb,
    ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right hnat_bound (Real.log_pos one_lt_two).le

/-- Unguarded form of the binary Markov-chain entropy inequality when the conditional transition
probabilities at `U = 1` and `U = 0` hold directly. -/
theorem entropy_ineq_markov_binary_of_pos {Ω ρ : Type*} [Fintype ρ] [MeasurableSpace ρ]
    [MeasurableSingletonClass ρ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M U : Ω → Fin 2} {R : Ω → ρ} (hM : Measurable M) (hU : Measurable U) (hR : Measurable R)
    (hU1 : P[M ⁻¹' {1} | U ⁻¹' {1}] = 1)
    (hU0 : P[M ⁻¹' {1} | U ⁻¹' {0}] = (3 : ℝ≥0∞)⁻¹)
    (hMarkov : ∀ (m u : Fin 2) (r : ρ), P (U ⁻¹' {u} ∩ R ⁻¹' {r}) ≠ 0 →
      P[M ⁻¹' {m} | U ⁻¹' {u} ∩ R ⁻¹' {r}] = P[M ⁻¹' {m} | U ⁻¹' {u}]) :
    shannonEntropyRVTwo M P - condEntropyRVTwo M R P +
        condEntropyRVTwo U (fun ω ↦ (R ω, M ω)) P ≤ Real.logb 2 (3 / 2) :=
  entropy_ineq_markov_binary hM hU hR (fun _ ↦ hU1) (fun _ ↦ hU0) hMarkov

end MarkovBinaryInequality

end InformationTheory

end
