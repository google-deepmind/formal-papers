module

public import PaperLib.Probability.Control.CostLinearProgramming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Discounted Markov Decision Processes

Universe-polymorphic canonical formalization of finite-state, finite-action discounted Markov
decision processes (MDPs) with probability-mass-function transition kernels and arbitrary
real-valued rewards, substochastic extensions of the discounted occupancy resolvent
`ProbabilityTheory.neumannSeriesMatrix`, Bellman consistency and reward-maximization optimality
operators factored onto `PaperLib.Probability.Decision.MarkovDecisionProcess.Basic` and
`PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue`, exact reward/cost duality
bridges to `PaperLib.Probability.Control.BellmanDuality`, reward sensitivity and monotonicity,
strict-gap policy uniqueness, and value/policy iteration bounds.

## Main declarations

- `ProbabilityTheory.MarkovDecisionProcess`, `ProbabilityTheory.MarkovDecisionProcess.Policy`:
  bundled finite discounted MDP with `PMF` kernel, real-valued reward, and stationary policies.
- `ProbabilityTheory.MarkovDecisionProcess.IsSubstochastic`,
  `ProbabilityTheory.IsStochasticMatrix.isSubstochastic`: row-substochasticity and properties of
  `ProbabilityTheory.neumannSeriesMatrix` (`neumannSeriesMatrix_nonneg`,
  `rowSum_neumannSeriesMatrix_le`, `rowSum_neumannSeriesMatrix_eq`,
  `one_sub_smul_mul_neumannSeriesMatrix_of_isSubstochastic`,
  `neumannSeriesMatrix_mul_one_sub_smul_of_isSubstochastic`,
  `neumannSeriesMatrix_eq_inv_of_isSubstochastic`, `neumannSeriesMatrix_mulVec_nonneg`,
  `neumannSeriesMatrix_mulVec_mono`, `abs_neumannSeriesMatrix_mulVec_le`,
  `neumannSeriesMatrix_le_of_le`, `neumannSeriesMatrix_sq_le`,
  `neumannSeriesMatrix_sub_neumannSeriesMatrix`).
- `ProbabilityTheory.MarkovDecisionProcess.policyProj`,
  `ProbabilityTheory.MarkovDecisionProcess.stateMatrix`,
  `ProbabilityTheory.MarkovDecisionProcess.stateActionMatrix`,
  `ProbabilityTheory.MarkovDecisionProcess.valueFn`,
  `ProbabilityTheory.MarkovDecisionProcess.qFn`: induced chains and Bellman consistency.
- `ProbabilityTheory.MarkovDecisionProcess.bellmanOptOp`,
  `ProbabilityTheory.MarkovDecisionProcess.optValueFn`,
  `ProbabilityTheory.MarkovDecisionProcess.optQFn`,
  `ProbabilityTheory.MarkovDecisionProcess.optPolicy`: contraction optimal values, greedy
  policies, sensitivity, strict-gap uniqueness, and Q-value / policy iteration convergence.
- `ProbabilityTheory.MarkovDecisionProcess.pmfTransitionKernel`,
  `ProbabilityTheory.MarkovDecisionProcess.isMDPTransitionKernel_pmfTransitionKernel`,
  `ProbabilityTheory.MarkovDecisionProcess.valueFn_eq_neg_mdpPolicyValue`,
  `ProbabilityTheory.MarkovDecisionProcess.optValueFn_eq_neg_mdpOptimalValue`,
  `ProbabilityTheory.MarkovDecisionProcess.optQFn_eq_neg_mdpOptimalQValue`: exact bridges to
  `PaperLib.Probability.Control.BellmanDuality` under negated cost `fun s a ↦ -r (s, a)`.

## References

* Gen Li, Yuting Wei, Yuejie Chi, Yuxin Chen, *Breaking the Sample Size Barrier in Model-Based
  Reinforcement Learning with a Generative Model*, arXiv:2005.12900 (2020) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

namespace ProbabilityTheory

open Finset Matrix

universe u v

/-- A finite discounted Markov decision process on state space `S` and action space `A`
with transition probability kernel `kernel`, real-valued reward `reward`, and discount factor
`discount ∈ [0, 1)`. -/
@[ext]
structure MarkovDecisionProcess (S : Type u) (A : Type v) [Fintype S] [Fintype A] where
  /-- Transition probability distribution `P(· | s, a)` on next states. -/
  kernel : S × A → PMF S
  /-- Immediate real-valued reward `r(s, a) ∈ ℝ`. -/
  reward : S × A → ℝ
  /-- Discount factor `γ ∈ [0, 1)`. -/
  discount : ℝ
  /-- Nonnegativity of the discount factor. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict sub-unit discount factor ensuring contraction. -/
  discount_lt_one : discount < 1

namespace MarkovDecisionProcess

/-- A deterministic stationary policy mapping each state to an action. -/
abbrev Policy (S : Type u) (A : Type v) := S → A

section SubstochasticDefs

variable {ι : Type*} [Fintype ι]

/-- Entrywise row-substochasticity of a square real matrix: `0 ≤ T i j` and `∑ j, T i j ≤ 1`. -/
@[expose] def IsSubstochastic (T : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j ≤ 1

/-- Definitional formula for `IsSubstochastic`. -/
lemma isSubstochastic_def (T : Matrix ι ι ℝ) :
    IsSubstochastic T = ((∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j ≤ 1) :=
  rfl

lemma isSubstochastic_iff (T : Matrix ι ι ℝ) :
    IsSubstochastic T ↔ (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j ≤ 1 :=
  Iff.rfl

end SubstochasticDefs

end MarkovDecisionProcess

/-- Every row-stochastic square real matrix is row-substochastic. -/
lemma IsStochasticMatrix.isSubstochastic {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ}
    (hT : IsStochasticMatrix T) : MarkovDecisionProcess.IsSubstochastic T :=
  ⟨hT.nonneg, fun i ↦ (hT.row_sum i).le⟩

namespace MarkovDecisionProcess

section Resolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pow_nonneg_of_nonneg {T : Matrix ι ι ℝ} (hT : ∀ i j, 0 ≤ T i j) :
    ∀ n : ℕ, ∀ i j, 0 ≤ (T ^ n) i j
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg_of_nonneg hT n i k) (hT k j)

private lemma rowSum_pow_le_one {T : Matrix ι ι ℝ} (hT : IsSubstochastic T) :
    ∀ n : ℕ, ∀ i, ∑ j, (T ^ n) i j ≤ 1
  | 0, i => by simp [Matrix.one_apply]
  | n + 1, i => by
    calc
      ∑ j, (T ^ (n + 1)) i j
        = ∑ j, ∑ k, (T ^ n) i k * T k j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ, Matrix.mul_apply]
      _ = ∑ k, (T ^ n) i k * ∑ j, T k j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k, (T ^ n) i k * 1 := by
            refine Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hT.2 k) (pow_nonneg_of_nonneg hT.1 n i k)
      _ ≤ 1 := by
            simpa using rowSum_pow_le_one hT n i

private lemma rowSum_pow_eq_one {T : Matrix ι ι ℝ} (hT : IsStochasticMatrix T) :
    ∀ n : ℕ, ∀ i, ∑ j, (T ^ n) i j = 1
  | 0, i => by simp [Matrix.one_apply]
  | n + 1, i => by
    calc
      ∑ j, (T ^ (n + 1)) i j
        = ∑ j, ∑ k, (T ^ n) i k * T k j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ, Matrix.mul_apply]
      _ = ∑ k, (T ^ n) i k * ∑ j, T k j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k, (T ^ n) i k * 1 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hT.row_sum k]
      _ = 1 := by simpa using rowSum_pow_eq_one hT n i

private lemma summable_neumann_entry {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (i j : ι) :
    Summable (fun n : ℕ ↦ γ ^ n * (T ^ n) i j) := by
  refine (summable_geometric_of_lt_one hγ0 hγ1).of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg hγ0 n) (pow_nonneg_of_nonneg hT.1 n i j)) fun n ↦ ?_
  calc
    γ ^ n * (T ^ n) i j
      ≤ γ ^ n * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 n)
          calc
            (T ^ n) i j
              ≤ ∑ k, (T ^ n) i k :=
                  Finset.single_le_sum (fun k _ ↦ pow_nonneg_of_nonneg hT.1 n i k) (mem_univ j)
            _ ≤ 1 := rowSum_pow_le_one hT n i
    _ = γ ^ n := mul_one _

/-- Entrywise nonnegativity of `neumannSeriesMatrix T γ` for row-substochastic `T` and `0 ≤ γ`. -/
lemma neumannSeriesMatrix_nonneg {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (i j : ι) :
    0 ≤ neumannSeriesMatrix T γ i j := by
  rw [neumannSeriesMatrix_apply]
  exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hγ0 n) (pow_nonneg_of_nonneg hT.1 n i j)

/-- Row-sum upper bound `∑ j, neumannSeriesMatrix T γ i j ≤ (1 - γ)⁻¹` for substochastic `T`. -/
lemma rowSum_neumannSeriesMatrix_le {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (i : ι) :
    ∑ j, neumannSeriesMatrix T γ i j ≤ (1 - γ)⁻¹ := by
  have hsum : ∑ j, (∑' n : ℕ, γ ^ n * (T ^ n) i j) = ∑' n : ℕ, ∑ j, γ ^ n * (T ^ n) i j :=
    (Summable.tsum_finsetSum fun j _ ↦ summable_neumann_entry hT hγ0 hγ1 i j).symm
  simp_rw [neumannSeriesMatrix_apply]
  rw [hsum, ← tsum_geometric_of_lt_one hγ0 hγ1]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ (summable_geometric_of_lt_one hγ0 hγ1)
  · rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left (rowSum_pow_le_one hT n i) (pow_nonneg hγ0 n)
  · exact summable_sum fun j _ ↦ summable_neumann_entry hT hγ0 hγ1 i j

/-- Exact row-sum identity `∑ j, neumannSeriesMatrix T γ i j = (1 - γ)⁻¹` for stochastic `T`. -/
lemma rowSum_neumannSeriesMatrix_eq {T : Matrix ι ι ℝ} (hT : IsStochasticMatrix T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (i : ι) :
    ∑ j, neumannSeriesMatrix T γ i j = (1 - γ)⁻¹ := by
  have hst := hT.isSubstochastic
  have hsum : ∑ j, (∑' n : ℕ, γ ^ n * (T ^ n) i j) = ∑' n : ℕ, ∑ j, γ ^ n * (T ^ n) i j :=
    (Summable.tsum_finsetSum fun j _ ↦ summable_neumann_entry hst hγ0 hγ1 i j).symm
  simp_rw [neumannSeriesMatrix_apply]
  rw [hsum, ← tsum_geometric_of_lt_one hγ0 hγ1]
  refine tsum_congr fun n ↦ ?_
  rw [← Finset.mul_sum, rowSum_pow_eq_one hT n i, mul_one]

/-- Left resolvent identity `(1 - γ • T) * neumannSeriesMatrix T γ = 1` for substochastic `T`. -/
lemma one_sub_smul_mul_neumannSeriesMatrix_of_isSubstochastic {T : Matrix ι ι ℝ}
    (hT : IsSubstochastic T) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 - γ • T) * neumannSeriesMatrix T γ = 1 := by
  ext i j
  rw [sub_mul, one_mul, Matrix.sub_apply, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  have hseries := (summable_neumann_entry hT hγ0 hγ1 i j).tsum_eq_zero_add
  simp only [pow_zero, one_mul, Matrix.one_apply, pow_succ', mul_assoc] at hseries
  have hshift :
      (∑' x : ℕ, γ * (γ ^ x * (T * T ^ x) i j)) =
        γ * ∑ k, T i k * neumannSeriesMatrix T γ k j := by
    rw [tsum_mul_left]
    congr 1
    have hmul_sum : ∀ x : ℕ, γ ^ x * (T * T ^ x) i j =
        ∑ k : ι, T i k * (γ ^ x * (T ^ x) k j) := by
      intro x
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hmul_sum]
    rw [Summable.tsum_finsetSum fun k _ ↦
      (summable_neumann_entry hT hγ0 hγ1 k j).mul_left (T i k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tsum_mul_left, ← neumannSeriesMatrix_apply]
  rw [hshift, ← neumannSeriesMatrix_apply] at hseries
  simp only [Matrix.one_apply] at hseries ⊢
  linarith

/-- Right resolvent identity `neumannSeriesMatrix T γ * (1 - γ • T) = 1` for substochastic `T`. -/
lemma neumannSeriesMatrix_mul_one_sub_smul_of_isSubstochastic {T : Matrix ι ι ℝ}
    (hT : IsSubstochastic T) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    neumannSeriesMatrix T γ * (1 - γ • T) = 1 :=
  mul_eq_one_comm.mp (one_sub_smul_mul_neumannSeriesMatrix_of_isSubstochastic hT hγ0 hγ1)

/-- Matrix-inverse identification `neumannSeriesMatrix T γ = (1 - γ • T)⁻¹` for substochastic
`T`. -/
lemma neumannSeriesMatrix_eq_inv_of_isSubstochastic {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    neumannSeriesMatrix T γ = (1 - γ • T)⁻¹ :=
  (Matrix.inv_eq_right_inv
    (one_sub_smul_mul_neumannSeriesMatrix_of_isSubstochastic hT hγ0 hγ1)).symm

/-- Nonnegativity preservation `0 ≤ (neumannSeriesMatrix T γ *ᵥ v) i` for `v ≥ 0`. -/
lemma neumannSeriesMatrix_mulVec_nonneg {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (i : ι) :
    0 ≤ (neumannSeriesMatrix T γ *ᵥ v) i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (neumannSeriesMatrix_nonneg hT hγ0 i j) (hv j)

/-- Pointwise monotonicity of `v ↦ neumannSeriesMatrix T γ *ᵥ v` for substochastic `T`. -/
lemma neumannSeriesMatrix_mulVec_mono {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {v₁ v₂ : ι → ℝ} (hle : ∀ i, v₁ i ≤ v₂ i) (i : ι) :
    (neumannSeriesMatrix T γ *ᵥ v₁) i ≤ (neumannSeriesMatrix T γ *ᵥ v₂) i :=
  Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hle j) (neumannSeriesMatrix_nonneg hT hγ0 i j)

/-- Supremum-norm bound `|(neumannSeriesMatrix T γ *ᵥ v) i| ≤ c / (1 - γ)` when `|v| ≤ c`. -/
lemma abs_neumannSeriesMatrix_mulVec_le {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ c) (i : ι) :
    |(neumannSeriesMatrix T γ *ᵥ v) i| ≤ c / (1 - γ) := by
  calc
    |(neumannSeriesMatrix T γ *ᵥ v) i|
      = |∑ j, neumannSeriesMatrix T γ i j * v j| := rfl
    _ ≤ ∑ j, |neumannSeriesMatrix T γ i j * v j| := abs_sum_le_sum_abs _ _
    _ = ∑ j, neumannSeriesMatrix T γ i j * |v j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (neumannSeriesMatrix_nonneg hT hγ0 i j)]
    _ ≤ ∑ j, neumannSeriesMatrix T γ i j * c :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hv j) (neumannSeriesMatrix_nonneg hT hγ0 i j)
    _ = (∑ j, neumannSeriesMatrix T γ i j) * c := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - γ)⁻¹ * c :=
          mul_le_mul_of_nonneg_right (rowSum_neumannSeriesMatrix_le hT hγ0 hγ1 i) hc
    _ = c / (1 - γ) := by rw [inv_mul_eq_div]

/-- Entrywise monotonicity of `neumannSeriesMatrix T γ` in the discount factor `γ ∈ [0, 1)`. -/
lemma neumannSeriesMatrix_le_of_le {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ₁ γ₂ : ℝ} (hγ₁0 : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂1 : γ₂ < 1) (i j : ι) :
    neumannSeriesMatrix T γ₁ i j ≤ neumannSeriesMatrix T γ₂ i j := by
  have hγ₁1 : γ₁ < 1 := lt_of_le_of_lt hγ₁₂ hγ₂1
  have hγ₂0 : 0 ≤ γ₂ := le_trans hγ₁0 hγ₁₂
  rw [neumannSeriesMatrix_apply, neumannSeriesMatrix_apply]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_neumann_entry hT hγ₁0 hγ₁1 i j)
    (summable_neumann_entry hT hγ₂0 hγ₂1 i j)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg_of_nonneg hT.1 n i j)
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hγ₁₂ hγ₁0 (pow_nonneg hγ₂0 k)

/-- Entrywise comparison `neumannSeriesMatrix T (γ ^ 2) i j ≤ neumannSeriesMatrix T γ i j`. -/
lemma neumannSeriesMatrix_sq_le {T : Matrix ι ι ℝ} (hT : IsSubstochastic T)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (i j : ι) :
    neumannSeriesMatrix T (γ ^ 2) i j ≤ neumannSeriesMatrix T γ i j :=
  neumannSeriesMatrix_le_of_le hT (sq_nonneg γ) (by nlinarith) hγ1 i j

/-- Resolvent perturbation identity
`neumannSeriesMatrix T₁ γ - neumannSeriesMatrix T₂ γ =
γ • (neumannSeriesMatrix T₁ γ * (T₁ - T₂) * neumannSeriesMatrix T₂ γ)`. -/
lemma neumannSeriesMatrix_sub_neumannSeriesMatrix {T₁ T₂ : Matrix ι ι ℝ}
    (hT₁ : IsSubstochastic T₁) (hT₂ : IsSubstochastic T₂)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    neumannSeriesMatrix T₁ γ - neumannSeriesMatrix T₂ γ =
      γ • (neumannSeriesMatrix T₁ γ * (T₁ - T₂) * neumannSeriesMatrix T₂ γ) := by
  have h1 := neumannSeriesMatrix_mul_one_sub_smul_of_isSubstochastic hT₁ hγ0 hγ1
  have h2 := one_sub_smul_mul_neumannSeriesMatrix_of_isSubstochastic hT₂ hγ0 hγ1
  calc
    neumannSeriesMatrix T₁ γ - neumannSeriesMatrix T₂ γ
      = neumannSeriesMatrix T₁ γ * 1 - 1 * neumannSeriesMatrix T₂ γ := by rw [mul_one, one_mul]
    _ = neumannSeriesMatrix T₁ γ * ((1 - γ • T₂) * neumannSeriesMatrix T₂ γ) -
          (neumannSeriesMatrix T₁ γ * (1 - γ • T₁)) * neumannSeriesMatrix T₂ γ := by rw [h2, h1]
    _ = neumannSeriesMatrix T₁ γ * ((1 - γ • T₂) - (1 - γ • T₁)) * neumannSeriesMatrix T₂ γ := by
          noncomm_ring
    _ = γ • (neumannSeriesMatrix T₁ γ * (T₁ - T₂) * neumannSeriesMatrix T₂ γ) := by
          have hid : (1 : Matrix ι ι ℝ) - γ • T₂ - (1 - γ • T₁) = γ • (T₁ - T₂) := by
            rw [smul_sub]
            abel
          rw [hid, mul_smul_comm, smul_mul_assoc]

end Resolvent

section MDPDefinitions

variable {S : Type u} {A : Type v}

/-- Sum of real probabilities of a finite `PMF` equals `1`. -/
lemma sum_pmf_toReal [Fintype S] (p : PMF S) : ∑ s : S, (p s).toReal = 1 :=
  PMF.sum_toReal_eq_one p

/-- Row-stochastic transition matrix `P : Matrix (S × A) S ℝ` associated with a transition kernel
`kernel : S × A → PMF S`. -/
@[expose] def kernelMatrix (kernel : S × A → PMF S) : Matrix (S × A) S ℝ :=
  Matrix.of fun (s, a) s' ↦ (kernel (s, a) s').toReal

@[simp]
lemma kernelMatrix_apply (kernel : S × A → PMF S) (p : S × A) (s' : S) :
    kernelMatrix kernel p s' = (kernel p s').toReal :=
  rfl

lemma kernelMatrix_nonneg (kernel : S × A → PMF S) (p : S × A) (s' : S) :
    0 ≤ kernelMatrix kernel p s' :=
  ENNReal.toReal_nonneg

lemma kernelMatrix_rowSum [Fintype S] (kernel : S × A → PMF S) (p : S × A) :
    ∑ s' : S, kernelMatrix kernel p s' = 1 :=
  sum_pmf_toReal (kernel p)

/-- Binary policy projection matrix `Π^π : Matrix S (S × A) ℝ` sending state `s` to `(s, π s)`. -/
@[expose] def policyProj [DecidableEq S] [DecidableEq A] (π : S → A) : Matrix S (S × A) ℝ :=
  Matrix.of fun s (s', a') ↦ if s = s' ∧ a' = π s then 1 else 0

@[simp]
lemma policyProj_apply [DecidableEq S] [DecidableEq A] (π : S → A) (s : S) (p : S × A) :
    policyProj π s p = if s = p.1 ∧ p.2 = π s then 1 else 0 :=
  rfl

/-- State-to-state transition matrix `P_π : Matrix S S ℝ` induced by policy `π`. -/
@[expose] def stateMatrix (kernel : S × A → PMF S) (π : S → A) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (kernel (s, π s) s').toReal

@[simp]
lemma stateMatrix_apply (kernel : S × A → PMF S) (π : S → A) (s s' : S) :
    stateMatrix kernel π s s' = (kernel (s, π s) s').toReal :=
  rfl

/-- The induced state transition matrix `stateMatrix kernel π` is row-stochastic. -/
lemma isStochasticMatrix_stateMatrix [Fintype S] (kernel : S × A → PMF S) (π : S → A) :
    IsStochasticMatrix (stateMatrix kernel π) :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ sum_pmf_toReal (kernel (s, π s))⟩

lemma stateMatrix_eq_policyProj_mul [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (π : S → A) :
    stateMatrix kernel π = policyProj π * kernelMatrix kernel := by
  ext s s'
  rw [stateMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ s₁ : S, (∑ a₁ : A, policyProj π s (s₁, a₁) * kernelMatrix kernel (s₁, a₁) s') =
      if s = s₁ then (kernel (s, π s) s').toReal else 0 := by
    intro s₁
    by_cases hs : s = s₁
    · subst hs
      simp [policyProj_apply, kernelMatrix_apply]
    · simp [policyProj_apply, hs]
  simp_rw [hrow]
  simp

/-- State-action transition matrix `P^π : Matrix (S × A) (S × A) ℝ` induced by policy `π`. -/
@[expose] def stateActionMatrix [DecidableEq A] (kernel : S × A → PMF S) (π : S → A) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun (s, a) (s', a') ↦ if a' = π s' then (kernel (s, a) s').toReal else 0

@[simp]
lemma stateActionMatrix_apply [DecidableEq A] (kernel : S × A → PMF S) (π : S → A)
    (p q : S × A) :
    stateActionMatrix kernel π p q = if q.2 = π q.1 then (kernel p q.1).toReal else 0 :=
  rfl

/-- The induced state-action transition matrix `stateActionMatrix kernel π` is row-stochastic. -/
lemma isStochasticMatrix_stateActionMatrix [Fintype S] [Fintype A] [DecidableEq A]
    (kernel : S × A → PMF S) (π : S → A) :
    IsStochasticMatrix (stateActionMatrix kernel π) := by
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · simp only [stateActionMatrix_apply]
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · simp only [stateActionMatrix_apply, Fintype.sum_prod_type, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact sum_pmf_toReal (kernel p)

lemma stateActionMatrix_eq_mul_policyProj [Fintype S] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (π : S → A) :
    stateActionMatrix kernel π = kernelMatrix kernel * policyProj π := by
  ext ⟨s, a⟩ ⟨s', a'⟩
  rw [stateActionMatrix_apply, Matrix.mul_apply]
  have hcol : ∀ u : S, kernelMatrix kernel (s, a) u * policyProj π u (s', a') =
      if u = s' ∧ a' = π s' then (kernel (s, a) s').toReal else 0 := by
    intro u
    by_cases hu : u = s'
    · subst hu
      by_cases ha : a' = π u
      · simp [policyProj_apply, kernelMatrix_apply, ha]
      · simp [policyProj_apply, ha]
    · simp [policyProj_apply, hu]
  simp_rw [hcol]
  by_cases ha : a' = π s'
  · simp [ha]
  · simp [ha]

/-- State reward vector `r_π : S → ℝ` restricted to actions selected by policy `π`. -/
@[expose] def policyReward (r : S × A → ℝ) (π : S → A) : S → ℝ :=
  fun s ↦ r (s, π s)

@[simp]
lemma policyReward_apply (r : S × A → ℝ) (π : S → A) (s : S) :
    policyReward r π s = r (s, π s) :=
  rfl

lemma policyProj_mulVec [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (π : S → A) (v : S × A → ℝ) :
    policyProj π *ᵥ v = policyReward v π := by
  ext s
  rw [mulVec, dotProduct, Fintype.sum_prod_type, policyReward_apply]
  have hrow : ∀ s₁ : S, (∑ a₁ : A, policyProj π s (s₁, a₁) * v (s₁, a₁)) =
      if s = s₁ then v (s, π s) else 0 := by
    intro s₁
    by_cases hs : s = s₁
    · subst hs
      simp [policyProj_apply]
    · simp [policyProj_apply, hs]
  simp_rw [hrow]
  simp

/-- State value function `V^π = (I - γ P_π)⁻¹ r_π` for transition kernel `kernel`,
reward `r`, discount `γ`, and policy `π`. -/
def valueFn [Fintype S] [DecidableEq S] (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ)
    (π : S → A) : S → ℝ :=
  if h : 0 ≤ γ ∧ γ < 1 then
    policyValue (Function.curry kernel) (Function.curry r) h.1 h.2 π
  else neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ policyReward r π

private lemma valueFn_eq_policyValue [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) :
    valueFn kernel r γ π = policyValue (Function.curry kernel) (Function.curry r) hγ0 hγ1 π := by
  rw [valueFn, dite_eq_left ⟨hγ0, hγ1⟩]

/-- Action-value function `Q^π = (I - γ P^π)⁻¹ r` for transition kernel `kernel`,
reward `r`, discount `γ`, and policy `π`. -/
def qFn [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (π : S → A) : S × A → ℝ :=
  if h : 0 ≤ γ ∧ γ < 1 then
    detPolicyQValue (Function.curry kernel) (Function.curry r) h.1 h.2 π
  else neumannSeriesMatrix (stateActionMatrix kernel π) γ *ᵥ r

private lemma qFn_eq_detPolicyQValue [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) :
    qFn kernel r γ π = detPolicyQValue (Function.curry kernel) (Function.curry r) hγ0 hγ1 π := by
  rw [qFn, dite_eq_left ⟨hγ0, hγ1⟩]

/-- Bellman consistency equation `V^π = r_π + γ P_π V^π` in matrix-vector form. -/
lemma valueFn_eq_policyReward_add [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) :
    valueFn kernel r γ π =
      policyReward r π + γ • (stateMatrix kernel π *ᵥ valueFn kernel r γ π) := by
  rw [valueFn_eq_policyValue kernel r hγ0 hγ1 π]
  ext s
  have hfp := congr_fun (policyBellmanOp_policyValue (Function.curry kernel)
    (Function.curry r) hγ0 hγ1 π) s
  rw [policyBellmanOp_apply, bellmanActionVal_def] at hfp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, policyReward_apply, mulVec, dotProduct,
    stateMatrix_apply, Function.curry_apply] at hfp ⊢
  exact hfp.symm

private lemma valueFn_eq_neumannSeriesMatrix [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) :
    valueFn kernel r γ π = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ policyReward r π := by
  have hst := isStochasticMatrix_stateMatrix kernel π
  have hfp := valueFn_eq_policyReward_add kernel r hγ0 hγ1 π
  have hmul : (1 - γ • stateMatrix kernel π) *ᵥ valueFn kernel r γ π = policyReward r π := by
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    exact sub_eq_of_eq_add hfp
  calc
    valueFn kernel r γ π
      = (neumannSeriesMatrix (stateMatrix kernel π) γ *
          (1 - γ • stateMatrix kernel π)) *ᵥ valueFn kernel r γ π := by
          rw [neumannSeriesMatrix_mul_one_sub_smul hst hγ0 hγ1, one_mulVec]
    _ = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
          ((1 - γ • stateMatrix kernel π) *ᵥ valueFn kernel r γ π) :=
          (mulVec_mulVec _ _ _).symm
    _ = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ policyReward r π := by rw [hmul]

lemma valueFn_apply [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) (s : S) :
    valueFn kernel r γ π s =
      r (s, π s) + γ * ∑ s' : S, (kernel (s, π s) s').toReal * valueFn kernel r γ π s' := by
  have h := congr_fun (valueFn_eq_policyReward_add kernel r hγ0 hγ1 π) s
  simpa [mulVec, dotProduct] using h

lemma qFn_eq_reward_add_qFn [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) :
    qFn kernel r γ π = r + γ • (stateActionMatrix kernel π *ᵥ qFn kernel r γ π) := by
  rw [qFn_eq_detPolicyQValue kernel r hγ0 hγ1 π]
  ext ⟨s, a⟩
  have hfp := congr_fun (policyQBellmanOp_detPolicyQValue (Function.curry kernel)
    (Function.curry r) hγ0 hγ1 π) (s, a)
  rw [policyQBellmanOp_apply, bellmanActionVal_def] at hfp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fintype.sum_prod_type,
    stateActionMatrix_apply, Function.curry_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hfp ⊢
  exact hfp.symm

/-- Bellman action-value consistency equation `Q^π = r + γ P V^π`. -/
lemma qFn_eq_reward_add_valueFn [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) :
    qFn kernel r γ π = r + γ • (kernelMatrix kernel *ᵥ valueFn kernel r γ π) := by
  rw [qFn_eq_detPolicyQValue kernel r hγ0 hγ1 π, valueFn_eq_policyValue kernel r hγ0 hγ1 π]
  ext ⟨s, a⟩
  have hq := detPolicyQValue_eq_bellmanActionVal (Function.curry kernel) (Function.curry r)
    hγ0 hγ1 π (s, a)
  rw [bellmanActionVal_def] at hq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, kernelMatrix_apply,
    Function.curry_apply] at hq ⊢
  exact hq

private lemma qFn_eq_neumannSeriesMatrix [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) :
    qFn kernel r γ π = neumannSeriesMatrix (stateActionMatrix kernel π) γ *ᵥ r := by
  have hst := isStochasticMatrix_stateActionMatrix kernel π
  have hfp := qFn_eq_reward_add_qFn kernel r hγ0 hγ1 π
  have hmul : (1 - γ • stateActionMatrix kernel π) *ᵥ qFn kernel r γ π = r := by
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    exact sub_eq_of_eq_add hfp
  calc
    qFn kernel r γ π
      = (neumannSeriesMatrix (stateActionMatrix kernel π) γ *
          (1 - γ • stateActionMatrix kernel π)) *ᵥ qFn kernel r γ π := by
          rw [neumannSeriesMatrix_mul_one_sub_smul hst hγ0 hγ1, one_mulVec]
    _ = neumannSeriesMatrix (stateActionMatrix kernel π) γ *ᵥ
          ((1 - γ • stateActionMatrix kernel π) *ᵥ qFn kernel r γ π) :=
          (mulVec_mulVec _ _ _).symm
    _ = neumannSeriesMatrix (stateActionMatrix kernel π) γ *ᵥ r := by rw [hmul]

lemma qFn_apply [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) (s : S) (a : A) :
    qFn kernel r γ π (s, a) =
      r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * valueFn kernel r γ π s' := by
  have h := congr_fun (qFn_eq_reward_add_valueFn kernel r hγ0 hγ1 π) (s, a)
  simpa [mulVec, dotProduct] using h

@[simp]
lemma qFn_apply_policy [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) (s : S) :
    qFn kernel r γ π (s, π s) = valueFn kernel r γ π s := by
  rw [qFn_eq_detPolicyQValue kernel r hγ0 hγ1 π, valueFn_eq_policyValue kernel r hγ0 hγ1 π]
  exact detPolicyQValue_apply_self (Function.curry kernel) (Function.curry r) hγ0 hγ1 π s

lemma valueFn_nonneg [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (π : S → A) (s : S) :
    0 ≤ valueFn kernel r γ π s := by
  by_cases hγ1 : γ < 1
  · rw [valueFn_eq_neumannSeriesMatrix kernel r hγ0 hγ1 π]
    exact neumannSeriesMatrix_mulVec_nonneg
      (isStochasticMatrix_stateMatrix kernel π).isSubstochastic
      hγ0 (fun s' ↦ hr (s', π s')) s
  · rw [valueFn, dite_eq_right (fun h ↦ hγ1 h.2)]
    exact neumannSeriesMatrix_mulVec_nonneg
      (isStochasticMatrix_stateMatrix kernel π).isSubstochastic
      hγ0 (fun s' ↦ hr (s', π s')) s

lemma abs_valueFn_le [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {M : ℝ} (hM : 0 ≤ M) (hr : ∀ p, |r p| ≤ M)
    (π : S → A) (s : S) :
    |valueFn kernel r γ π s| ≤ M / (1 - γ) := by
  rw [valueFn_eq_neumannSeriesMatrix kernel r hγ0 hγ1 π]
  exact abs_neumannSeriesMatrix_mulVec_le (isStochasticMatrix_stateMatrix kernel π).isSubstochastic
    hγ0 hγ1 hM (fun s' ↦ hr (s', π s')) s

lemma abs_qFn_le [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {M : ℝ} (hM : 0 ≤ M) (hr : ∀ p, |r p| ≤ M)
    (π : S → A) (p : S × A) :
    |qFn kernel r γ π p| ≤ M / (1 - γ) := by
  rw [qFn_eq_neumannSeriesMatrix kernel r hγ0 hγ1 π]
  exact abs_neumannSeriesMatrix_mulVec_le
    (isStochasticMatrix_stateActionMatrix kernel π).isSubstochastic hγ0 hγ1 hM hr p

lemma abs_valueFn_sub_reward_le [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r₁ r₂ : S × A → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ p, |r₁ p - r₂ p| ≤ M) (π : S → A) (s : S) :
    |valueFn kernel r₁ γ π s - valueFn kernel r₂ γ π s| ≤ M / (1 - γ) := by
  have hsub : valueFn kernel r₁ γ π - valueFn kernel r₂ γ π =
      neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
        (policyReward r₁ π - policyReward r₂ π) := by
    rw [valueFn_eq_neumannSeriesMatrix kernel r₁ hγ0 hγ1 π,
      valueFn_eq_neumannSeriesMatrix kernel r₂ hγ0 hγ1 π, mulVec_sub]
  rw [← Pi.sub_apply, hsub]
  exact abs_neumannSeriesMatrix_mulVec_le
    (isStochasticMatrix_stateMatrix kernel π).isSubstochastic hγ0 hγ1 hM
    (fun s' ↦ hr (s', π s')) s

end MDPDefinitions

section Optimality

variable {S : Type u} {A : Type v}

private lemma ciSup_eq_univ_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (⨆ i : ι, f i) = Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' f (mem_univ i)) ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [hi]
  exact le_ciSup (Finite.bddAbove_range f) i

/-- Bellman optimality operator on state value vectors `V : S → ℝ`. -/
@[expose] def bellmanOptOp [Fintype S] (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ)
    (V : S → ℝ) : S → ℝ :=
  fun s ↦ ⨆ a : A, r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * V s'

private lemma bellmanOptOp_eq_optBellmanOp [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (V : S → ℝ) :
    bellmanOptOp kernel r γ V =
      optBellmanOp (Function.curry kernel) (Function.curry r) γ V := by
  ext s
  rw [bellmanOptOp, optBellmanOp_apply, ciSup_eq_univ_sup']
  simp only [bellmanActionVal_def, Function.curry_apply]

lemma dist_bellmanOptOp_le [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (V₁ V₂ : S → ℝ) :
    dist (bellmanOptOp kernel r γ V₁) (bellmanOptOp kernel r γ V₂) ≤ γ * dist V₁ V₂ := by
  classical
  let _ := Fintype.ofFinite A
  simpa only [bellmanOptOp_eq_optBellmanOp, dist_eq_norm] using
    norm_optBellmanOp_sub_le (Function.curry kernel) (Function.curry r) hγ0 V₁ V₂

/-- For `0 ≤ γ < 1`, `bellmanOptOp` is a `γ`-contraction on `(S → ℝ)` in the supremum metric. -/
lemma contractingWith_bellmanOptOp [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (bellmanOptOp kernel r γ) :=
  ⟨hγ1, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ dist_bellmanOptOp_le kernel r hγ0 V₁ V₂⟩

/-- Optimal value function `V⋆` defined as the unique fixed point of `bellmanOptOp`. -/
def optValueFn [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) : S → ℝ :=
  if h : 0 ≤ γ ∧ γ < 1 then
    let _ := Fintype.ofFinite A
    optValue (Function.curry kernel) (Function.curry r) h.1 h.2
  else 0

private lemma optValueFn_eq_optValue [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optValueFn kernel r γ =
      optValue (Function.curry kernel) (Function.curry r) hγ0 hγ1 := by
  rw [optValueFn, dite_eq_left ⟨hγ0, hγ1⟩]
  exact congrArg (fun inst : Fintype A ↦
    @optValue S A _ inst _ (Function.curry kernel) (Function.curry r) γ hγ0 hγ1)
    (Subsingleton.elim _ _)

/-- Optimal action-value function `Q⋆(s, a) = r(s, a) + γ ∑_{s'} P(s'|s,a) V⋆(s')`. -/
def optQFn [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) : S × A → ℝ :=
  if h : 0 ≤ γ ∧ γ < 1 then
    let _ := Fintype.ofFinite A
    optQValue (Function.curry kernel) (Function.curry r) h.1 h.2
  else fun p ↦ r p

private lemma optQFn_eq_optQValue [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optQFn kernel r γ =
      optQValue (Function.curry kernel) (Function.curry r) hγ0 hγ1 := by
  rw [optQFn, dite_eq_left ⟨hγ0, hγ1⟩]
  exact congrArg (fun inst : Fintype A ↦
    @optQValue S A _ inst _ (Function.curry kernel) (Function.curry r) γ hγ0 hγ1)
    (Subsingleton.elim _ _)

@[simp]
lemma optQFn_apply [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (s : S) (a : A) :
    optQFn kernel r γ (s, a) =
      r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * optValueFn kernel r γ s' := by
  classical
  let _ := Fintype.ofFinite A
  by_cases h : 0 ≤ γ ∧ γ < 1
  · rw [optQFn_eq_optQValue kernel r h.1 h.2, optValueFn_eq_optValue kernel r h.1 h.2]
    simpa [bellmanActionVal_def] using
      optQValue_eq_bellmanActionVal (Function.curry kernel) (Function.curry r) h.1 h.2 (s, a)
  · rw [optQFn, dite_eq_right h, optValueFn, dite_eq_right h]
    simp

/-- Fixed-point equation `bellmanOptOp kernel r γ V⋆ = V⋆`. -/
lemma optValueFn_fixedPoint [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    bellmanOptOp kernel r γ (optValueFn kernel r γ) = optValueFn kernel r γ := by
  classical
  let _ := Fintype.ofFinite A
  rw [optValueFn_eq_optValue kernel r hγ0 hγ1, bellmanOptOp_eq_optBellmanOp]
  exact optBellmanOp_optValue (Function.curry kernel) (Function.curry r) hγ0 hγ1

lemma optValueFn_eq_iSup_optQFn [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    optValueFn kernel r γ s = ⨆ a : A, optQFn kernel r γ (s, a) := by
  classical
  let _ := Fintype.ofFinite A
  rw [optValueFn_eq_optValue kernel r hγ0 hγ1, ciSup_eq_univ_sup']
  simp_rw [optQFn_eq_optQValue kernel r hγ0 hγ1]
  exact (sup'_optQValue_eq_optValue (Function.curry kernel) (Function.curry r) hγ0 hγ1 s).symm

lemma optQFn_le_optValueFn [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (a : A) :
    optQFn kernel r γ (s, a) ≤ optValueFn kernel r γ s := by
  rw [optValueFn_eq_iSup_optQFn kernel r hγ0 hγ1 s]
  exact le_ciSup (Finite.bddAbove_range fun b : A ↦ optQFn kernel r γ (s, b)) a

lemma eq_optValueFn_of_fixedPoint [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {V : S → ℝ} (hV : bellmanOptOp kernel r γ V = V) :
    V = optValueFn kernel r γ := by
  classical
  let _ := Fintype.ofFinite A
  rw [optValueFn_eq_optValue kernel r hγ0 hγ1]
  rw [bellmanOptOp_eq_optBellmanOp] at hV
  exact optValue_unique (Function.curry kernel) (Function.curry r) hγ0 hγ1 hV

/-- Greedy selector choosing an action maximizing `f s : A → ℝ` at each state `s`. -/
@[expose] def greedyPolicy [Fintype A] [Nonempty A] (f : S → A → ℝ) : S → A :=
  fun s ↦ Classical.choose (Finset.exists_max_image Finset.univ (f s) Finset.univ_nonempty)

lemma greedyPolicy_spec [Fintype A] [Nonempty A] (f : S → A → ℝ) (s : S) (a : A) :
    f s a ≤ f s (greedyPolicy f s) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (f s) Finset.univ_nonempty)).2 a (mem_univ a)

@[simp]
lemma iSup_eq_greedyPolicy [Fintype A] [Nonempty A] (f : S → A → ℝ) (s : S) :
    (⨆ a : A, f s a) = f s (greedyPolicy f s) := by
  apply le_antisymm
  · exact ciSup_le fun a ↦ greedyPolicy_spec f s a
  · exact le_ciSup (Finite.bddAbove_range fun a : A ↦ f s a) (greedyPolicy f s)

/-- Deterministic optimal policy `π⋆` attaining the Bellman optimality maximum at every state. -/
@[expose] def optPolicy [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) : S → A :=
  greedyPolicy fun s a ↦ optQFn kernel r γ (s, a)

lemma optValueFn_eq_optQFn_optPolicy [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    optValueFn kernel r γ s = optQFn kernel r γ (s, optPolicy kernel r γ s) := by
  rw [optValueFn_eq_iSup_optQFn kernel r hγ0 hγ1 s, optPolicy]
  exact iSup_eq_greedyPolicy (fun s a ↦ optQFn kernel r γ (s, a)) s

/-- The greedy optimal policy `optPolicy` achieves `V^{π⋆} = V⋆`. -/
lemma valueFn_optPolicy_eq_optValueFn [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    valueFn kernel r γ (optPolicy kernel r γ) = optValueFn kernel r γ := by
  classical
  rw [valueFn_eq_policyValue kernel r hγ0 hγ1, optValueFn_eq_optValue kernel r hγ0 hγ1]
  refine policyValue_eq_optValue_of_isGreedyPolicy (Function.curry kernel) (Function.curry r)
    hγ0 hγ1 (isGreedyPolicy_iff_forall.mpr fun s a ↦ ?_)
  have hspec : optQFn kernel r γ (s, a) ≤ optQFn kernel r γ (s, optPolicy kernel r γ s) :=
    greedyPolicy_spec (fun s' a' ↦ optQFn kernel r γ (s', a')) s a
  simpa only [optQFn_apply, optValueFn_eq_optValue kernel r hγ0 hγ1, bellmanActionVal_def,
    Function.curry_apply] using hspec

/-- The greedy optimal policy `optPolicy` achieves `Q^{π⋆} = Q⋆`. -/
lemma qFn_optPolicy_eq_optQFn [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    qFn kernel r γ (optPolicy kernel r γ) = optQFn kernel r γ := by
  ext ⟨s, a⟩
  rw [qFn_apply kernel r hγ0 hγ1 (optPolicy kernel r γ) s a,
    valueFn_optPolicy_eq_optValueFn kernel r hγ0 hγ1, optQFn_apply]

/-- Pointwise optimality bound `V^π(s) ≤ V⋆(s)` for every stationary policy `π`. -/
lemma valueFn_le_optValueFn [Fintype S] [Finite A] [Nonempty A] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) (s : S) :
    valueFn kernel r γ π s ≤ optValueFn kernel r γ s := by
  classical
  let _ := Fintype.ofFinite A
  rw [valueFn_eq_policyValue kernel r hγ0 hγ1 π, optValueFn_eq_optValue kernel r hγ0 hγ1]
  exact policyValue_le_optValue (Function.curry kernel) (Function.curry r) hγ0 hγ1 π s

/-- Pointwise optimality bound `Q^π(p) ≤ Q⋆(p)` for every stationary policy `π`. -/
lemma qFn_le_optQFn [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) (p : S × A) :
    qFn kernel r γ π p ≤ optQFn kernel r γ p := by
  classical
  rw [qFn_eq_detPolicyQValue kernel r hγ0 hγ1 π, optQFn_eq_optQValue kernel r hγ0 hγ1]
  exact detPolicyQValue_le_optQValue (Function.curry kernel) (Function.curry r) hγ0 hγ1 π p

/-- Reward sensitivity bound `|V⋆(r₁)(s) - V⋆(r₂)(s)| ≤ M / (1 - γ)` when `|r₁ - r₂| ≤ M`. -/
lemma abs_optValueFn_sub_le [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r₁ r₂ : S × A → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ p, |r₁ p - r₂ p| ≤ M) (s : S) :
    |optValueFn kernel r₁ γ s - optValueFn kernel r₂ γ s| ≤ M / (1 - γ) := by
  classical
  cases nonempty_fintype A
  rw [abs_le]
  constructor
  · have h1 : valueFn kernel r₂ γ (optPolicy kernel r₂ γ) s = optValueFn kernel r₂ γ s :=
      congr_fun (valueFn_optPolicy_eq_optValueFn kernel r₂ hγ0 hγ1) s
    have h2 := valueFn_le_optValueFn kernel r₁ hγ0 hγ1 (optPolicy kernel r₂ γ) s
    have h3 := (abs_le.mp (abs_valueFn_sub_reward_le kernel r₁ r₂ hγ0 hγ1 hM hr
      (optPolicy kernel r₂ γ) s)).1
    linarith
  · have h1 : valueFn kernel r₁ γ (optPolicy kernel r₁ γ) s = optValueFn kernel r₁ γ s :=
      congr_fun (valueFn_optPolicy_eq_optValueFn kernel r₁ hγ0 hγ1) s
    have h2 := valueFn_le_optValueFn kernel r₂ hγ0 hγ1 (optPolicy kernel r₁ γ) s
    have h3 := (abs_le.mp (abs_valueFn_sub_reward_le kernel r₁ r₂ hγ0 hγ1 hM hr
      (optPolicy kernel r₁ γ) s)).2
    linarith

/-- Reward sensitivity bound `|Q⋆(r₁)(p) - Q⋆(r₂)(p)| ≤ M / (1 - γ)` when `|r₁ - r₂| ≤ M`. -/
lemma abs_optQFn_sub_le [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r₁ r₂ : S × A → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ p, |r₁ p - r₂ p| ≤ M) (p : S × A) :
    |optQFn kernel r₁ γ p - optQFn kernel r₂ γ p| ≤ M / (1 - γ) := by
  rcases p with ⟨s, a⟩
  have hsub : optQFn kernel r₁ γ (s, a) - optQFn kernel r₂ γ (s, a) =
      (r₁ (s, a) - r₂ (s, a)) +
        γ * ∑ s' : S, (kernel (s, a) s').toReal *
          (optValueFn kernel r₁ γ s' - optValueFn kernel r₂ γ s') := by
    simp only [optQFn_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsub]
  have hV :
      |∑ s' : S,
          (kernel (s, a) s').toReal * (optValueFn kernel r₁ γ s' - optValueFn kernel r₂ γ s')| ≤
        M / (1 - γ) := by
    calc
      |∑ s' : S,
          (kernel (s, a) s').toReal * (optValueFn kernel r₁ γ s' - optValueFn kernel r₂ γ s')|
        ≤ ∑ s' : S,
            |(kernel (s, a) s').toReal *
              (optValueFn kernel r₁ γ s' - optValueFn kernel r₂ γ s')| :=
            abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, (kernel (s, a) s').toReal *
            |optValueFn kernel r₁ γ s' - optValueFn kernel r₂ γ s'| := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ s' : S, (kernel (s, a) s').toReal * (M / (1 - γ)) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (abs_optValueFn_sub_le kernel r₁ r₂ hγ0 hγ1 hM hr s')
                ENNReal.toReal_nonneg
      _ = (∑ s' : S, (kernel (s, a) s').toReal) * (M / (1 - γ)) := (Finset.sum_mul _ _ _).symm
      _ = M / (1 - γ) := by rw [sum_pmf_toReal, one_mul]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  calc
    |(r₁ (s, a) - r₂ (s, a)) +
        γ * ∑ s' : S,
          (kernel (s, a) s').toReal * (optValueFn kernel r₁ γ s' - optValueFn kernel r₂ γ s')|
      ≤ |r₁ (s, a) - r₂ (s, a)| +
          γ * |∑ s' : S, (kernel (s, a) s').toReal *
            (optValueFn kernel r₁ γ s' - optValueFn kernel r₂ γ s')| := by
            calc
              _ ≤ |r₁ (s, a) - r₂ (s, a)| +
                    |γ * ∑ s' : S, (kernel (s, a) s').toReal *
                      (optValueFn kernel r₁ γ s' - optValueFn kernel r₂ γ s')| :=
                  abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_of_nonneg hγ0]
    _ ≤ M + γ * (M / (1 - γ)) := add_le_add (hr (s, a)) (mul_le_mul_of_nonneg_left hV hγ0)
    _ = M / (1 - γ) := by
          field_simp [h1γ.ne']
          ring

/-- Pointwise monotonicity of `optValueFn` with respect to the reward vector. -/
lemma optValueFn_mono_reward [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) {r₁ r₂ : S × A → ℝ}
    (hr : ∀ p, r₁ p ≤ r₂ p) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    optValueFn kernel r₁ γ s ≤ optValueFn kernel r₂ γ s := by
  classical
  cases nonempty_fintype A
  let π₁ := optPolicy kernel r₁ γ
  have hopt1 : optValueFn kernel r₁ γ s = valueFn kernel r₁ γ π₁ s :=
    (congr_fun (valueFn_optPolicy_eq_optValueFn kernel r₁ hγ0 hγ1) s).symm
  calc
    optValueFn kernel r₁ γ s
      = valueFn kernel r₁ γ π₁ s := hopt1
    _ = (neumannSeriesMatrix (stateMatrix kernel π₁) γ *ᵥ policyReward r₁ π₁) s := by
          rw [valueFn_eq_neumannSeriesMatrix kernel r₁ hγ0 hγ1 π₁]
    _ ≤ (neumannSeriesMatrix (stateMatrix kernel π₁) γ *ᵥ policyReward r₂ π₁) s :=
          neumannSeriesMatrix_mulVec_mono
            (isStochasticMatrix_stateMatrix kernel π₁).isSubstochastic
            hγ0 (fun s' ↦ hr (s', π₁ s')) s
    _ = valueFn kernel r₂ γ π₁ s := by
          rw [valueFn_eq_neumannSeriesMatrix kernel r₂ hγ0 hγ1 π₁]
    _ ≤ optValueFn kernel r₂ γ s := valueFn_le_optValueFn kernel r₂ hγ0 hγ1 π₁ s

/-- Pointwise monotonicity of `optQFn` with respect to the reward vector. -/
lemma optQFn_mono_reward [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) {r₁ r₂ : S × A → ℝ}
    (hr : ∀ p, r₁ p ≤ r₂ p) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (p : S × A) :
    optQFn kernel r₁ γ p ≤ optQFn kernel r₂ γ p := by
  rcases p with ⟨s, a⟩
  simp only [optQFn_apply]
  refine add_le_add (hr (s, a)) (mul_le_mul_of_nonneg_left ?_ hγ0)
  exact Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left (optValueFn_mono_reward kernel hr hγ0 hγ1 s') ENNReal.toReal_nonneg

/-- Strict action-value gap implies `optPolicy` coincides with `π`. -/
lemma eq_optPolicy_of_strict_gap [Fintype S] [Fintype A] [Nonempty A]
    {kernel : S × A → PMF S} {r : S × A → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : S → A}
    (hgap : ∀ s : S, ∀ a : A, a ≠ π s → optQFn kernel r γ (s, a) < optQFn kernel r γ (s, π s)) :
    optPolicy kernel r γ = π := by
  ext s
  by_contra hne
  have hlt := hgap s (optPolicy kernel r γ s) hne
  have hle := optQFn_le_optValueFn kernel r hγ0 hγ1 s (π s)
  rw [optValueFn_eq_optQFn_optPolicy kernel r hγ0 hγ1 s] at hle
  linarith

/-- Greedy policy induced by a Q-function estimate `Q : S × A → ℝ`. -/
@[expose] def greedyQPolicy [Fintype A] [Nonempty A] (Q : S × A → ℝ) : S → A :=
  greedyPolicy fun s a ↦ Q (s, a)

/-- Any estimate `Q` within `ω / 2` in supremum norm of `Q⋆` under strict gap `ω` recovers
`optPolicy`. -/
lemma eq_optPolicy_of_greedyQPolicy_approx [Fintype S] [Fintype A] [Nonempty A]
    {kernel : S × A → PMF S} {r : S × A → ℝ} {γ : ℝ}
    {Q : S × A → ℝ} {ω : ℝ}
    (hgap : ∀ s : S, ∀ a : A, a ≠ optPolicy kernel r γ s →
      ω ≤ optQFn kernel r γ (s, optPolicy kernel r γ s) - optQFn kernel r γ (s, a))
    (happrox : ∀ p : S × A, |Q p - optQFn kernel r γ p| < ω / 2) :
    greedyQPolicy Q = optPolicy kernel r γ := by
  ext s
  by_contra hne
  have hsep := hgap s (greedyQPolicy Q s) hne
  have h1 := (abs_lt.mp (happrox (s, optPolicy kernel r γ s))).1
  have h2 := (abs_lt.mp (happrox (s, greedyQPolicy Q s))).2
  have hgreedy : Q (s, optPolicy kernel r γ s) ≤ Q (s, greedyQPolicy Q s) :=
    greedyPolicy_spec (fun s' a' ↦ Q (s', a')) s (optPolicy kernel r γ s)
  linarith

end Optimality

section CostMinimizationBridge

variable {S : Type u} {A : Type v}

/-- Real-valued action-indexed transition family `P(s, a, s') = (kernel (s, a) s').toReal`
bridging `PMF`-valued MDP kernels to `ProbabilityTheory.IsMDPTransitionKernel`. -/
@[expose] def pmfTransitionKernel (kernel : S × A → PMF S) : S → A → S → ℝ :=
  fun s a s' ↦ (kernel (s, a) s').toReal

/-- Definitional formula for `pmfTransitionKernel`. -/
lemma pmfTransitionKernel_def (kernel : S × A → PMF S) :
    pmfTransitionKernel kernel = fun s a s' ↦ (kernel (s, a) s').toReal :=
  rfl

@[simp]
lemma pmfTransitionKernel_apply (kernel : S × A → PMF S) (s : S) (a : A) (s' : S) :
    pmfTransitionKernel kernel s a s' = (kernel (s, a) s').toReal :=
  rfl

/-- Every `PMF`-valued MDP kernel induces a canonical `IsMDPTransitionKernel`. -/
theorem isMDPTransitionKernel_pmfTransitionKernel [Fintype S] (kernel : S × A → PMF S) :
    IsMDPTransitionKernel (pmfTransitionKernel kernel) := by
  rw [isMDPTransitionKernel_iff]
  exact fun a ↦ ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ sum_pmf_toReal (kernel (s, a))⟩

/-- Exact policy-value duality between reward maximization (`valueFn`) and cost minimization
(`mdpPolicyValue`) under negated cost `fun s a ↦ -r (s, a)`. -/
theorem valueFn_eq_neg_mdpPolicyValue [Fintype S] [Fintype A] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) :
    valueFn kernel r γ π =
      -mdpPolicyValue (pmfTransitionKernel kernel) (fun s a ↦ -r (s, a)) γ
        (deterministicPolicyMatrix π) := by
  have hP := isMDPTransitionKernel_pmfTransitionKernel kernel
  have hπ := isStochasticMatrix_deterministicPolicyMatrix π
  have hfp :
      mdpPolicyBellmanOp (pmfTransitionKernel kernel) (fun s a ↦ -r (s, a)) γ
          (deterministicPolicyMatrix π) (-valueFn kernel r γ π) =
        -valueFn kernel r γ π := by
    ext s
    rw [mdpPolicyBellmanOp_apply, mdpPolicyCost_deterministicPolicyMatrix]
    simp only [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, pmfTransitionKernel_apply,
      Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    have hv := valueFn_apply kernel r hγ0 hγ1 π s
    linarith
  have heq := eq_mdpPolicyValue_of_fixedPt hP (fun s a ↦ -r (s, a)) hγ0 hγ1 hπ hfp
  exact neg_eq_iff_eq_neg.mp heq

private lemma neg_inf'_eq_sup'_neg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    -(s.inf' hs f) = s.sup' hs (fun a ↦ -f a) := by
  refine le_antisymm ?_ ?_
  · have hle : s.inf' hs f ≥ -(s.sup' hs (fun a ↦ -f a)) :=
      (Finset.le_inf'_iff hs f).mpr fun a ha ↦ neg_le.mp (Finset.le_sup' (fun b ↦ -f b) ha)
    linarith
  · exact Finset.sup'_le hs _ fun a ha ↦ neg_le_neg (Finset.inf'_le f ha)

/-- Exact optimal state-value duality between reward maximization (`optValueFn`) and cost
minimization (`mdpOptimalValue`) under negated cost `fun s a ↦ -r (s, a)`. -/
theorem optValueFn_eq_neg_mdpOptimalValue [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optValueFn kernel r γ =
      -mdpOptimalValue (pmfTransitionKernel kernel) (fun s a ↦ -r (s, a)) γ := by
  have hP := isMDPTransitionKernel_pmfTransitionKernel kernel
  set Vmin := mdpOptimalValue (pmfTransitionKernel kernel) (fun s a ↦ -r (s, a)) γ
  have hfp : bellmanOptOp kernel r γ (-Vmin) = -Vmin := by
    ext s
    have hB := congr_fun (mdpBellmanValueOp_mdpOptimalValue hP (fun s a ↦ -r (s, a)) hγ0 hγ1) s
    rw [mdpBellmanValueOp_apply] at hB
    dsimp only [Vmin]
    rw [bellmanOptOp, ciSup_eq_univ_sup', Pi.neg_apply, ← hB,
      neg_inf'_eq_sup'_neg Finset.univ Finset.univ_nonempty]
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun a ↦ ?_)
    simp only [pmfTransitionKernel_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  exact (eq_optValueFn_of_fixedPoint kernel r hγ0 hγ1 hfp).symm

/-- Exact optimal action-value duality between reward maximization (`optQFn`) and cost
minimization (`mdpOptimalQValue`) under negated cost `fun s a ↦ -r (s, a)`. -/
theorem optQFn_eq_neg_mdpOptimalQValue [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optQFn kernel r γ =
      -mdpOptimalQValue (pmfTransitionKernel kernel) (fun s a ↦ -r (s, a)) γ := by
  have hP := isMDPTransitionKernel_pmfTransitionKernel kernel
  ext ⟨s, a⟩
  rw [optQFn_apply, optValueFn_eq_neg_mdpOptimalValue kernel r hγ0 hγ1, Pi.neg_apply,
    mdpOptimalQValue_eq_cost_add_mul_sum_mdpOptimalValue hP (fun s a ↦ -r (s, a)) hγ0 hγ1 s a]
  simp only [pmfTransitionKernel_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

end CostMinimizationBridge

section Algorithms

variable {S : Type u} {A : Type v}

/-- One step of Q-value iteration on `(kernel, r, γ)`. -/
@[expose] def qBellmanOptOp [Fintype S] (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ)
    (Q : S × A → ℝ) : S × A → ℝ :=
  fun (s, a) ↦ r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * ⨆ a' : A, Q (s', a')

private lemma qBellmanOptOp_eq_optQBellmanOp [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (Q : S × A → ℝ) :
    qBellmanOptOp kernel r γ Q =
      optQBellmanOp (Function.curry kernel) (Function.curry r) γ Q := by
  ext ⟨s, a⟩
  rw [qBellmanOptOp, optQBellmanOp_apply, bellmanActionVal_def]
  simp only [ciSup_eq_univ_sup', Function.curry_apply]

/-- `k`-th iterate of Q-value iteration initialized at `0`. -/
@[expose] def qValueIter [Fintype S] (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) :
    ℕ → S × A → ℝ
  | 0 => 0
  | k + 1 => qBellmanOptOp kernel r γ (qValueIter kernel r γ k)

/-- `k`-th policy iteration iterate initialized at `greedyQPolicy 0`. -/
@[expose] def policyIter [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) : ℕ → S → A
  | 0 => greedyQPolicy 0
  | k + 1 => greedyQPolicy (qFn kernel r γ (policyIter kernel r γ k))

lemma optQFn_fixedPoint_qBellmanOptOp [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    qBellmanOptOp kernel r γ (optQFn kernel r γ) = optQFn kernel r γ := by
  ext ⟨s, a⟩
  simp only [qBellmanOptOp, optQFn_apply]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  congr 1
  simp_rw [← optQFn_apply]
  exact (optValueFn_eq_iSup_optQFn kernel r hγ0 hγ1 s').symm

lemma abs_qBellmanOptOp_sub_optQFn_le [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (Q : S × A → ℝ) (p : S × A) :
    |qBellmanOptOp kernel r γ Q p - optQFn kernel r γ p| ≤
      γ * ⨆ q : S × A, |Q q - optQFn kernel r γ q| := by
  classical
  let _ := Fintype.ofFinite A
  conv_lhs => rhs; rw [← optQFn_fixedPoint_qBellmanOptOp kernel r hγ0 hγ1]
  have hnorm :
      |qBellmanOptOp kernel r γ Q p - qBellmanOptOp kernel r γ (optQFn kernel r γ) p| ≤
        ‖qBellmanOptOp kernel r γ Q - qBellmanOptOp kernel r γ (optQFn kernel r γ)‖ := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (qBellmanOptOp kernel r γ Q - qBellmanOptOp kernel r γ (optQFn kernel r γ)) p
  refine hnorm.trans ?_
  rw [qBellmanOptOp_eq_optQBellmanOp, qBellmanOptOp_eq_optQBellmanOp]
  refine (norm_optQBellmanOp_sub_le (Function.curry kernel) (Function.curry r)
    hγ0 Q (optQFn kernel r γ)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  have hD : 0 ≤ ⨆ q : S × A, |Q q - optQFn kernel r γ q| := by
    let : Nonempty S := ⟨p.1⟩
    exact le_trans (abs_nonneg _)
      (le_ciSup (Finite.bddAbove_range fun q : S × A ↦ |Q q - optQFn kernel r γ q|) p)
  exact (pi_norm_le_iff_of_nonneg hD).mpr fun q ↦
    Real.norm_eq_abs _ ▸
      le_ciSup (Finite.bddAbove_range fun q : S × A ↦ |Q q - optQFn kernel r γ q|) q

/-- Geometric convergence of Q-value iteration `|Q^(k)(p) - Q⋆(p)| ≤ γ^k M / (1 - γ)`. -/
lemma abs_qValueIter_sub_optQFn_le [Fintype S] [Finite A] [Nonempty S] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ p, |r p| ≤ M) :
    ∀ k : ℕ, ∀ p : S × A,
      |qValueIter kernel r γ k p - optQFn kernel r γ p| ≤ γ ^ k * (M / (1 - γ))
  | 0, p => by
      simp only [qValueIter, Pi.zero_apply, zero_sub, abs_neg, pow_zero, one_mul]
      have h0 : optQFn kernel 0 γ = 0 := by
        have hV0 : optValueFn kernel 0 γ = 0 :=
          (eq_optValueFn_of_fixedPoint kernel 0 hγ0 hγ1 (by ext s; simp [bellmanOptOp])).symm
        ext ⟨s, a⟩
        simp [optQFn_apply, hV0]
      calc
        |optQFn kernel r γ p|
          = |optQFn kernel r γ p - optQFn kernel 0 γ p| := by rw [h0, Pi.zero_apply, sub_zero]
        _ ≤ M / (1 - γ) :=
              abs_optQFn_sub_le kernel r 0 hγ0 hγ1 hM (fun q ↦ by simpa using hr q) p
  | k + 1, p => by
      rw [qValueIter, pow_succ', mul_assoc]
      refine (abs_qBellmanOptOp_sub_optQFn_le kernel r hγ0 hγ1 _ p).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hγ0
      exact ciSup_le fun q ↦ abs_qValueIter_sub_optQFn_le kernel r hγ0 hγ1 hM hr k q

/-- Suboptimality bound `|Q^{greedy(Q)}(p) - Q⋆(p)| ≤ 2 γ δ_Q / (1 - γ)` for greedy policies. -/
lemma abs_qFn_greedyQPolicy_sub_optQFn_le [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (Q : S × A → ℝ) {δQ : ℝ} (hδQ : 0 ≤ δQ)
    (hQ : ∀ p : S × A, |Q p - optQFn kernel r γ p| ≤ δQ) (p : S × A) :
    |qFn kernel r γ (greedyQPolicy Q) p - optQFn kernel r γ p| ≤ 2 * γ * δQ / (1 - γ) := by
  let π := greedyQPolicy Q
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hVgap : ∀ s : S, optValueFn kernel r γ s - valueFn kernel r γ π s ≤ 2 * δQ / (1 - γ) := by
    have hnonneg : ∀ s' : S,
        ((1 - γ • stateMatrix kernel π) *ᵥ (optValueFn kernel r γ - valueFn kernel r γ π)) s' ≤
          2 * δQ := by
      intro s'
      have hbell := valueFn_apply kernel r hγ0 hγ1 π s'
      have hopt := optValueFn_eq_optQFn_optPolicy kernel r hγ0 hγ1 s'
      have hgreedy : Q (s', optPolicy kernel r γ s') ≤ Q (s', π s') :=
        greedyPolicy_spec (fun s a ↦ Q (s, a)) s' (optPolicy kernel r γ s')
      have ha := (abs_le.mp (hQ (s', optPolicy kernel r γ s'))).1
      have hb := (abs_le.mp (hQ (s', π s'))).2
      have hle_q : optValueFn kernel r γ s' ≤ optQFn kernel r γ (s', π s') + 2 * δQ := by
        rw [hopt]
        linarith
      rw [optQFn_apply] at hle_q
      rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        mulVec, dotProduct]
      simp_rw [Pi.sub_apply, stateMatrix_apply, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hst := isStochasticMatrix_stateMatrix kernel π
    intro s
    calc
      optValueFn kernel r γ s - valueFn kernel r γ π s
        = (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
            ((1 - γ • stateMatrix kernel π) *ᵥ
              (optValueFn kernel r γ - valueFn kernel r γ π))) s := by
            rw [mulVec_mulVec, neumannSeriesMatrix_mul_one_sub_smul hst hγ0 hγ1, one_mulVec,
              Pi.sub_apply]
      _ ≤ (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ (fun _ ↦ 2 * δQ)) s :=
            neumannSeriesMatrix_mulVec_mono hst.isSubstochastic hγ0 hnonneg s
      _ = (∑ s' : S, neumannSeriesMatrix (stateMatrix kernel π) γ s s') * (2 * δQ) := by
            simp [mulVec, dotProduct, Finset.sum_mul]
      _ ≤ (1 - γ)⁻¹ * (2 * δQ) :=
            mul_le_mul_of_nonneg_right
              (rowSum_neumannSeriesMatrix_le hst.isSubstochastic hγ0 hγ1 s) (by positivity)
      _ = 2 * δQ / (1 - γ) := by rw [inv_mul_eq_div]
  rcases p with ⟨s, a⟩
  have hle : qFn kernel r γ π (s, a) ≤ optQFn kernel r γ (s, a) :=
    qFn_le_optQFn kernel r hγ0 hγ1 π (s, a)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hsub : optQFn kernel r γ (s, a) - qFn kernel r γ π (s, a) =
      γ * ∑ s' : S, (kernel (s, a) s').toReal *
        (optValueFn kernel r γ s' - valueFn kernel r γ π s') := by
    rw [optQFn_apply, qFn_apply kernel r hγ0 hγ1 π s a]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsub]
  have hsum :
      ∑ s' : S, (kernel (s, a) s').toReal * (optValueFn kernel r γ s' - valueFn kernel r γ π s') ≤
        2 * δQ / (1 - γ) := by
    calc
      ∑ s' : S, (kernel (s, a) s').toReal * (optValueFn kernel r γ s' - valueFn kernel r γ π s')
        ≤ ∑ s' : S, (kernel (s, a) s').toReal * (2 * δQ / (1 - γ)) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hVgap s') ENNReal.toReal_nonneg
      _ = (∑ s' : S, (kernel (s, a) s').toReal) * (2 * δQ / (1 - γ)) :=
            (Finset.sum_mul _ _ _).symm
      _ = 2 * δQ / (1 - γ) := by rw [sum_pmf_toReal, one_mul]
  calc
    γ * ∑ s' : S, (kernel (s, a) s').toReal * (optValueFn kernel r γ s' - valueFn kernel r γ π s')
      ≤ γ * (2 * δQ / (1 - γ)) := mul_le_mul_of_nonneg_left hsum hγ0
    _ = 2 * γ * δQ / (1 - γ) := by ring

/-- Geometric convergence of policy iteration
`|Q^{π_k}(p) - Q⋆(p)| ≤ 2 γ^(k + 1) M / (1 - γ)^2`. -/
lemma abs_qFn_policyIter_sub_optQFn_le [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ p, |r p| ≤ M) :
    ∀ k : ℕ, ∀ p : S × A,
      |qFn kernel r γ (policyIter kernel r γ k) p - optQFn kernel r γ p| ≤
        2 * γ ^ (k + 1) * M / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hViter : ∀ k : ℕ, ∀ s : S,
      0 ≤ optValueFn kernel r γ s - valueFn kernel r γ (policyIter kernel r γ k) s ∧
      optValueFn kernel r γ s - valueFn kernel r γ (policyIter kernel r γ k) s ≤
        γ ^ k * (2 * M / (1 - γ)) := by
    intro k
    induction k with
    | zero =>
        intro s
        refine ⟨sub_nonneg.mpr (valueFn_le_optValueFn kernel r hγ0 hγ1 _ s), ?_⟩
        have hV0 : optValueFn kernel 0 γ = 0 :=
          (eq_optValueFn_of_fixedPoint kernel 0 hγ0 hγ1 (by ext s'; simp [bellmanOptOp])).symm
        have h1 : |optValueFn kernel r γ s| ≤ M / (1 - γ) := by
          simpa [hV0] using
            abs_optValueFn_sub_le kernel r 0 hγ0 hγ1 hM (fun q ↦ by simpa using hr q) s
        have h2 := abs_valueFn_le kernel r hγ0 hγ1 hM hr (policyIter kernel r γ 0) s
        rw [pow_zero, one_mul]
        exact (sub_le_sub (abs_le.mp h1).2 (abs_le.mp h2).1).trans_eq (by ring)
    | succ k ih =>
        intro s
        let πk := policyIter kernel r γ k
        let πk1 := policyIter kernel r γ (k + 1)
        refine ⟨sub_nonneg.mpr (valueFn_le_optValueFn kernel r hγ0 hγ1 πk1 s), ?_⟩
        have hres_all : ∀ s' : S,
            0 ≤ ((1 - γ • stateMatrix kernel πk1) *ᵥ
              (valueFn kernel r γ πk1 - valueFn kernel r γ πk)) s' := by
          intro s'
          rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            mulVec, dotProduct]
          have hV1 := valueFn_apply kernel r hγ0 hγ1 πk1 s'
          have hle : valueFn kernel r γ πk s' ≤ qFn kernel r γ πk (s', πk1 s') := by
            rw [← qFn_apply_policy kernel r hγ0 hγ1 πk s']
            exact greedyPolicy_spec (fun u a ↦ qFn kernel r γ πk (u, a)) s' (πk s')
          rw [qFn_apply kernel r hγ0 hγ1 πk s' (πk1 s')] at hle
          simp_rw [Pi.sub_apply, stateMatrix_apply, mul_sub, Finset.sum_sub_distrib]
          linarith
        have hst := isStochasticMatrix_stateMatrix kernel πk1
        have hvle : ∀ s' : S, valueFn kernel r γ πk s' ≤ valueFn kernel r γ πk1 s' := by
          intro s'
          have hn := neumannSeriesMatrix_mulVec_nonneg hst.isSubstochastic hγ0 hres_all s'
          rw [mulVec_mulVec, neumannSeriesMatrix_mul_one_sub_smul hst hγ0 hγ1, one_mulVec,
            Pi.sub_apply] at hn
          linarith
        have hstep :
            bellmanOptOp kernel r γ (valueFn kernel r γ πk) s ≤ valueFn kernel r γ πk1 s := by
          have hbell_opt :
              bellmanOptOp kernel r γ (valueFn kernel r γ πk) s =
                qFn kernel r γ πk (s, πk1 s) := by
            simp only [bellmanOptOp]
            simp_rw [← qFn_apply kernel r hγ0 hγ1 πk s]
            exact iSup_eq_greedyPolicy (fun s' a' ↦ qFn kernel r γ πk (s', a')) s
          have hdiff :
              bellmanOptOp kernel r γ (valueFn kernel r γ πk) s - valueFn kernel r γ πk1 s =
                γ * ∑ s' : S, (kernel (s, πk1 s) s').toReal *
                  (valueFn kernel r γ πk s' - valueFn kernel r γ πk1 s') := by
            rw [hbell_opt, qFn_apply kernel r hγ0 hγ1 πk s (πk1 s),
              valueFn_apply kernel r hγ0 hγ1 πk1 s]
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            ring
          have hneg :
              bellmanOptOp kernel r γ (valueFn kernel r γ πk) s -
                valueFn kernel r γ πk1 s ≤ 0 := by
            rw [hdiff]
            exact mul_nonpos_of_nonneg_of_nonpos hγ0 (Finset.sum_nonpos fun s' _ ↦
              mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (sub_nonpos.mpr (hvle s')))
          linarith
        have hcontr :
            optValueFn kernel r γ s - bellmanOptOp kernel r γ (valueFn kernel r γ πk) s ≤
              γ * (γ ^ k * (2 * M / (1 - γ))) := by
          have hle : optValueFn kernel r γ s - bellmanOptOp kernel r γ (valueFn kernel r γ πk) s ≤
              dist (bellmanOptOp kernel r γ (optValueFn kernel r γ))
                (bellmanOptOp kernel r γ (valueFn kernel r γ πk)) := by
            rw [optValueFn_fixedPoint kernel r hγ0 hγ1]
            exact (le_abs_self _).trans (dist_le_pi_dist (optValueFn kernel r γ)
              (bellmanOptOp kernel r γ (valueFn kernel r γ πk)) s)
          refine hle.trans ((dist_bellmanOptOp_le kernel r hγ0 _ _).trans ?_)
          refine mul_le_mul_of_nonneg_left ((dist_pi_le_iff (by positivity)).2 fun s' ↦ ?_) hγ0
          rw [Real.dist_eq, abs_of_nonneg (ih s').1]
          exact (ih s').2
        rw [pow_succ', mul_assoc]
        linarith
  intro k ⟨s, a⟩
  have hle := qFn_le_optQFn kernel r hγ0 hγ1 (policyIter kernel r γ k) (s, a)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), optQFn_apply,
    qFn_apply kernel r hγ0 hγ1 (policyIter kernel r γ k) s a]
  have hsub :
      (r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * optValueFn kernel r γ s') -
        (r (s, a) + γ * ∑ s' : S,
          (kernel (s, a) s').toReal * valueFn kernel r γ (policyIter kernel r γ k) s') =
        γ * ∑ s' : S, (kernel (s, a) s').toReal *
          (optValueFn kernel r γ s' - valueFn kernel r γ (policyIter kernel r γ k) s') := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsub]
  have hsum :
      ∑ s' : S, (kernel (s, a) s').toReal *
          (optValueFn kernel r γ s' - valueFn kernel r γ (policyIter kernel r γ k) s') ≤
        γ ^ k * (2 * M / (1 - γ)) := by
    calc
      ∑ s' : S, (kernel (s, a) s').toReal *
          (optValueFn kernel r γ s' - valueFn kernel r γ (policyIter kernel r γ k) s')
        ≤ ∑ s' : S, (kernel (s, a) s').toReal * (γ ^ k * (2 * M / (1 - γ))) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hViter k s').2 ENNReal.toReal_nonneg
      _ = (∑ s' : S, (kernel (s, a) s').toReal) * (γ ^ k * (2 * M / (1 - γ))) :=
            (Finset.sum_mul _ _ _).symm
      _ = γ ^ k * (2 * M / (1 - γ)) := by rw [sum_pmf_toReal, one_mul]
  have hpow : (1 - γ) ^ 2 ≤ 1 - γ := by nlinarith [sub_le_self 1 hγ0]
  calc
    γ * ∑ s' : S, (kernel (s, a) s').toReal *
        (optValueFn kernel r γ s' - valueFn kernel r γ (policyIter kernel r γ k) s')
      ≤ γ * (γ ^ k * (2 * M / (1 - γ))) := mul_le_mul_of_nonneg_left hsum hγ0
    _ = (2 * γ ^ (k + 1) * M) / (1 - γ) := by rw [pow_succ']; ring
    _ ≤ (2 * γ ^ (k + 1) * M) / (1 - γ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1γ) hpow

end Algorithms

section Witness

/- Concrete two-state, two-action discounted MDP witness with signed rewards (`1` and `-1`) and
discount factor `1 / 2`, establishing joint non-vacuity and nontrivial optimal value separation
under standard Lean axioms. -/
example :
    ∃ (M : MarkovDecisionProcess (Fin 2) (Fin 2)),
      Nontrivial (Fin 2) ∧ 0 < M.discount ∧ M.discount < 1 ∧ (∃ p, M.reward p < 0) ∧
      (optPolicy M.kernel M.reward M.discount 0 = 0) ∧
      (optQFn M.kernel M.reward M.discount (0, 1) <
        optQFn M.kernel M.reward M.discount (0, 0)) ∧
      (0 < optValueFn M.kernel M.reward M.discount 0) := by
  let M : MarkovDecisionProcess (Fin 2) (Fin 2) :=
    { kernel := fun p ↦ if p.2 = 0 then PMF.pure 0 else PMF.pure 1
      reward := fun p ↦ if p.2 = 0 then 1 else -1
      discount := 1 / 2
      discount_nonneg := by norm_num
      discount_lt_one := by norm_num }
  have hγ0 : (0 : ℝ) ≤ M.discount := M.discount_nonneg
  have hγ1 : M.discount < 1 := M.discount_lt_one
  let Vconst : Fin 2 → ℝ := fun _ ↦ 2
  have hfix : bellmanOptOp M.kernel M.reward M.discount Vconst = Vconst := by
    ext s
    have h0 : M.reward (s, 0) + M.discount *
        ∑ s' : Fin 2, (M.kernel (s, 0) s').toReal * Vconst s' = 2 := by
      simp [M, Vconst]; norm_num
    have h1 : M.reward (s, 1) + M.discount *
        ∑ s' : Fin 2, (M.kernel (s, 1) s').toReal * Vconst s' = 0 := by
      simp [M, Vconst]
    have hsup : (⨆ a : Fin 2, M.reward (s, a) + M.discount *
        ∑ s' : Fin 2, (M.kernel (s, a) s').toReal * Vconst s') = 2 := by
      refine le_antisymm
        (ciSup_le fun a ↦ by fin_cases a; exacts [h0.le, h1.le.trans (by norm_num)]) ?_
      have hle := le_ciSup (Finite.bddAbove_range fun a : Fin 2 ↦
        M.reward (s, a) + M.discount * ∑ s' : Fin 2, (M.kernel (s, a) s').toReal * Vconst s') 0
      linarith
    simpa [bellmanOptOp, Vconst] using hsup
  have hVstar : optValueFn M.kernel M.reward M.discount = Vconst :=
    (eq_optValueFn_of_fixedPoint M.kernel M.reward hγ0 hγ1 hfix).symm
  have hs0 : ∀ s, optQFn M.kernel M.reward M.discount (s, 0) = 2 := fun s ↦ by
    rw [optQFn_apply, hVstar]; simp [M, Vconst]; norm_num
  have hs1 : ∀ s, optQFn M.kernel M.reward M.discount (s, 1) = 0 := fun s ↦ by
    rw [optQFn_apply, hVstar]; simp [M, Vconst]
  have hpi : optPolicy M.kernel M.reward M.discount = fun _ : Fin 2 ↦ (0 : Fin 2) := by
    refine eq_optPolicy_of_strict_gap hγ0 hγ1 fun s a ha ↦ ?_
    have ha1 : a = 1 := by omega
    subst ha1; linarith [hs0 s, hs1 s]
  refine ⟨M, inferInstance, by norm_num [M], by norm_num [M], ⟨(0, 1), by norm_num [M]⟩,
    congr_fun hpi 0, by linarith [hs0 0, hs1 0], by simp [hVstar, Vconst]⟩

end Witness

end MarkovDecisionProcess

end ProbabilityTheory

end
