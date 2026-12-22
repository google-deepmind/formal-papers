module

public import PaperLib.Probability.Decision.FiniteHorizonMDP.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Weighted MDP State Abstraction and Uniform $Q^*$-Suboptimality Bounds

This module formalizes weighted state aggregation for finite-state Markov decision processes
(Li, Walsh, and Littman, 2006) and uniform $Q^*$-error suboptimality bounds for lifted greedy
policies (Abel, Hershkowitz, and Littman, 2016) across finite-horizon non-stationary MDPs and
infinite-horizon discounted MDPs, on canonical `Mathlib` probability mass functions (`PMF`) and
the Bellman operators of `FiniteHorizonMDP.Basic` and `MarkovDecisionProcess.Basic`.

## Main declarations

- `ProbabilityTheory.IsMDPStateWeight`, `ProbabilityTheory.abstractStateReward`,
  `ProbabilityTheory.abstractStateFiberPMF`, `ProbabilityTheory.abstractStatePMF`,
  `ProbabilityTheory.liftAbstractPolicy`, `ProbabilityTheory.liftAbstractFhPolicy`: weighted state
  aggregation, fiber and transition distributions, policy lifting, and $Q$-value decompositions
  (`fhActionVal_abstractState`, `bellmanActionVal_abstractState`).
- `ProbabilityTheory.abs_abstractFhQ_sub_groundFhQ_le`,
  `ProbabilityTheory.abs_abstractFhOptValue_sub_groundFhOptValue_le`,
  `ProbabilityTheory.fhOptValue_sub_liftedGreedy_le`,
  `ProbabilityTheory.fhOptValue_sub_liftedGreedy_const_le`: finite-horizon $Q^*$-uniformity value
  and $(N - t)(N - t + 1)\varepsilon_0$ lifted-greedy suboptimality bounds.
- `ProbabilityTheory.abs_abstractOptValue_sub_groundOptValue_le`,
  `ProbabilityTheory.abs_abstractOptQ_sub_groundOptQ_le`,
  `ProbabilityTheory.optValue_sub_liftedGreedy_le`: discounted infinite-horizon
  $\varepsilon / (1 - \gamma)$ value/Q approximation and $2\varepsilon / (1 - \gamma)^2$
  suboptimality bounds.
- `ProbabilityTheory.exists_nontrivial_stateAbstraction_fin_three`,
  `ProbabilityTheory.exists_not_suboptimal_bound_without_qStar_close`: nontrivial three-state
  aggregation witness and sharpness counterexample without $Q^*$-closeness.

## References

* Marc Rigter, Danial Dervovic, Parisa Hassanzadeh, Jason Long, Parisa Zehtabi, et al., *Optimal
  Admission Control for Multiclass Queues with Time-Varying Arrival Rates via State
  Abstraction*, arXiv:2203.08019 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### State-Aggregation Weights, Abstract Kernels, and Policy Lifting -/

section WeightDefs

variable {S Shat : Type*} [Fintype S] [DecidableEq Shat]

/-- A state-aggregation weighting `w : S → ℝ` for `ψ : S → Shat` assigns nonnegative weights
summing to `1` on every abstract-state fiber `{s : S | ψ s = sHat}`. -/
def IsMDPStateWeight (ψ : S → Shat) (w : S → ℝ) : Prop :=
  (∀ s : S, 0 ≤ w s) ∧ ∀ sHat : Shat, ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s = 1

/-- Definitional unfolding of `ProbabilityTheory.IsMDPStateWeight`. -/
lemma isMDPStateWeight_def (ψ : S → Shat) (w : S → ℝ) :
    IsMDPStateWeight ψ w = ((∀ s : S, 0 ≤ w s) ∧
      ∀ sHat : Shat, ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s = 1) := by rfl

/-- Characterization of `ProbabilityTheory.IsMDPStateWeight`. -/
@[simp, grind =]
lemma isMDPStateWeight_iff {ψ : S → Shat} {w : S → ℝ} :
    IsMDPStateWeight ψ w ↔ (∀ s : S, 0 ≤ w s) ∧
      ∀ sHat : Shat, ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s = 1 := by exact Iff.rfl

/-- Every coordinate of a state-aggregation weight vector is nonnegative. -/
lemma IsMDPStateWeight.nonneg {ψ : S → Shat} {w : S → ℝ} (hw : IsMDPStateWeight ψ w) (s : S) :
    0 ≤ w s := hw.1 s

/-- The weights in each fiber `{s : S | ψ s = sHat}` sum to `1`. -/
lemma IsMDPStateWeight.sum_eq_one {ψ : S → Shat} {w : S → ℝ} (hw : IsMDPStateWeight ψ w)
    (sHat : Shat) : ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s = 1 := hw.2 sHat

/-- Every coordinate of a state-aggregation weight vector is at most `1`. -/
lemma IsMDPStateWeight.le_one {ψ : S → Shat} {w : S → ℝ} (hw : IsMDPStateWeight ψ w) (s : S) :
    w s ≤ 1 := by
  rw [← hw.sum_eq_one (ψ s)]
  exact Finset.single_le_sum (fun s' _ ↦ hw.nonneg s')
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩)

/-- Every coordinate of a state-aggregation weight vector lies in `[0, 1]`. -/
lemma IsMDPStateWeight.nonneg_le_one {ψ : S → Shat} {w : S → ℝ} (hw : IsMDPStateWeight ψ w)
    (s : S) : 0 ≤ w s ∧ w s ≤ 1 := ⟨hw.nonneg s, hw.le_one s⟩

/-- A state-abstraction map admitting an `IsMDPStateWeight` is surjective. -/
theorem IsMDPStateWeight.surjective {ψ : S → Shat} {w : S → ℝ} (hw : IsMDPStateWeight ψ w) :
    Function.Surjective ψ := by
  intro sHat; by_contra hnone; push Not at hnone
  have h01 := hw.sum_eq_one sHat
  rw [Finset.filter_eq_empty_iff.mpr fun s _ ↦ hnone s, Finset.sum_empty] at h01; norm_num at h01

end WeightDefs

section AggregationOperators

variable {S Shat A : Type*} [Fintype S] [DecidableEq Shat]

private lemma sum_ofReal_fiber_eq_one (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (sHat : Shat) :
    ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), ENNReal.ofReal (w s) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hw.nonneg s, hw.sum_eq_one sHat, ENNReal.ofReal_one]

/-- Weighted aggregate reward $\hat{r}(\hat{s}, a) = \sum_{s : \psi(s) = \hat{s}} w(s)\,r(s, a)$
on the abstract state space `Shat`. -/
def abstractStateReward (ψ : S → Shat) (w : S → ℝ) (r : S → A → ℝ) (sHat : Shat) (a : A) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s * r s a

/-- Definitional unfolding of `ProbabilityTheory.abstractStateReward`. -/
lemma abstractStateReward_def (ψ : S → Shat) (w : S → ℝ) (r : S → A → ℝ) :
    abstractStateReward ψ w r =
      fun sHat a ↦ ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s * r s a := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.abstractStateReward`. -/
@[simp, grind =]
lemma abstractStateReward_apply (ψ : S → Shat) (w : S → ℝ) (r : S → A → ℝ) (sHat : Shat)
    (a : A) : abstractStateReward ψ w r sHat a =
      ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s * r s a := by rfl

/-- Conditional ground-state fiber distribution `w(· | sHat)` as a `PMF S`. -/
def abstractStateFiberPMF (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (sHat : Shat) : PMF S :=
  PMF.ofFintype (fun s ↦ if ψ s = sHat then ENNReal.ofReal (w s) else 0) <| by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; exact sum_ofReal_fiber_eq_one ψ w hw sHat

/-- Definitional unfolding of `ProbabilityTheory.abstractStateFiberPMF`. -/
lemma abstractStateFiberPMF_def (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (sHat : Shat) : abstractStateFiberPMF ψ w hw sHat =
      PMF.ofFintype (fun s ↦ if ψ s = sHat then ENNReal.ofReal (w s) else 0)
        (by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            exact sum_ofReal_fiber_eq_one ψ w hw sHat) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.abstractStateFiberPMF`. -/
@[simp, grind =]
lemma abstractStateFiberPMF_apply_eq (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (sHat : Shat) (s : S) :
    abstractStateFiberPMF ψ w hw sHat s = if ψ s = sHat then ENNReal.ofReal (w s) else 0 := by
  rw [abstractStateFiberPMF_def, PMF.ofFintype_apply]

/-- Real-valued pointwise probability mass of `ProbabilityTheory.abstractStateFiberPMF`. -/
lemma toReal_abstractStateFiberPMF_apply (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (sHat : Shat) (s : S) :
    (abstractStateFiberPMF ψ w hw sHat s).toReal = if ψ s = sHat then w s else 0 := by
  rw [abstractStateFiberPMF_apply_eq]; split_ifs <;> simp [ENNReal.toReal_ofReal (hw.nonneg s)]

/-- Expectation against `abstractStateFiberPMF ψ w hw sHat` equals the `w`-weighted fiber sum. -/
lemma sum_toReal_mul_abstractStateFiberPMF (ψ : S → Shat) (w : S → ℝ)
    (hw : IsMDPStateWeight ψ w) (sHat : Shat) (g : S → ℝ) :
    ∑ s : S, (abstractStateFiberPMF ψ w hw sHat s).toReal * g s =
      ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s * g s := by
  simp only [toReal_abstractStateFiberPMF_apply, ite_mul, zero_mul, Finset.sum_ite,
    Finset.sum_const_zero, add_zero]

/-- Weighted aggregate transition kernel on the abstract state space `Shat`. -/
def abstractStatePMF (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (P : S → A → PMF S) (sHat : Shat) (a : A) : PMF Shat :=
  (abstractStateFiberPMF ψ w hw sHat).bind fun s ↦ (P s a).map ψ

/-- Definitional unfolding of `ProbabilityTheory.abstractStatePMF`. -/
lemma abstractStatePMF_def (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (P : S → A → PMF S) (sHat : Shat) (a : A) : abstractStatePMF ψ w hw P sHat a =
      (abstractStateFiberPMF ψ w hw sHat).bind fun s ↦ (P s a).map ψ := by rfl

/-- Exact fiber-sum transition mass formula for `ProbabilityTheory.abstractStatePMF`. -/
lemma abstractStatePMF_apply_eq_sum (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (P : S → A → PMF S) (sHat : Shat) (a : A) (sHat' : Shat) :
    abstractStatePMF ψ w hw P sHat a sHat' =
      ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat),
        ENNReal.ofReal (w s) * ∑ s' ∈ Finset.univ.filter (fun s' ↦ ψ s' = sHat'), P s a s' := by
  rw [abstractStatePMF_def, PMF.bind_apply, tsum_fintype]
  have hstep : ∀ s : S, abstractStateFiberPMF ψ w hw sHat s * ((P s a).map ψ sHat') =
      if ψ s = sHat then ENNReal.ofReal (w s) *
        ∑ s' ∈ Finset.univ.filter (fun s' ↦ ψ s' = sHat'), P s a s' else 0 := fun s ↦ by
    rw [abstractStateFiberPMF_apply_eq, PMF.map_apply, tsum_fintype]
    split_ifs with hs
    · refine congrArg (ENNReal.ofReal (w s) * ·) ?_; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun s' _ ↦ by by_cases h : ψ s' = sHat' <;> simp [h, Ne.symm]
    · simp
  simp only [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Real-valued transition mass formula for `ProbabilityTheory.abstractStatePMF`. -/
lemma toReal_abstractStatePMF_apply (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (P : S → A → PMF S) (sHat : Shat) (a : A) (sHat' : Shat) :
    (abstractStatePMF ψ w hw P sHat a sHat').toReal =
      ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat),
        w s * ∑ s' ∈ Finset.univ.filter (fun s' ↦ ψ s' = sHat'), (P s a s').toReal := by
  rw [abstractStatePMF_apply_eq_sum, ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun s' _ ↦ (P s a).apply_ne_top s')]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw.nonneg s), ENNReal.toReal_sum fun s' _ ↦ (P s a).apply_ne_top s']

/-- Expectation under `abstractStatePMF ψ w hw P sHat a` equals the `w`-weighted fiber average
of ground expectations of `v ∘ ψ`. -/
theorem abstractStatePMF_toReal_eq [Fintype Shat] (ψ : S → Shat) (w : S → ℝ)
    (hw : IsMDPStateWeight ψ w) (P : S → A → PMF S) (sHat : Shat) (a : A) (v : Shat → ℝ) :
    ∑ sHat' : Shat, (abstractStatePMF ψ w hw P sHat a sHat').toReal * v sHat' =
      ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat),
        w s * ∑ s' : S, (P s a s').toReal * v (ψ s') := by
  have h1 : ∀ sHat' : Shat, (abstractStatePMF ψ w hw P sHat a sHat').toReal * v sHat' =
      ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s *
        ∑ s' ∈ Finset.univ.filter (fun s' ↦ ψ s' = sHat'), (P s a s').toReal * v (ψ s') := by
    intro sHat'; rw [toReal_abstractStatePMF_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [mul_assoc, Finset.sum_mul]
    exact congrArg (w s * ·)
      (Finset.sum_congr rfl fun s' hs' ↦ by rw [(Finset.mem_filter.mp hs').2])
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum]; exact congrArg (w s * ·)
    (Finset.sum_fiberwise Finset.univ ψ fun s' ↦ (P s a s').toReal * v (ψ s'))

/-- Lifting a stationary abstract policy `dHat : Shat → A` along `ψ : S → Shat`. -/
def liftAbstractPolicy {S Shat A : Type*} (ψ : S → Shat) (dHat : Shat → A) (s : S) : A :=
  dHat (ψ s)

/-- Definitional unfolding of `ProbabilityTheory.liftAbstractPolicy`. -/
lemma liftAbstractPolicy_def {S Shat A : Type*} (ψ : S → Shat) (dHat : Shat → A) :
    liftAbstractPolicy ψ dHat = fun s ↦ dHat (ψ s) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.liftAbstractPolicy`. -/
@[simp, grind =]
lemma liftAbstractPolicy_apply {S Shat A : Type*} (ψ : S → Shat) (dHat : Shat → A) (s : S) :
    liftAbstractPolicy ψ dHat s = dHat (ψ s) := by rfl

/-- Lifting a finite-horizon non-stationary abstract policy `πHat : ℕ → Shat → A` along `ψ`. -/
def liftAbstractFhPolicy {S Shat A : Type*} (ψ : S → Shat) (πHat : ℕ → Shat → A) (t : ℕ)
    (s : S) : A := πHat t (ψ s)

/-- Definitional unfolding of `ProbabilityTheory.liftAbstractFhPolicy`. -/
lemma liftAbstractFhPolicy_def {S Shat A : Type*} (ψ : S → Shat) (πHat : ℕ → Shat → A) :
    liftAbstractFhPolicy ψ πHat = fun t s ↦ πHat t (ψ s) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.liftAbstractFhPolicy`. -/
@[simp, grind =]
lemma liftAbstractFhPolicy_apply {S Shat A : Type*} (ψ : S → Shat) (πHat : ℕ → Shat → A)
    (t : ℕ) (s : S) : liftAbstractFhPolicy ψ πHat t s = πHat t (ψ s) := by rfl

/-- Fiberwise decomposition of the abstract finite-horizon $Q$-value operator. -/
theorem fhActionVal_abstractState [Fintype Shat] (ψ : S → Shat) (w : S → ℝ)
    (hw : IsMDPStateWeight ψ w) (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (t : ℕ)
    (vHat : Shat → ℝ) (sHat : Shat) (a : A) :
    fhActionVal (fun k ↦ abstractStatePMF ψ w hw (P k))
        (fun k ↦ abstractStateReward ψ w (r k)) t vHat sHat a =
      ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat),
        w s * fhActionVal P r t (fun s' ↦ vHat (ψ s')) s a := by
  rw [fhActionVal_def, abstractStateReward_apply, abstractStatePMF_toReal_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [fhActionVal_def, mul_add]

/-- Fiberwise decomposition of the abstract discounted Bellman $Q$-value operator. -/
theorem bellmanActionVal_abstractState [Fintype Shat] (ψ : S → Shat) (w : S → ℝ)
    (hw : IsMDPStateWeight ψ w) (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (vHat : Shat → ℝ) (sHat : Shat) (a : A) :
    bellmanActionVal (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) γ vHat sHat a =
      ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat),
        w s * bellmanActionVal P r γ (fun s' ↦ vHat (ψ s')) s a := by
  rw [bellmanActionVal_def, abstractStateReward_apply, abstractStatePMF_toReal_eq,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [bellmanActionVal_def, mul_add]; ring

end AggregationOperators

/-! ### Finite-Horizon Abel-Hershkowitz-Littman Suboptimality Bounds -/

section SharedHelpers

private lemma nat_le_backward_ind {P : ℕ → Prop} (N : ℕ)
    (hN : P N) (hstep : ∀ t < N, P (t + 1) → P t) {t : ℕ} (ht : t ≤ N) : P t := by
  suffices h : ∀ d m : ℕ, m ≤ N → N - m = d → P m from h (N - t) t ht rfl
  intro d; induction d with
  | zero => intro m hm h0; rw [show m = N by omega]; exact hN
  | succ d ih => intro m hm hmd; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

private lemma abs_sup'_sub_sup'_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (f g : α → ℝ)
    {C : ℝ} (hC : ∀ a ∈ s, |f a - g a| ≤ C) : |s.sup' hs f - s.sup' hs g| ≤ C := by
  obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hs f
  obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_sup' hs g
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [neg_le_sub_iff_le_add, hgb]; linarith [(abs_le.mp (hC b hb)).1, Finset.le_sup' f hb]
  · rw [hfa]; linarith [(abs_le.mp (hC a ha)).2, Finset.le_sup' g ha]

private lemma abs_pmf_sum_mul_le {S : Type*} [Fintype S] (p : PMF S) {f : S → ℝ} {C : ℝ}
    (hf : ∀ s, |f s| ≤ C) : |∑ s : S, (p s).toReal * f s| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hf s)
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])

private lemma abs_fiber_weighted_sum_le {S Shat : Type*} [Fintype S] [DecidableEq Shat]
    (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w) (sHat : Shat) {f : S → ℝ} {C : ℝ}
    (hf : ∀ s, ψ s = sHat → |f s| ≤ C) :
    |∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s * f s| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul, abs_of_nonneg (hw.nonneg _)]
  exact (Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
    (hf s (Finset.mem_filter.mp hs).2) (hw.nonneg s)).trans_eq
    (by rw [← Finset.sum_mul, hw.sum_eq_one sHat, one_mul])

end SharedHelpers

section FiniteHorizonAbstraction

variable {S Shat A : Type*} [Fintype S] [Fintype Shat] [DecidableEq Shat] (ψ : S → Shat)
  (w : S → ℝ) (hw : IsMDPStateWeight ψ w) (feas : ℕ → S → Finset A)
  (hfeas : ∀ t s, (feas t s).Nonempty) (absFeas : ℕ → Shat → Finset A)
  (habsFeas : ∀ t sHat, (absFeas t sHat).Nonempty) (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)

private lemma abs_fhQ_step_of_value_bound (N : ℕ)
    (hfeas_compat : ∀ t < N, ∀ s, feas t s = absFeas t (ψ s)) {t : ℕ} (ht : t < N)
    {v : S → ℝ} {vHat : Shat → ℝ} {εt Bnext : ℝ} (hv : ∀ s : S, |vHat (ψ s) - v s| ≤ Bnext)
    (hq : ∀ s₁ s₂, ψ s₁ = ψ s₂ → ∀ a ∈ feas t s₁,
      |fhActionVal P r t v s₁ a - fhActionVal P r t v s₂ a| ≤ εt)
    (s : S) {a : A} (ha : a ∈ feas t s) :
    |fhActionVal (fun k ↦ abstractStatePMF ψ w hw (P k))
        (fun k ↦ abstractStateReward ψ w (r k)) t vHat (ψ s) a -
      fhActionVal P r t v s a| ≤ εt + Bnext := by
  rw [fhActionVal_abstractState, show fhActionVal P r t v s a =
      ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ ψ s₁ = ψ s), w s₁ * fhActionVal P r t v s a by
    rw [← Finset.sum_mul, hw.sum_eq_one (ψ s), one_mul], ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]; refine abs_fiber_weighted_sum_le ψ w hw (ψ s) fun s₁ hs₁ ↦ ?_
  have ha₁ : a ∈ feas t s₁ := by rw [hfeas_compat t ht s₁, hs₁, ← hfeas_compat t ht s]; exact ha
  have h1 : |fhActionVal P r t (fun s' ↦ vHat (ψ s')) s₁ a - fhActionVal P r t v s₁ a| ≤
      Bnext := by
    rw [show fhActionVal P r t (fun s' ↦ vHat (ψ s')) s₁ a - fhActionVal P r t v s₁ a =
        ∑ s' : S, (P t s₁ a s').toReal * (vHat (ψ s') - v s') by
      simp only [fhActionVal_def, mul_sub, Finset.sum_sub_distrib]; ring]
    exact abs_pmf_sum_mul_le (P t s₁ a) hv
  rw [show fhActionVal P r t (fun s' ↦ vHat (ψ s')) s₁ a - fhActionVal P r t v s a =
    (fhActionVal P r t (fun s' ↦ vHat (ψ s')) s₁ a - fhActionVal P r t v s₁ a) +
      (fhActionVal P r t v s₁ a - fhActionVal P r t v s a) by ring]
  exact (abs_add_le _ _).trans (by linarith [hq s₁ s hs₁ a ha₁])

private lemma sup'_congr_set {α : Type*} {s₁ s₂ : Finset α} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty)
    (heq : s₁ = s₂) (f : α → ℝ) : s₁.sup' h₁ f = s₂.sup' h₂ f := by subst heq; rfl

/-- Finite-horizon Abel–Hershkowitz–Littman optimal state-value approximation bound under uniform
stagewise $Q^*$-error tolerances `ε k` and terminal tolerance `εN`. -/
theorem abs_abstractFhOptValue_sub_groundFhOptValue_le (rN : S → ℝ) (rNHat : Shat → ℝ) (N : ℕ)
    (hfeas_compat : ∀ t < N, ∀ s, feas t s = absFeas t (ψ s)) {ε : ℕ → ℝ}
    (hεnn : ∀ k < N, 0 ≤ ε k) {εN : ℝ} (hεNnn : 0 ≤ εN) (hrN : ∀ s : S, |rNHat (ψ s) - rN s| ≤ εN)
    (hQ_close : ∀ t < N, ∀ s₁ s₂, ψ s₁ = ψ s₂ → ∀ a ∈ feas t s₁,
      |fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s₁ a -
        fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s₂ a| ≤ ε t)
    {t : ℕ} (ht : t ≤ N) (s : S) :
    |fhOptValue absFeas habsFeas (fun k ↦ abstractStatePMF ψ w hw (P k))
        (fun k ↦ abstractStateReward ψ w (r k)) rNHat N t (ψ s) -
      fhOptValue feas hfeas P r rN N t s| ≤ εN + ∑ k ∈ Finset.Ico t N, ε k := by
  let PHat := fun k ↦ abstractStatePMF ψ w hw (P k)
  let rHat := fun k ↦ abstractStateReward ψ w (r k)
  let D : ℕ → S → ℝ := fun j x ↦
    fhOptValue absFeas habsFeas PHat rHat rNHat N j (ψ x) - fhOptValue feas hfeas P r rN N j x
  have hnorm : ‖D t‖ ≤ εN + ∑ k ∈ Finset.Ico t N, ε k := by
    refine nat_le_backward_ind
      (P := fun j ↦ ‖D j‖ ≤ εN + ∑ k ∈ Finset.Ico j N, ε k) N ?_ (fun j hj ih ↦ ?_) ht
    · rw [Finset.Ico_self, Finset.sum_empty, add_zero]
      refine (pi_norm_le_iff_of_nonneg hεNnn).mpr fun x ↦ ?_
      dsimp only [D]; rw [Real.norm_eq_abs, fhOptValue_terminal, fhOptValue_terminal]; exact hrN x
    · refine (pi_norm_le_iff_of_nonneg (add_nonneg hεNnn (Finset.sum_nonneg fun k hk ↦
        hεnn k (Finset.mem_Ico.mp hk).2))).mpr fun x ↦ ?_
      dsimp only [D]; rw [Real.norm_eq_abs, fhOptValue_step absFeas habsFeas PHat rHat rNHat N hj,
        fhOptValue_step feas hfeas P r rN N hj, fhOptBellmanOp_apply, fhOptBellmanOp_apply,
        sup'_congr_set (habsFeas j (ψ x)) (hfeas j x) (hfeas_compat j hj x).symm,
        Finset.sum_eq_sum_Ico_succ_bot hj]
      have hnext : ∀ y : S, |D (j + 1) y| ≤ εN + ∑ k ∈ Finset.Ico (j + 1) N, ε k := fun y ↦ by
        have hy := norm_le_pi_norm (D (j + 1)) y; rw [Real.norm_eq_abs] at hy; exact hy.trans ih
      exact (abs_sup'_sub_sup'_le (feas j x) (hfeas j x) _ _ fun a ha ↦
        abs_fhQ_step_of_value_bound ψ w hw feas absFeas P r N hfeas_compat hj hnext
          (hQ_close j hj) x ha).trans_eq (by ring)
  have hs := norm_le_pi_norm (D t) s; rw [Real.norm_eq_abs] at hs; exact hs.trans hnorm

/-- Finite-horizon Abel–Hershkowitz–Littman $Q^*$-value approximation bound at every stage
`t < N` and feasible action `a ∈ feas t s`. -/
theorem abs_abstractFhQ_sub_groundFhQ_le (rN : S → ℝ) (rNHat : Shat → ℝ) (N : ℕ)
    (hfeas_compat : ∀ t < N, ∀ s, feas t s = absFeas t (ψ s)) {ε : ℕ → ℝ}
    (hεnn : ∀ k < N, 0 ≤ ε k) {εN : ℝ} (hεNnn : 0 ≤ εN) (hrN : ∀ s : S, |rNHat (ψ s) - rN s| ≤ εN)
    (hQ_close : ∀ t < N, ∀ s₁ s₂, ψ s₁ = ψ s₂ → ∀ a ∈ feas t s₁,
      |fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s₁ a -
        fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s₂ a| ≤ ε t)
    {t : ℕ} (ht : t < N) (s : S) {a : A} (ha : a ∈ feas t s) :
    |fhActionVal (fun k ↦ abstractStatePMF ψ w hw (P k))
        (fun k ↦ abstractStateReward ψ w (r k)) t
        (fhOptValue absFeas habsFeas (fun k ↦ abstractStatePMF ψ w hw (P k))
          (fun k ↦ abstractStateReward ψ w (r k)) rNHat N (t + 1)) (ψ s) a -
      fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s a| ≤
      εN + ∑ k ∈ Finset.Ico t N, ε k := by
  have hnext := fun x ↦ abs_abstractFhOptValue_sub_groundFhOptValue_le ψ w hw feas hfeas
    absFeas habsFeas P r rN rNHat N hfeas_compat hεnn hεNnn hrN hQ_close (Nat.succ_le_of_lt ht) x
  rw [Finset.sum_eq_sum_Ico_succ_bot ht]; exact (abs_fhQ_step_of_value_bound ψ w hw feas absFeas
    P r N hfeas_compat ht hnext (hQ_close t ht) s ha).trans_eq (by ring)

/-- Lifting any stagewise Bellman-greedy abstract policy produces a feasible ground policy whenever
feasible action sets agree on fibers (`feas t s = absFeas t (ψ s)` for `t < N`). -/
theorem isFhFeasiblePolicy_liftAbstractFhPolicy (rNHat : Shat → ℝ) (N : ℕ)
    (hfeas_compat : ∀ t < N, ∀ s, feas t s = absFeas t (ψ s)) {πHat : ℕ → Shat → A}
    (hπHat : IsFhGreedyPolicy absFeas habsFeas (fun k ↦ abstractStatePMF ψ w hw (P k))
      (fun k ↦ abstractStateReward ψ w (r k)) rNHat N πHat) :
    IsFhFeasiblePolicy feas N (liftAbstractFhPolicy ψ πHat) := by
  intro t ht s; rw [hfeas_compat t ht s, liftAbstractFhPolicy_apply]; exact (hπHat t ht).1 (ψ s)

/-- Finite-horizon Abel–Hershkowitz–Littman suboptimality bound for a lifted greedy policy from a
weighted $Q^*$-uniform state abstraction. -/
theorem fhOptValue_sub_liftedGreedy_le (rN : S → ℝ) (rNHat : Shat → ℝ) (N : ℕ)
    (hfeas_compat : ∀ t < N, ∀ s, feas t s = absFeas t (ψ s)) {ε : ℕ → ℝ}
    (hεnn : ∀ k < N, 0 ≤ ε k) {εN : ℝ} (hεNnn : 0 ≤ εN) (hrN : ∀ s : S, |rNHat (ψ s) - rN s| ≤ εN)
    (hQ_close : ∀ t < N, ∀ s₁ s₂, ψ s₁ = ψ s₂ → ∀ a ∈ feas t s₁,
      |fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s₁ a -
        fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s₂ a| ≤ ε t)
    {πHat : ℕ → Shat → A}
    (hπHat : IsFhGreedyPolicy absFeas habsFeas (fun k ↦ abstractStatePMF ψ w hw (P k))
      (fun k ↦ abstractStateReward ψ w (r k)) rNHat N πHat)
    {t : ℕ} (ht : t ≤ N) (s : S) :
    0 ≤ fhOptValue feas hfeas P r rN N t s -
        fhPolicyValue P r rN N (liftAbstractFhPolicy ψ πHat) t s ∧
      fhOptValue feas hfeas P r rN N t s -
          fhPolicyValue P r rN N (liftAbstractFhPolicy ψ πHat) t s ≤
        2 * ∑ k ∈ Finset.Ico t N, (εN + ∑ j ∈ Finset.Ico k N, ε j) := by
  let πGA := liftAbstractFhPolicy ψ πHat
  have hfeasπ := isFhFeasiblePolicy_liftAbstractFhPolicy ψ w hw feas absFeas habsFeas P r rNHat N
    hfeas_compat hπHat
  let B : ℕ → ℝ := fun k ↦ 2 * (εN + ∑ j ∈ Finset.Ico k N, ε j)
  have hB : ∀ k < N,
      ‖fhOptBellmanOp feas hfeas P r k (fhOptValue feas hfeas P r rN N (k + 1)) -
        fhPolicyBellmanOp P r k (πGA k) (fhOptValue feas hfeas P r rN N (k + 1))‖ ≤ B k := by
    intro k hk
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (add_nonneg hεNnn
      (Finset.sum_nonneg fun j hj ↦ hεnn j (Finset.mem_Ico.mp hj).2)))).mpr fun x ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, fhPolicyBellmanOp_apply]
    have hge := fhActionVal_le_fhOptBellmanOp feas hfeas P r k
      (fhOptValue feas hfeas P r rN N (k + 1)) x (hfeasπ k hk x)
    obtain ⟨aStar, haStar, hmax⟩ := Finset.exists_mem_eq_sup' (hfeas k x)
      (fun a ↦ fhActionVal P r k (fhOptValue feas hfeas P r rN N (k + 1)) x a)
    have h1 := (abs_le.mp (abs_abstractFhQ_sub_groundFhQ_le ψ w hw feas hfeas absFeas habsFeas
      P r rN rNHat N hfeas_compat hεnn hεNnn hrN hQ_close hk x haStar)).1
    have h2 := (abs_le.mp (abs_abstractFhQ_sub_groundFhQ_le ψ w hw feas hfeas absFeas habsFeas
      P r rN rNHat N hfeas_compat hεnn hεNnn hrN hQ_close hk x (hfeasπ k hk x))).2
    have hstg := ((isFhStageGreedy_iff_forall absFeas habsFeas _ _).mp (hπHat k hk)).2
      (ψ x) aStar (by rw [← hfeas_compat k hk x]; exact haStar)
    rw [abs_of_nonneg (sub_nonneg.mpr hge), fhOptBellmanOp_apply, hmax]
    rw [liftAbstractFhPolicy_apply] at h2 ⊢
    linarith
  have hres := fhOptValue_sub_fhPolicyValue_le P r feas hfeas rN N hfeasπ hB ht s
  exact ⟨hres.1, hres.2.trans_eq (by simp only [B, ← Finset.mul_sum])⟩

private lemma two_mul_sum_Ico_sub_eq (t N : ℕ) (ht : t ≤ N) :
    2 * ∑ k ∈ Finset.Ico t N, ((N - k : ℕ) : ℝ) = (N - t : ℝ) * ((N - t : ℝ) + 1) := by
  refine nat_le_backward_ind
    (P := fun j ↦ 2 * ∑ k ∈ Finset.Ico j N, ((N - k : ℕ) : ℝ) =
      (N - j : ℝ) * ((N - j : ℝ) + 1)) N (by simp) (fun j hj ih ↦ ?_) ht
  rw [Finset.sum_eq_sum_Ico_succ_bot hj, mul_add, ih, Nat.cast_sub hj.le,
    show (N : ℝ) - ((j + 1 : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) - 1 by push_cast; ring]; ring

/-- Constant-tolerance finite-horizon suboptimality bound: with zero terminal rewards and uniform
$Q^*$-error bound `ε₀ ≥ 0`, lifting an abstract greedy policy incurs at most
`(N - t)(N - t + 1) ε₀` suboptimality from stage `t ≤ N`. -/
theorem fhOptValue_sub_liftedGreedy_const_le (N : ℕ)
    (hfeas_compat : ∀ t < N, ∀ s, feas t s = absFeas t (ψ s)) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hQ_close : ∀ t < N, ∀ s₁ s₂, ψ s₁ = ψ s₂ → ∀ a ∈ feas t s₁,
      |fhActionVal P r t (fhOptValue feas hfeas P r 0 N (t + 1)) s₁ a -
        fhActionVal P r t (fhOptValue feas hfeas P r 0 N (t + 1)) s₂ a| ≤ ε₀)
    {πHat : ℕ → Shat → A}
    (hπHat : IsFhGreedyPolicy absFeas habsFeas (fun k ↦ abstractStatePMF ψ w hw (P k))
      (fun k ↦ abstractStateReward ψ w (r k)) 0 N πHat) {t : ℕ} (ht : t ≤ N) (s : S) :
    0 ≤ fhOptValue feas hfeas P r 0 N t s -
        fhPolicyValue P r 0 N (liftAbstractFhPolicy ψ πHat) t s ∧
      fhOptValue feas hfeas P r 0 N t s -
          fhPolicyValue P r 0 N (liftAbstractFhPolicy ψ πHat) t s ≤
        ((N - t : ℝ) * ((N - t : ℝ) + 1)) * ε₀ := by
  have hmain := fhOptValue_sub_liftedGreedy_le ψ w hw feas hfeas absFeas habsFeas P r 0 0 N
    hfeas_compat (fun _ _ ↦ hε₀) le_rfl (fun _ ↦ by simp) hQ_close hπHat ht s
  refine ⟨hmain.1, hmain.2.trans_eq ?_⟩
  rw [show ∑ k ∈ Finset.Ico t N, ((0 : ℝ) + ∑ _j ∈ Finset.Ico k N, ε₀) =
      (∑ k ∈ Finset.Ico t N, ((N - k : ℕ) : ℝ)) * ε₀ by
    simp only [zero_add, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.sum_mul],
    ← mul_assoc, two_mul_sum_Ico_sub_eq t N ht]

end FiniteHorizonAbstraction

/-! ### Discounted Infinite-Horizon Abel-Hershkowitz-Littman Theorem -/

section DiscountedAbstraction

variable {S Shat A : Type*} [Fintype S] [Fintype Shat] [DecidableEq Shat] [Fintype A] [Nonempty A]
  (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w) (P : S → A → PMF S) (r : S → A → ℝ)

omit [Fintype A] [Nonempty A] in
private lemma abs_bellmanQ_step_of_value_bound {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {v : S → ℝ} {vHat : Shat → ℝ} {ε Δ : ℝ} (hv : ∀ s : S, |vHat (ψ s) - v s| ≤ Δ)
    (hq : ∀ s₁ s₂ a, ψ s₁ = ψ s₂ →
      |bellmanActionVal P r γ v s₁ a - bellmanActionVal P r γ v s₂ a| ≤ ε)
    (s : S) (a : A) :
    |bellmanActionVal (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) γ vHat (ψ s) a -
      bellmanActionVal P r γ v s a| ≤ γ * Δ + ε := by
  rw [bellmanActionVal_abstractState, show bellmanActionVal P r γ v s a =
      ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ ψ s₁ = ψ s), w s₁ * bellmanActionVal P r γ v s a by
    rw [← Finset.sum_mul, hw.sum_eq_one (ψ s), one_mul], ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]; refine abs_fiber_weighted_sum_le ψ w hw (ψ s) fun s₁ hs₁ ↦ ?_
  have h1 : |bellmanActionVal P r γ (fun s' ↦ vHat (ψ s')) s₁ a -
      bellmanActionVal P r γ v s₁ a| ≤ γ * Δ := by
    rw [show bellmanActionVal P r γ (fun s' ↦ vHat (ψ s')) s₁ a -
        bellmanActionVal P r γ v s₁ a =
        γ * ∑ s' : S, (P s₁ a s').toReal * (vHat (ψ s') - v s') by
      simp only [bellmanActionVal_def, mul_sub, Finset.sum_sub_distrib]; ring,
      abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (abs_pmf_sum_mul_le (P s₁ a) hv) hγ₀
  rw [show bellmanActionVal P r γ (fun s' ↦ vHat (ψ s')) s₁ a - bellmanActionVal P r γ v s a =
    (bellmanActionVal P r γ (fun s' ↦ vHat (ψ s')) s₁ a - bellmanActionVal P r γ v s₁ a) +
      (bellmanActionVal P r γ v s₁ a - bellmanActionVal P r γ v s a) by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 (hq s₁ s a hs₁))

/-- Infinite-horizon discounted Abel–Hershkowitz–Littman optimal state-value approximation bound:
if ground optimal $Q^*$-values vary by at most `ε` within each `ψ`-fiber, then
`|V̂^*(ψ s) - V^*(s)| ≤ ε / (1 - γ)`. -/
theorem abs_abstractOptValue_sub_groundOptValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hQ_close : ∀ s₁ s₂ a, ψ s₁ = ψ s₂ →
      |bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₁ a -
        bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₂ a| ≤ ε) (s : S) :
    |optValue (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) hγ₀ hγ₁ (ψ s) -
      optValue P r hγ₀ hγ₁ s| ≤ ε / (1 - γ) := by
  let PHat := abstractStatePMF ψ w hw P; let rHat := abstractStateReward ψ w r
  let diff : S → ℝ := fun x ↦ optValue PHat rHat hγ₀ hγ₁ (ψ x) - optValue P r hγ₀ hγ₁ x
  have hnorm_le : ‖diff‖ ≤ γ * ‖diff‖ + ε := by
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hγ₀ (norm_nonneg diff)) hε)).mpr
      fun x ↦ ?_
    rw [Real.norm_eq_abs]; dsimp only [diff]
    rw [congr_fun (optBellmanOp_optValue PHat rHat hγ₀ hγ₁).symm (ψ x),
      congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁).symm x, optBellmanOp_apply,
      optBellmanOp_apply]
    refine abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _ fun a _ ↦
      abs_bellmanQ_step_of_value_bound ψ w hw P r hγ₀ (fun y ↦ ?_) hQ_close x a
    have hy := norm_le_pi_norm diff y; rwa [Real.norm_eq_abs] at hy
  have hnorm : ‖diff‖ ≤ ε / (1 - γ) := by rw [le_div_iff₀ (sub_pos.mpr hγ₁)]; linarith
  have hs := norm_le_pi_norm diff s; rw [Real.norm_eq_abs] at hs; exact hs.trans hnorm

/-- Infinite-horizon discounted Abel–Hershkowitz–Littman optimal $Q$-value approximation bound:
under `ε`-uniformity of $Q^*$ on `ψ`-fibers, `|Q̂^*(ψ s, a) - Q^*(s, a)| ≤ ε / (1 - γ)`. -/
theorem abs_abstractOptQ_sub_groundOptQ_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ε : ℝ}
    (hε : 0 ≤ ε) (hQ_close : ∀ s₁ s₂ a, ψ s₁ = ψ s₂ →
      |bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₁ a -
        bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₂ a| ≤ ε) (s : S) (a : A) :
    |bellmanActionVal (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) γ
        (optValue (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) hγ₀ hγ₁) (ψ s) a -
      bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a| ≤ ε / (1 - γ) := by
  have hstep := abs_bellmanQ_step_of_value_bound ψ w hw P r hγ₀
    (abs_abstractOptValue_sub_groundOptValue_le ψ w hw P r hγ₀ hγ₁ hε hQ_close) hQ_close s a
  refine hstep.trans_eq ?_; field_simp [(sub_pos.mpr hγ₁).ne']; ring

/-- Infinite-horizon discounted Abel–Hershkowitz–Littman suboptimality theorem (Abel,
Hershkowitz, and Littman, 2016, Theorem 2): lifting any greedy policy `dHat` of a weighted
$Q^*$-uniform abstract MDP yields `0 ≤ V^*(s) - v^{dHat ∘ ψ}(s) ≤ 2 ε / (1 - γ)^2`. -/
theorem optValue_sub_liftedGreedy_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ε : ℝ}
    (hε : 0 ≤ ε) (hQ_close : ∀ s₁ s₂ a, ψ s₁ = ψ s₂ →
      |bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₁ a -
        bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₂ a| ≤ ε) {dHat : Shat → A}
    (hdHat : IsGreedyPolicy (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) γ
      (optValue (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) hγ₀ hγ₁) dHat) (s : S) :
    0 ≤ optValue P r hγ₀ hγ₁ s -
        policyValue P r hγ₀ hγ₁ (liftAbstractPolicy ψ dHat) s ∧
      optValue P r hγ₀ hγ₁ s -
          policyValue P r hγ₀ hγ₁ (liftAbstractPolicy ψ dHat) s ≤
        2 * ε / (1 - γ) ^ 2 := by
  let πGA := liftAbstractPolicy ψ dHat
  refine ⟨sub_nonneg.mpr (policyValue_le_optValue P r hγ₀ hγ₁ πGA s), ?_⟩
  let Vstar := optValue P r hγ₀ hγ₁
  have hstep : ∀ x : S, Vstar x - policyBellmanOp P r γ πGA Vstar x ≤ 2 * ε / (1 - γ) := by
    intro x; let aStar := greedyPolicy P r γ Vstar x
    have hVstar : Vstar x = bellmanActionVal P r γ Vstar x aStar := by
      dsimp only [Vstar, aStar]; rw [congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁).symm x,
        optBellmanOp_apply, bellmanActionVal_greedyPolicy]
    have h1 := (abs_le.mp (abs_abstractOptQ_sub_groundOptQ_le ψ w hw P r hγ₀ hγ₁ hε hQ_close x
      aStar)).1
    have h2 := (abs_le.mp (abs_abstractOptQ_sub_groundOptQ_le ψ w hw P r hγ₀ hγ₁ hε hQ_close x
      (πGA x))).2
    have hd_max := (isGreedyPolicy_iff_forall.mp hdHat) (ψ x) aStar
    rw [policyBellmanOp_apply, hVstar]; dsimp only [Vstar, πGA] at h1 h2 hd_max ⊢
    rw [liftAbstractPolicy_apply] at h2 ⊢
    linarith [(by ring : ε / (1 - γ) + ε / (1 - γ) = 2 * ε / (1 - γ))]
  let c : ℝ := 2 * ε / (1 - γ) ^ 2
  have hsub : Vstar + Function.const S (-c) ≤
      policyBellmanOp P r γ πGA (Vstar + Function.const S (-c)) := by
    intro x; rw [policyBellmanOp_add_const, Pi.add_apply, Pi.add_apply, Function.const_apply,
      Function.const_apply]
    linarith [hstep x,
      (by dsimp only [c]; field_simp [(sub_pos.mpr hγ₁).ne'] : (1 - γ) * c = 2 * ε / (1 - γ))]
  have hle := le_policyValue_of_le_policyBellmanOp P r hγ₀ hγ₁ πGA hsub s
  rw [Pi.add_apply, Function.const_apply] at hle; linarith

end DiscountedAbstraction

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma bellmanActionVal_pure {S A : Type*} [Fintype S]
    (r : S → A → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    bellmanActionVal (fun x _ ↦ PMF.pure x) r γ v s a = r s a + γ * v s := by
  classical
  rw [bellmanActionVal_def]; simp [PMF.pure_apply, apply_ite ENNReal.toReal]

private lemma abstractStatePMF_pure {S Shat A : Type*} [Fintype S]
    [DecidableEq Shat] (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w)
    (sHat : Shat) (a : A) :
    abstractStatePMF ψ w hw (fun s _ ↦ PMF.pure s) sHat a = PMF.pure sHat := by
  classical
  ext sHat'; rw [abstractStatePMF_apply_eq_sum, PMF.pure_apply]
  have hterm : ∀ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), ENNReal.ofReal (w s) *
      ∑ s' ∈ Finset.univ.filter (fun s' ↦ ψ s' = sHat'), (PMF.pure s : PMF S) s' =
      if sHat' = sHat then ENNReal.ofReal (w s) else 0 := fun s hs ↦ by
    have hs_eq : ψ s = sHat := (Finset.mem_filter.mp hs).2
    by_cases h : sHat' = sHat
    · subst h; rw [Finset.sum_eq_single_of_mem s (Finset.mem_filter.mpr
        ⟨Finset.mem_univ s, hs_eq⟩) fun _ _ hne ↦ by simp [PMF.pure_apply, hne]]
      simp [PMF.pure_apply]
    · simp only [h, ↓reduceIte, mul_eq_zero]; right; refine Finset.sum_eq_zero fun s' hs' ↦ ?_
      simp only [PMF.pure_apply]; split_ifs with heq
      · exact absurd ((heq ▸ (Finset.mem_filter.mp hs').2).symm.trans hs_eq) h
      · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases h : sHat' = sHat <;> simp [h, sum_ofReal_fiber_eq_one ψ w hw sHat]

private lemma sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by fin_cases a <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

private lemma pure_fin_three_weight (w : Fin 3 → ℝ) (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1)
    (hw2 : 0 ≤ w 2) (h01 : w 0 + w 1 = 1) (h2 : w 2 = 1) :
    IsMDPStateWeight (fun s : Fin 3 ↦ if s = 2 then (1 : Fin 2) else 0) w := by
  refine ⟨fun s ↦ by fin_cases s <;> assumption, fun sHat ↦ ?_⟩
  fin_cases sHat <;> simp [Fin.sum_univ_three, Finset.sum_filter] <;> linarith

private lemma pure_fin_three_optValue {r : Fin 3 → Fin 2 → ℝ} {v : Fin 3 → ℝ}
    {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1}
    (hv : ∀ s : Fin 3, max (r s 0 + 1 / 2 * v s) (r s 1 + 1 / 2 * v s) = v s) :
    v = optValue (fun s _ ↦ PMF.pure s) r hγ₀ hγ₁ := by
  refine optValue_unique _ _ hγ₀ hγ₁ ?_; ext s
  rw [optBellmanOp_apply, sup'_fin_two, bellmanActionVal_pure, bellmanActionVal_pure]; exact hv s

private lemma pure_fin_three_abstract (ψ : Fin 3 → Fin 2) (w : Fin 3 → ℝ)
    (hw : IsMDPStateWeight ψ w) (r : Fin 3 → Fin 2 → ℝ) (vHat : Fin 2 → ℝ)
    (dHat : Fin 2 → Fin 2) (hγ₀ : (0 : ℝ) ≤ 1 / 2) (hγ₁ : (1 / 2 : ℝ) < 1)
    (hv : ∀ sHat : Fin 2, max (abstractStateReward ψ w r sHat 0 + 1 / 2 * vHat sHat)
      (abstractStateReward ψ w r sHat 1 + 1 / 2 * vHat sHat) = vHat sHat)
    (hd : ∀ sHat a, abstractStateReward ψ w r sHat a + 1 / 2 * vHat sHat ≤
      abstractStateReward ψ w r sHat (dHat sHat) + 1 / 2 * vHat sHat) :
    IsGreedyPolicy (abstractStatePMF ψ w hw fun s _ ↦ PMF.pure s)
      (abstractStateReward ψ w r) (1 / 2)
      (optValue (abstractStatePMF ψ w hw fun s _ ↦ PMF.pure s)
        (abstractStateReward ψ w r) hγ₀ hγ₁) dHat := by
  have hPHat : abstractStatePMF ψ w hw (fun (s : Fin 3) (_ : Fin 2) ↦ PMF.pure s) =
      fun sHat _ ↦ PMF.pure sHat := by ext s a s'; rw [abstractStatePMF_pure]
  rw [← optValue_unique _ _ hγ₀ hγ₁ (v := vHat) (by ext sHat; rw [optBellmanOp_apply,
    sup'_fin_two, hPHat, bellmanActionVal_pure, bellmanActionVal_pure]; exact hv sHat),
    isGreedyPolicy_iff_forall]
  intro sHat a; simp_rw [hPHat, bellmanActionVal_pure]; exact hd sHat a

private lemma pure_fin_three_policyValue (r : Fin 3 → Fin 2 → ℝ) (d : Fin 3 → Fin 2)
    {v : Fin 3 → ℝ} {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1}
    (hv : ∀ s : Fin 3, r s (d s) + 1 / 2 * v s = v s) :
    v = policyValue (fun s _ ↦ PMF.pure s) r hγ₀ hγ₁ d := by
  refine policyValue_unique _ _ hγ₀ hγ₁ _ ?_; ext s
  rw [policyBellmanOp_apply, bellmanActionVal_pure]; exact hv s

/-- Nontrivial `Fin 3 → Fin 2` state-abstraction witness with `ψ 0 = ψ 1 = 0`, `ψ 2 = 1`,
`ε > 0`, and strict suboptimality `0 < V^*(0) - v^{dHat ∘ ψ}(0) ≤ 2 ε / (1 - γ)^2`. -/
theorem exists_nontrivial_stateAbstraction_fin_three :
    ∃ (ψ : Fin 3 → Fin 2) (w : Fin 3 → ℝ) (hw : IsMDPStateWeight ψ w)
      (P : Fin 3 → Fin 2 → PMF (Fin 3)) (r : Fin 3 → Fin 2 → ℝ)
      (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ε : ℝ) (dHat : Fin 2 → Fin 2),
      0 < ε ∧ ψ 0 = 0 ∧ ψ 1 = 0 ∧ ψ 2 = 1 ∧
      (∀ s₁ s₂ a, ψ s₁ = ψ s₂ →
        |bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₁ a -
          bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₂ a| ≤ ε) ∧
      IsGreedyPolicy (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) γ
        (optValue (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) hγ₀ hγ₁) dHat ∧
      ∃ s : Fin 3,
        0 < optValue P r hγ₀ hγ₁ s - policyValue P r hγ₀ hγ₁ (liftAbstractPolicy ψ dHat) s ∧
        optValue P r hγ₀ hγ₁ s - policyValue P r hγ₀ hγ₁ (liftAbstractPolicy ψ dHat) s ≤
          2 * ε / (1 - γ) ^ 2 := by
  let ψ : Fin 3 → Fin 2 := fun s ↦ if s = 2 then 1 else 0
  let w : Fin 3 → ℝ := fun s ↦ if s = 2 then 1 else 1 / 2
  have hw := pure_fin_three_weight w (by norm_num [w]) (by norm_num [w]) (by norm_num [w])
    (by norm_num [w]) (by norm_num [w])
  let P : Fin 3 → Fin 2 → PMF (Fin 3) := fun s _ ↦ PMF.pure s
  let r : Fin 3 → Fin 2 → ℝ := fun s a ↦
    if s = 0 then (if a = 0 then 1 / 2 else 0) else if s = 1 then (if a = 1 then 1 else 0) else 0
  have hγ : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  let ε : ℝ := 3 / 2; let Vstar : Fin 3 → ℝ := fun s ↦ if s = 0 then 1 else if s = 1 then 2 else 0
  have hVstar : Vstar = optValue P r hγ.1 hγ.2 :=
    pure_fin_three_optValue fun s ↦ by fin_cases s <;> norm_num [r, Vstar]
  let VhatStar : Fin 2 → ℝ := fun sHat ↦ if sHat = 0 then 1 else 0
  let dHat : Fin 2 → Fin 2 := fun sHat ↦ if sHat = 0 then 1 else 0
  have hdHat := pure_fin_three_abstract ψ w hw r VhatStar dHat hγ.1 hγ.2
    (fun sHat ↦ by simp only [abstractStateReward_apply, Fin.sum_univ_three, Finset.sum_filter]
                   fin_cases sHat <;> norm_num [ψ, w, r, VhatStar])
    (fun sHat a ↦ by simp only [abstractStateReward_apply, Fin.sum_univ_three, Finset.sum_filter]
                     fin_cases sHat <;> fin_cases a <;> norm_num [ψ, w, r, VhatStar, dHat])
  have hQ_close : ∀ s₁ s₂ a, ψ s₁ = ψ s₂ →
      |bellmanActionVal P r (1 / 2) (optValue P r hγ.1 hγ.2) s₁ a -
        bellmanActionVal P r (1 / 2) (optValue P r hγ.1 hγ.2) s₂ a| ≤ ε := by
    intro s₁ s₂ a hψ; rw [← hVstar]; simp only [P, bellmanActionVal_pure]
    fin_cases s₁ <;> fin_cases s₂ <;> fin_cases a <;>
      first | (simp [ψ] at hψ; done) | (simp [r, Vstar, ε]; norm_num)
  have hvπ : (fun s : Fin 3 ↦ if s = 1 then (2 : ℝ) else 0) =
      policyValue P r hγ.1 hγ.2 (liftAbstractPolicy ψ dHat) :=
    pure_fin_three_policyValue r _ fun s ↦ by
      rw [liftAbstractPolicy_apply]; fin_cases s <;> norm_num [ψ, dHat, r]
  refine ⟨ψ, w, hw, P, r, 1 / 2, hγ.1, hγ.2, ε, dHat, by norm_num [ε], rfl, rfl, rfl,
    hQ_close, hdHat, 0, ?_⟩
  rw [← hVstar, ← hvπ]; norm_num [Vstar, ε]

/-- Sharpness counterexample: if $Q^*$-closeness fails on a fiber—even while $V^*$ is identically
constant on every fiber—the lifted greedy policy of a weighted abstraction can violate
$V^*(s) - v^{\hat{d} \circ \psi}(s) \le 2 \varepsilon / (1 - \gamma)^2$. -/
theorem exists_not_suboptimal_bound_without_qStar_close :
    ∃ (ψ : Fin 3 → Fin 2) (w : Fin 3 → ℝ) (hw : IsMDPStateWeight ψ w)
      (P : Fin 3 → Fin 2 → PMF (Fin 3)) (r : Fin 3 → Fin 2 → ℝ)
      (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ε : ℝ) (dHat : Fin 2 → Fin 2),
      0 < ε ∧
      (∀ s₁ s₂, ψ s₁ = ψ s₂ → |optValue P r hγ₀ hγ₁ s₁ - optValue P r hγ₀ hγ₁ s₂| ≤ ε) ∧
      IsGreedyPolicy (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) γ
        (optValue (abstractStatePMF ψ w hw P) (abstractStateReward ψ w r) hγ₀ hγ₁) dHat ∧
      ¬ (∀ s₁ s₂ a, ψ s₁ = ψ s₂ →
        |bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₁ a -
          bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s₂ a| ≤ ε) ∧
      ∃ s : Fin 3,
        2 * ε / (1 - γ) ^ 2 <
          optValue P r hγ₀ hγ₁ s - policyValue P r hγ₀ hγ₁ (liftAbstractPolicy ψ dHat) s := by
  let ψ : Fin 3 → Fin 2 := fun s ↦ if s = 2 then 1 else 0
  let w : Fin 3 → ℝ := fun s ↦ if s = 0 then 1 / 4 else if s = 1 then 3 / 4 else 1
  have hw := pure_fin_three_weight w (by norm_num [w]) (by norm_num [w]) (by norm_num [w])
    (by norm_num [w]) (by norm_num [w])
  let P : Fin 3 → Fin 2 → PMF (Fin 3) := fun s _ ↦ PMF.pure s
  let r : Fin 3 → Fin 2 → ℝ := fun s a ↦
    if s = 0 then (if a = 0 then 1 else 0) else if s = 1 then (if a = 1 then 1 else 0) else 0
  have hγ : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  let ε : ℝ := 1 / 8; let Vstar : Fin 3 → ℝ := fun s ↦ if s = 2 then 0 else 2
  have hVstar : Vstar = optValue P r hγ.1 hγ.2 :=
    pure_fin_three_optValue fun s ↦ by fin_cases s <;> norm_num [r, Vstar]
  have hV_close : ∀ s₁ s₂, ψ s₁ = ψ s₂ →
      |optValue P r hγ.1 hγ.2 s₁ - optValue P r hγ.1 hγ.2 s₂| ≤ ε := by
    intro s₁ s₂ hψ; rw [← hVstar]
    fin_cases s₁ <;> fin_cases s₂ <;> first | (simp [ψ] at hψ; done) | simp [Vstar, ε]
  let VhatStar : Fin 2 → ℝ := fun sHat ↦ if sHat = 0 then 3 / 2 else 0
  let dHat : Fin 2 → Fin 2 := fun sHat ↦ if sHat = 0 then 1 else 0
  have hdHat := pure_fin_three_abstract ψ w hw r VhatStar dHat hγ.1 hγ.2
    (fun sHat ↦ by simp only [abstractStateReward_apply, Fin.sum_univ_three, Finset.sum_filter]
                   fin_cases sHat <;> norm_num [ψ, w, r, VhatStar])
    (fun sHat a ↦ by simp only [abstractStateReward_apply, Fin.sum_univ_three, Finset.sum_filter]
                     fin_cases sHat <;> fin_cases a <;> norm_num [ψ, w, r, VhatStar, dHat])
  have hnotQ : ¬ (∀ s₁ s₂ a, ψ s₁ = ψ s₂ →
      |bellmanActionVal P r (1 / 2) (optValue P r hγ.1 hγ.2) s₁ a -
        bellmanActionVal P r (1 / 2) (optValue P r hγ.1 hγ.2) s₂ a| ≤ ε) := by
    intro hq; have h01 := hq 0 1 0 rfl; rw [← hVstar] at h01
    simp only [P, bellmanActionVal_pure] at h01; norm_num [r, Vstar, ε] at h01
  have hvπ : (fun s : Fin 3 ↦ if s = 1 then (2 : ℝ) else 0) =
      policyValue P r hγ.1 hγ.2 (liftAbstractPolicy ψ dHat) :=
    pure_fin_three_policyValue r _ fun s ↦ by
      rw [liftAbstractPolicy_apply]; fin_cases s <;> norm_num [ψ, dHat, r]
  refine ⟨ψ, w, hw, P, r, 1 / 2, hγ.1, hγ.2, ε, dHat, by norm_num [ε], hV_close,
    hdHat, hnotQ, 0, ?_⟩
  rw [← hVstar, ← hvπ]; norm_num [Vstar, ε]

end Witnesses

end ProbabilityTheory

end
end
