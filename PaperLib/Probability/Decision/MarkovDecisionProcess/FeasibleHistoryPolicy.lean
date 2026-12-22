module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.FeasibleAction
public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# General Finite-State MDPs: Non-Anticipating History-Dependent Policies

Develops non-anticipating history-dependent randomized policies (`MdpHistoryPolicy`) on finite
state-action spaces with state-dependent feasible action sets (`FeasibleAction`), and bridges them
canonically to `PaperLib.ProbabilityTheory.MDP.HistoryPolicy`, `MDP.trajMeasure`, and
`MDP.discountedReturn` (`HistoryPolicy`):

1. **Finite-horizon histories and history-dependent policies**: `MdpHistory`, `MdpHistory.last`,
   `MdpHistory.prepend`, `MdpHistoryPolicy`, `IsFeasibleHistoryPolicy`, one-step policy shifting
   (`MdpHistoryPolicy.shift`), and embeddings from stationary stochastic policies and deterministic
   rules (`MdpHistoryPolicy.ofStochastic`, `MdpHistoryPolicy.ofRule`).
2. **Stage-by-stage, discounted, and Cesàro average cost evaluations**: `historyStageCost`,
   `historyHorizonDiscountedCost`, `historyDiscountedCost`, `historyAvgCostInf`,
   `historyAvgCostSup`, projection-invariance for feasible policies (`historyStageCost_feasible_eq`,
   `historyDiscountedCost_feasible_eq`), and exact agreement with matrix-iterate and unichain
   average costs on stationary embeddings (`historyStageCost_ofStochastic`,
   `historyDiscountedCost_ofStochastic`, `historyAvgCostInf_ofStochastic_of_unichain`,
   `historyAvgCostSup_ofStochastic_of_unichain`).
3. **Global discounted and average-cost optimality over history-dependent policies**: absolute
   summability (`summable_historyDiscountedCost`), Cesàro boundedness
   (`isBoundedUnder_cesaro_historyStageCost`), discounted optimality
   (`feasibleOptValue_le_historyDiscountedCost`, `feasibleOptValue_eq_sInf_historyDiscountedCost`),
   average-cost lower bounds (`avgGain_le_historyAvgCostInf`, `avgGain_le_historyAvgCostSup`),
   and unconditional stage-by-stage dominance under action-independent transitions
   (`historyStageCost_le_of_transition_indep`) without positivity or unichain assumptions.
4. **Canonical bridge to `PaperLib.ProbabilityTheory.MDP`**: explicit equivalences
   `MdpHistory.equivMDPHistory` and `MdpHistoryPolicy.equivMDP`, admissibility equivalence
   `isFeasibleHistoryPolicy_ofMDP_iff`, exact identification of trajectory-measure expected
   discounted return with `historyDiscountedCost`
   (`integral_discountedReturn_eq_historyDiscountedCost`), and discounted optimality over
   `MDP.IsAdmissibleHistoryPolicy` (`feasibleOptValue_le_integral_discountedReturn`).
5. **Concrete `Fin 2` witnesses**: positive and negative witnesses separating genuinely
   non-Markov feasible history policies from stationary Markov policies and infeasible rules.

## Main declarations

* `ProbabilityTheory.MdpHistory`, `ProbabilityTheory.MdpHistory.last`,
  `ProbabilityTheory.MdpHistory.prepend`, `ProbabilityTheory.MdpHistoryPolicy`,
  `ProbabilityTheory.IsFeasibleHistoryPolicy`, `ProbabilityTheory.MdpHistoryPolicy.shift`,
  `ProbabilityTheory.MdpHistoryPolicy.ofStochastic`, `ProbabilityTheory.MdpHistoryPolicy.ofRule`.
* `ProbabilityTheory.historyStageCost`, `ProbabilityTheory.historyHorizonDiscountedCost`,
  `ProbabilityTheory.historyDiscountedCost`, `ProbabilityTheory.historyAvgCostInf`,
  `ProbabilityTheory.historyAvgCostSup`, `ProbabilityTheory.historyStageCost_ofStochastic`,
  `ProbabilityTheory.historyDiscountedCost_ofStochastic`,
  `ProbabilityTheory.historyAvgCostInf_ofStochastic_of_unichain`,
  `ProbabilityTheory.historyAvgCostSup_ofStochastic_of_unichain`.
* `ProbabilityTheory.summable_historyDiscountedCost`,
  `ProbabilityTheory.isBoundedUnder_cesaro_historyStageCost`,
  `ProbabilityTheory.feasibleOptValue_le_historyDiscountedCost`,
  `ProbabilityTheory.feasibleOptValue_eq_sInf_historyDiscountedCost`,
  `ProbabilityTheory.avgGain_le_historyAvgCostInf`,
  `ProbabilityTheory.avgGain_le_historyAvgCostSup`,
  `ProbabilityTheory.historyStageCost_le_of_transition_indep`.
* `ProbabilityTheory.MdpHistory.equivMDPHistory`, `ProbabilityTheory.MdpHistoryPolicy.ofMDP`,
  `ProbabilityTheory.MdpHistoryPolicy.toMDP`, `ProbabilityTheory.MdpHistoryPolicy.equivMDP`,
  `ProbabilityTheory.isFeasibleHistoryPolicy_ofMDP_iff`,
  `ProbabilityTheory.isAdmissibleHistoryPolicy_toMDP_iff`,
  `ProbabilityTheory.integral_discountedReturn_eq_historyDiscountedCost`,
  `ProbabilityTheory.feasibleOptValue_le_integral_discountedReturn`.

## References

* Oguzhan Alagoz, Sebastian A. Alvarez Avendaño, John Oruongo, Gabriel Zayas-Cabán, *Optimizing
  Patient Transitions to Skilled Nursing Facilities*, arXiv:2203.04335 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix Topology
open scoped BigOperators Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Finite-Horizon Histories and Non-Anticipating Policies -/

section MdpHistoryDefs

/-- Finite-horizon state-action trajectory of length `t`, recording the initial state and each
subsequent action and next state. -/
inductive MdpHistory (S Act : Type*) : ℕ → Type _
  | init : S → MdpHistory S Act 0
  | step {t : ℕ} : MdpHistory S Act t → Act → S → MdpHistory S Act (t + 1)

/-- The current (terminal) state of a finite-horizon history `h : MdpHistory S Act t`. -/
def MdpHistory.last {S Act : Type*} : ∀ {t : ℕ}, MdpHistory S Act t → S
  | 0, .init s => s
  | _ + 1, .step _ _ s => s

/-- Terminal state of an initial history `.init s`. -/
@[simp, grind =]
lemma MdpHistory.last_init {S Act : Type*} (s : S) :
    (MdpHistory.init s : MdpHistory S Act 0).last = s :=
  rfl

/-- Terminal state of a stepped history `h.step a s`. -/
@[simp, grind =]
lemma MdpHistory.last_step {S Act : Type*} {t : ℕ} (h : MdpHistory S Act t) (a : Act) (s : S) :
    (h.step a s).last = s :=
  rfl

/-- Prepend an initial state-action pair `(s₀, a)` to the beginning of a finite-horizon history. -/
def MdpHistory.prepend {S Act : Type*} (s₀ : S) (a : Act) :
    ∀ {t : ℕ}, MdpHistory S Act t → MdpHistory S Act (t + 1)
  | 0, .init s₁ => MdpHistory.step (MdpHistory.init s₀) a s₁
  | _ + 1, .step h b s' => MdpHistory.step (h.prepend s₀ a) b s'

/-- Prepending `(s₀, a)` at the start of a history preserves its terminal state `last`. -/
@[simp, grind =]
lemma MdpHistory.last_prepend {S Act : Type*} {t : ℕ} (s₀ : S) (a : Act)
    (h : MdpHistory S Act t) : (h.prepend s₀ a).last = h.last := by
  cases h <;> rfl

end MdpHistoryDefs

section MdpHistoryPolicyDefs

variable {S Act : Type*}

/-- Non-anticipating history-dependent randomized policy: at every stage `t : ℕ` and history
`h : MdpHistory S Act t`, `actDist t h` is a probability distribution over actions `Act`. -/
@[ext]
structure MdpHistoryPolicy (S Act : Type*) [Fintype Act] where
  /-- Action probability distribution conditioned on the stage-`t` history. -/
  actDist : ∀ t : ℕ, MdpHistory S Act t → Act → ℝ
  /-- Action probabilities are everywhere nonnegative. -/
  nonneg : ∀ t (h : MdpHistory S Act t) a, 0 ≤ actDist t h a
  /-- Action probabilities sum to `1` at every history. -/
  sum_eq_one : ∀ t (h : MdpHistory S Act t), ∑ a : Act, actDist t h a = 1

/-- Every action probability of a `MdpHistoryPolicy` is bounded above by `1`. -/
lemma MdpHistoryPolicy.le_one [Fintype Act] (π : MdpHistoryPolicy S Act) (t : ℕ)
    (h : MdpHistory S Act t) (a : Act) : π.actDist t h a ≤ 1 := by
  rw [← π.sum_eq_one t h]
  exact Finset.single_le_sum (fun b _ ↦ π.nonneg t h b) (Finset.mem_univ a)

/-- A history-dependent policy `π` is feasible for `A : S → Finset Act` if at every history `h`,
every action outside `A h.last` receives zero probability. -/
def IsFeasibleHistoryPolicy [Fintype Act] (A : S → Finset Act) (π : MdpHistoryPolicy S Act) :
    Prop :=
  ∀ t (h : MdpHistory S Act t) (a : Act), a ∉ A h.last → π.actDist t h a = 0

/-- Definitional equality for `ProbabilityTheory.IsFeasibleHistoryPolicy`. -/
lemma isFeasibleHistoryPolicy_def [Fintype Act] (A : S → Finset Act)
    (π : MdpHistoryPolicy S Act) :
    IsFeasibleHistoryPolicy A π =
      (∀ t (h : MdpHistory S Act t) (a : Act), a ∉ A h.last → π.actDist t h a = 0) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsFeasibleHistoryPolicy`. -/
@[simp, grind =]
lemma isFeasibleHistoryPolicy_iff [Fintype Act] (A : S → Finset Act)
    (π : MdpHistoryPolicy S Act) :
    IsFeasibleHistoryPolicy A π ↔
      ∀ t (h : MdpHistory S Act t) (a : Act), a ∉ A h.last → π.actDist t h a = 0 :=
  Iff.rfl

/-- Every feasible history policy on state `s` forces `A s` to be nonempty. -/
lemma IsFeasibleHistoryPolicy.nonempty_at [Fintype Act] {A : S → Finset Act}
    {π : MdpHistoryPolicy S Act} (hπ : IsFeasibleHistoryPolicy A π) (s : S) : (A s).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hzero : ∑ a : Act, π.actDist 0 (MdpHistory.init s) a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hπ 0 (MdpHistory.init s) a (by simp [hEmpty])
  linarith [π.sum_eq_one 0 (MdpHistory.init s)]

/-- One-step shifted history policy conditioned on initial state `s₀` and initial action `a`. -/
def MdpHistoryPolicy.shift [Fintype Act] (π : MdpHistoryPolicy S Act) (s₀ : S) (a : Act) :
    MdpHistoryPolicy S Act where
  actDist t h := π.actDist (t + 1) (h.prepend s₀ a)
  nonneg t h b := π.nonneg (t + 1) (h.prepend s₀ a) b
  sum_eq_one t h := π.sum_eq_one (t + 1) (h.prepend s₀ a)

/-- Definitional equality for `ProbabilityTheory.MdpHistoryPolicy.shift`. -/
lemma MdpHistoryPolicy.shift_def [Fintype Act] (π : MdpHistoryPolicy S Act) (s₀ : S) (a : Act) :
    π.shift s₀ a = {
      actDist := fun t h ↦ π.actDist (t + 1) (h.prepend s₀ a)
      nonneg := fun t h b ↦ π.nonneg (t + 1) (h.prepend s₀ a) b
      sum_eq_one := fun t h ↦ π.sum_eq_one (t + 1) (h.prepend s₀ a) } :=
  rfl

/-- Action-distribution evaluation of `MdpHistoryPolicy.shift`. -/
@[simp, grind =]
lemma MdpHistoryPolicy.shift_actDist [Fintype Act] (π : MdpHistoryPolicy S Act) (s₀ : S) (a : Act)
    (t : ℕ) (h : MdpHistory S Act t) (b : Act) :
    (π.shift s₀ a).actDist t h b = π.actDist (t + 1) (h.prepend s₀ a) b :=
  rfl

/-- Shifting preserves feasibility of history-dependent policies. -/
lemma IsFeasibleHistoryPolicy.shift [Fintype Act] {A : S → Finset Act} {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) (a : Act) :
    IsFeasibleHistoryPolicy A (π.shift s₀ a) :=
  fun t h b hb ↦ hπ (t + 1) (h.prepend s₀ a) b (by simpa only [MdpHistory.last_prepend] using hb)

/-- Embed any stationary stochastic policy matrix `π : Matrix S Act ℝ` as a `MdpHistoryPolicy`. -/
def MdpHistoryPolicy.ofStochastic [Fintype Act] (π : Matrix S Act ℝ) (hπ : IsStochasticMatrix π) :
    MdpHistoryPolicy S Act where
  actDist _ h a := π h.last a
  nonneg _ h a := hπ.nonneg h.last a
  sum_eq_one _ h := hπ.row_sum h.last

/-- Action-distribution evaluation of `MdpHistoryPolicy.ofStochastic`. -/
@[simp, grind =]
lemma MdpHistoryPolicy.ofStochastic_actDist [Fintype Act] (π : Matrix S Act ℝ)
    (hπ : IsStochasticMatrix π) (t : ℕ) (h : MdpHistory S Act t) (a : Act) :
    (MdpHistoryPolicy.ofStochastic π hπ).actDist t h a = π h.last a :=
  rfl

/-- Stationary stochastic embeddings are invariant under `MdpHistoryPolicy.shift`. -/
@[simp]
lemma MdpHistoryPolicy.shift_ofStochastic [Fintype Act] (π : Matrix S Act ℝ)
    (hπ : IsStochasticMatrix π) (s₀ : S) (a : Act) :
    (MdpHistoryPolicy.ofStochastic π hπ).shift s₀ a = MdpHistoryPolicy.ofStochastic π hπ := by
  ext t h b
  simp

/-- `MdpHistoryPolicy.ofStochastic π hπ` is feasible iff `π` is a feasible stochastic policy. -/
theorem isFeasibleHistoryPolicy_ofStochastic_iff [Fintype Act] (A : S → Finset Act)
    (π : Matrix S Act ℝ) (hπ : IsStochasticMatrix π) :
    IsFeasibleHistoryPolicy A (MdpHistoryPolicy.ofStochastic π hπ) ↔
      IsFeasibleStochasticPolicy A π := by
  refine ⟨fun h ↦ ⟨hπ, fun s a ha ↦ h 0 (MdpHistory.init s) a (by simpa using ha)⟩,
    fun h t hist a ha ↦ h.eq_zero_of_notMem ha⟩

/-- Any feasible stationary stochastic policy embeds as a feasible history policy. -/
lemma IsFeasibleStochasticPolicy.isFeasibleHistoryPolicy [Fintype Act] {A : S → Finset Act}
    {π : Matrix S Act ℝ} (hπ : IsFeasibleStochasticPolicy A π) :
    IsFeasibleHistoryPolicy A (MdpHistoryPolicy.ofStochastic π hπ.isStochasticMatrix) :=
  (isFeasibleHistoryPolicy_ofStochastic_iff A π hπ.isStochasticMatrix).mpr hπ

/-- Embed any deterministic decision rule `d : S → Act` as a `MdpHistoryPolicy`. -/
noncomputable def MdpHistoryPolicy.ofRule [Fintype Act] (d : S → Act) : MdpHistoryPolicy S Act :=
  MdpHistoryPolicy.ofStochastic (deterministicPolicyMatrix d)
    (isStochasticMatrix_deterministicPolicyMatrix d)

/-- Definitional equality for `ProbabilityTheory.MdpHistoryPolicy.ofRule`. -/
lemma MdpHistoryPolicy.ofRule_def [Fintype Act] (d : S → Act) :
    MdpHistoryPolicy.ofRule d = MdpHistoryPolicy.ofStochastic (deterministicPolicyMatrix d)
      (isStochasticMatrix_deterministicPolicyMatrix d) :=
  rfl

/-- Deterministic rule embeddings are invariant under `MdpHistoryPolicy.shift`. -/
@[simp]
lemma MdpHistoryPolicy.shift_ofRule [Fintype Act] (d : S → Act) (s₀ : S) (a : Act) :
    (MdpHistoryPolicy.ofRule d).shift s₀ a = MdpHistoryPolicy.ofRule d :=
  MdpHistoryPolicy.shift_ofStochastic _ _ s₀ a

/-- `MdpHistoryPolicy.ofRule d` is feasible iff `d` is a feasible deterministic rule. -/
theorem isFeasibleHistoryPolicy_ofRule_iff [Fintype Act] (A : S → Finset Act) (d : S → Act) :
    IsFeasibleHistoryPolicy A (MdpHistoryPolicy.ofRule d) ↔ IsFeasibleRule A d := by
  rw [MdpHistoryPolicy.ofRule_def, isFeasibleHistoryPolicy_ofStochastic_iff,
    isFeasibleStochasticPolicy_deterministicPolicyMatrix]

/-- Every feasible deterministic decision rule embeds as a feasible history policy. -/
lemma IsFeasibleRule.isFeasibleHistoryPolicy [Fintype Act] {A : S → Finset Act} {d : S → Act}
    (hd : IsFeasibleRule A d) : IsFeasibleHistoryPolicy A (MdpHistoryPolicy.ofRule d) :=
  (isFeasibleHistoryPolicy_ofRule_iff A d).mpr hd

end MdpHistoryPolicyDefs

/-! ### 2. Stage-by-Stage, Discounted, and Average-Cost Evaluations -/

section HistoryCostEvaluations

variable {S Act : Type*} [Fintype S] [Fintype Act]

/-- Expected stage-`t` cost incurred under history-dependent policy `π` starting from initial
state `s₀`, defined recursively by shifting `π` along `(s₀, a)`. -/
def historyStageCost (P : S → Act → S → ℝ) (c : S → Act → ℝ) :
    MdpHistoryPolicy S Act → ℕ → S → ℝ
  | π, 0, s₀ => ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * c s₀ a
  | π, t + 1, s₀ =>
      ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
        ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁

/-- Stage-`0` evaluation of `ProbabilityTheory.historyStageCost`. -/
@[simp, grind =]
lemma historyStageCost_zero (P : S → Act → S → ℝ) (c : S → Act → ℝ) (π : MdpHistoryPolicy S Act)
    (s₀ : S) :
    historyStageCost P c π 0 s₀ = ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * c s₀ a :=
  rfl

/-- Inductive step of `ProbabilityTheory.historyStageCost`. -/
@[simp, grind =]
lemma historyStageCost_succ (P : S → Act → S → ℝ) (c : S → Act → ℝ) (π : MdpHistoryPolicy S Act)
    (t : ℕ) (s₀ : S) :
    historyStageCost P c π (t + 1) s₀ =
      ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
        ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁ :=
  rfl

/-- Finite-horizon `N`-step `α`-discounted expected cost of `π` starting from `s₀`. -/
def historyHorizonDiscountedCost (P : S → Act → S → ℝ) (c : S → Act → ℝ) (α : ℝ)
    (π : MdpHistoryPolicy S Act) (N : ℕ) (s₀ : S) : ℝ :=
  ∑ t ∈ Finset.range N, α ^ t * historyStageCost P c π t s₀

/-- Definitional equality for `ProbabilityTheory.historyHorizonDiscountedCost`. -/
lemma historyHorizonDiscountedCost_def (P : S → Act → S → ℝ) (c : S → Act → ℝ) (α : ℝ)
    (π : MdpHistoryPolicy S Act) (N : ℕ) (s₀ : S) :
    historyHorizonDiscountedCost P c α π N s₀ =
      ∑ t ∈ Finset.range N, α ^ t * historyStageCost P c π t s₀ :=
  rfl

/-- Infinite-horizon `α`-discounted expected cost of a history-dependent policy `π`. -/
noncomputable def historyDiscountedCost (P : S → Act → S → ℝ) (c : S → Act → ℝ) (α : ℝ)
    (π : MdpHistoryPolicy S Act) (s₀ : S) : ℝ :=
  ∑' t : ℕ, α ^ t * historyStageCost P c π t s₀

/-- Definitional equality for `ProbabilityTheory.historyDiscountedCost`. -/
lemma historyDiscountedCost_def (P : S → Act → S → ℝ) (c : S → Act → ℝ) (α : ℝ)
    (π : MdpHistoryPolicy S Act) (s₀ : S) :
    historyDiscountedCost P c α π s₀ = ∑' t : ℕ, α ^ t * historyStageCost P c π t s₀ :=
  rfl

/-- Long-run `liminf` Cesàro average cost of a history-dependent policy `π` starting at `s₀`. -/
noncomputable def historyAvgCostInf (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (π : MdpHistoryPolicy S Act) (s₀ : S) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
    ∑ t ∈ Finset.range N, historyStageCost P c π t s₀) atTop

/-- Definitional equality for `ProbabilityTheory.historyAvgCostInf`. -/
lemma historyAvgCostInf_def (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (π : MdpHistoryPolicy S Act) (s₀ : S) :
    historyAvgCostInf P c π s₀ = Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, historyStageCost P c π t s₀) atTop :=
  rfl

/-- Long-run `limsup` Cesàro average cost of a history-dependent policy `π` starting at `s₀`. -/
noncomputable def historyAvgCostSup (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (π : MdpHistoryPolicy S Act) (s₀ : S) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
    ∑ t ∈ Finset.range N, historyStageCost P c π t s₀) atTop

/-- Definitional equality for `ProbabilityTheory.historyAvgCostSup`. -/
lemma historyAvgCostSup_def (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    (π : MdpHistoryPolicy S Act) (s₀ : S) :
    historyAvgCostSup P c π s₀ = Filter.limsup (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, historyStageCost P c π t s₀) atTop :=
  rfl

/-- For any feasible history policy `π`, `historyStageCost` agrees identically between `(P, c)` and
the projected total-action MDP `(feasibleKernel A hA P, feasibleCost A hA c)`. -/
theorem historyStageCost_feasible_eq {A : S → Finset Act} (hA : ∀ s, (A s).Nonempty)
    (P : S → Act → S → ℝ) (c : S → Act → ℝ) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (t : ℕ) (s₀ : S) :
    historyStageCost (feasibleKernel A hA P) (feasibleCost A hA c) π t s₀ =
      historyStageCost P c π t s₀ := by
  induction t generalizing π s₀ with
  | zero =>
    simp only [historyStageCost_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ A s₀
    · rw [feasibleCost_of_mem A hA c ha]
    · simp [hπ 0 (MdpHistory.init s₀) a (by simpa using ha)]
  | succ t ih =>
    simp only [historyStageCost_succ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ A s₀
    · congr 1
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [feasibleKernel_of_mem A hA P ha, ih (hπ.shift s₀ a) s₁]
    · simp [hπ 0 (MdpHistory.init s₀) a (by simpa using ha)]

/-- For any feasible history policy `π`, `historyDiscountedCost` agrees between `(P, c)` and
`(feasibleKernel A hA P, feasibleCost A hA c)`. -/
theorem historyDiscountedCost_feasible_eq {A : S → Finset Act} (hA : ∀ s, (A s).Nonempty)
    (P : S → Act → S → ℝ) (c : S → Act → ℝ) (α : ℝ) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) :
    historyDiscountedCost (feasibleKernel A hA P) (feasibleCost A hA c) α π s₀ =
      historyDiscountedCost P c α π s₀ := by
  simp only [historyDiscountedCost_def]
  exact tsum_congr fun t ↦ by rw [historyStageCost_feasible_eq hA P c hπ t s₀]

end HistoryCostEvaluations

/-! ### 3. Bridges to Stationary Matrix Iterates and Unichain Average Costs -/

section HistoryStochasticBridge

variable {S Act : Type*} [Fintype S] [Fintype Act]

/-- Stage-`t` cost of a stationary embedding `MdpHistoryPolicy.ofStochastic π hπ` agrees with the
`t`-fold transition-matrix iterate `((P^π *ᵥ ·)^[t] c_π)(s₀)`. -/
theorem historyStageCost_ofStochastic (P : S → Act → S → ℝ) (c : S → Act → ℝ)
    {π : Matrix S Act ℝ} (hπ : IsStochasticMatrix π) (t : ℕ) (s₀ : S) :
    historyStageCost P c (MdpHistoryPolicy.ofStochastic π hπ) t s₀ =
      ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t] (mdpPolicyCost c π)) s₀ := by
  induction t generalizing s₀ with
  | zero =>
    simp only [historyStageCost_zero, MdpHistoryPolicy.ofStochastic_actDist, MdpHistory.last_init,
      Function.iterate_zero_apply, mdpPolicyCost_apply]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  | succ t ih =>
    rw [historyStageCost_succ, Function.iterate_succ_apply']
    simp only [MdpHistoryPolicy.ofStochastic_actDist, MdpHistory.last_init,
      MdpHistoryPolicy.shift_ofStochastic, Matrix.mulVec, dotProduct,
      mdpPolicyTransitionMatrix_apply]
    simp_rw [ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Discounted cost of `MdpHistoryPolicy.ofStochastic π hπ` equals `mdpPolicyValue P c α π`. -/
theorem historyDiscountedCost_ofStochastic (P : S → Act → S → ℝ) (c : S → Act → ℝ) (α : ℝ)
    {π : Matrix S Act ℝ} (hπ : IsStochasticMatrix π) (s₀ : S) :
    historyDiscountedCost P c α (MdpHistoryPolicy.ofStochastic π hπ) s₀ =
      mdpPolicyValue P c α π s₀ := by
  simp only [historyDiscountedCost_def, historyStageCost_ofStochastic, mdpPolicyValue_apply]

/-- Stage-`0` cost of `MdpHistoryPolicy.ofRule d` equals `c s₀ (d s₀)`. -/
lemma historyStageCost_ofRule_zero (P : S → Act → S → ℝ) (c : S → Act → ℝ) (d : S → Act)
    (s₀ : S) : historyStageCost P c (MdpHistoryPolicy.ofRule d) 0 s₀ = c s₀ (d s₀) := by
  rw [MdpHistoryPolicy.ofRule_def, historyStageCost_ofStochastic]
  simpa using mdpPolicyCost_deterministicPolicyMatrix c d s₀

/-- Inductive step of `historyStageCost` along a deterministic rule `d`. -/
lemma historyStageCost_ofRule_succ (P : S → Act → S → ℝ) (c : S → Act → ℝ) (d : S → Act)
    (t : ℕ) (s₀ : S) :
    historyStageCost P c (MdpHistoryPolicy.ofRule d) (t + 1) s₀ =
      ∑ s₁ : S, P s₀ (d s₀) s₁ * historyStageCost P c (MdpHistoryPolicy.ofRule d) t s₁ := by
  classical
  rw [historyStageCost_succ]
  simp only [MdpHistoryPolicy.ofRule_def, MdpHistoryPolicy.ofStochastic_actDist,
    MdpHistory.last_init, MdpHistoryPolicy.shift_ofStochastic, deterministicPolicyMatrix_apply]
  simp

/-- For a unichain stationary policy `π`, `historyAvgCostInf` coincides with `policyAverageCost`. -/
theorem historyAvgCostInf_ofStochastic_of_unichain [DecidableEq S] (P : S → Act → S → ℝ)
    (c : S → Act → ℝ) {π : Matrix S Act ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s₀ : S) :
    historyAvgCostInf P c (MdpHistoryPolicy.ofStochastic π hπ) s₀ = policyAverageCost c hPπ := by
  have hlim := tendsto_cesaro_iterate_policyAverageCost c hPπ s₀
  simp_rw [← historyStageCost_ofStochastic P c hπ] at hlim
  exact hlim.liminf_eq

/-- For a unichain stationary policy `π`, `historyAvgCostSup` coincides with `policyAverageCost`. -/
theorem historyAvgCostSup_ofStochastic_of_unichain [DecidableEq S] (P : S → Act → S → ℝ)
    (c : S → Act → ℝ) {π : Matrix S Act ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s₀ : S) :
    historyAvgCostSup P c (MdpHistoryPolicy.ofStochastic π hπ) s₀ = policyAverageCost c hPπ := by
  have hlim := tendsto_cesaro_iterate_policyAverageCost c hPπ s₀
  simp_rw [← historyStageCost_ofStochastic P c hπ] at hlim
  exact hlim.limsup_eq

/-- `liminf` average cost of a unichain deterministic rule equals `policyAverageCost`. -/
theorem historyAvgCostInf_ofRule_of_unichain [DecidableEq S] (P : S → Act → S → ℝ)
    (c : S → Act → ℝ) {d : S → Act}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) (s₀ : S) :
    historyAvgCostInf P c (MdpHistoryPolicy.ofRule d) s₀ = policyAverageCost c hPd :=
  historyAvgCostInf_ofStochastic_of_unichain P c (isStochasticMatrix_deterministicPolicyMatrix d)
    hPd s₀

/-- `limsup` average cost of a unichain deterministic rule equals `policyAverageCost`. -/
theorem historyAvgCostSup_ofRule_of_unichain [DecidableEq S] (P : S → Act → S → ℝ)
    (c : S → Act → ℝ) {d : S → Act}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) (s₀ : S) :
    historyAvgCostSup P c (MdpHistoryPolicy.ofRule d) s₀ = policyAverageCost c hPd :=
  historyAvgCostSup_ofStochastic_of_unichain P c (isStochasticMatrix_deterministicPolicyMatrix d)
    hPd s₀

end HistoryStochasticBridge

/-! ### 4. Discounted Optimality over History-Dependent Policies -/

section HistoryCostBound

private lemma exists_cost_bound_of_feasible {S Act : Type*} [Finite S] [Fintype Act]
    {A : S → Finset Act} {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (c : S → Act → ℝ) (s₀ : S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : S, ∀ a ∈ A s, |c s a| ≤ M := by
  have := Fintype.ofFinite S
  obtain ⟨a₀, ha₀⟩ := hπ.nonempty_at s₀
  refine ⟨Finset.univ.sup' ⟨(s₀, a₀), Finset.mem_univ _⟩ (fun sa : S × Act ↦ |c sa.1 sa.2|), ?_,
    fun s a _ ↦ Finset.le_sup' (fun sa : S × Act ↦ |c sa.1 sa.2|) (Finset.mem_univ (s, a))⟩
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun sa : S × Act ↦ |c sa.1 sa.2|) (Finset.mem_univ (s₀, a₀)))

end HistoryCostBound

section HistoryDiscountedOptimality

variable {S Act : Type*} [Fintype S] [Fintype Act]

private lemma abs_historyStageCost_le_sup {A : S → Finset Act} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) (c : S → Act → ℝ) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) {M : ℝ} (hM : ∀ s : S, ∀ a ∈ A s, |c s a| ≤ M)
    (t : ℕ) (s₀ : S) : |historyStageCost P c π t s₀| ≤ M := by
  induction t generalizing π s₀ with
  | zero =>
    rw [historyStageCost_zero]
    calc |∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * c s₀ a|
        ≤ ∑ a : Act, |π.actDist 0 (MdpHistory.init s₀) a * c s₀ a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * |c s₀ a| :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (π.nonneg 0 (MdpHistory.init s₀) a)]
      _ ≤ ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * M := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          by_cases ha : a ∈ A s₀
          · exact mul_le_mul_of_nonneg_left (hM s₀ a ha) (π.nonneg 0 (MdpHistory.init s₀) a)
          · simp [hπ 0 (MdpHistory.init s₀) a (by simpa using ha)]
      _ = M := by rw [← Finset.sum_mul, π.sum_eq_one 0 (MdpHistory.init s₀), one_mul]
  | succ t ih =>
    rw [historyStageCost_succ]
    calc |∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
            ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁|
        ≤ ∑ a : Act, |π.actDist 0 (MdpHistory.init s₀) a *
            ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
            |∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁| :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (π.nonneg 0 (MdpHistory.init s₀) a)]
      _ ≤ ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * M := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          by_cases ha : a ∈ A s₀
          · refine mul_le_mul_of_nonneg_left ?_ (π.nonneg 0 (MdpHistory.init s₀) a)
            calc |∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁|
                ≤ ∑ s₁ : S, |P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s₁ : S, P s₀ a s₁ * |historyStageCost P c (π.shift s₀ a) t s₁| :=
                  Finset.sum_congr rfl fun s₁ _ ↦ by rw [abs_mul, abs_of_nonneg (hP.nonneg ha s₁)]
              _ ≤ ∑ s₁ : S, P s₀ a s₁ * M := Finset.sum_le_sum fun s₁ _ ↦
                  mul_le_mul_of_nonneg_left (ih (hπ.shift s₀ a) s₁) (hP.nonneg ha s₁)
              _ = M := by rw [← Finset.sum_mul, hP.sum_eq_one ha, one_mul]
          · simp [hπ 0 (MdpHistory.init s₀) a (by simpa using ha)]
      _ = M := by rw [← Finset.sum_mul, π.sum_eq_one 0 (MdpHistory.init s₀), one_mul]

/-- Absolute summability of the discounted history-policy cost series for `0 ≤ α < 1`, any
feasible MDP kernel `P`, and any feasible history-dependent policy `π`. -/
theorem summable_historyDiscountedCost {A : S → Finset Act} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) (c : S → Act → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {π : MdpHistoryPolicy S Act} (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) :
    Summable (fun t : ℕ ↦ α ^ t * historyStageCost P c π t s₀) := by
  obtain ⟨M, _, hM⟩ := exists_cost_bound_of_feasible hπ c s₀
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hα₀ hα₁).mul_right M) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα₀ t)]
  exact mul_le_mul_of_nonneg_left (abs_historyStageCost_le_sup hP c hπ hM t s₀)
    (pow_nonneg hα₀ t)

/-- Boundedness of Cesàro average history-policy costs, guarding `Filter.liminf` and
`Filter.limsup`. -/
theorem isBoundedUnder_cesaro_historyStageCost {A : S → Finset Act} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) (c : S → Act → ℝ) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) :
    let f : ℕ → ℝ := fun N ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, historyStageCost P c π t s₀
    IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f := by
  obtain ⟨M, hM₀, hM⟩ := exists_cost_bound_of_feasible hπ c s₀
  have habs (N : ℕ) :
      |(1 / (N : ℝ)) * ∑ t ∈ Finset.range N, historyStageCost P c π t s₀| ≤ M := by
    by_cases hN : N = 0
    · subst hN; simpa using hM₀
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum : |∑ t ∈ Finset.range N, historyStageCost P c π t s₀| ≤ (N : ℝ) * M :=
        calc |∑ t ∈ Finset.range N, historyStageCost P c π t s₀|
            ≤ ∑ t ∈ Finset.range N, |historyStageCost P c π t s₀| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Finset.range N, M := Finset.sum_le_sum fun t _ ↦
              abs_historyStageCost_le_sup hP c hπ hM t s₀
          _ = (N : ℝ) * M := by simp
      calc (1 / (N : ℝ)) * |∑ t ∈ Finset.range N, historyStageCost P c π t s₀|
          ≤ (1 / (N : ℝ)) * ((N : ℝ) * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = M := by field_simp [hNpos.ne']
  exact ⟨⟨M, eventually_map.mpr <| Eventually.of_forall fun N ↦ (abs_le.mp (habs N)).2⟩,
    ⟨-M, eventually_map.mpr <| Eventually.of_forall fun N ↦ (abs_le.mp (habs N)).1⟩⟩

private lemma feasibleOptValue_le_horizon_add_tail [Nonempty Act] {A : S → Finset Act}
    (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P)
    (c : S → Act → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (N : ℕ) (s₀ : S) :
    feasibleOptValue P c A hA α s₀ ≤
      historyHorizonDiscountedCost P c α π N s₀ + α ^ N * ‖feasibleOptValue P c A hA α‖ := by
  let V := feasibleOptValue P c A hA α
  have hbell : ∀ s : S, ∀ a ∈ A s, V s ≤ c s a + α * ∑ s₁ : S, P s a s₁ * V s₁ := fun s a ha ↦ by
    have heq := congr_fun (feasibleBellmanOp_feasibleOptValue c hA hP hα₀ hα₁) s
    dsimp only [V]
    rw [← heq, feasibleBellmanOp_apply]
    exact Finset.inf'_le _ ha
  induction N generalizing π s₀ with
  | zero =>
    simp only [historyHorizonDiscountedCost_def, Finset.range_zero, Finset.sum_empty, pow_zero,
      one_mul, zero_add]
    exact (le_abs_self (V s₀)).trans
      (Real.norm_eq_abs (V s₀) ▸ norm_le_pi_norm V s₀)
  | succ N ih =>
    have hstep (a : Act) (ha : a ∈ A s₀) :
        V s₀ ≤ c s₀ a + α * ∑ s₁ : S, P s₀ a s₁ *
          (historyHorizonDiscountedCost P c α (π.shift s₀ a) N s₁ + α ^ N * ‖V‖) := by
      refine (hbell s₀ a ha).trans (add_le_add_right ?_ _)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₁ _ ↦ ?_) hα₀
      exact mul_le_mul_of_nonneg_left (ih (hπ.shift s₀ a) s₁) (hP.nonneg ha s₁)
    have hexp (a : Act) (ha : a ∈ A s₀) :
        c s₀ a + α * ∑ s₁ : S, P s₀ a s₁ *
            (historyHorizonDiscountedCost P c α (π.shift s₀ a) N s₁ + α ^ N * ‖V‖) =
          c s₀ a + (∑ t ∈ Finset.range N, α ^ (t + 1) *
              ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁) +
            α ^ (N + 1) * ‖V‖ := by
      have hconst : ∑ s₁ : S, P s₀ a s₁ * (α ^ N * ‖V‖) = α ^ N * ‖V‖ := by
        rw [← Finset.sum_mul, hP.sum_eq_one ha, one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib, hconst, historyHorizonDiscountedCost_def]
      have hexp0 : ∑ s₁ : S, α * (P s₀ a s₁ * ∑ t ∈ Finset.range N,
            α ^ t * historyStageCost P c (π.shift s₀ a) t s₁) =
          ∑ t ∈ Finset.range N, α ^ (t + 1) *
            ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁ := by
        calc ∑ s₁ : S, α * (P s₀ a s₁ * ∑ t ∈ Finset.range N,
                α ^ t * historyStageCost P c (π.shift s₀ a) t s₁)
            = ∑ s₁ : S, ∑ t ∈ Finset.range N,
                α * (P s₀ a s₁ * (α ^ t * historyStageCost P c (π.shift s₀ a) t s₁)) := by
              refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = ∑ t ∈ Finset.range N, ∑ s₁ : S,
                α * (P s₀ a s₁ * (α ^ t * historyStageCost P c (π.shift s₀ a) t s₁)) :=
              Finset.sum_comm
          _ = ∑ t ∈ Finset.range N, α ^ (t + 1) *
                ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁ := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
              rw [pow_succ']
              ring
      rw [mul_add, Finset.mul_sum, hexp0, pow_succ']
      ring
    have hsum : V s₀ ≤ ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
        (c s₀ a + (∑ t ∈ Finset.range N, α ^ (t + 1) *
            ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁) +
          α ^ (N + 1) * ‖V‖) := by
      calc V s₀ = ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * V s₀ := by
            rw [← Finset.sum_mul, π.sum_eq_one 0 (MdpHistory.init s₀), one_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            by_cases ha : a ∈ A s₀
            · rw [← hexp a ha]
              exact mul_le_mul_of_nonneg_left (hstep a ha) (π.nonneg 0 (MdpHistory.init s₀) a)
            · simp [hπ 0 (MdpHistory.init s₀) a (by simpa using ha)]
    have hrhs : (∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
          (c s₀ a + (∑ t ∈ Finset.range N, α ^ (t + 1) *
              ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁) +
            α ^ (N + 1) * ‖V‖)) =
        historyHorizonDiscountedCost P c α π (N + 1) s₀ + α ^ (N + 1) * ‖V‖ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        π.sum_eq_one 0 (MdpHistory.init s₀), one_mul, Finset.mul_sum]
      congr 1
      rw [historyHorizonDiscountedCost_def, Finset.sum_range_succ', pow_zero, one_mul,
        historyStageCost_zero, add_comm]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [historyStageCost_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ by ring
    exact hsum.trans_eq hrhs

/-- **Discounted optimality lower bound over arbitrary history-dependent policies:**
every feasible history-dependent policy `π` satisfies `feasibleOptValue ≤ historyDiscountedCost`. -/
theorem feasibleOptValue_le_historyDiscountedCost [Nonempty Act] {A : S → Finset Act}
    (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P)
    (c : S → Act → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) :
    feasibleOptValue P c A hA α s₀ ≤ historyDiscountedCost P c α π s₀ := by
  have hsum : Tendsto (fun N : ℕ ↦ historyHorizonDiscountedCost P c α π N s₀) atTop
      (𝓝 (historyDiscountedCost P c α π s₀)) :=
    (summable_historyDiscountedCost hP c hα₀ hα₁ hπ s₀).hasSum.tendsto_sum_nat
  have htail : Tendsto (fun N : ℕ ↦ α ^ N * ‖feasibleOptValue P c A hA α‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const _
  exact ge_of_tendsto (by simpa only [add_zero] using hsum.add htail)
    (Eventually.of_forall fun N ↦ feasibleOptValue_le_horizon_add_tail hA hP c hα₀ hα₁ hπ N s₀)

/-- Existence of a greedy feasible deterministic rule attaining `feasibleOptValue`. -/
theorem exists_feasibleGreedyRule_historyDiscountedCost [Nonempty Act] {A : S → Finset Act}
    (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P)
    (c : S → Act → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ d : S → Act, IsFeasibleRule A d ∧ ∀ s₀ : S,
      historyDiscountedCost P c α (MdpHistoryPolicy.ofRule d) s₀ =
        feasibleOptValue P c A hA α s₀ := by
  let V := feasibleOptValue P c A hA α
  let d := feasibleGreedyRule P c A hA α V
  have hd : IsFeasibleRule A d := isFeasibleRule_feasibleGreedyRule P c A hA α V
  refine ⟨d, hd, fun s₀ ↦ ?_⟩
  have hfp : mdpPolicyBellmanOp (feasibleKernel A hA P) (feasibleCost A hA c) α
      (deterministicPolicyMatrix d) V = V := by
    ext s
    rw [mdpPolicyBellmanOp_apply,
      congrFun (mdpPolicyCost_feasibleCost_deterministic A hA c hd) s,
      mdpPolicyTransitionMatrix_feasibleKernel_deterministic A hA P hd]
    simp only [Matrix.of_apply]
    rw [feasibleGreedyRule_spec P c A hA α V s]
    exact congrFun (feasibleBellmanOp_feasibleOptValue c hA hP hα₀ hα₁) s
  have hV_eq := eq_mdpPolicyValue_of_fixedPt (isMDPTransitionKernel_feasibleKernel hA hP)
    (feasibleCost A hA c) hα₀ hα₁ (isStochasticMatrix_deterministicPolicyMatrix d) hfp
  rw [← historyDiscountedCost_feasible_eq hA P c α hd.isFeasibleHistoryPolicy s₀,
    MdpHistoryPolicy.ofRule_def, historyDiscountedCost_ofStochastic, ← hV_eq]

/-- `feasibleOptValue` is the minimum of `historyDiscountedCost` over all feasible
history-dependent policies. -/
theorem isLeast_historyDiscountedCost [Nonempty Act] {A : S → Finset Act}
    (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P)
    (c : S → Act → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (s₀ : S) :
    IsLeast
      ((fun π : MdpHistoryPolicy S Act ↦ historyDiscountedCost P c α π s₀) ''
        {π : MdpHistoryPolicy S Act | IsFeasibleHistoryPolicy A π})
      (feasibleOptValue P c A hA α s₀) := by
  obtain ⟨d, hd, hd_eq⟩ := exists_feasibleGreedyRule_historyDiscountedCost hA hP c hα₀ hα₁
  exact ⟨⟨MdpHistoryPolicy.ofRule d, hd.isFeasibleHistoryPolicy, hd_eq s₀⟩,
    fun _ ⟨π, hπ, hEq⟩ ↦ hEq ▸ feasibleOptValue_le_historyDiscountedCost hA hP c hα₀ hα₁ hπ s₀⟩

/-- Exact `sInf` characterization of `feasibleOptValue` over all feasible history-dependent
policies. -/
theorem feasibleOptValue_eq_sInf_historyDiscountedCost [Nonempty Act] {A : S → Finset Act}
    (hA : ∀ s, (A s).Nonempty) {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P)
    (c : S → Act → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (s₀ : S) :
    feasibleOptValue P c A hA α s₀ = sInf
      ((fun π : MdpHistoryPolicy S Act ↦ historyDiscountedCost P c α π s₀) ''
        {π : MdpHistoryPolicy S Act | IsFeasibleHistoryPolicy A π}) :=
  (isLeast_historyDiscountedCost hA hP c hα₀ hα₁ s₀).csInf_eq.symm

end HistoryDiscountedOptimality

/-! ### 5. Average-Cost Optimality over History-Dependent Policies -/

section HistoryAverageOptimality

variable {S Act : Type*} [Fintype S] [Fintype Act]

/-- Finite-horizon telescoping lower bound for arbitrary feasible history-dependent policies under
a feasible ACOE solution `(g, h)`. -/
theorem sum_historyStageCost_ge_of_isFeasibleAvgBellmanSol {A : S → Finset Act}
    {hA : ∀ s, (A s).Nonempty} {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P)
    {c : S → Act → ℝ} {g : ℝ} {h : S → ℝ} (hsol : IsFeasibleAvgBellmanSol P c A hA g h)
    {π : MdpHistoryPolicy S Act} (hπ : IsFeasibleHistoryPolicy A π) (N : ℕ) (s₀ : S) :
    (N : ℝ) * g + h s₀ ≤ (∑ t ∈ Finset.range N, historyStageCost P c π t s₀) + ‖h‖ := by
  induction N generalizing π s₀ with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, Finset.range_zero, Finset.sum_empty]
    exact (le_abs_self (h s₀)).trans (Real.norm_eq_abs (h s₀) ▸ norm_le_pi_norm h s₀)
  | succ N ih =>
    have hstep (a : Act) (ha : a ∈ A s₀) :
        ((N + 1 : ℕ) : ℝ) * g + h s₀ ≤
          c s₀ a + (∑ t ∈ Finset.range N, ∑ s₁ : S,
              P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁) + ‖h‖ := by
      have hconst1 : ∑ s₁ : S, P s₀ a s₁ * ((N : ℝ) * g) = (N : ℝ) * g := by
        rw [← Finset.sum_mul, hP.sum_eq_one ha, one_mul]
      have hconst2 : ∑ s₁ : S, P s₀ a s₁ * ‖h‖ = ‖h‖ := by
        rw [← Finset.sum_mul, hP.sum_eq_one ha, one_mul]
      have hsum_ih : ∑ s₁ : S, P s₀ a s₁ * ((N : ℝ) * g + h s₁) ≤
          ∑ s₁ : S, P s₀ a s₁ *
            ((∑ t ∈ Finset.range N, historyStageCost P c (π.shift s₀ a) t s₁) + ‖h‖) :=
        Finset.sum_le_sum fun s₁ _ ↦
          mul_le_mul_of_nonneg_left (ih (hπ.shift s₀ a) s₁) (hP.nonneg ha s₁)
      simp_rw [mul_add, Finset.sum_add_distrib, hconst1, hconst2] at hsum_ih
      have hswap : ∑ s₁ : S, P s₀ a s₁ *
            ∑ t ∈ Finset.range N, historyStageCost P c (π.shift s₀ a) t s₁ =
          ∑ t ∈ Finset.range N, ∑ s₁ : S,
            P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap] at hsum_ih
      push_cast
      linarith [hsol.le_action ha]
    have hsum : ((N + 1 : ℕ) : ℝ) * g + h s₀ ≤
        ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
          (c s₀ a + (∑ t ∈ Finset.range N, ∑ s₁ : S,
              P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁) + ‖h‖) := by
      calc ((N + 1 : ℕ) : ℝ) * g + h s₀
          = ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
              (((N + 1 : ℕ) : ℝ) * g + h s₀) := by
            rw [← Finset.sum_mul, π.sum_eq_one 0 (MdpHistory.init s₀), one_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            by_cases ha : a ∈ A s₀
            · exact mul_le_mul_of_nonneg_left (hstep a ha) (π.nonneg 0 (MdpHistory.init s₀) a)
            · simp [hπ 0 (MdpHistory.init s₀) a (by simpa using ha)]
    have hrhs : (∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
          (c s₀ a + (∑ t ∈ Finset.range N, ∑ s₁ : S,
              P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁) + ‖h‖)) =
        (∑ t ∈ Finset.range (N + 1), historyStageCost P c π t s₀) + ‖h‖ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        π.sum_eq_one 0 (MdpHistory.init s₀), one_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_range_succ', historyStageCost_zero, add_comm]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [historyStageCost_succ]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum]
    exact hsum.trans_eq hrhs

/-- Non-asymptotic `O(1 / N)` Cesàro average-cost lower bound for arbitrary feasible
history-dependent policies. -/
theorem cesaro_historyStageCost_ge_sub_div {A : S → Finset Act} {hA : ∀ s, (A s).Nonempty}
    {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P) {c : S → Act → ℝ} {g : ℝ}
    {h : S → ℝ} (hsol : IsFeasibleAvgBellmanSol P c A hA g h) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) {N : ℕ} (hN : 1 ≤ N) (s₀ : S) :
    g - 2 * ‖h‖ / (N : ℝ) ≤
      (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, historyStageCost P c π t s₀ := by
  have htel := sum_historyStageCost_ge_of_isFeasibleAvgBellmanSol hP hsol hπ N s₀
  have hB : -‖h‖ ≤ h s₀ :=
    (abs_le.mp (Real.norm_eq_abs (h s₀) ▸ norm_le_pi_norm h s₀)).1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlow : (N : ℝ) * g - 2 * ‖h‖ ≤ ∑ t ∈ Finset.range N, historyStageCost P c π t s₀ := by
    linarith
  calc g - 2 * ‖h‖ / (N : ℝ) = (1 / (N : ℝ)) * ((N : ℝ) * g - 2 * ‖h‖) := by
        field_simp [hNpos.ne']
    _ ≤ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, historyStageCost P c π t s₀ :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **Optimality over all feasible history-dependent policies (`liminf` average cost):** for any
solution `(g, h)` of `IsFeasibleAvgBellmanSol` and any `IsFeasibleHistoryPolicy A π`,
`g ≤ historyAvgCostInf P c π s₀`. -/
theorem avgGain_le_historyAvgCostInf {A : S → Finset Act} {hA : ∀ s, (A s).Nonempty}
    {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P) {c : S → Act → ℝ} {g : ℝ}
    {h : S → ℝ} (hsol : IsFeasibleAvgBellmanSol P c A hA g h) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) : g ≤ historyAvgCostInf P c π s₀ := by
  have hBdd := isBoundedUnder_cesaro_historyStageCost hP c hπ s₀
  refine le_of_forall_lt fun b hb ↦ lt_of_lt_of_le (by linarith : b < g - (g - b) / 2) ?_
  refine le_liminf_of_le hBdd.1.isCoboundedUnder_ge ?_
  have hlim : Tendsto (fun N : ℕ ↦ g - 2 * ‖h‖ / (N : ℝ)) atTop (𝓝 g) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := g)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖h‖))
  filter_upwards [hlim.eventually (eventually_gt_nhds (by linarith : g - (g - b) / 2 < g)),
    eventually_ge_atTop 1] with N hN hN1
  exact hN.le.trans (cesaro_historyStageCost_ge_sub_div hP hsol hπ hN1 s₀)

/-- **Optimality over all feasible history-dependent policies (`limsup` average cost):** for any
solution `(g, h)` of `IsFeasibleAvgBellmanSol` and any `IsFeasibleHistoryPolicy A π`,
`g ≤ historyAvgCostSup P c π s₀`. -/
theorem avgGain_le_historyAvgCostSup {A : S → Finset Act} {hA : ∀ s, (A s).Nonempty}
    {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P) {c : S → Act → ℝ} {g : ℝ}
    {h : S → ℝ} (hsol : IsFeasibleAvgBellmanSol P c A hA g h) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) : g ≤ historyAvgCostSup P c π s₀ := by
  have hBdd := isBoundedUnder_cesaro_historyStageCost hP c hπ s₀
  exact (avgGain_le_historyAvgCostInf hP hsol hπ s₀).trans (liminf_le_limsup hBdd.1 hBdd.2)

end HistoryAverageOptimality

/-! ### 6. Unconditional Stage-by-Stage Dominance under Action-Independent Transitions -/

section HistoryTransitionIndepOptimality

variable {S Act : Type*} [Fintype S] [Fintype Act]

/-- **Stage-by-stage dominance under action-independent transitions:** if transition probabilities
depend only on the current state (`P s a s' = Q s s'` for all `a ∈ A s`) and `d` minimizes
one-step costs pointwise (`c s (d s) ≤ c s a` for all `a ∈ A s`), then `MdpHistoryPolicy.ofRule d`
achieves the minimal expected cost at every stage `t : ℕ` among all feasible history-dependent
policies (without requiring strict positivity or unichain assumptions). -/
theorem historyStageCost_le_of_transition_indep {A : S → Finset Act} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) (c : S → Act → ℝ) (Q : S → S → ℝ)
    (hPQ : ∀ s : S, ∀ a ∈ A s, ∀ s' : S, P s a s' = Q s s') {d : S → Act}
    (hd : IsFeasibleRule A d) (hc_min : ∀ s : S, ∀ a ∈ A s, c s (d s) ≤ c s a)
    {π : MdpHistoryPolicy S Act} (hπ : IsFeasibleHistoryPolicy A π) (t : ℕ) (s₀ : S) :
    historyStageCost P c (MdpHistoryPolicy.ofRule d) t s₀ ≤ historyStageCost P c π t s₀ := by
  induction t generalizing π s₀ with
  | zero =>
    rw [historyStageCost_ofRule_zero, historyStageCost_zero]
    calc c s₀ (d s₀) = ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * c s₀ (d s₀) := by
          rw [← Finset.sum_mul, π.sum_eq_one 0 (MdpHistory.init s₀), one_mul]
      _ ≤ ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a * c s₀ a := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          by_cases ha : a ∈ A s₀
          · exact mul_le_mul_of_nonneg_left (hc_min s₀ a ha) (π.nonneg 0 (MdpHistory.init s₀) a)
          · simp [hπ 0 (MdpHistory.init s₀) a (by simpa using ha)]
  | succ t ih =>
    rw [historyStageCost_ofRule_succ, historyStageCost_succ]
    have hsum_d : ∑ s₁ : S, P s₀ (d s₀) s₁ * historyStageCost P c (MdpHistoryPolicy.ofRule d) t s₁ =
        ∑ s₁ : S, Q s₀ s₁ * historyStageCost P c (MdpHistoryPolicy.ofRule d) t s₁ :=
      Finset.sum_congr rfl fun s₁ _ ↦ by rw [hPQ s₀ (d s₀) (hd s₀) s₁]
    rw [hsum_d]
    calc ∑ s₁ : S, Q s₀ s₁ * historyStageCost P c (MdpHistoryPolicy.ofRule d) t s₁
        = ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
            ∑ s₁ : S, Q s₀ s₁ * historyStageCost P c (MdpHistoryPolicy.ofRule d) t s₁ := by
          rw [← Finset.sum_mul, π.sum_eq_one 0 (MdpHistory.init s₀), one_mul]
      _ ≤ ∑ a : Act, π.actDist 0 (MdpHistory.init s₀) a *
            ∑ s₁ : S, P s₀ a s₁ * historyStageCost P c (π.shift s₀ a) t s₁ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          by_cases ha : a ∈ A s₀
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₁ _ ↦ ?_)
              (π.nonneg 0 (MdpHistory.init s₀) a)
            rw [hPQ s₀ a ha s₁]
            exact mul_le_mul_of_nonneg_left (ih (hπ.shift s₀ a) s₁)
              (by simpa only [hPQ s₀ a ha s₁] using hP.nonneg ha s₁)
          · simp [hπ 0 (MdpHistory.init s₀) a (by simpa using ha)]

/-- Discounted optimality of a stage-cost-minimizing feasible rule `d` over all feasible
history-dependent policies when transitions do not depend on the feasible action. -/
theorem historyDiscountedCost_le_of_transition_indep {A : S → Finset Act}
    {P : S → Act → S → ℝ} (hP : IsFeasibleMDPKernel A P) (c : S → Act → ℝ) (Q : S → S → ℝ)
    (hPQ : ∀ s : S, ∀ a ∈ A s, ∀ s' : S, P s a s' = Q s s') {d : S → Act}
    (hd : IsFeasibleRule A d) (hc_min : ∀ s : S, ∀ a ∈ A s, c s (d s) ≤ c s a)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {π : MdpHistoryPolicy S Act}
    (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) :
    historyDiscountedCost P c α (MdpHistoryPolicy.ofRule d) s₀ ≤
      historyDiscountedCost P c α π s₀ :=
  (summable_historyDiscountedCost hP c hα₀ hα₁ hd.isFeasibleHistoryPolicy s₀).tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left
      (historyStageCost_le_of_transition_indep hP c Q hPQ hd hc_min hπ t s₀) (pow_nonneg hα₀ t))
    (summable_historyDiscountedCost hP c hα₀ hα₁ hπ s₀)

/-- `liminf` average-cost optimality of a stage-cost-minimizing feasible rule `d` over all
feasible history-dependent policies when transitions do not depend on the feasible action. -/
theorem historyAvgCostInf_le_of_transition_indep {A : S → Finset Act} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) (c : S → Act → ℝ) (Q : S → S → ℝ)
    (hPQ : ∀ s : S, ∀ a ∈ A s, ∀ s' : S, P s a s' = Q s s') {d : S → Act}
    (hd : IsFeasibleRule A d) (hc_min : ∀ s : S, ∀ a ∈ A s, c s (d s) ≤ c s a)
    {π : MdpHistoryPolicy S Act} (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) :
    historyAvgCostInf P c (MdpHistoryPolicy.ofRule d) s₀ ≤ historyAvgCostInf P c π s₀ := by
  have hBdd_d := isBoundedUnder_cesaro_historyStageCost hP c hd.isFeasibleHistoryPolicy s₀
  have hBdd_π := isBoundedUnder_cesaro_historyStageCost hP c hπ s₀
  refine liminf_le_liminf (Eventually.of_forall fun N ↦ ?_) hBdd_d.2
    hBdd_π.1.isCoboundedUnder_ge
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
  exact historyStageCost_le_of_transition_indep hP c Q hPQ hd hc_min hπ t s₀

/-- `limsup` average-cost optimality of a stage-cost-minimizing feasible rule `d` over all
feasible history-dependent policies when transitions do not depend on the feasible action. -/
theorem historyAvgCostSup_le_of_transition_indep {A : S → Finset Act} {P : S → Act → S → ℝ}
    (hP : IsFeasibleMDPKernel A P) (c : S → Act → ℝ) (Q : S → S → ℝ)
    (hPQ : ∀ s : S, ∀ a ∈ A s, ∀ s' : S, P s a s' = Q s s') {d : S → Act}
    (hd : IsFeasibleRule A d) (hc_min : ∀ s : S, ∀ a ∈ A s, c s (d s) ≤ c s a)
    {π : MdpHistoryPolicy S Act} (hπ : IsFeasibleHistoryPolicy A π) (s₀ : S) :
    historyAvgCostSup P c (MdpHistoryPolicy.ofRule d) s₀ ≤ historyAvgCostSup P c π s₀ := by
  have hBdd_d := isBoundedUnder_cesaro_historyStageCost hP c hd.isFeasibleHistoryPolicy s₀
  have hBdd_π := isBoundedUnder_cesaro_historyStageCost hP c hπ s₀
  refine limsup_le_limsup (Eventually.of_forall fun N ↦ ?_) hBdd_d.2.isCoboundedUnder_le
    hBdd_π.1
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
  exact historyStageCost_le_of_transition_indep hP c Q hPQ hd hc_min hπ t s₀

end HistoryTransitionIndepOptimality

/-! ### 7. Concrete `Fin 2` Benchmark Witnesses -/

section HistoryWitnesses

private def twoStateActionSets' : Fin 2 → Finset (Fin 2)
  | 0 => Finset.univ
  | 1 => {0}

private def firstStateOfHistory {S Act : Type*} : ∀ {t : ℕ}, MdpHistory S Act t → S
  | 0, .init s₀ => s₀
  | _ + 1, .step h _ _ => firstStateOfHistory h

/-- Positive `[Nontrivial]` `Fin 2` witness: a genuinely history-dependent (non-Markov) feasible
`MdpHistoryPolicy` whose stage-`1` action at state `0` depends on the initial state at stage `0`. -/
theorem exists_nontrivial_isFeasibleHistoryPolicy :
    ∃ (A : Fin 2 → Finset (Fin 2)) (π : MdpHistoryPolicy (Fin 2) (Fin 2)),
      IsFeasibleHistoryPolicy A π ∧
        π.actDist 1 ((MdpHistory.init 0).step 0 0) ≠
          π.actDist 1 ((MdpHistory.init 1).step 0 0) := by
  let dist : ∀ t, MdpHistory (Fin 2) (Fin 2) t → Fin 2 → ℝ := fun t h a ↦
    if t = 1 ∧ h.last = 0 then (if a = firstStateOfHistory h then 1 else 0)
    else (if a = 0 then 1 else 0)
  have hdist_nn (t : ℕ) (h : MdpHistory (Fin 2) (Fin 2) t) (a : Fin 2) : 0 ≤ dist t h a := by
    dsimp only [dist]; split_ifs <;> norm_num
  have hdist_sum (t : ℕ) (h : MdpHistory (Fin 2) (Fin 2) t) : ∑ a : Fin 2, dist t h a = 1 := by
    dsimp only [dist]
    split_ifs with hc
    · generalize firstStateOfHistory h = x
      fin_cases x <;> simp
    · simp
  refine ⟨twoStateActionSets', ⟨dist, hdist_nn, hdist_sum⟩, fun t h a ha ↦ ?_, ?_⟩
  · dsimp only [dist]
    have hlast_cases : h.last = 0 ∨ h.last = 1 := by
      generalize h.last = s; fin_cases s <;> simp
    rcases hlast_cases with hl | hl
    · exfalso; apply ha; simp [twoStateActionSets', hl]
    · have ha_cases : a = 0 ∨ a = 1 := by
        generalize a = b; fin_cases b <;> simp
      rcases ha_cases with ha0 | ha1
      · exfalso; apply ha; simp [twoStateActionSets', hl, ha0]
      · simp [hl, ha1]
  · intro hEq
    have h0 := congrFun hEq 0
    norm_num [dist, firstStateOfHistory] at h0

/-- Negative `[Nontrivial]` `Fin 2` witness: selecting infeasible action `1 ∉ A 1` violates
`IsFeasibleHistoryPolicy`. -/
theorem exists_not_isFeasibleHistoryPolicy :
    ∃ (A : Fin 2 → Finset (Fin 2)) (π : MdpHistoryPolicy (Fin 2) (Fin 2)),
      ¬ IsFeasibleHistoryPolicy A π := by
  refine ⟨twoStateActionSets', MdpHistoryPolicy.ofRule (fun _ ↦ 1), fun hF ↦ ?_⟩
  have hbad := hF 0 (MdpHistory.init 1) 1 (by simp [twoStateActionSets'])
  simp [MdpHistoryPolicy.ofRule] at hbad

end HistoryWitnesses

/-! ### 8. Canonical Bridge to `PaperLib.ProbabilityTheory.MDP`
Histories and Trajectory Measures -/

section MdpTrajectoryBridge

universe u

open MeasureTheory
open scoped ENNReal

/-- Embed a `ProbabilityTheory.MdpHistory S A t` into
`PaperLib.ProbabilityTheory.MDP.History S A t`. -/
def MdpHistory.toMDPHistory {S A : Type u} :
    ∀ {t : ℕ}, MdpHistory S A t → MDP.History S A t
  | 0, .init s => s
  | _ + 1, .step h a s => (MdpHistory.toMDPHistory h, a, s)

/-- Project a `PaperLib.ProbabilityTheory.MDP.History S A t` to
`ProbabilityTheory.MdpHistory S A t`. -/
def MdpHistory.ofMDPHistory {S A : Type u} :
    ∀ {t : ℕ}, MDP.History S A t → MdpHistory S A t
  | 0, s => .init s
  | _ + 1, (h, a, s) => .step (MdpHistory.ofMDPHistory h) a s

/-- `MdpHistory.toMDPHistory` preserves the terminal state (`lastState` / `last`). -/
@[simp]
lemma MdpHistory.lastState_toMDPHistory {S A : Type u} :
    ∀ {t : ℕ} (h : MdpHistory S A t), (MdpHistory.toMDPHistory h).lastState = h.last
  | 0, .init _ => rfl
  | _ + 1, .step _ _ _ => rfl

/-- `MdpHistory.ofMDPHistory` preserves the terminal state (`last` / `lastState`). -/
@[simp]
lemma MdpHistory.last_ofMDPHistory {S A : Type u} :
    ∀ {t : ℕ} (h : MDP.History S A t), (MdpHistory.ofMDPHistory h).last = h.lastState
  | 0, _ => rfl
  | _ + 1, (_, _, _) => rfl

/-- Left inverse `ofMDPHistory (toMDPHistory h) = h` for finite histories. -/
@[simp]
lemma MdpHistory.ofMDPHistory_toMDPHistory {S A : Type u} :
    ∀ {t : ℕ} (h : MdpHistory S A t), MdpHistory.ofMDPHistory (MdpHistory.toMDPHistory h) = h
  | 0, .init _ => rfl
  | _ + 1, .step h a s => congrArg (fun x ↦ MdpHistory.step x a s) (ofMDPHistory_toMDPHistory h)

/-- Right inverse `toMDPHistory (ofMDPHistory h) = h` for `MDP.History`. -/
@[simp]
lemma MdpHistory.toMDPHistory_ofMDPHistory {S A : Type u} :
    ∀ {t : ℕ} (h : MDP.History S A t), MdpHistory.toMDPHistory (MdpHistory.ofMDPHistory h) = h
  | 0, _ => rfl
  | _ + 1, (h, a, s) => congrArg (fun x ↦ (x, a, s)) (toMDPHistory_ofMDPHistory h)

/-- Canonical equivalence between inductive `MdpHistory S A t` and `MDP.History S A t`. -/
def MdpHistory.equivMDPHistory (S A : Type u) (t : ℕ) :
    MdpHistory S A t ≃ MDP.History S A t where
  toFun := MdpHistory.toMDPHistory
  invFun := MdpHistory.ofMDPHistory
  left_inv := MdpHistory.ofMDPHistory_toMDPHistory
  right_inv := MdpHistory.toMDPHistory_ofMDPHistory

/-- Convert a `PMF`-valued `MDP.HistoryPolicy S A` into a real-valued `MdpHistoryPolicy S A`. -/
noncomputable def MdpHistoryPolicy.ofMDP {S A : Type u} [Fintype A]
    (π : MDP.HistoryPolicy S A) : MdpHistoryPolicy S A where
  actDist t h a := (π t (MdpHistory.toMDPHistory h) a).toReal
  nonneg _ _ _ := ENNReal.toReal_nonneg
  sum_eq_one t h := PMF.sum_toReal_eq_one (π t (MdpHistory.toMDPHistory h))

/-- Evaluation formula for `MdpHistoryPolicy.ofMDP`. -/
@[simp, grind =]
lemma MdpHistoryPolicy.ofMDP_actDist {S A : Type u} [Fintype A] (π : MDP.HistoryPolicy S A)
    (t : ℕ) (h : MdpHistory S A t) (a : A) :
    (MdpHistoryPolicy.ofMDP π).actDist t h a = (π t (MdpHistory.toMDPHistory h) a).toReal :=
  rfl

/-- Convert a real-valued `MdpHistoryPolicy S A` on a finite action type into an
`MDP.HistoryPolicy`. -/
noncomputable def MdpHistoryPolicy.toMDP {S A : Type u} [Fintype A]
    (π : MdpHistoryPolicy S A) : MDP.HistoryPolicy S A :=
  fun t h ↦ PMF.ofFintype (fun a ↦ ENNReal.ofReal (π.actDist t (MdpHistory.ofMDPHistory h) a))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ π.nonneg t (MdpHistory.ofMDPHistory h) a),
        π.sum_eq_one t (MdpHistory.ofMDPHistory h), ENNReal.ofReal_one])

/-- Evaluation formula for `MdpHistoryPolicy.toMDP`. -/
@[simp, grind =]
lemma MdpHistoryPolicy.toMDP_apply {S A : Type u} [Fintype A] (π : MdpHistoryPolicy S A)
    (t : ℕ) (h : MDP.History S A t) (a : A) :
    π.toMDP t h a = ENNReal.ofReal (π.actDist t (MdpHistory.ofMDPHistory h) a) :=
  rfl

/-- Left inverse `ofMDP (toMDP π) = π` for finite-action history policies. -/
@[simp]
lemma MdpHistoryPolicy.ofMDP_toMDP {S A : Type u} [Fintype A] (π : MdpHistoryPolicy S A) :
    MdpHistoryPolicy.ofMDP π.toMDP = π := by
  ext t h a
  rw [MdpHistoryPolicy.ofMDP_actDist, MdpHistoryPolicy.toMDP_apply,
    MdpHistory.ofMDPHistory_toMDPHistory]
  exact ENNReal.toReal_ofReal (π.nonneg t h a)

/-- Right inverse `toMDP (ofMDP π) = π` for `MDP.HistoryPolicy`. -/
@[simp]
lemma MdpHistoryPolicy.toMDP_ofMDP {S A : Type u} [Fintype A] (π : MDP.HistoryPolicy S A) :
    (MdpHistoryPolicy.ofMDP π).toMDP = π := by
  funext t h
  ext a
  rw [MdpHistoryPolicy.toMDP_apply, MdpHistoryPolicy.ofMDP_actDist,
    MdpHistory.toMDPHistory_ofMDPHistory]
  exact ENNReal.ofReal_toReal ((π t h).apply_ne_top a)

/-- Canonical equivalence between `MdpHistoryPolicy S A` and `MDP.HistoryPolicy S A` for finite
action spaces `A`. -/
noncomputable def MdpHistoryPolicy.equivMDP (S A : Type u) [Fintype A] :
    MdpHistoryPolicy S A ≃ MDP.HistoryPolicy S A where
  toFun := MdpHistoryPolicy.toMDP
  invFun := MdpHistoryPolicy.ofMDP
  left_inv := MdpHistoryPolicy.ofMDP_toMDP
  right_inv := MdpHistoryPolicy.toMDP_ofMDP

/-- A `PMF`-valued `MDP.HistoryPolicy` embeds as a feasible `MdpHistoryPolicy` iff it is admissible
for `(fun s ↦ (A s : Set A))` in the sense of `MDP.IsAdmissibleHistoryPolicy`. -/
theorem isFeasibleHistoryPolicy_ofMDP_iff {S A : Type u} [Fintype A]
    (Aset : S → Finset A) (π : MDP.HistoryPolicy S A) :
    IsFeasibleHistoryPolicy Aset (MdpHistoryPolicy.ofMDP π) ↔
      MDP.IsAdmissibleHistoryPolicy (fun s ↦ (Aset s : Set A)) π := by
  rw [isFeasibleHistoryPolicy_iff, MDP.isAdmissibleHistoryPolicy_iff]
  constructor
  · intro h t hist a hpos
    by_contra ha
    have h0 := h t (MdpHistory.ofMDPHistory hist) a (by simpa using ha)
    rw [MdpHistoryPolicy.ofMDP_actDist, MdpHistory.toMDPHistory_ofMDPHistory,
      ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with h0 | htop
    · exact hpos.ne' h0
    · exact ((π t hist).apply_ne_top a) htop
  · intro h t hist a ha
    rw [MdpHistoryPolicy.ofMDP_actDist]
    by_cases hp : π t (MdpHistory.toMDPHistory hist) a = 0
    · simp [hp]
    · exfalso
      exact ha (by
        have hadm := h t (MdpHistory.toMDPHistory hist) a (pos_iff_ne_zero.mpr hp)
        simpa using hadm)

/-- A real-valued `MdpHistoryPolicy` maps under `MdpHistoryPolicy.toMDP` to an admissible
`MDP.HistoryPolicy` iff it satisfies `IsFeasibleHistoryPolicy`. -/
theorem isAdmissibleHistoryPolicy_toMDP_iff {S A : Type u} [Fintype A]
    (Aset : S → Finset A) (π : MdpHistoryPolicy S A) :
    MDP.IsAdmissibleHistoryPolicy (fun s ↦ (Aset s : Set A)) π.toMDP ↔
      IsFeasibleHistoryPolicy Aset π := by
  rw [← isFeasibleHistoryPolicy_ofMDP_iff, MdpHistoryPolicy.ofMDP_toMDP]

private lemma isMDPTransitionKernel_pmfToReal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) :
    IsMDPTransitionKernel (fun s a s' ↦ (P s a s').toReal) := by
  rw [isMDPTransitionKernel_iff]
  exact fun _ ↦ ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ PMF.sum_toReal_eq_one (P s _)⟩

private def prependMDPHistory {S A : Type u} (s₀ : S) (a : A) :
    ∀ {t : ℕ}, MDP.History S A t → MDP.History S A (t + 1)
  | 0, s₁ => (s₀, a, s₁)
  | _ + 1, (h, b, s') => (prependMDPHistory s₀ a h, b, s')

private lemma toMDPHistory_prepend {S A : Type u} (s₀ : S) (a : A) :
    ∀ {t : ℕ} (h : MdpHistory S A t),
      MdpHistory.toMDPHistory (h.prepend s₀ a) = prependMDPHistory s₀ a (MdpHistory.toMDPHistory h)
  | 0, .init _ => rfl
  | _ + 1, .step h b s => congrArg (fun x ↦ (x, b, s)) (toMDPHistory_prepend s₀ a h)

private lemma lastState_prependMDPHistory {S A : Type u} (s₀ : S) (a : A) :
    ∀ {t : ℕ} (h : MDP.History S A t), (prependMDPHistory s₀ a h).lastState = h.lastState
  | 0, _ => rfl
  | _ + 1, (_, _, _) => rfl

private def shiftMDPHistoryPolicy {S A : Type u} (π : MDP.HistoryPolicy S A)
    (s₀ : S) (a : A) : MDP.HistoryPolicy S A :=
  fun t h ↦ π (t + 1) (prependMDPHistory s₀ a h)

private lemma ofMDP_shift {S A : Type u} [Fintype A] (π : MDP.HistoryPolicy S A)
    (s₀ : S) (a : A) :
    (MdpHistoryPolicy.ofMDP π).shift s₀ a =
      MdpHistoryPolicy.ofMDP (shiftMDPHistoryPolicy π s₀ a) := by
  ext t h b
  simp [shiftMDPHistoryPolicy, toMDPHistory_prepend]

private lemma prefixPMF_succ_eq_bind {S A : Type u} (P : S → A → PMF S)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    ∀ t : ℕ, MDP.prefixPMF P π x₀ (t + 1) =
      (π 0 x₀).bind fun a ↦ (P x₀ a).bind fun x₁ ↦
        (MDP.prefixPMF P (shiftMDPHistoryPolicy π x₀ a) x₁ t).map (prependMDPHistory x₀ a)
  | 0 => by
    rw [MDP.prefixPMF_succ, MDP.prefixPMF_zero]
    refine (@PMF.pure_bind (MDP.History S A 0) (MDP.History S A 1) x₀
      (fun h ↦ (π 0 h).bind fun a ↦ (P h.lastState a).map fun x' ↦ (h, a, x'))).trans ?_
    refine congrArg (PMF.bind (π 0 x₀)) (funext fun a ↦ ?_)
    have hzero (x₁ : S) :
        (MDP.prefixPMF P (shiftMDPHistoryPolicy π x₀ a) x₁ 0).map (prependMDPHistory x₀ a) =
          PMF.pure ((x₀, a, x₁) : MDP.History S A 1) :=
      @PMF.pure_map (MDP.History S A 0) (MDP.History S A 1) (prependMDPHistory x₀ a) x₁
    simp_rw [hzero]
    exact (@PMF.bind_pure_comp S (MDP.History S A 1) (fun x₁ ↦ (x₀, a, x₁)) (P x₀ a)).symm
  | t + 1 => by
    rw [MDP.prefixPMF_succ, prefixPMF_succ_eq_bind P π x₀ t, PMF.bind_bind]
    refine congrArg (PMF.bind (π 0 x₀)) (funext fun a ↦ ?_)
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind (P x₀ a)) (funext fun x₁ ↦ ?_)
    rw [PMF.bind_map, MDP.prefixPMF_succ]
    refine Eq.trans ?_ (@PMF.map_bind (MDP.History S A t) (MDP.History S A (t + 1))
      (MDP.History S A (t + 2)) _ _ (prependMDPHistory x₀ a)).symm
    refine congrArg (PMF.bind (MDP.prefixPMF P (shiftMDPHistoryPolicy π x₀ a) x₁ t))
      (funext fun h ↦ ?_)
    change (π (t + 1) (prependMDPHistory x₀ a h)).bind
        (fun b ↦ (P (prependMDPHistory x₀ a h).lastState b).map fun s' ↦
          (prependMDPHistory x₀ a h, b, s')) =
      ((shiftMDPHistoryPolicy π x₀ a t h).bind
        (fun b ↦ (P h.lastState b).map fun s' ↦ (h, b, s')) :
          PMF (MDP.History S A (t + 1))).map (prependMDPHistory x₀ a)
    rw [lastState_prependMDPHistory]
    symm
    refine (@PMF.map_bind A (MDP.History S A (t + 1)) (MDP.History S A (t + 2))
      (shiftMDPHistoryPolicy π x₀ a t h) _ (prependMDPHistory x₀ a)).trans ?_
    refine congrArg (PMF.bind (π (t + 1) (prependMDPHistory x₀ a h))) (funext fun b ↦ ?_)
    refine (@PMF.map_comp S (MDP.History S A (t + 1)) (MDP.History S A (t + 2))
      (fun s' ↦ (h, b, s')) (P h.lastState b) (prependMDPHistory x₀ a)).trans ?_
    rfl

private noncomputable def prefixActionDist {S A : Type u} (P : S → A → PMF S)
    (π : MDP.HistoryPolicy S A) (x₀ : S) (t : ℕ) : PMF (S × A) :=
  (MDP.prefixPMF P π x₀ t).bind fun h ↦ (π t h).map fun a ↦ (h.lastState, a)

private lemma prefixActionDist_zero {S A : Type u} (P : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    (x₀ : S) : prefixActionDist P π x₀ 0 = (π 0 x₀).map fun a ↦ (x₀, a) :=
  @PMF.pure_bind (MDP.History S A 0) (S × A) x₀
    (fun h ↦ (π 0 h).map fun a ↦ (MDP.History.lastState h, a))

private lemma prefixActionDist_succ {S A : Type u} (P : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    (x₀ : S) (t : ℕ) :
    prefixActionDist P π x₀ (t + 1) = (π 0 x₀).bind fun a ↦ (P x₀ a).bind fun x₁ ↦
      prefixActionDist P (shiftMDPHistoryPolicy π x₀ a) x₁ t := by
  rw [prefixActionDist, prefixPMF_succ_eq_bind, PMF.bind_bind]
  refine congrArg (PMF.bind (π 0 x₀)) (funext fun a ↦ ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind (P x₀ a)) (funext fun x₁ ↦ ?_)
  rw [PMF.bind_map]
  refine congrArg (PMF.bind (MDP.prefixPMF P (shiftMDPHistoryPolicy π x₀ a) x₁ t))
    (funext fun h ↦ ?_)
  dsimp only [Function.comp_apply, shiftMDPHistoryPolicy]
  rw [lastState_prependMDPHistory]

private lemma lastState_trajToHistory {S A : Type u} :
    ∀ (t : ℕ) (ω : ℕ → S × A), (MDP.trajToHistory t ω).lastState = (ω t).1
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma map_trajMeasure_eval_eq_prefixActionDist {S A : Type u}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) (π : MDP.HistoryPolicy S A) (x₀ : S) (t : ℕ) :
    (MDP.trajMeasure P π x₀).map (fun ω : ℕ → S × A ↦ ω t) =
      (prefixActionDist P π x₀ t).toMeasure := by
  let projSA : MDP.History S A (t + 1) → S × A :=
    fun (h, a, _) ↦ (MDP.History.lastState (S := S) (A := A) (t := t) h, a)
  have hproj : Measurable projSA := measurable_of_countable _
  have hmap := congrArg (Measure.map projSA) (MDP.map_trajMeasure_eq_prefixPMF P π x₀ (t + 1))
  rw [Measure.map_map hproj (MDP.measurable_trajToHistory (t + 1)),
    PMF.toMeasure_map projSA _ hproj] at hmap
  have hcomp : projSA ∘ MDP.trajToHistory (t + 1) = fun ω : ℕ → S × A ↦ ω t := by
    ext1 ω
    change (MDP.History.lastState (MDP.trajToHistory t ω), (ω t).2) = ω t
    rw [lastState_trajToHistory]
  have hpmf : (MDP.prefixPMF P π x₀ (t + 1)).map projSA = prefixActionDist P π x₀ t := by
    rw [MDP.prefixPMF_succ]
    refine (@PMF.map_bind (MDP.History S A t) (MDP.History S A (t + 1)) (S × A)
      _ _ projSA).trans ?_
    refine congrArg (PMF.bind (MDP.prefixPMF P π x₀ t)) (funext fun h ↦ ?_)
    refine (@PMF.map_bind A (MDP.History S A (t + 1)) (S × A) (π t h) _ projSA).trans ?_
    refine congrArg (PMF.bind (π t h)) (funext fun a ↦ ?_)
    refine (@PMF.map_comp S (MDP.History S A (t + 1)) (S × A)
      (fun x' ↦ (h, a, x')) (P h.lastState a) projSA).trans ?_
    change (P h.lastState a).map (fun _ ↦ (h.lastState, a)) = PMF.pure (h.lastState, a)
    exact PMF.map_const _ _
  rw [hcomp, hpmf] at hmap
  exact hmap

private lemma sum_toReal_bind_eq {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    ∑ b : β, ((p.bind q) b).toReal * f b =
      ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * f b := by
  have hcoord (b : β) :
      ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hcoord, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _

private lemma sum_toReal_map_eq {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    ∑ b : β, ((p.map g) b).toReal * f b = ∑ a : α, (p a).toReal * f (g a) := by
  rw [← PMF.bind_pure_comp, sum_toReal_bind_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  classical
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

private lemma sum_prefixActionDist_eq_historyStageCost {S A : Type u} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) (π : MDP.HistoryPolicy S A) (t : ℕ) (x₀ : S) :
    ∑ sa : S × A, (prefixActionDist P π x₀ t sa).toReal * c sa.1 sa.2 =
      historyStageCost (fun s a s' ↦ (P s a s').toReal) c (MdpHistoryPolicy.ofMDP π) t x₀ := by
  induction t generalizing π x₀ with
  | zero =>
    rw [prefixActionDist_zero, sum_toReal_map_eq]
    rfl
  | succ t ih =>
    rw [prefixActionDist_succ, sum_toReal_bind_eq, historyStageCost_succ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [sum_toReal_bind_eq]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    congr 1
    rw [ofMDP_shift]
    exact ih (shiftMDPHistoryPolicy π x₀ a) x₁

/-- Expected discounted return under the Ionescu–Tulcea trajectory measure of
`π : MDP.HistoryPolicy` equals `historyDiscountedCost` applied to `MdpHistoryPolicy.ofMDP π`. -/
theorem integral_discountedReturn_eq_historyDiscountedCost {S A : Type u}
    [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (c : S → A → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    ∫ ω, MDP.discountedReturn c α ω ∂(MDP.trajMeasure P π x₀) =
      historyDiscountedCost (fun s a s' ↦ (P s a s').toReal) c α (MdpHistoryPolicy.ofMDP π) x₀ := by
  obtain ⟨M, hM₀, hC⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s a, |c s a| ≤ M :=
    ⟨∑ s : S, ∑ a : A, |c s a|,
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg (c s a),
      fun s a ↦
        (Finset.single_le_sum (fun a' _ ↦ abs_nonneg (c s a')) (Finset.mem_univ a)).trans
          (Finset.single_le_sum (fun s' _ ↦
            Finset.sum_nonneg fun a' _ ↦ abs_nonneg (c s' a')) (Finset.mem_univ s))⟩
  have hint_t (t : ℕ) :
      ∫ ω, α ^ t * c (ω t).1 (ω t).2 ∂(MDP.trajMeasure P π x₀) =
        α ^ t * historyStageCost (fun s a s' ↦ (P s a s').toReal) c
          (MdpHistoryPolicy.ofMDP π) t x₀ := by
    have hmeas : Measurable (fun sa : S × A ↦ α ^ t * c sa.1 sa.2) := measurable_of_countable _
    have hmap : ∫ ω, α ^ t * c (ω t).1 (ω t).2 ∂(MDP.trajMeasure P π x₀) =
        ∫ sa : S × A, α ^ t * c sa.1 sa.2 ∂(prefixActionDist P π x₀ t).toMeasure := by
      rw [← map_trajMeasure_eval_eq_prefixActionDist P π x₀ t,
        integral_map (measurable_pi_apply t).aemeasurable hmeas.aestronglyMeasurable]
    rw [hmap, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← sum_prefixActionDist_eq_historyStageCost, Finset.mul_sum]
    exact Finset.sum_congr rfl fun sa _ ↦ by ring
  have haes (t : ℕ) : AEStronglyMeasurable (fun ω : ℕ → S × A ↦ α ^ t * c (ω t).1 (ω t).2)
      (MDP.trajMeasure P π x₀) :=
    (measurable_const.mul ((measurable_of_countable (Function.uncurry c)).comp
      (measurable_pi_apply t))).aestronglyMeasurable
  have hne : ∑' t : ℕ, ∫⁻ ω, ‖α ^ t * c (ω t).1 (ω t).2‖ₑ
      ∂(MDP.trajMeasure P π x₀) ≠ ∞ := by
    have hle (t : ℕ) :
        ∫⁻ ω, ‖α ^ t * c (ω t).1 (ω t).2‖ₑ ∂(MDP.trajMeasure P π x₀) ≤
          ENNReal.ofReal (α ^ t * M) := by
      have hpt (ω : ℕ → S × A) :
          ‖α ^ t * c (ω t).1 (ω t).2‖ₑ ≤ ENNReal.ofReal (α ^ t * M) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (pow_nonneg hα₀ t)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hC _ _) (pow_nonneg hα₀ t))
      exact (lintegral_mono hpt).trans_eq (by
        rw [lintegral_const,
          @measure_univ _ _ (MDP.trajMeasure P π x₀)
            (MDP.instIsProbabilityMeasureTrajMeasure P π x₀),
          mul_one])
    have hsum_enn : (∑' t : ℕ, ENNReal.ofReal (α ^ t * M)) =
        ENNReal.ofReal (∑' t : ℕ, α ^ t * M) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun t ↦ mul_nonneg (pow_nonneg hα₀ t) hM₀)
        ((summable_geometric_of_lt_one hα₀ hα₁).mul_right M)).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne ((tsum_le_tsum hle).trans_eq hsum_enn)
  rw [show (∫ ω, MDP.discountedReturn c α ω ∂(MDP.trajMeasure P π x₀)) =
      ∫ ω, ∑' t : ℕ, α ^ t * c (ω t).1 (ω t).2 ∂(MDP.trajMeasure P π x₀) from rfl,
    integral_tsum haes hne, historyDiscountedCost_def]
  exact tsum_congr hint_t

/-- Discounted optimality of `feasibleOptValue` directly over all `PMF`-valued
`MDP.HistoryPolicy` instances admissible for `(fun s ↦ (Aset s : Set A))`. -/
theorem feasibleOptValue_le_integral_discountedReturn {S A : Type u}
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (Aset : S → Finset A) (hA : ∀ s, (Aset s).Nonempty)
    (P : S → A → PMF S) (c : S → A → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {π : MDP.HistoryPolicy S A}
    (hπ : MDP.IsAdmissibleHistoryPolicy (fun s ↦ (Aset s : Set A)) π) (x₀ : S) :
    feasibleOptValue (fun s a s' ↦ (P s a s').toReal) c Aset hA α x₀ ≤
      ∫ ω, MDP.discountedReturn c α ω ∂(MDP.trajMeasure P π x₀) := by
  rw [integral_discountedReturn_eq_historyDiscountedCost P c hα₀ hα₁ π x₀]
  exact feasibleOptValue_le_historyDiscountedCost hA
    ((isMDPTransitionKernel_pmfToReal P).isFeasibleMDPKernel Aset) c hα₀ hα₁
    ((isFeasibleHistoryPolicy_ofMDP_iff Aset π).mpr hπ) x₀

end MdpTrajectoryBridge

end ProbabilityTheory
