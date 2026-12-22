module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Nonstationary Markov Decision Processes and Backward Induction

This module formalizes finite-horizon nonstationary Markov decision processes (MDPs) over
time-indexed finite state spaces $(S_t)_{t=0}^{T}$ and finite nonempty action spaces
$(A_t)_{t=0}^{T-1}$, with Markov transition kernels $P_t : S_t \to A_t \to \mathrm{PMF}(S_{t+1})$,
stage costs $c_t : S_t \to A_t \to \mathbb{R}$, and terminal cost $c_T : S_T \to \mathbb{R}$.
It establishes backward dynamic programming and the optimality of deterministic Markovian
strategies over all history-dependent deterministic strategies.

## Main declarations

- `ProbabilityTheory.NonstationaryMDP`: finite-horizon nonstationary MDP structure with
  time-indexed state spaces $(S_t)_{t=0}^T$ and action spaces $(A_t)_{t=0}^{T-1}$ (complementing the
  time-homogeneous carrier `ProbabilityTheory.FiniteHorizonMDP` on fixed state/action types).
- `ProbabilityTheory.NonstationaryMDP.History`: recursive state-action history space $H_t$ and
  current-state projection `currState`.
- `ProbabilityTheory.NonstationaryMDP.HistoryStrategy`,
  `ProbabilityTheory.NonstationaryMDP.MarkovStrategy`,
  `ProbabilityTheory.NonstationaryMDP.toHistory`: history-dependent and Markovian strategies.
- `ProbabilityTheory.NonstationaryMDP.historyCostToGo`,
  `ProbabilityTheory.NonstationaryMDP.totalExpectedCost`,
  `ProbabilityTheory.NonstationaryMDP.markovValue`,
  `ProbabilityTheory.NonstationaryMDP.optValue`,
  `ProbabilityTheory.NonstationaryMDP.IsBellmanGreedy`: cost-to-go, backward value functions, and
  Bellman-greedy Markovian strategies.
- `ProbabilityTheory.NonstationaryMDP.historyCostToGo_toHistory`: Markovian strategies have
  history-independent cost-to-go coinciding with `markovValue`.
- `ProbabilityTheory.NonstationaryMDP.optValue_le_historyCostToGo`,
  `ProbabilityTheory.NonstationaryMDP.optTotalCost_le_totalExpectedCost`: lower bound of backward
  value functions over all history-dependent strategies.
- `ProbabilityTheory.NonstationaryMDP.exists_isBellmanGreedy`,
  `ProbabilityTheory.NonstationaryMDP.totalExpectedCost_eq_optTotalCost_of_isBellmanGreedy`,
  `ProbabilityTheory.NonstationaryMDP.exists_markovStrategy_totalExpectedCost_le`: existence and
  global optimality of Bellman-greedy Markovian strategies over all history-dependent strategies.
- `ProbabilityTheory.exists_nontrivial_nonstationaryMDP_strict_lt`: non-degenerate witness with
  distinct state-space cardinalities across stages and strict suboptimality of a non-greedy
  history-dependent strategy.

## References

* Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, *Optimal communication and
  control strategies in a multi-agent MDP problem*, arXiv:2104.10923 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

universe u

namespace ProbabilityTheory

/-- A finite-horizon nonstationary Markov decision process over horizon $T \in \mathbb{N}$ with
time-varying finite state spaces `State t` ($0 \le t \le T$), finite nonempty action spaces
`Action t` ($0 \le t < T$), Markov transition kernels `transition`, stage costs `stageCost`, and
terminal cost `terminalCost`. -/
structure NonstationaryMDP (T : ℕ) : Type (u + 1) where
  /-- State space at time $t \in \{0, \dots, T\}$. -/
  State : Fin (T + 1) → Type u
  /-- Action space at time $t \in \{0, \dots, T - 1\}$. -/
  Action : Fin T → Type u
  /-- Finiteness of each state space. -/
  stateFintype : ∀ t, Fintype (State t)
  /-- Finiteness of each action space. -/
  actionFintype : ∀ t, Fintype (Action t)
  /-- Nonemptiness of each action space. -/
  actionNonempty : ∀ t, Nonempty (Action t)
  /-- Markov transition kernel from time $t$ to time $t + 1$. -/
  transition : ∀ t : Fin T, State t.castSucc → Action t → PMF (State t.succ)
  /-- Running stage cost at time $t < T$. -/
  stageCost : ∀ t : Fin T, State t.castSucc → Action t → ℝ
  /-- Terminal cost at time $T$. -/
  terminalCost : State (Fin.last T) → ℝ

namespace NonstationaryMDP

variable {T : ℕ} (M : NonstationaryMDP.{u} T)

attribute [instance] stateFintype actionFintype actionNonempty

/-- State-action history up to time $k \le T$: $H_0 = S_0$ and
$H_{k+1} = H_k \times A_k \times S_{k+1}$. -/
def History : ∀ k : ℕ, k ≤ T → Type u
  | 0, _ => M.State ⟨0, Nat.zero_lt_succ T⟩
  | k + 1, hk =>
      History k (Nat.le_of_succ_le hk) × M.Action ⟨k, hk⟩ × M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩

/-- Unfolding formula for `History` at $k = 0$. -/
lemma history_zero : M.History 0 (Nat.zero_le T) = M.State ⟨0, Nat.zero_lt_succ T⟩ :=
  rfl

/-- Unfolding formula for `History` at $k + 1$. -/
lemma history_succ (k : ℕ) (hk : k + 1 ≤ T) :
    M.History (k + 1) hk =
      (M.History k (Nat.le_of_succ_le hk) × M.Action ⟨k, hk⟩ ×
        M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩) :=
  rfl

/-- Current state projection $\mathrm{curr}_k : H_k \to S_k$. -/
def currState : ∀ {k : ℕ} (hk : k ≤ T), M.History k hk → M.State ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _, s => s
  | _ + 1, _, h => h.2.2

/-- Evaluating `currState` at $k = 0$. -/
@[simp, grind =]
lemma currState_zero (s : M.State ⟨0, Nat.zero_lt_succ T⟩) :
    M.currState (Nat.zero_le T) s = s :=
  rfl

/-- Evaluating `currState` at a successor history $(h, a, s')$. -/
@[simp, grind =]
lemma currState_succ {k : ℕ} (hk : k + 1 ≤ T)
    (h : M.History k (Nat.le_of_succ_le hk)) (a : M.Action ⟨k, hk⟩)
    (s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩) :
    M.currState hk (h, a, s') = s' :=
  rfl

/-- A deterministic history-dependent strategy choosing an action in $A_k$ as a function of the
history $h_k \in H_k$ for each $k < T$. -/
abbrev HistoryStrategy : Type u :=
  ∀ (k : ℕ) (hk : k < T), M.History k (Nat.le_of_lt hk) → M.Action ⟨k, hk⟩

/-- A deterministic Markovian strategy choosing an action in $A_t$ as a function of the current
state $s_t \in S_t$ for each $t < T$. -/
abbrev MarkovStrategy : Type u :=
  ∀ t : Fin T, M.State t.castSucc → M.Action t

/-- Canonical embedding of a Markovian strategy into history-dependent strategies via the
current-state projection. -/
def toHistory (μ : M.MarkovStrategy) : M.HistoryStrategy :=
  fun k hk h ↦ μ ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h)

/-- Unfolding formula for `toHistory`. -/
lemma toHistory_def (μ : M.MarkovStrategy) :
    M.toHistory μ = fun k hk h ↦ μ ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) :=
  rfl

/-- Applying an embedded Markovian strategy to a history evaluates it at the current state. -/
@[simp, grind =]
lemma toHistory_apply (μ : M.MarkovStrategy) {k : ℕ} (hk : k < T)
    (h : M.History k (Nat.le_of_lt hk)) :
    M.toHistory μ k hk h = μ ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) :=
  rfl

/-- Backward expected cost-to-go $J_k^\pi(h_k)$ of a history-dependent strategy $\pi$ from step
$k \le T$ onward, defined by recursion on the remaining horizon $r = T - k$. -/
noncomputable def historyCostToGoAux (π : M.HistoryStrategy) :
    ∀ (r : ℕ) (k : ℕ) (hkr : k + r = T), M.History k (by omega) → ℝ
  | 0, k, hkr, h => by
      have hkT : k = T := by omega
      subst hkT
      exact M.terminalCost (M.currState (le_refl k) h)
  | r + 1, k, hkr, h =>
      let hk : k < T := by omega
      let a : M.Action ⟨k, hk⟩ := π k hk h
      M.stageCost ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) a +
        ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
          (M.transition ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) a s').toReal *
            historyCostToGoAux π r (k + 1) (by omega) (h, a, s')

/-- Expected cost-to-go $J_k^\pi(h_k)$ of a history-dependent strategy $\pi$ from step $k \le T$
and history $h_k \in H_k$. -/
noncomputable def historyCostToGo (π : M.HistoryStrategy) (k : ℕ) (hk : k ≤ T)
    (h : M.History k hk) : ℝ :=
  M.historyCostToGoAux π (T - k) k (Nat.add_sub_of_le hk) h

private lemma historyCostToGoAux_eq_of_eq (π : M.HistoryStrategy)
    {r₁ r₂ k : ℕ} (hr : r₁ = r₂) (hkr₁ : k + r₁ = T) (hkr₂ : k + r₂ = T)
    (h : M.History k (by omega)) :
    M.historyCostToGoAux π r₁ k hkr₁ h = M.historyCostToGoAux π r₂ k hkr₂ h := by
  subst hr
  rfl

/-- At the terminal horizon $k = T$, the cost-to-go equals the terminal cost of the final state. -/
@[simp, grind =]
lemma historyCostToGo_last (π : M.HistoryStrategy) (h : M.History T (le_refl T)) :
    M.historyCostToGo π T (le_refl T) h = M.terminalCost (M.currState (le_refl T) h) := by
  unfold historyCostToGo
  rw [M.historyCostToGoAux_eq_of_eq π (Nat.sub_self T) (Nat.add_sub_of_le (le_refl T))
    (Nat.add_zero T) h]
  rfl

/-- One-step backward Bellman recursion for `historyCostToGo` at $k < T$. -/
lemma historyCostToGo_step (π : M.HistoryStrategy) {k : ℕ} (hk : k < T)
    (h : M.History k (Nat.le_of_lt hk)) :
    M.historyCostToGo π k (Nat.le_of_lt hk) h =
      M.stageCost ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) (π k hk h) +
        ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
          (M.transition ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) (π k hk h) s').toReal *
            M.historyCostToGo π (k + 1) hk (h, π k hk h, s') := by
  unfold historyCostToGo
  rw [M.historyCostToGoAux_eq_of_eq π (r₂ := (T - (k + 1)) + 1) (by omega)
    (Nat.add_sub_of_le (Nat.le_of_lt hk)) (by omega) h]
  rfl

/-- Total expected cost of a history-dependent strategy $\pi$ under initial state distribution
$\nu_0 \in \mathrm{PMF}(S_0)$. -/
noncomputable def totalExpectedCost (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ T⟩))
    (π : M.HistoryStrategy) : ℝ :=
  ∑ s₀ : M.State ⟨0, Nat.zero_lt_succ T⟩, (ν₀ s₀).toReal * M.historyCostToGo π 0 (Nat.zero_le T) s₀

/-- Unfolding formula for `totalExpectedCost`. -/
lemma totalExpectedCost_def (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ T⟩))
    (π : M.HistoryStrategy) :
    M.totalExpectedCost ν₀ π =
      ∑ s₀ : M.State ⟨0, Nat.zero_lt_succ T⟩,
        (ν₀ s₀).toReal * M.historyCostToGo π 0 (Nat.zero_le T) s₀ :=
  rfl

/-- Backward value function $V_k^\mu(s)$ of a Markovian strategy $\mu$, defined by recursion on
$r = T - k$. -/
noncomputable def markovValueAux (μ : M.MarkovStrategy) :
    ∀ (r : ℕ) (k : ℕ) (hkr : k + r = T), M.State ⟨k, by omega⟩ → ℝ
  | 0, k, hkr, s => by
      have hkT : k = T := by omega
      subst hkT
      exact M.terminalCost s
  | r + 1, k, hkr, s =>
      let hk : k < T := by omega
      let a := μ ⟨k, hk⟩ s
      M.stageCost ⟨k, hk⟩ s a +
        ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
          (M.transition ⟨k, hk⟩ s a s').toReal *
            markovValueAux μ r (k + 1) (by omega) s'

/-- Value function $V_k^\mu(s)$ of a Markovian strategy $\mu$ from time $k \le T$ and state
$s \in S_k$. -/
noncomputable def markovValue (μ : M.MarkovStrategy) (k : ℕ) (hk : k ≤ T)
    (s : M.State ⟨k, Nat.lt_succ_of_le hk⟩) : ℝ :=
  M.markovValueAux μ (T - k) k (Nat.add_sub_of_le hk) s

private lemma markovValueAux_eq_of_eq (μ : M.MarkovStrategy)
    {r₁ r₂ k : ℕ} (hr : r₁ = r₂) (hkr₁ : k + r₁ = T) (hkr₂ : k + r₂ = T)
    (s : M.State ⟨k, by omega⟩) :
    M.markovValueAux μ r₁ k hkr₁ s = M.markovValueAux μ r₂ k hkr₂ s := by
  subst hr
  rfl

/-- Terminal value of `markovValue` at $k = T$. -/
@[simp, grind =]
lemma markovValue_last (μ : M.MarkovStrategy) (s : M.State (Fin.last T)) :
    M.markovValue μ T (le_refl T) s = M.terminalCost s := by
  unfold markovValue
  rw [M.markovValueAux_eq_of_eq μ (Nat.sub_self T) (Nat.add_sub_of_le (le_refl T))
    (Nat.add_zero T) s]
  rfl

/-- One-step backward recursion for `markovValue` at $k < T$. -/
lemma markovValue_step (μ : M.MarkovStrategy) {k : ℕ} (hk : k < T)
    (s : M.State ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩) :
    M.markovValue μ k (Nat.le_of_lt hk) s =
      M.stageCost ⟨k, hk⟩ s (μ ⟨k, hk⟩ s) +
        ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
          (M.transition ⟨k, hk⟩ s (μ ⟨k, hk⟩ s) s').toReal *
            M.markovValue μ (k + 1) hk s' := by
  unfold markovValue
  rw [M.markovValueAux_eq_of_eq μ (r₂ := (T - (k + 1)) + 1) (by omega)
    (Nat.add_sub_of_le (Nat.le_of_lt hk)) (by omega) s]
  rfl

/-- Optimal backward value function $V_k^*(s)$ defined by recursion on $r = T - k$. -/
noncomputable def optValueAux :
    ∀ (r : ℕ) (k : ℕ) (hkr : k + r = T), M.State ⟨k, by omega⟩ → ℝ
  | 0, k, hkr, s => by
      have hkT : k = T := by omega
      subst hkT
      exact M.terminalCost s
  | r + 1, k, hkr, s =>
      let hk : k < T := by omega
      Finset.univ.inf' Finset.univ_nonempty fun a : M.Action ⟨k, hk⟩ ↦
        M.stageCost ⟨k, hk⟩ s a +
          ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
            (M.transition ⟨k, hk⟩ s a s').toReal *
              optValueAux r (k + 1) (by omega) s'

/-- Optimal backward value function $V_k(s)$ at time $k \le T$ and state $s \in S_k$. -/
noncomputable def optValue (k : ℕ) (hk : k ≤ T)
    (s : M.State ⟨k, Nat.lt_succ_of_le hk⟩) : ℝ :=
  M.optValueAux (T - k) k (Nat.add_sub_of_le hk) s

private lemma optValueAux_eq_of_eq
    {r₁ r₂ k : ℕ} (hr : r₁ = r₂) (hkr₁ : k + r₁ = T) (hkr₂ : k + r₂ = T)
    (s : M.State ⟨k, by omega⟩) :
    M.optValueAux r₁ k hkr₁ s = M.optValueAux r₂ k hkr₂ s := by
  subst hr
  rfl

/-- Optimal one-step state-action $Q$-value at time $k < T$. -/
noncomputable def optQValue {k : ℕ} (hk : k < T)
    (s : M.State ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩) (a : M.Action ⟨k, hk⟩) : ℝ :=
  M.stageCost ⟨k, hk⟩ s a +
    ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
      (M.transition ⟨k, hk⟩ s a s').toReal * M.optValue (k + 1) hk s'

/-- Unfolding formula for `optQValue`. -/
lemma optQValue_def {k : ℕ} (hk : k < T)
    (s : M.State ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩) (a : M.Action ⟨k, hk⟩) :
    M.optQValue hk s a =
      M.stageCost ⟨k, hk⟩ s a +
        ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
          (M.transition ⟨k, hk⟩ s a s').toReal * M.optValue (k + 1) hk s' :=
  rfl

/-- Terminal value of `optValue` at $k = T$. -/
@[simp, grind =]
lemma optValue_last (s : M.State (Fin.last T)) :
    M.optValue T (le_refl T) s = M.terminalCost s := by
  unfold optValue
  rw [M.optValueAux_eq_of_eq (Nat.sub_self T) (Nat.add_sub_of_le (le_refl T))
    (Nat.add_zero T) s]
  rfl

/-- One-step Bellman optimality equation for `optValue` at $k < T$. -/
lemma optValue_step {k : ℕ} (hk : k < T)
    (s : M.State ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩) :
    M.optValue k (Nat.le_of_lt hk) s =
      Finset.univ.inf' Finset.univ_nonempty (M.optQValue hk s) := by
  unfold optValue optQValue
  rw [M.optValueAux_eq_of_eq (r₂ := (T - (k + 1)) + 1) (by omega)
    (Nat.add_sub_of_le (Nat.le_of_lt hk)) (by omega) s]
  rfl

/-- Optimal total expected cost from initial state distribution $\nu_0 \in \mathrm{PMF}(S_0)$. -/
noncomputable def optTotalCost (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ T⟩)) : ℝ :=
  ∑ s₀ : M.State ⟨0, Nat.zero_lt_succ T⟩, (ν₀ s₀).toReal * M.optValue 0 (Nat.zero_le T) s₀

/-- Unfolding formula for `optTotalCost`. -/
lemma optTotalCost_def (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ T⟩)) :
    M.optTotalCost ν₀ =
      ∑ s₀ : M.State ⟨0, Nat.zero_lt_succ T⟩, (ν₀ s₀).toReal * M.optValue 0 (Nat.zero_le T) s₀ :=
  rfl

/-- A Markovian strategy $\mu$ is Bellman-greedy if at every stage $t < T$ and state $s \in S_t$,
the action $\mu_t(s)$ attains the Bellman minimum `optValue`. -/
def IsBellmanGreedy (μ : M.MarkovStrategy) : Prop :=
  ∀ (t : Fin T) (s : M.State t.castSucc),
    M.optQValue t.isLt s (μ t s) = M.optValue t.val (Nat.le_of_lt t.isLt) s

/-- Unfolding formula for `IsBellmanGreedy`. -/
lemma isBellmanGreedy_def (μ : M.MarkovStrategy) :
    M.IsBellmanGreedy μ =
      (∀ (t : Fin T) (s : M.State t.castSucc),
        M.optQValue t.isLt s (μ t s) = M.optValue t.val (Nat.le_of_lt t.isLt) s) :=
  rfl

/-- Pointwise characterization of `IsBellmanGreedy`. -/
@[simp, grind =]
lemma isBellmanGreedy_iff (μ : M.MarkovStrategy) :
    M.IsBellmanGreedy μ ↔
      ∀ (t : Fin T) (s : M.State t.castSucc),
        M.optQValue t.isLt s (μ t s) = M.optValue t.val (Nat.le_of_lt t.isLt) s :=
  Iff.rfl

private lemma historyCostToGoAux_toHistory (μ : M.MarkovStrategy) :
    ∀ (r k : ℕ) (hkr : k + r = T) (h : M.History k (by omega)),
      M.historyCostToGoAux (M.toHistory μ) r k hkr h =
        M.markovValueAux μ r k hkr (M.currState (by omega) h)
  | 0, k, hkr, h => by
      have hkT : k = T := by omega
      subst hkT
      rfl
  | r + 1, k, hkr, h => by
      simp only [historyCostToGoAux, markovValueAux, toHistory_apply]
      congr 1
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [historyCostToGoAux_toHistory μ r (k + 1) (by omega)
        (h, μ ⟨k, by omega⟩ (M.currState (by omega) h), s'), currState_succ]

/-- For every Markovian strategy $\mu$, the cost-to-go of its history embedding depends on the
history only through the current state and coincides with `markovValue`. -/
theorem historyCostToGo_toHistory (μ : M.MarkovStrategy) (k : ℕ) (hk : k ≤ T)
    (h : M.History k hk) :
    M.historyCostToGo (M.toHistory μ) k hk h = M.markovValue μ k hk (M.currState hk h) :=
  M.historyCostToGoAux_toHistory μ (T - k) k (Nat.add_sub_of_le hk) h

private lemma optValueAux_le_historyCostToGoAux (π : M.HistoryStrategy) :
    ∀ (r k : ℕ) (hkr : k + r = T) (h : M.History k (by omega)),
      M.optValueAux r k hkr (M.currState (by omega) h) ≤
        M.historyCostToGoAux π r k hkr h
  | 0, k, hkr, h => by
      have hkT : k = T := by omega
      subst hkT
      exact le_rfl
  | r + 1, k, hkr, h => by
      have hk : k < T := by omega
      simp only [optValueAux, historyCostToGoAux]
      calc
        Finset.univ.inf' Finset.univ_nonempty (fun a : M.Action ⟨k, hk⟩ ↦
            M.stageCost ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) a +
              ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
                (M.transition ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) a s').toReal *
                  M.optValueAux r (k + 1) (by omega) s')
            ≤ M.stageCost ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) (π k hk h) +
                ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
                  (M.transition ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) (π k hk h) s').toReal *
                    M.optValueAux r (k + 1) (by omega) s' :=
          Finset.inf'_le _ (Finset.mem_univ (π k hk h))
        _ ≤ M.stageCost ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) (π k hk h) +
              ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
                (M.transition ⟨k, hk⟩ (M.currState (Nat.le_of_lt hk) h) (π k hk h) s').toReal *
                  M.historyCostToGoAux π r (k + 1) (by omega) (h, π k hk h, s') := by
          gcongr with s' _
          simpa [currState_succ] using
            optValueAux_le_historyCostToGoAux π r (k + 1) (by omega) (h, π k hk h, s')

/-- The optimal backward value function lower-bounds the cost-to-go of every history-dependent
strategy at every stage and history. -/
theorem optValue_le_historyCostToGo (π : M.HistoryStrategy) (k : ℕ) (hk : k ≤ T)
    (h : M.History k hk) :
    M.optValue k hk (M.currState hk h) ≤ M.historyCostToGo π k hk h :=
  M.optValueAux_le_historyCostToGoAux π (T - k) k (Nat.add_sub_of_le hk) h

/-- The optimal total expected cost lower-bounds the total expected cost of every history-dependent
strategy under every initial state distribution. -/
theorem optTotalCost_le_totalExpectedCost (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ T⟩))
    (π : M.HistoryStrategy) :
    M.optTotalCost ν₀ ≤ M.totalExpectedCost ν₀ π := by
  rw [optTotalCost_def, totalExpectedCost_def]
  refine Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simpa using M.optValue_le_historyCostToGo π 0 (Nat.zero_le T) s₀

/-- Existence of a Bellman-greedy Markovian strategy. -/
theorem exists_isBellmanGreedy : ∃ μ : M.MarkovStrategy, M.IsBellmanGreedy μ := by
  have hchoice :
      ∀ (t : Fin T) (s : M.State t.castSucc),
        ∃ a : M.Action t, M.optQValue t.isLt s a = M.optValue t.val (Nat.le_of_lt t.isLt) s := by
    intro t s
    obtain ⟨a, _, ha⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (M.optQValue t.isLt s)
    exact ⟨a, (M.optValue_step t.isLt s).trans ha |>.symm⟩
  choose μ hμ using hchoice
  exact ⟨μ, hμ⟩

private lemma markovValueAux_eq_optValueAux_of_isBellmanGreedy {μ : M.MarkovStrategy}
    (hμ : M.IsBellmanGreedy μ) :
    ∀ (r k : ℕ) (hkr : k + r = T) (s : M.State ⟨k, by omega⟩),
      M.markovValueAux μ r k hkr s = M.optValueAux r k hkr s
  | 0, k, hkr, s => by
      have hkT : k = T := by omega
      subst hkT
      rfl
  | r + 1, k, hkr, s => by
      have hk : k < T := by omega
      have hstep :
          M.markovValueAux μ (r + 1) k hkr s =
            M.stageCost ⟨k, hk⟩ s (μ ⟨k, hk⟩ s) +
              ∑ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
                (M.transition ⟨k, hk⟩ s (μ ⟨k, hk⟩ s) s').toReal *
                  M.optValueAux r (k + 1) (by omega) s' := by
        simp only [markovValueAux]
        congr 1
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [markovValueAux_eq_optValueAux_of_isBellmanGreedy hμ r (k + 1) (by omega) s']
      rw [hstep]
      have hg := hμ ⟨k, hk⟩ s
      rw [optQValue_def] at hg
      have h1 : ∀ s' : M.State ⟨k + 1, Nat.lt_succ_of_le hk⟩,
          M.optValue (k + 1) hk s' = M.optValueAux r (k + 1) (by omega) s' := fun s' ↦
        M.optValueAux_eq_of_eq (by omega) (Nat.add_sub_of_le hk) (by omega) s'
      have h2 : M.optValue k (Nat.le_of_lt hk) s = M.optValueAux (r + 1) k hkr s :=
        M.optValueAux_eq_of_eq (by omega) (Nat.add_sub_of_le (Nat.le_of_lt hk)) hkr s
      simp_rw [← h1]
      rw [← h2]
      exact hg

/-- Every Bellman-greedy Markovian strategy attains `optValue` at every stage and state. -/
theorem markovValue_eq_optValue_of_isBellmanGreedy {μ : M.MarkovStrategy}
    (hμ : M.IsBellmanGreedy μ) (k : ℕ) (hk : k ≤ T)
    (s : M.State ⟨k, Nat.lt_succ_of_le hk⟩) :
    M.markovValue μ k hk s = M.optValue k hk s :=
  M.markovValueAux_eq_optValueAux_of_isBellmanGreedy hμ (T - k) k (Nat.add_sub_of_le hk) s

/-- Every Bellman-greedy Markovian strategy attains the optimal total expected cost for every
initial state distribution. -/
theorem totalExpectedCost_eq_optTotalCost_of_isBellmanGreedy
    (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ T⟩)) {μ : M.MarkovStrategy}
    (hμ : M.IsBellmanGreedy μ) :
    M.totalExpectedCost ν₀ (M.toHistory μ) = M.optTotalCost ν₀ := by
  rw [totalExpectedCost_def, optTotalCost_def]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [M.historyCostToGo_toHistory μ 0 (Nat.zero_le T) s₀, currState_zero,
    M.markovValue_eq_optValue_of_isBellmanGreedy hμ 0 (Nat.zero_le T) s₀]

/-- Every Bellman-greedy Markovian strategy is globally optimal among all history-dependent
strategies for every initial state distribution. -/
theorem totalExpectedCost_le_of_isBellmanGreedy
    (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ T⟩)) {μ : M.MarkovStrategy}
    (hμ : M.IsBellmanGreedy μ) (π : M.HistoryStrategy) :
    M.totalExpectedCost ν₀ (M.toHistory μ) ≤ M.totalExpectedCost ν₀ π := by
  rw [M.totalExpectedCost_eq_optTotalCost_of_isBellmanGreedy ν₀ hμ]
  exact M.optTotalCost_le_totalExpectedCost ν₀ π

/-- Restricting attention from history-dependent strategies to Markovian strategies is without loss
of optimality in any finite-horizon nonstationary MDP. -/
theorem exists_markovStrategy_totalExpectedCost_le
    (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ T⟩)) :
    ∃ μ : M.MarkovStrategy, ∀ π : M.HistoryStrategy,
      M.totalExpectedCost ν₀ (M.toHistory μ) ≤ M.totalExpectedCost ν₀ π := by
  obtain ⟨μ, hμ⟩ := M.exists_isBellmanGreedy
  exact ⟨μ, M.totalExpectedCost_le_of_isBellmanGreedy ν₀ hμ⟩

end NonstationaryMDP

private abbrev witnessState (t : Fin 3) : Type :=
  Fin (if t.val = 1 then 3 else 2)

private noncomputable abbrev witnessNonstationaryMDP : NonstationaryMDP.{0} 2 where
  State := witnessState
  Action _ := Fin 2
  stateFintype _ := inferInstance
  actionFintype _ := inferInstance
  actionNonempty _ := ⟨0⟩
  transition
    | ⟨0, _⟩, s, a => PMF.pure ⟨(s.val + a.val) % 3, Nat.mod_lt _ (by decide)⟩
    | ⟨1, _⟩, s, a => PMF.pure ⟨(s.val + a.val) % 2, Nat.mod_lt _ (by decide)⟩
  stageCost
    | ⟨0, _⟩, _, a => if a.val = 0 then 0 else 2
    | ⟨1, _⟩, s, a => if (s.val + a.val) % 2 = 0 then 0 else 3
  terminalCost s := if s.val = 0 then 0 else 1

/-- Non-degenerate horizon-$2$ nonstationary MDP witness with genuinely time-varying state-space
cardinalities ($|S_0| = 2 \ne 3 = |S_1|$) where a Bellman-greedy Markovian strategy strictly
outperforms a history-dependent strategy. -/
theorem exists_nontrivial_nonstationaryMDP_strict_lt :
    ∃ (M : NonstationaryMDP.{0} 2) (ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ 2⟩))
      (μ : M.MarkovStrategy) (π : M.HistoryStrategy),
      Fintype.card (M.State ⟨0, by decide⟩) ≠ Fintype.card (M.State ⟨1, by decide⟩) ∧
        M.IsBellmanGreedy μ ∧
        M.totalExpectedCost ν₀ (M.toHistory μ) < M.totalExpectedCost ν₀ π := by
  classical
  let M := witnessNonstationaryMDP
  let s₀ : M.State ⟨0, Nat.zero_lt_succ 2⟩ := (0 : Fin 2)
  let ν₀ : PMF (M.State ⟨0, Nat.zero_lt_succ 2⟩) := PMF.pure s₀
  let μ₀ : M.MarkovStrategy
    | ⟨0, _⟩, _ => (0 : Fin 2)
    | ⟨1, _⟩, s => (⟨s.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  have hcard : Fintype.card (M.State ⟨0, by decide⟩) ≠ Fintype.card (M.State ⟨1, by decide⟩) := by
    decide
  have hpure_sum : ∀ {α : Type} [Fintype α] [DecidableEq α] (x : α) (f : α → ℝ),
      (∑ y : α, (PMF.pure x y).toReal * f y) = f x := fun x f ↦ by
    rw [Finset.sum_eq_single x]
    · simp [PMF.pure_apply]
    · intro y _ hne; simp [PMF.pure_apply, hne]
    · exact fun habs ↦ absurd (Finset.mem_univ x) habs
  let h₀ : M.History 0 (Nat.zero_le 2) := s₀
  have hcost_pure : ∀ π : M.HistoryStrategy,
      M.totalExpectedCost ν₀ π = M.historyCostToGo π 0 (Nat.zero_le 2) h₀ :=
    fun π ↦ hpure_sum s₀ (fun x ↦ M.historyCostToGo π 0 (Nat.zero_le 2) x)
  have hμ₀_step1 : ∀ s₁ : M.State ⟨1, by decide⟩, M.markovValue μ₀ 1 (by decide) s₁ = 0 :=
    fun s₁ ↦ by
      have hstep := M.markovValue_step μ₀ (by decide : 1 < 2) s₁
      let s₂ : M.State ⟨2, by decide⟩ := ⟨(s₁.val + s₁.val % 2) % 2, Nat.mod_lt _ (by decide)⟩
      have hsum : (∑ y : M.State ⟨2, by decide⟩,
          (M.transition ⟨1, by decide⟩ s₁ (μ₀ ⟨1, by decide⟩ s₁) y).toReal *
            M.markovValue μ₀ 2 le_rfl y) = M.terminalCost s₂ :=
        (hpure_sum s₂ (fun y ↦ M.markovValue μ₀ 2 le_rfl y)).trans (M.markovValue_last μ₀ s₂)
      have hmod : (s₁.val + s₁.val % 2) % 2 = 0 := by omega
      have hst : M.stageCost ⟨1, by decide⟩ s₁ (μ₀ ⟨1, by decide⟩ s₁) = 0 := by
        change (if (s₁.val + s₁.val % 2) % 2 = 0 then (0 : ℝ) else 3) = 0
        simp [hmod]
      have hterm : M.terminalCost s₂ = 0 := by
        change (if (s₁.val + s₁.val % 2) % 2 = 0 then (0 : ℝ) else 1) = 0
        simp [hmod]
      linarith
  have hμ₀_cost : M.totalExpectedCost ν₀ (M.toHistory μ₀) = 0 := by
    rw [hcost_pure, M.historyCostToGo_toHistory]
    have hcurr : M.currState (Nat.zero_le 2) h₀ = s₀ := rfl
    rw [hcurr]
    have hstep0 := M.markovValue_step μ₀ (by decide : 0 < 2) s₀
    let s₁₀ : M.State ⟨1, by decide⟩ := ⟨0, by decide⟩
    have hst0 : M.stageCost ⟨0, by decide⟩ s₀ (μ₀ ⟨0, by decide⟩ s₀) = 0 := rfl
    have hsum0 : (∑ y : M.State ⟨1, by decide⟩,
        (M.transition ⟨0, by decide⟩ s₀ (μ₀ ⟨0, by decide⟩ s₀) y).toReal *
          M.markovValue μ₀ 1 (by decide) y) = 0 :=
      (hpure_sum s₁₀ (fun y ↦ M.markovValue μ₀ 1 (by decide) y)).trans (hμ₀_step1 s₁₀)
    linarith
  let πBad : M.HistoryStrategy := fun k hk h ↦
    match k, hk, h with
    | 0, _, _ => (1 : Fin 2)
    | 1, _, (h0, _, _) => h0
  have hπBad_step1 : ∀ (h₁ : M.History 1 (by decide)),
      0 ≤ M.historyCostToGo πBad 1 (by decide) h₁ := fun h₁ ↦ by
    rw [M.historyCostToGo_step πBad (by decide : 1 < 2) h₁]
    refine add_nonneg ?_ (Finset.sum_nonneg fun s₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_)
    · change 0 ≤ (if ((M.currState (by decide) h₁).val + (πBad 1 (by decide) h₁).val) % 2 = 0
        then (0 : ℝ) else 3)
      by_cases hpar : ((M.currState (by decide) h₁).val + (πBad 1 (by decide) h₁).val) % 2 = 0 <;>
        simp [hpar]
    · have hlast : M.historyCostToGo πBad (1 + 1) (by decide) (h₁, πBad 1 (by decide) h₁, s₂) =
          M.terminalCost (M.currState le_rfl (h₁, πBad 1 (by decide) h₁, s₂)) :=
        M.historyCostToGo_last πBad (h₁, πBad 1 (by decide) h₁, s₂)
      rw [hlast]
      change 0 ≤ (if s₂.val = 0 then (0 : ℝ) else 1)
      by_cases hs₂ : s₂.val = 0 <;> simp [hs₂]
  have hπBad_pos : 0 < M.totalExpectedCost ν₀ πBad := by
    rw [hcost_pure, M.historyCostToGo_step πBad (by decide : 0 < 2)]
    have hstage : M.stageCost ⟨0, by decide⟩ (M.currState (by decide) h₀)
        (πBad 0 (by decide) h₀) = 2 := rfl
    have hsum_nn : 0 ≤ ∑ s₁ : M.State ⟨1, by decide⟩,
        (M.transition ⟨0, by decide⟩ (M.currState (by decide) h₀)
          (πBad 0 (by decide) h₀) s₁).toReal *
          M.historyCostToGo πBad 1 (by decide) (h₀, πBad 0 (by decide) h₀, s₁) :=
      Finset.sum_nonneg fun s₁ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hπBad_step1 _)
    linarith
  obtain ⟨μ, hμ⟩ := M.exists_isBellmanGreedy
  refine ⟨M, ν₀, μ, πBad, hcard, hμ, ?_⟩
  have hle : M.totalExpectedCost ν₀ (M.toHistory μ) ≤ 0 :=
    (M.totalExpectedCost_le_of_isBellmanGreedy ν₀ hμ (M.toHistory μ₀)).trans_eq hμ₀_cost
  linarith

end ProbabilityTheory
