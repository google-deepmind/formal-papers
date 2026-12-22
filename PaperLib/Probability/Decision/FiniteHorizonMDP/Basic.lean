module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Markov Decision Processes: Backward Induction and Disturbance Monotonicity

Operator-theoretic foundations for finite-horizon, non-stationary Markov decision processes on
finite state spaces with stage- and state-dependent feasible action sets, directly on canonical
`Mathlib` probability mass functions (`PMF`) and supremum-norm value vectors (`S → ℝ`).

## Main declarations

- `ProbabilityTheory.fhActionVal`, `ProbabilityTheory.fhPolicyBellmanOp`,
  `ProbabilityTheory.fhOptBellmanOp`, `ProbabilityTheory.fhPolicyValue`,
  `ProbabilityTheory.fhOptValue`: stagewise $Q$-value operator, deterministic and optimal Bellman
  operators, and backward-induction policy and optimal value recursions.
- `ProbabilityTheory.IsFhFeasiblePolicy`, `ProbabilityTheory.IsFhStageGreedy`,
  `ProbabilityTheory.IsFhGreedyPolicy`, `ProbabilityTheory.fhGreedyRule`: feasible Markovian
  policies, stagewise Bellman greediness, and canonical greedy action selection.
- `ProbabilityTheory.fhPolicyValue_le_fhOptValue`,
  `ProbabilityTheory.fhPolicyValue_eq_fhOptValue_iff_greedy`,
  `ProbabilityTheory.exists_fhGreedyPolicy_eq_fhOptValue`: backward-induction verification,
  optimality characterization, and existence of optimal deterministic Markovian policies.
- `ProbabilityTheory.fhMarkovOp`, `ProbabilityTheory.fhPropagator`,
  `ProbabilityTheory.fhPolicyValue_eq_sum_propagator`,
  `ProbabilityTheory.fhOptValue_sub_fhPolicyValue_eq_sum_propagator`,
  `ProbabilityTheory.norm_fhOptValue_sub_le`: advantage telescoping, approximate greediness error
  bounds, and reward perturbation stability.
- `ProbabilityTheory.fhDisturbanceKernel`, `ProbabilityTheory.fhDisturbanceReward`,
  `ProbabilityTheory.fhActionVal_disturbance_eq`,
  `ProbabilityTheory.fhOptValue_mono_of_dominating`,
  `ProbabilityTheory.fhOptValue_mono_of_disturbance`: exogenous disturbance pushforward
  representation and multidimensional value-function monotonicity on partial orders, with a
  `Fin 2` sharpness witness.

## References

* Amin Asadi, Sarah Nurre Pinkley, *A Monotone Approximate Dynamic Programming Approach for the
  Stochastic Scheduling, Allocation, and Inventory Replenishment Problem: Applications to Drone
  and Electric Vehicle Battery Swap Stations*, arXiv:2105.07026 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

private lemma nat_le_backward_ind {P : ℕ → Prop} (N : ℕ)
    (hN : P N) (hstep : ∀ t < N, P (t + 1) → P t) {t : ℕ} (ht : t ≤ N) : P t := by
  suffices h : ∀ d m : ℕ, m ≤ N → N - m = d → P m from h (N - t) t ht rfl
  intro d
  induction d with
  | zero =>
    intro m hm h0
    have hmn : m = N := by omega
    subst hmn
    exact hN
  | succ d ih =>
    intro m hm hmd
    have hlt : m < N := by omega
    exact hstep m hlt (ih (m + 1) (by omega) (by omega))

private lemma nat_backward_ind {P : ℕ → Prop} (N : ℕ)
    (hbase : ∀ t, N ≤ t → P t) (hstep : ∀ t < N, P (t + 1) → P t) (t : ℕ) : P t := by
  by_cases hle : t ≤ N
  · exact nat_le_backward_ind N (hbase N le_rfl) hstep hle
  · exact hbase t (by omega)

/-! ### Bellman Operators, Policy Evaluation, and Backward Induction -/

section BellmanDefs

variable {S A : Type*} [Fintype S] (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)

/-- Stage-$t$ state-action Bellman evaluation $r_t(s, a) + \sum_{s' \in S} P_t(s' \mid s, a) v(s')$
for a finite-horizon Markov decision process. -/
def fhActionVal (t : ℕ) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  r t s a + ∑ s' : S, (P t s a s').toReal * v s'

/-- Definitional unfolding of `ProbabilityTheory.fhActionVal`. -/
lemma fhActionVal_def (t : ℕ) (v : S → ℝ) (s : S) (a : A) :
    fhActionVal P r t v s a = r t s a + ∑ s' : S, (P t s a s').toReal * v s' := (rfl)

/-- At the zero continuation value vector, `fhActionVal` reduces to the immediate stage reward. -/
@[simp, grind =]
lemma fhActionVal_zero_val (t : ℕ) (s : S) (a : A) :
    fhActionVal P r t 0 s a = r t s a := by
  simp [fhActionVal]

/-- Shifting $v$ by a constant $c$ shifts `fhActionVal` by $c$. -/
lemma fhActionVal_add_const (t : ℕ) (v : S → ℝ) (c : ℝ) (s : S) (a : A) :
    fhActionVal P r t (v + Function.const S c) s a = fhActionVal P r t v s a + c := by
  simp only [fhActionVal, Pi.add_apply, Function.const_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  ring

/-- `fhActionVal` is monotone in the continuation value vector $v$. -/
lemma fhActionVal_mono (t : ℕ) {v w : S → ℝ} (hvw : v ≤ w) (s : S) (a : A) :
    fhActionVal P r t v s a ≤ fhActionVal P r t w s a := by
  rw [fhActionVal_def, fhActionVal_def]
  gcongr with s'
  exact hvw s'

/-- Pointwise $\ell_\infty$-non-expansiveness of `fhActionVal`. -/
theorem abs_fhActionVal_sub_le (t : ℕ) (v w : S → ℝ) (s : S) (a : A) :
    |fhActionVal P r t v s a - fhActionVal P r t w s a| ≤ ‖v - w‖ := by
  have hvw : v ≤ w + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn : ‖(v - w) s'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (v s' - w s')]
  have hwv : w ≤ v + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn : ‖(v - w) s'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s'
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (w s' - v s')]
  have h1 := fhActionVal_mono P r t hvw s a
  have h2 := fhActionVal_mono P r t hwv s a
  rw [fhActionVal_add_const] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Stage-$t$ policy Bellman operator $(T_t^d v)(s) = Q_t(v)(s, d(s))$. -/
def fhPolicyBellmanOp (t : ℕ) (d : S → A) (v : S → ℝ) : S → ℝ :=
  fun s ↦ fhActionVal P r t v s (d s)

/-- Definitional unfolding of `ProbabilityTheory.fhPolicyBellmanOp`. -/
lemma fhPolicyBellmanOp_def (t : ℕ) (d : S → A) (v : S → ℝ) :
    fhPolicyBellmanOp P r t d v = fun s ↦ fhActionVal P r t v s (d s) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.fhPolicyBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma fhPolicyBellmanOp_apply (t : ℕ) (d : S → A) (v : S → ℝ) (s : S) :
    fhPolicyBellmanOp P r t d v s = fhActionVal P r t v s (d s) := (rfl)

/-- `fhPolicyBellmanOp` is monotone in $v$. -/
theorem fhPolicyBellmanOp_mono (t : ℕ) (d : S → A) :
    Monotone (fhPolicyBellmanOp P r t d) :=
  fun _ _ hvw s ↦ fhActionVal_mono P r t hvw s (d s)

/-- Constant-shift equivariance $T_t^d(v + c\,\mathbf{1}_S) = T_t^d v + c\,\mathbf{1}_S$. -/
theorem fhPolicyBellmanOp_add_const (t : ℕ) (d : S → A) (v : S → ℝ) (c : ℝ) :
    fhPolicyBellmanOp P r t d (v + Function.const S c) =
      fhPolicyBellmanOp P r t d v + Function.const S c :=
  funext fun s ↦ fhActionVal_add_const P r t v c s (d s)

/-- Supremum-norm non-expansiveness $\|T_t^d v - T_t^d w\|_\infty \le \|v - w\|_\infty$. -/
theorem norm_fhPolicyBellmanOp_sub_le (t : ℕ) (d : S → A) (v w : S → ℝ) :
    ‖fhPolicyBellmanOp P r t d v - fhPolicyBellmanOp P r t d w‖ ≤ ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, fhPolicyBellmanOp_apply, fhPolicyBellmanOp_apply]
  exact abs_fhActionVal_sub_le P r t v w s (d s)

/-- Backward-induction policy value recursion $V_t^\pi$ for horizon $N$, defined by $V_t^\pi = r_N$
for $t \ge N$ and $V_t^\pi = T_t^{\pi_t} V_{t+1}^\pi$ for $t < N$. -/
def fhPolicyValue (rN : S → ℝ) (N : ℕ) (π : ℕ → S → A) (t : ℕ) : S → ℝ :=
  if _ : t < N then
    fhPolicyBellmanOp P r t (π t) (fhPolicyValue rN N π (t + 1))
  else rN
termination_by N - t

/-- At or past the terminal epoch $t \ge N$, `fhPolicyValue` equals the terminal reward $r_N$. -/
@[simp, grind =]
lemma fhPolicyValue_of_le (rN : S → ℝ) (N : ℕ) (π : ℕ → S → A) {t : ℕ} (ht : N ≤ t) :
    fhPolicyValue P r rN N π t = rN := by
  rw [fhPolicyValue]
  split_ifs with h
  · exact absurd h (not_lt.mpr ht)
  · rfl

/-- At epoch $N$, `fhPolicyValue` equals the terminal reward $r_N$. -/
lemma fhPolicyValue_terminal (rN : S → ℝ) (N : ℕ) (π : ℕ → S → A) :
    fhPolicyValue P r rN N π N = rN :=
  fhPolicyValue_of_le P r rN N π le_rfl

/-- Backward recursion step for `fhPolicyValue` at stage $t < N$. -/
@[simp, grind =]
lemma fhPolicyValue_step (rN : S → ℝ) (N : ℕ) (π : ℕ → S → A) {t : ℕ} (ht : t < N) :
    fhPolicyValue P r rN N π t =
      fhPolicyBellmanOp P r t (π t) (fhPolicyValue P r rN N π (t + 1)) := by
  conv_lhs => rw [fhPolicyValue]
  split_ifs
  rfl

end BellmanDefs

section OptBellmanDefs

variable {S A : Type*} [Fintype S] (feas : ℕ → S → Finset A)
  (hfeas : ∀ t s, (feas t s).Nonempty) (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)

/-- Optimal backward-induction Bellman operator
$(T_t^* v)(s) = \max_{a \in A_t(s)} Q_t(v)(s, a)$. -/
def fhOptBellmanOp (t : ℕ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ (feas t s).sup' (hfeas t s) (fun a ↦ fhActionVal P r t v s a)

/-- Definitional unfolding of `ProbabilityTheory.fhOptBellmanOp`. -/
lemma fhOptBellmanOp_def (t : ℕ) (v : S → ℝ) :
    fhOptBellmanOp feas hfeas P r t v =
      fun s ↦ (feas t s).sup' (hfeas t s) (fun a ↦ fhActionVal P r t v s a) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.fhOptBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma fhOptBellmanOp_apply (t : ℕ) (v : S → ℝ) (s : S) :
    fhOptBellmanOp feas hfeas P r t v s =
      (feas t s).sup' (hfeas t s) (fun a ↦ fhActionVal P r t v s a) := (rfl)

/-- Every feasible action $a \in A_t(s)$ satisfies $Q_t(v)(s, a) \le (T_t^* v)(s)$. -/
lemma fhActionVal_le_fhOptBellmanOp (t : ℕ) (v : S → ℝ) (s : S) {a : A}
    (ha : a ∈ feas t s) :
    fhActionVal P r t v s a ≤ fhOptBellmanOp feas hfeas P r t v s :=
  Finset.le_sup' (fun b ↦ fhActionVal P r t v s b) ha

/-- Upper-bound characterization of `fhOptBellmanOp`. -/
lemma fhOptBellmanOp_le_iff (t : ℕ) (v w : S → ℝ) :
    fhOptBellmanOp feas hfeas P r t v ≤ w ↔
      ∀ s, ∀ a ∈ feas t s, fhActionVal P r t v s a ≤ w s :=
  ⟨fun h s _ ha ↦ (fhActionVal_le_fhOptBellmanOp feas hfeas P r t v s ha).trans (h s),
    fun h s ↦ Finset.sup'_le (hfeas t s) _ fun a ha ↦ h s a ha⟩

/-- Any feasible decision rule satisfies $T_t^d v \le T_t^* v$. -/
lemma fhPolicyBellmanOp_le_fhOptBellmanOp (t : ℕ) {d : S → A}
    (hd : ∀ s, d s ∈ feas t s) (v : S → ℝ) :
    fhPolicyBellmanOp P r t d v ≤ fhOptBellmanOp feas hfeas P r t v :=
  fun s ↦ fhActionVal_le_fhOptBellmanOp feas hfeas P r t v s (hd s)

/-- Monotonicity of `fhOptBellmanOp` in $v$. -/
theorem fhOptBellmanOp_mono (t : ℕ) :
    Monotone (fhOptBellmanOp feas hfeas P r t) :=
  fun _ _ hvw s ↦ Finset.sup'_le (hfeas t s) _ fun a ha ↦
    (fhActionVal_mono P r t hvw s a).trans
      (fhActionVal_le_fhOptBellmanOp feas hfeas P r t _ s ha)

/-- Constant-shift equivariance $T_t^*(v + c\,\mathbf{1}_S) = T_t^* v + c\,\mathbf{1}_S$. -/
theorem fhOptBellmanOp_add_const (t : ℕ) (v : S → ℝ) (c : ℝ) :
    fhOptBellmanOp feas hfeas P r t (v + Function.const S c) =
      fhOptBellmanOp feas hfeas P r t v + Function.const S c := by
  ext s
  apply le_antisymm
  · refine Finset.sup'_le (hfeas t s) _ fun a ha ↦ ?_
    rw [fhActionVal_add_const, Pi.add_apply, Function.const_apply]
    linarith [fhActionVal_le_fhOptBellmanOp feas hfeas P r t v s ha]
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' (hfeas t s)
      (fun a ↦ fhActionVal P r t v s a)
    rw [Pi.add_apply, Function.const_apply, fhOptBellmanOp_apply, hmax, ← fhActionVal_add_const]
    exact fhActionVal_le_fhOptBellmanOp feas hfeas P r t (v + Function.const S c) s ha

/-- Supremum-norm non-expansiveness $\|T_t^* v - T_t^* w\|_\infty \le \|v - w\|_\infty$. -/
theorem norm_fhOptBellmanOp_sub_le (t : ℕ) (v w : S → ℝ) :
    ‖fhOptBellmanOp feas hfeas P r t v - fhOptBellmanOp feas hfeas P r t w‖ ≤ ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  obtain ⟨a, ha, hva⟩ := Finset.exists_mem_eq_sup' (hfeas t s)
    (fun x ↦ fhActionVal P r t v s x)
  obtain ⟨b, hb, hwb⟩ := Finset.exists_mem_eq_sup' (hfeas t s)
    (fun x ↦ fhActionVal P r t w s x)
  have h1 : fhOptBellmanOp feas hfeas P r t v s - fhOptBellmanOp feas hfeas P r t w s ≤
      fhActionVal P r t v s a - fhActionVal P r t w s a := by
    rw [fhOptBellmanOp_apply, hva]
    linarith [fhActionVal_le_fhOptBellmanOp feas hfeas P r t w s ha]
  have h2 : fhOptBellmanOp feas hfeas P r t w s - fhOptBellmanOp feas hfeas P r t v s ≤
      fhActionVal P r t w s b - fhActionVal P r t v s b := by
    rw [fhOptBellmanOp_apply, hwb]
    linarith [fhActionVal_le_fhOptBellmanOp feas hfeas P r t v s hb]
  have h2' := (abs_le.mp (abs_fhActionVal_sub_le P r t w v s b)).2
  rw [norm_sub_rev w v] at h2'
  exact abs_le.mpr ⟨by linarith,
    h1.trans ((abs_le.mp (abs_fhActionVal_sub_le P r t v w s a)).2)⟩

/-- Optimal backward-induction value function recursion $V_t^*$. -/
def fhOptValue (rN : S → ℝ) (N : ℕ) (t : ℕ) : S → ℝ :=
  if _ : t < N then
    fhOptBellmanOp feas hfeas P r t (fhOptValue rN N (t + 1))
  else rN
termination_by N - t

/-- At or past the terminal epoch $t \ge N$, `fhOptValue` equals the terminal reward $r_N$. -/
@[simp, grind =]
lemma fhOptValue_of_le (rN : S → ℝ) (N : ℕ) {t : ℕ} (ht : N ≤ t) :
    fhOptValue feas hfeas P r rN N t = rN := by
  rw [fhOptValue]
  split_ifs with h
  · exact absurd h (not_lt.mpr ht)
  · rfl

/-- At epoch $N$, `fhOptValue` equals the terminal reward $r_N$. -/
lemma fhOptValue_terminal (rN : S → ℝ) (N : ℕ) :
    fhOptValue feas hfeas P r rN N N = rN :=
  fhOptValue_of_le feas hfeas P r rN N le_rfl

/-- Backward recursion step for `fhOptValue` at stage $t < N$. -/
@[simp, grind =]
lemma fhOptValue_step (rN : S → ℝ) (N : ℕ) {t : ℕ} (ht : t < N) :
    fhOptValue feas hfeas P r rN N t =
      fhOptBellmanOp feas hfeas P r t (fhOptValue feas hfeas P r rN N (t + 1)) := by
  conv_lhs => rw [fhOptValue]
  split_ifs
  rfl

/-- Feasibility predicate for a deterministic Markovian policy $\pi = (d_0, \dots, d_{N-1})$. -/
def IsFhFeasiblePolicy (N : ℕ) (π : ℕ → S → A) : Prop :=
  ∀ t < N, ∀ s, π t s ∈ feas t s

omit [Fintype S] in
/-- Definitional unfolding of `ProbabilityTheory.IsFhFeasiblePolicy`. -/
lemma isFhFeasiblePolicy_def (N : ℕ) (π : ℕ → S → A) :
    IsFhFeasiblePolicy feas N π = (∀ t < N, ∀ s, π t s ∈ feas t s) := (rfl)

omit [Fintype S] in
/-- Characterization of `ProbabilityTheory.IsFhFeasiblePolicy`. -/
@[simp, grind =]
lemma isFhFeasiblePolicy_iff {N : ℕ} {π : ℕ → S → A} :
    IsFhFeasiblePolicy feas N π ↔ ∀ t < N, ∀ s, π t s ∈ feas t s := Iff.rfl

/-- A decision rule $d$ is Bellman-greedy with respect to $v$ at stage $t$ if $d$ is feasible and
$T_t^d v = T_t^* v$. -/
def IsFhStageGreedy (t : ℕ) (v : S → ℝ) (d : S → A) : Prop :=
  (∀ s, d s ∈ feas t s) ∧ fhPolicyBellmanOp P r t d v = fhOptBellmanOp feas hfeas P r t v

/-- Definitional unfolding of `ProbabilityTheory.IsFhStageGreedy`. -/
lemma isFhStageGreedy_def (t : ℕ) (v : S → ℝ) (d : S → A) :
    IsFhStageGreedy feas hfeas P r t v d =
      ((∀ s, d s ∈ feas t s) ∧
        fhPolicyBellmanOp P r t d v = fhOptBellmanOp feas hfeas P r t v) := (rfl)

/-- Characterization of `ProbabilityTheory.IsFhStageGreedy`. -/
@[simp, grind =]
lemma isFhStageGreedy_iff {t : ℕ} {v : S → ℝ} {d : S → A} :
    IsFhStageGreedy feas hfeas P r t v d ↔
      (∀ s, d s ∈ feas t s) ∧
        fhPolicyBellmanOp P r t d v = fhOptBellmanOp feas hfeas P r t v := Iff.rfl

/-- Pointwise maximization characterization of `ProbabilityTheory.IsFhStageGreedy`. -/
lemma isFhStageGreedy_iff_forall {t : ℕ} {v : S → ℝ} {d : S → A} :
    IsFhStageGreedy feas hfeas P r t v d ↔
      (∀ s, d s ∈ feas t s) ∧
        ∀ s, ∀ a ∈ feas t s, fhActionVal P r t v s a ≤ fhActionVal P r t v s (d s) := by
  rw [isFhStageGreedy_iff]
  constructor
  · rintro ⟨hd, heq⟩
    refine ⟨hd, fun s a ha ↦ ?_⟩
    rw [← fhPolicyBellmanOp_apply P r t d v s, heq]
    exact fhActionVal_le_fhOptBellmanOp feas hfeas P r t v s ha
  · rintro ⟨hd, hmax⟩
    refine ⟨hd, funext fun s ↦ le_antisymm
      (fhPolicyBellmanOp_le_fhOptBellmanOp feas hfeas P r t hd v s) ?_⟩
    exact Finset.sup'_le (hfeas t s) _ fun a ha ↦ hmax s a ha

/-- Stagewise Bellman greediness of a finite-horizon policy $\pi$ with respect to optimal values
$V^*$. -/
def IsFhGreedyPolicy (rN : S → ℝ) (N : ℕ) (π : ℕ → S → A) : Prop :=
  ∀ t < N, IsFhStageGreedy feas hfeas P r t (fhOptValue feas hfeas P r rN N (t + 1)) (π t)

/-- Definitional unfolding of `ProbabilityTheory.IsFhGreedyPolicy`. -/
lemma isFhGreedyPolicy_def (rN : S → ℝ) (N : ℕ) (π : ℕ → S → A) :
    IsFhGreedyPolicy feas hfeas P r rN N π =
      (∀ t < N, IsFhStageGreedy feas hfeas P r t
        (fhOptValue feas hfeas P r rN N (t + 1)) (π t)) := (rfl)

/-- Characterization of `ProbabilityTheory.IsFhGreedyPolicy`. -/
@[simp, grind =]
lemma isFhGreedyPolicy_iff {rN : S → ℝ} {N : ℕ} {π : ℕ → S → A} :
    IsFhGreedyPolicy feas hfeas P r rN N π ↔
      ∀ t < N, IsFhStageGreedy feas hfeas P r t
        (fhOptValue feas hfeas P r rN N (t + 1)) (π t) := Iff.rfl

/-- Canonical greedy decision rule selecting an action maximizing `fhActionVal P r t v s` over
`feas t s`. -/
def fhGreedyRule (t : ℕ) (v : S → ℝ) : S → A :=
  fun s ↦ (Finset.exists_mem_eq_sup' (hfeas t s) (fun a ↦ fhActionVal P r t v s a)).choose

/-- Definitional unfolding of `ProbabilityTheory.fhGreedyRule`. -/
lemma fhGreedyRule_def (t : ℕ) (v : S → ℝ) :
    fhGreedyRule feas hfeas P r t v =
      fun s ↦ (Finset.exists_mem_eq_sup' (hfeas t s)
        (fun a ↦ fhActionVal P r t v s a)).choose := (rfl)

/-- `fhGreedyRule` selects a feasible action in `feas t s`. -/
lemma fhGreedyRule_mem (t : ℕ) (v : S → ℝ) (s : S) :
    fhGreedyRule feas hfeas P r t v s ∈ feas t s :=
  (Finset.exists_mem_eq_sup' (hfeas t s) (fun a ↦ fhActionVal P r t v s a)).choose_spec.1

/-- `fhGreedyRule` attains `fhOptBellmanOp` at every state `s`. -/
@[simp, grind =]
lemma fhActionVal_fhGreedyRule (t : ℕ) (v : S → ℝ) (s : S) :
    fhActionVal P r t v s (fhGreedyRule feas hfeas P r t v s) =
      fhOptBellmanOp feas hfeas P r t v s :=
  (Finset.exists_mem_eq_sup' (hfeas t s)
    (fun a ↦ fhActionVal P r t v s a)).choose_spec.2.symm

/-- `fhGreedyRule feas hfeas P r t v` is stagewise Bellman-greedy with respect to `v`. -/
theorem isFhStageGreedy_fhGreedyRule (t : ℕ) (v : S → ℝ) :
    IsFhStageGreedy feas hfeas P r t v (fhGreedyRule feas hfeas P r t v) := by
  refine ⟨fhGreedyRule_mem feas hfeas P r t v, funext fun s ↦ ?_⟩
  rw [fhPolicyBellmanOp_apply, fhActionVal_fhGreedyRule]

/-- Backward-induction verification: every feasible policy satisfies $V_t^\pi \le V_t^*$. -/
theorem fhPolicyValue_le_fhOptValue (rN : S → ℝ) (N : ℕ) {π : ℕ → S → A}
    (hπ : IsFhFeasiblePolicy feas N π) (t : ℕ) :
    fhPolicyValue P r rN N π t ≤ fhOptValue feas hfeas P r rN N t := by
  refine nat_backward_ind
    (P := fun m ↦ fhPolicyValue P r rN N π m ≤ fhOptValue feas hfeas P r rN N m)
    N (fun k hk ↦ ?_) (fun k hk ih ↦ ?_) t
  · rw [fhPolicyValue_of_le P r rN N π hk, fhOptValue_of_le feas hfeas P r rN N hk]
  · rw [fhPolicyValue_step P r rN N π hk, fhOptValue_step feas hfeas P r rN N hk]
    exact (fhPolicyBellmanOp_mono P r k (π k) ih).trans
      (fhPolicyBellmanOp_le_fhOptBellmanOp feas hfeas P r k (hπ k hk) _)

/-- Characterization of optimal feasible policies: a feasible policy $\pi^*$ satisfies
$V_t^{\pi^*} = V_t^*$ for all $t \le N$ if and only if $\pi^*$ is stagewise Bellman-greedy. -/
theorem fhPolicyValue_eq_fhOptValue_iff_greedy (rN : S → ℝ) (N : ℕ) {π : ℕ → S → A} :
    (IsFhFeasiblePolicy feas N π ∧ ∀ t ≤ N,
        fhPolicyValue P r rN N π t = fhOptValue feas hfeas P r rN N t) ↔
      IsFhGreedyPolicy feas hfeas P r rN N π := by
  constructor
  · rintro ⟨hfeasπ, heq⟩ t ht
    refine ⟨hfeasπ t ht, ?_⟩
    have ht1 := heq (t + 1) (by omega)
    have ht0 := heq t (by omega)
    rw [fhPolicyValue_step P r rN N π ht, fhOptValue_step feas hfeas P r rN N ht] at ht0
    rw [ht1] at ht0
    exact ht0
  · intro hgreedy
    have hfeasπ : IsFhFeasiblePolicy feas N π := fun t ht ↦ (hgreedy t ht).1
    refine ⟨hfeasπ, fun t ht ↦ nat_le_backward_ind
      (P := fun m ↦ fhPolicyValue P r rN N π m = fhOptValue feas hfeas P r rN N m)
      N ?_ (fun k hk ih ↦ ?_) ht⟩
    · rw [fhPolicyValue_terminal, fhOptValue_terminal]
    · rw [fhPolicyValue_step P r rN N π hk, fhOptValue_step feas hfeas P r rN N hk, ih]
      exact (hgreedy k hk).2

/-- Existence of a stagewise Bellman-greedy feasible policy attaining $V_t^*$ at every epoch. -/
theorem exists_fhGreedyPolicy_eq_fhOptValue (rN : S → ℝ) (N : ℕ) :
    ∃ π : ℕ → S → A, IsFhGreedyPolicy feas hfeas P r rN N π ∧
      ∀ t ≤ N, fhPolicyValue P r rN N π t = fhOptValue feas hfeas P r rN N t := by
  let π : ℕ → S → A := fun t ↦
    fhGreedyRule feas hfeas P r t (fhOptValue feas hfeas P r rN N (t + 1))
  have hgreedy : IsFhGreedyPolicy feas hfeas P r rN N π :=
    fun t _ ↦ isFhStageGreedy_fhGreedyRule feas hfeas P r t _
  exact ⟨π, hgreedy, ((fhPolicyValue_eq_fhOptValue_iff_greedy feas hfeas P r rN N).mpr hgreedy).2⟩

end OptBellmanDefs

/-! ### Advantage Telescoping, Approximate Greediness, and Reward Stability -/

section TelescopingAndStability

variable {S A : Type*} [Fintype S] (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)

/-- Stage-$t$ Markov transition expectation operator $(P_t^d v)(s) =
\sum_{s' \in S} P_t(s' \mid s, d(s))\,v(s')$. -/
def fhMarkovOp (t : ℕ) (d : S → A) (v : S → ℝ) : S → ℝ :=
  fun s ↦ ∑ s' : S, (P t s (d s) s').toReal * v s'

/-- Definitional unfolding of `ProbabilityTheory.fhMarkovOp`. -/
lemma fhMarkovOp_def (t : ℕ) (d : S → A) (v : S → ℝ) :
    fhMarkovOp P t d v = fun s ↦ ∑ s' : S, (P t s (d s) s').toReal * v s' := (rfl)

/-- Evaluation formula for `ProbabilityTheory.fhMarkovOp`. -/
@[simp, grind =]
lemma fhMarkovOp_apply (t : ℕ) (d : S → A) (v : S → ℝ) (s : S) :
    fhMarkovOp P t d v s = ∑ s' : S, (P t s (d s) s').toReal * v s' := (rfl)

/-- Linearity of `fhMarkovOp` under addition. -/
lemma fhMarkovOp_add (t : ℕ) (d : S → A) (v w : S → ℝ) :
    fhMarkovOp P t d (v + w) = fhMarkovOp P t d v + fhMarkovOp P t d w := by
  ext s
  simp only [fhMarkovOp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `fhMarkovOp` under subtraction. -/
lemma fhMarkovOp_sub (t : ℕ) (d : S → A) (v w : S → ℝ) :
    fhMarkovOp P t d (v - w) = fhMarkovOp P t d v - fhMarkovOp P t d w := by
  ext s
  simp only [fhMarkovOp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `fhMarkovOp` is non-expansive in the supremum norm. -/
lemma norm_fhMarkovOp_le (t : ℕ) (d : S → A) (v : S → ℝ) :
    ‖fhMarkovOp P t d v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, fhMarkovOp_apply]
  calc
    |∑ s' : S, (P t s (d s) s').toReal * v s'|
      ≤ ∑ s' : S, |(P t s (d s) s').toReal * v s'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, (P t s (d s) s').toReal * |v s'| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s' : S, (P t s (d s) s').toReal * ‖v‖ := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v s'
    _ = ‖v‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Splitting $T_t^d v = r_t^d + P_t^d v$. -/
lemma fhPolicyBellmanOp_eq_add_fhMarkovOp (t : ℕ) (d : S → A) (v : S → ℝ) :
    fhPolicyBellmanOp P r t d v = (fun s ↦ r t s (d s)) + fhMarkovOp P t d v := (rfl)

/-- Multi-step transition propagator $\Phi_{t, k}^\pi = P_t^{d_t} \cdots P_{k-1}^{d_{k-1}}$ from
epoch $t$ to epoch $k$, defined via remaining step count $k - t$. -/
def fhPropagator (π : ℕ → S → A) (t k : ℕ) (v : S → ℝ) : S → ℝ :=
  if _ : t < k then
    fhMarkovOp P t (π t) (fhPropagator π (t + 1) k v)
  else v
termination_by k - t

/-- At $k \le t$, the multi-step propagator is the identity. -/
@[simp, grind =]
lemma fhPropagator_of_le (π : ℕ → S → A) {t k : ℕ} (htk : k ≤ t) (v : S → ℝ) :
    fhPropagator P π t k v = v := by
  rw [fhPropagator]
  split_ifs with h
  · exact absurd h (not_lt.mpr htk)
  · rfl

/-- At $t < k$, `fhPropagator` unfolds one step on the left. -/
@[simp, grind =]
lemma fhPropagator_step (π : ℕ → S → A) {t k : ℕ} (htk : t < k) (v : S → ℝ) :
    fhPropagator P π t k v = fhMarkovOp P t (π t) (fhPropagator P π (t + 1) k v) := by
  conv_lhs => rw [fhPropagator]
  split_ifs
  rfl

/-- `fhPropagator` is linear under addition. -/
lemma fhPropagator_add (π : ℕ → S → A) (t k : ℕ) (v w : S → ℝ) :
    fhPropagator P π t k (v + w) = fhPropagator P π t k v + fhPropagator P π t k w := by
  refine nat_backward_ind
    (P := fun m ↦ fhPropagator P π m k (v + w) =
      fhPropagator P π m k v + fhPropagator P π m k w)
    k (fun m hm ↦ ?_) (fun m hm ih ↦ ?_) t
  · simp [fhPropagator_of_le P π hm]
  · rw [fhPropagator_step P π hm, fhPropagator_step P π hm, fhPropagator_step P π hm,
      ih, fhMarkovOp_add]

/-- Every multi-step propagator $\Phi_{t, k}^\pi$ is non-expansive in the supremum norm. -/
theorem norm_fhPropagator_le (π : ℕ → S → A) (t k : ℕ) (v : S → ℝ) :
    ‖fhPropagator P π t k v‖ ≤ ‖v‖ := by
  refine nat_backward_ind (P := fun m ↦ ‖fhPropagator P π m k v‖ ≤ ‖v‖)
    k (fun m hm ↦ ?_) (fun m hm ih ↦ ?_) t
  · rw [fhPropagator_of_le P π hm]
  · rw [fhPropagator_step P π hm]
    exact (norm_fhMarkovOp_le P m (π m) _).trans ih

/-- Cumulative rollout representation $V_t^\pi = \sum_{k=t}^{N-1} \Phi_{t, k}^\pi r_k^{\pi_k} +
\Phi_{t, N}^\pi r_N$. -/
theorem fhPolicyValue_eq_sum_propagator (rN : S → ℝ) (N : ℕ) (π : ℕ → S → A) {t : ℕ}
    (ht : t ≤ N) :
    fhPolicyValue P r rN N π t =
      (∑ k ∈ Finset.Ico t N, fhPropagator P π t k (fun s ↦ r k s (π k s))) +
        fhPropagator P π t N rN := by
  refine nat_le_backward_ind
    (P := fun m ↦ fhPolicyValue P r rN N π m =
      (∑ k ∈ Finset.Ico m N, fhPropagator P π m k (fun s ↦ r k s (π k s))) +
        fhPropagator P π m N rN)
    N (by simp) (fun m hlt ih ↦ ?_) ht
  rw [fhPolicyValue_step P r rN N π hlt, fhPolicyBellmanOp_eq_add_fhMarkovOp, ih,
    fhMarkovOp_add, Finset.sum_eq_sum_Ico_succ_bot hlt, fhPropagator_of_le P π le_rfl,
    add_assoc, ← fhPropagator_step P π hlt]
  congr 1
  have hcomm : fhMarkovOp P m (π m)
      (∑ k ∈ Finset.Ico (m + 1) N, fhPropagator P π (m + 1) k (fun s ↦ r k s (π k s))) =
      ∑ k ∈ Finset.Ico (m + 1) N,
        fhMarkovOp P m (π m) (fhPropagator P π (m + 1) k (fun s ↦ r k s (π k s))) := by
    ext s
    simp only [fhMarkovOp_apply, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hcomm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmk : m < k := by rw [Finset.mem_Ico] at hk; omega
  rw [fhPropagator_step P π hmk]

/-- Suboptimality telescoping formula:
$V_t^* - V_t^\pi = \sum_{k=t}^{N-1} \Phi_{t, k}^\pi (T_k^* V_{k+1}^* - T_k^{\pi_k} V_{k+1}^*)$. -/
theorem fhOptValue_sub_fhPolicyValue_eq_sum_propagator (feas : ℕ → S → Finset A)
    (hfeas : ∀ t s, (feas t s).Nonempty) (rN : S → ℝ) (N : ℕ) (π : ℕ → S → A) {t : ℕ}
    (ht : t ≤ N) :
    fhOptValue feas hfeas P r rN N t - fhPolicyValue P r rN N π t =
      ∑ k ∈ Finset.Ico t N, fhPropagator P π t k
        (fhOptBellmanOp feas hfeas P r k (fhOptValue feas hfeas P r rN N (k + 1)) -
          fhPolicyBellmanOp P r k (π k) (fhOptValue feas hfeas P r rN N (k + 1))) := by
  refine nat_le_backward_ind
    (P := fun m ↦ fhOptValue feas hfeas P r rN N m - fhPolicyValue P r rN N π m =
      ∑ k ∈ Finset.Ico m N, fhPropagator P π m k
        (fhOptBellmanOp feas hfeas P r k (fhOptValue feas hfeas P r rN N (k + 1)) -
          fhPolicyBellmanOp P r k (π k) (fhOptValue feas hfeas P r rN N (k + 1))))
    N (by simp) (fun m hlt ih ↦ ?_) ht
  have hsplit : fhOptValue feas hfeas P r rN N m - fhPolicyValue P r rN N π m =
      (fhOptBellmanOp feas hfeas P r m (fhOptValue feas hfeas P r rN N (m + 1)) -
        fhPolicyBellmanOp P r m (π m) (fhOptValue feas hfeas P r rN N (m + 1))) +
      fhMarkovOp P m (π m)
        (fhOptValue feas hfeas P r rN N (m + 1) - fhPolicyValue P r rN N π (m + 1)) := by
    rw [fhOptValue_step feas hfeas P r rN N hlt, fhPolicyValue_step P r rN N π hlt,
      fhMarkovOp_sub, fhPolicyBellmanOp_eq_add_fhMarkovOp, fhPolicyBellmanOp_eq_add_fhMarkovOp]
    ext s
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsplit, ih, Finset.sum_eq_sum_Ico_succ_bot hlt, fhPropagator_of_le P π le_rfl]
  congr 1
  have hcomm : fhMarkovOp P m (π m)
      (∑ k ∈ Finset.Ico (m + 1) N, fhPropagator P π (m + 1) k
        (fhOptBellmanOp feas hfeas P r k (fhOptValue feas hfeas P r rN N (k + 1)) -
          fhPolicyBellmanOp P r k (π k) (fhOptValue feas hfeas P r rN N (k + 1)))) =
      ∑ k ∈ Finset.Ico (m + 1) N, fhMarkovOp P m (π m)
        (fhPropagator P π (m + 1) k
          (fhOptBellmanOp feas hfeas P r k (fhOptValue feas hfeas P r rN N (k + 1)) -
            fhPolicyBellmanOp P r k (π k) (fhOptValue feas hfeas P r rN N (k + 1)))) := by
    ext s
    simp only [fhMarkovOp_apply, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmk : m < k := by rw [Finset.mem_Ico] at hk; omega
  rw [fhPropagator_step P π hmk]

/-- Approximate-greediness suboptimality bound: if
$\|T_k^* V_{k+1}^* - T_k^{\pi_k} V_{k+1}^*\|_\infty \le \varepsilon_k$ for $t \le k < N$, then
$0 \le V_t^*(s) - V_t^\pi(s) \le \sum_{k=t}^{N-1} \varepsilon_k$. -/
theorem fhOptValue_sub_fhPolicyValue_le (feas : ℕ → S → Finset A)
    (hfeas : ∀ t s, (feas t s).Nonempty) (rN : S → ℝ) (N : ℕ) {π : ℕ → S → A}
    (hπ : IsFhFeasiblePolicy feas N π) {ε : ℕ → ℝ}
    (hε : ∀ k < N, ‖fhOptBellmanOp feas hfeas P r k (fhOptValue feas hfeas P r rN N (k + 1)) -
      fhPolicyBellmanOp P r k (π k) (fhOptValue feas hfeas P r rN N (k + 1))‖ ≤ ε k)
    {t : ℕ} (ht : t ≤ N) (s : S) :
    0 ≤ fhOptValue feas hfeas P r rN N t s - fhPolicyValue P r rN N π t s ∧
      fhOptValue feas hfeas P r rN N t s - fhPolicyValue P r rN N π t s ≤
        ∑ k ∈ Finset.Ico t N, ε k := by
  refine ⟨sub_nonneg.mpr (fhPolicyValue_le_fhOptValue feas hfeas P r rN N hπ t s), ?_⟩
  have hnorm : ‖fhOptValue feas hfeas P r rN N t - fhPolicyValue P r rN N π t‖ ≤
      ∑ k ∈ Finset.Ico t N, ε k := by
    rw [fhOptValue_sub_fhPolicyValue_eq_sum_propagator P r feas hfeas rN N π ht]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    exact (norm_fhPropagator_le P π t k _).trans (hε k hkN)
  have hpt := norm_le_pi_norm (fhOptValue feas hfeas P r rN N t - fhPolicyValue P r rN N π t) s
  rw [Pi.sub_apply, Real.norm_eq_abs] at hpt
  exact (le_abs_self _).trans (hpt.trans hnorm)

/-- Reward perturbation stability: if two finite-horizon MDPs share `(S, A, N, feas, P)` with
rewards `(r, rN)` and `(r', rN')`, then
$\|V_t^* - \widetilde{V}_t^*\|_\infty \le \|r_N - \tilde{r}_N\|_\infty +
\sum_{k=t}^{N-1} \sup_{s, a \in A_k(s)} |r_k(s, a) - \tilde{r}_k(s, a)|$. -/
theorem norm_fhOptValue_sub_le (feas : ℕ → S → Finset A)
    (hfeas : ∀ t s, (feas t s).Nonempty) (r' : ℕ → S → A → ℝ) (rN rN' : S → ℝ)
    (N : ℕ) {ρ : ℕ → ℝ}
    (hρ : ∀ k < N, ∀ s, ∀ a ∈ feas k s, |r k s a - r' k s a| ≤ ρ k)
    (hρnn : ∀ k < N, 0 ≤ ρ k) {t : ℕ} (ht : t ≤ N) :
    ‖fhOptValue feas hfeas P r rN N t - fhOptValue feas hfeas P r' rN' N t‖ ≤
      ‖rN - rN'‖ + ∑ k ∈ Finset.Ico t N, ρ k := by
  refine nat_le_backward_ind
    (P := fun m ↦ ‖fhOptValue feas hfeas P r rN N m - fhOptValue feas hfeas P r' rN' N m‖ ≤
      ‖rN - rN'‖ + ∑ k ∈ Finset.Ico m N, ρ k)
    N (by simp) (fun m hlt ih ↦ ?_) ht
  have hbound : 0 ≤ ‖rN - rN'‖ + ∑ k ∈ Finset.Ico m N, ρ k :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k hk ↦ hρnn k (Finset.mem_Ico.mp hk).2)
  rw [fhOptValue_step feas hfeas P r rN N hlt, fhOptValue_step feas hfeas P r' rN' N hlt]
  refine (pi_norm_le_iff_of_nonneg hbound).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  let V1 := fhOptValue feas hfeas P r rN N (m + 1)
  let V2 := fhOptValue feas hfeas P r' rN' N (m + 1)
  have hq : ∀ a ∈ feas m s, |fhActionVal P r m V1 s a - fhActionVal P r' m V2 s a| ≤
      ρ m + ‖V1 - V2‖ := fun a ha ↦ by
    have hdiff : fhActionVal P r m V1 s a - fhActionVal P r' m V2 s a =
        (r m s a - r' m s a) +
          ∑ s' : S, (P m s a s').toReal * (V1 s' - V2 s') := by
      simp only [fhActionVal_def, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    have htail : |∑ s' : S, (P m s a s').toReal * (V1 s' - V2 s')| ≤ ‖V1 - V2‖ := by
      have h := abs_fhActionVal_sub_le P (fun _ _ _ ↦ 0) m V1 V2 s a
      simpa [fhActionVal_def, mul_sub, Finset.sum_sub_distrib] using h
    exact (abs_add_le _ _).trans (add_le_add (hρ m hlt s a ha) htail)
  obtain ⟨a, ha, hmax1⟩ := Finset.exists_mem_eq_sup' (hfeas m s)
    (fun x ↦ fhActionVal P r m V1 s x)
  obtain ⟨b, hb, hmax2⟩ := Finset.exists_mem_eq_sup' (hfeas m s)
    (fun x ↦ fhActionVal P r' m V2 s x)
  have hup : fhOptBellmanOp feas hfeas P r m V1 s -
      fhOptBellmanOp feas hfeas P r' m V2 s ≤ ρ m + ‖V1 - V2‖ := by
    rw [fhOptBellmanOp_apply, hmax1]
    have h1 : fhActionVal P r m V1 s a - fhActionVal P r' m V2 s a ≤ ρ m + ‖V1 - V2‖ :=
      (le_abs_self _).trans (hq a ha)
    linarith [fhActionVal_le_fhOptBellmanOp feas hfeas P r' m V2 s ha]
  have hlo : fhOptBellmanOp feas hfeas P r' m V2 s -
      fhOptBellmanOp feas hfeas P r m V1 s ≤ ρ m + ‖V1 - V2‖ := by
    rw [fhOptBellmanOp_apply, hmax2]
    have h2 : fhActionVal P r' m V2 s b - fhActionVal P r m V1 s b ≤ ρ m + ‖V1 - V2‖ :=
      ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans (hq b hb)
    linarith [fhActionVal_le_fhOptBellmanOp feas hfeas P r m V1 s hb]
  have hstep : |fhOptBellmanOp feas hfeas P r m V1 s -
      fhOptBellmanOp feas hfeas P r' m V2 s| ≤ ρ m + ‖V1 - V2‖ :=
    abs_le.mpr ⟨by linarith, hup⟩
  rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
  linarith

end TelescopingAndStability

/-! ### Disturbance Pushforward Representation and Value-Function Monotonicity -/

section DisturbanceAndMonotonicity

variable {S A W : Type*}

/-- Pushforward Markov transition kernel induced by an exogenous disturbance distribution
$\mu \in \Delta(W)$ and transition map $f : S \times A \times W \to S$. -/
def fhDisturbanceKernel (μ : PMF W) (f : S → A → W → S) (s : S) (a : A) : PMF S :=
  μ.map (f s a)

/-- Definitional unfolding of `ProbabilityTheory.fhDisturbanceKernel`. -/
lemma fhDisturbanceKernel_def (μ : PMF W) (f : S → A → W → S) (s : S) (a : A) :
    fhDisturbanceKernel μ f s a = μ.map (f s a) := (rfl)

/-- Expected stage reward induced by a disturbance distribution $\mu \in \Delta(W)$ and realized
reward $\tilde{r} : S \times A \times W \to \mathbb{R}$. -/
def fhDisturbanceReward [Fintype W] (μ : PMF W) (rRealized : S → A → W → ℝ) (s : S)
    (a : A) : ℝ :=
  ∑ w : W, (μ w).toReal * rRealized s a w

/-- Definitional unfolding of `ProbabilityTheory.fhDisturbanceReward`. -/
lemma fhDisturbanceReward_def [Fintype W] (μ : PMF W) (rRealized : S → A → W → ℝ) (s : S)
    (a : A) :
    fhDisturbanceReward μ rRealized s a = ∑ w : W, (μ w).toReal * rRealized s a w := (rfl)

variable [Fintype S] [Fintype W]

/-- Exact disturbance pushforward formula for the stage-$t$ $Q$-value operator:
$Q_t(v)(s, a) = \sum_{w \in W} \mu_t(w) \bigl(\tilde{r}_t(s, a, w) + v(f_t(s, a, w))\bigr)$. -/
theorem fhActionVal_disturbance_eq (μ : ℕ → PMF W) (f : ℕ → S → A → W → S)
    (rRealized : ℕ → S → A → W → ℝ) (t : ℕ) (v : S → ℝ) (s : S) (a : A) :
    fhActionVal (fun k ↦ fhDisturbanceKernel (μ k) (f k))
        (fun k ↦ fhDisturbanceReward (μ k) (rRealized k)) t v s a =
      ∑ w : W, (μ t w).toReal * (rRealized t s a w + v (f t s a w)) := by
  classical
  have hsum : ∑ s' : S, ((μ t).map (f t s a) s').toReal * v s' =
      ∑ w : W, (μ t w).toReal * v (f t s a w) := by
    have hmap : ∀ s' : S, ((μ t).map (f t s a) s').toReal =
        ∑ w ∈ Finset.univ.filter (fun w ↦ f t s a w = s'), (μ t w).toReal := by
      intro s'
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (f := fun b ↦ if s' = f t s a b then μ t b else 0)
          fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : s' = f t s a w
      · subst hw; simp
      · simp [hw, Ne.symm hw]
    calc
      ∑ s' : S, ((μ t).map (f t s a) s').toReal * v s'
        = ∑ s' : S, (∑ w ∈ Finset.univ.filter (fun w ↦ f t s a w = s'), (μ t w).toReal) *
            v s' := Finset.sum_congr rfl fun s' _ ↦ by rw [hmap s']
      _ = ∑ s' : S, ∑ w ∈ Finset.univ.filter (fun w ↦ f t s a w = s'),
            (μ t w).toReal * v (f t s a w) := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [(Finset.mem_filter.mp hw).2]
      _ = ∑ w : W, (μ t w).toReal * v (f t s a w) :=
          Finset.sum_fiberwise Finset.univ (f t s a) (fun w ↦ (μ t w).toReal * v (f t s a w))
  rw [fhActionVal_def, fhDisturbanceKernel_def, fhDisturbanceReward_def, hsum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ by ring

/-- Dominating-action Bellman monotonicity: if for every $s \le s'$ and $a \in A_t(s)$ there
exists $a' \in A_t(s')$ with $Q_t(v)(s, a) \le Q_t(v)(s', a')$, then $T_t^* v$ is monotone. -/
theorem fhOptBellmanOp_mono_of_dominating [Preorder S]
    (feas : ℕ → S → Finset A) (hfeas : ∀ t s, (feas t s).Nonempty)
    (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (t : ℕ) (v : S → ℝ)
    (hdom : ∀ ⦃s s' : S⦄, s ≤ s' → ∀ a ∈ feas t s, ∃ a' ∈ feas t s',
      fhActionVal P r t v s a ≤ fhActionVal P r t v s' a') :
    Monotone (fhOptBellmanOp feas hfeas P r t v) := by
  intro s s' hss'
  refine Finset.sup'_le (hfeas t s) _ fun a ha ↦ ?_
  obtain ⟨a', ha', hle⟩ := hdom hss' a ha
  exact hle.trans (fhActionVal_le_fhOptBellmanOp feas hfeas P r t v s' ha')

/-- Value-function monotonicity by backward induction from stagewise dominating-action
preservation on a preordered finite state space. -/
theorem fhOptValue_mono_of_dominating [Preorder S]
    (feas : ℕ → S → Finset A) (hfeas : ∀ t s, (feas t s).Nonempty)
    (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (rN : S → ℝ) (N : ℕ)
    (hrN : Monotone rN)
    (hdom : ∀ t < N, ∀ v : S → ℝ, Monotone v →
      ∀ ⦃s s' : S⦄, s ≤ s' → ∀ a ∈ feas t s, ∃ a' ∈ feas t s',
        fhActionVal P r t v s a ≤ fhActionVal P r t v s' a')
    (t : ℕ) :
    Monotone (fhOptValue feas hfeas P r rN N t) := by
  refine nat_backward_ind (P := fun m ↦ Monotone (fhOptValue feas hfeas P r rN N m))
    N (fun m hm ↦ ?_) (fun m hm ih ↦ ?_) t
  · rw [fhOptValue_of_le feas hfeas P r rN N hm]
    exact hrN
  · rw [fhOptValue_step feas hfeas P r rN N hm]
    exact fhOptBellmanOp_mono_of_dominating feas hfeas P r m _ (hdom m hm _ ih)

/-- Upward-feasibility disturbance monotonicity (Papadaki–Powell and Jiang–Powell): under upward
compatible feasible action sets $A_t(s) \subseteq A_t(s')$ and monotone stagewise rewards,
transition maps, and terminal reward on a partial order `(S, ≤)`, every optimal value function
$V_t^*$ is monotone non-decreasing on `(S, ≤)`. -/
theorem fhOptValue_mono_of_disturbance [Preorder S]
    (feas : ℕ → S → Finset A) (hfeas : ∀ t s, (feas t s).Nonempty)
    (μ : ℕ → PMF W) (f : ℕ → S → A → W → S) (rRealized : ℕ → S → A → W → ℝ)
    (rN : S → ℝ) (N : ℕ)
    (hUp : ∀ t < N, ∀ ⦃s s' : S⦄, s ≤ s' → feas t s ⊆ feas t s')
    (hrMono : ∀ t < N, ∀ ⦃s s' : S⦄, s ≤ s' → ∀ a ∈ feas t s, ∀ w : W,
      0 < (μ t w).toReal → rRealized t s a w ≤ rRealized t s' a w)
    (hfMono : ∀ t < N, ∀ ⦃s s' : S⦄, s ≤ s' → ∀ a ∈ feas t s, ∀ w : W,
      0 < (μ t w).toReal → f t s a w ≤ f t s' a w)
    (hrN : Monotone rN) (t : ℕ) :
    Monotone (fhOptValue feas hfeas (fun k ↦ fhDisturbanceKernel (μ k) (f k))
      (fun k ↦ fhDisturbanceReward (μ k) (rRealized k)) rN N t) := by
  refine fhOptValue_mono_of_dominating feas hfeas _ _ rN N hrN ?_ t
  intro k hk v hv s s' hss' a ha
  refine ⟨a, hUp k hk hss' ha, ?_⟩
  rw [fhActionVal_disturbance_eq, fhActionVal_disturbance_eq]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hw : (μ k w).toReal = 0
  · simp [hw]
  · have hpos : 0 < (μ k w).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw)
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    exact add_le_add (hrMono k hk hss' a ha w hpos) (hv (hfMono k hk hss' a ha w hpos))

end DisturbanceAndMonotonicity

/-! ### Sharpness Witness on `Fin 2` -/

section SharpnessWitness

/-- Sharpness witness on `Fin 2`: when upward action feasibility $A_t(s) \subseteq A_t(s')$ fails,
`fhOptValue` can strictly decrease even if stagewise rewards, disturbance transitions, and
terminal reward are all monotone non-decreasing. -/
theorem exists_not_mono_fhOptValue_without_upward_feas_fin_two :
    ∃ (feas : ℕ → Fin 2 → Finset (Fin 2)) (hfeas : ∀ t s, (feas t s).Nonempty)
      (μ : ℕ → PMF Unit) (f : ℕ → Fin 2 → Fin 2 → Unit → Fin 2)
      (rRealized : ℕ → Fin 2 → Fin 2 → Unit → ℝ) (rN : Fin 2 → ℝ),
      (∀ t s s' a w, s ≤ s' → rRealized t s a w ≤ rRealized t s' a w) ∧
      (∀ t s s' a w, s ≤ s' → f t s a w ≤ f t s' a w) ∧
      Monotone rN ∧
      ¬ Monotone (fhOptValue feas hfeas (fun k ↦ fhDisturbanceKernel (μ k) (f k))
        (fun k ↦ fhDisturbanceReward (μ k) (rRealized k)) rN 1 0) := by
  let feas : ℕ → Fin 2 → Finset (Fin 2) := fun _ s ↦ if s = 0 then {0, 1} else {0}
  have hfeas : ∀ t s, (feas t s).Nonempty := fun _ s ↦ by
    fin_cases s <;> simp [feas]
  let μ : ℕ → PMF Unit := fun _ ↦ PMF.pure ()
  let f : ℕ → Fin 2 → Fin 2 → Unit → Fin 2 := fun _ s _ _ ↦ s
  let rRealized : ℕ → Fin 2 → Fin 2 → Unit → ℝ := fun _ _ a _ ↦ if a = 1 then 1 else 0
  let rN : Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨feas, hfeas, μ, f, rRealized, rN, fun _ _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ h ↦ h, fun _ _ _ ↦ le_rfl, fun hmono ↦ ?_⟩
  have h01 := hmono (by decide : (0 : Fin 2) ≤ 1)
  have hv0 : fhOptValue feas hfeas (fun k ↦ fhDisturbanceKernel (μ k) (f k))
      (fun k ↦ fhDisturbanceReward (μ k) (rRealized k)) rN 1 0 0 = 1 := by
    rw [fhOptValue_step feas hfeas _ _ rN 1 (by decide), fhOptBellmanOp_apply,
      fhOptValue_of_le feas hfeas _ _ rN 1 (by decide)]
    have ha0 : fhActionVal (fun k ↦ fhDisturbanceKernel (μ k) (f k))
        (fun k ↦ fhDisturbanceReward (μ k) (rRealized k)) 0 rN 0 0 = 0 := by
      rw [fhActionVal_disturbance_eq]; simp [μ, rRealized, rN]
    have ha1 : fhActionVal (fun k ↦ fhDisturbanceKernel (μ k) (f k))
        (fun k ↦ fhDisturbanceReward (μ k) (rRealized k)) 0 rN 0 1 = 1 := by
      rw [fhActionVal_disturbance_eq]; simp [μ, rRealized, rN]
    have hset : feas 0 0 = ({0, 1} : Finset (Fin 2)) := by simp [feas]
    simp only [hset]
    rw [Finset.sup'_insert (by decide : ({1} : Finset (Fin 2)).Nonempty),
      Finset.sup'_singleton, ha0, ha1]
    norm_num
  have hv1 : fhOptValue feas hfeas (fun k ↦ fhDisturbanceKernel (μ k) (f k))
      (fun k ↦ fhDisturbanceReward (μ k) (rRealized k)) rN 1 0 1 = 0 := by
    rw [fhOptValue_step feas hfeas _ _ rN 1 (by decide), fhOptBellmanOp_apply,
      fhOptValue_of_le feas hfeas _ _ rN 1 (by decide)]
    have ha0 : fhActionVal (fun k ↦ fhDisturbanceKernel (μ k) (f k))
        (fun k ↦ fhDisturbanceReward (μ k) (rRealized k)) 0 rN 1 0 = 0 := by
      rw [fhActionVal_disturbance_eq]; simp [μ, rRealized, rN]
    have hset : feas 0 1 = ({0} : Finset (Fin 2)) := by simp [feas]
    simp only [hset, Finset.sup'_singleton, ha0]
  linarith

end SharpnessWitness

end ProbabilityTheory

end
end
