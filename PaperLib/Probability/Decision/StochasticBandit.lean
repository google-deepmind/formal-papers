module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Multi-Armed Bandits: Trajectories, Wald–Robbins Identity, and UCB Bounds

This module develops measure-theoretic foundations for finite-armed stochastic multi-armed bandit
problems over canonical Mathlib spaces (`Fin N`, `ℕ`, `ℝ`, `Measure Ω`, `iIndepFun`, and Bochner
integrals):

1. **Deterministic trajectory and pull-count calculus**: Given `N` arms, a causal policy
   `π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N`, and an outcome reward table `x : Fin N → ℕ → ℝ`
   where `x n k` is the reward of arm `n` on its `(k + 1)`-th pull, `banditTrace π x t` records the
   prefix of `(arm, reward)` pairs observed prior to step `t`, together with the selected arm
   `banditTraceArm`, pull count `banditTraceCount`, instantaneous reward `banditTraceReward`,
   cumulative reward identity `sum_banditTraceReward_eq`, and prefix-table invariance
   `banditTrace_eq_of_eq_lt`.
2. **Probabilistic trajectories, independence, and the Wald–Robbins regret identity**: For an
   outcome table `X : Fin N → ℕ → Ω → ℝ`, we establish measurability of histories, arms, pull
   counts, rewards, and empirical means (`banditEmpMean`), prove via single-entry table zeroing that
   `{k < banditPullCount π X T n}` is independent of `X n k` under
   `iIndepFun (Function.uncurry X) μ` (`indepFun_indicator_lt_banditPullCount`), and deduce the
   Wald–Robbins regret decomposition (`banditRegret_eq_sum` and `banditRegret_eq_sum_suboptimal`).
3. **Constructive `argmaxFin`, generic UCB index policies, and pull-count union bounds**: We define
   a constructive deterministic argmax `argmaxFin`, generic index policies `banditIndexPolicy`
   with initialization phase `t < N` and index maximization for `N ≤ t`, initialization pull-count
   bounds, the finite-horizon expected pull-count union bound
   `expected_banditPullCount_banditIndexPolicy_le`, and a two-arm Bernoulli non-vacuity witness
   `exists_nontrivial_banditRegret_witness`.

## Main declarations

- `ProbabilityTheory.banditTrace`, `ProbabilityTheory.banditTraceArm`,
  `ProbabilityTheory.banditTraceCount`, `ProbabilityTheory.banditTraceReward`,
  `ProbabilityTheory.banditHistCount`, `ProbabilityTheory.banditHistMean`,
  `ProbabilityTheory.sum_banditTraceCount`, `ProbabilityTheory.banditTraceCount_le`,
  `ProbabilityTheory.banditTraceCount_mono`, `ProbabilityTheory.sum_banditTraceReward_eq`,
  `ProbabilityTheory.banditTrace_eq_of_eq_lt`: deterministic bandit trajectory calculus.
- `ProbabilityTheory.banditHistory`, `ProbabilityTheory.banditArm`,
  `ProbabilityTheory.banditPullCount`, `ProbabilityTheory.banditReward`,
  `ProbabilityTheory.banditEmpMean`, `ProbabilityTheory.measurable_banditHistory`,
  `ProbabilityTheory.measurable_banditArm`, `ProbabilityTheory.measurable_banditPullCount`,
  `ProbabilityTheory.measurable_banditReward`, `ProbabilityTheory.measurable_banditEmpMean`,
  `ProbabilityTheory.indepFun_indicator_lt_banditPullCount`: probabilistic bandit processes and
  pre-pull independence.
- `ProbabilityTheory.banditOptimalMean`, `ProbabilityTheory.le_banditOptimalMean`,
  `ProbabilityTheory.exists_eq_banditOptimalMean`, `ProbabilityTheory.banditRegret`,
  `ProbabilityTheory.banditRegret_eq_sum`, `ProbabilityTheory.banditRegret_eq_sum_suboptimal`,
  `ProbabilityTheory.banditRegret_nonneg`: optimal mean and Wald–Robbins regret decomposition.
- `ProbabilityTheory.argmaxFin`, `ProbabilityTheory.le_argmaxFin`,
  `ProbabilityTheory.measurable_argmaxFin`, `ProbabilityTheory.banditIndexPolicy`,
  `ProbabilityTheory.measurable_banditIndexPolicy`,
  `ProbabilityTheory.banditPullCount_banditIndexPolicy_of_le`,
  `ProbabilityTheory.one_le_banditPullCount_banditIndexPolicy`,
  `ProbabilityTheory.banditPullCount_banditIndexPolicy_le_sub`,
  `ProbabilityTheory.expected_banditPullCount_banditIndexPolicy_le`,
  `ProbabilityTheory.exists_nontrivial_banditRegret_witness`: constructive UCB policies, expected
  suboptimal pull-count union bound, and two-arm Bernoulli witness.

## References

* Keqin Liu, Tianshuo Zheng, Zhi-Hua Zhou, *Extended UCB Policies for Multi-armed Bandit
  Problems*, arXiv:1112.1768 (2011) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset
open MeasureTheory

namespace ProbabilityTheory

/-! ### Deterministic Bandit Trajectory and Pull-Count Calculus -/

section DeterministicTrajectory

/-- Deterministic bandit interaction trace of length `t`: given `N` arms, a causal policy
`π : (s : ℕ) → (Fin s → Fin N × ℝ) → Fin N`, and an outcome reward table `x : Fin N → ℕ → ℝ`
where `x n k` is the reward of arm `n` on its `(k + 1)`-th pull, `banditTrace π x t` records the
`(arm, reward)` pairs observed prior to round `t`. -/
def banditTrace {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) : (t : ℕ) → Fin t → Fin N × ℝ
  | 0 => Fin.elim0
  | t + 1 =>
    let h := banditTrace π x t
    let a := π t h
    let c := #{s : Fin t | (h s).1 = a}
    Fin.snoc h (a, x a c)

/-- Arm selected by causal policy `π` on outcome table `x` at step `t`. -/
def banditTraceArm {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) : Fin N :=
  π t (banditTrace π x t)

/-- Number of times arm `n` has been pulled prior to step `t` along `banditTrace π x t`. -/
def banditTraceCount {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) (n : Fin N) : ℕ :=
  #{s : Fin t | (banditTrace π x t s).1 = n}

/-- Reward obtained at step `t` along `banditTrace π x t`. -/
def banditTraceReward {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) : ℝ :=
  x (banditTraceArm π x t) (banditTraceCount π x t (banditTraceArm π x t))

/-- Definitional unfolding of `ProbabilityTheory.banditTraceArm`. -/
lemma banditTraceArm_def {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) :
    banditTraceArm π x t = π t (banditTrace π x t) := by rfl

/-- Definitional unfolding of `ProbabilityTheory.banditTraceCount`. -/
lemma banditTraceCount_def {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) (n : Fin N) :
    banditTraceCount π x t n = #{s : Fin t | (banditTrace π x t s).1 = n} := by rfl

/-- Definitional unfolding of `ProbabilityTheory.banditTraceReward`. -/
lemma banditTraceReward_def {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) :
    banditTraceReward π x t =
      x (banditTraceArm π x t) (banditTraceCount π x t (banditTraceArm π x t)) := by rfl

/-- At horizon `0`, the deterministic bandit trace is the empty tuple `Fin.elim0`. -/
@[simp, grind =]
lemma banditTrace_zero {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) :
    banditTrace π x 0 = Fin.elim0 := by rfl

/-- One-step recursion appending `(banditTraceArm π x t, banditTraceReward π x t)` to
`banditTrace π x t`. -/
lemma banditTrace_succ {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) :
    banditTrace π x (t + 1) =
      Fin.snoc (banditTrace π x t) (banditTraceArm π x t, banditTraceReward π x t) := by rfl

/-- Prior coordinates `s.castSucc` of `banditTrace π x (t + 1)` agree with `banditTrace π x t s`. -/
@[simp, grind =]
lemma banditTrace_castSucc {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) (s : Fin t) :
    banditTrace π x (t + 1) s.castSucc = banditTrace π x t s := by
  rw [banditTrace_succ, Fin.snoc_castSucc]

/-- The final entry `Fin.last t` of `banditTrace π x (t + 1)` is
`(banditTraceArm π x t, banditTraceReward π x t)`. -/
@[simp, grind =]
lemma banditTrace_last {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) :
    banditTrace π x (t + 1) (Fin.last t) = (banditTraceArm π x t, banditTraceReward π x t) := by
  rw [banditTrace_succ, Fin.snoc_last]

/-- Prior to round `0`, every arm has pull count `0`. -/
@[simp, grind =]
lemma banditTraceCount_zero {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (n : Fin N) :
    banditTraceCount π x 0 n = 0 := by
  simp [banditTraceCount_def]

/-- One-step update for `ProbabilityTheory.banditTraceCount`. -/
lemma banditTraceCount_succ {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) (n : Fin N) :
    banditTraceCount π x (t + 1) n =
      banditTraceCount π x t n + if banditTraceArm π x t = n then 1 else 0 := by
  rw [banditTraceCount_def, banditTraceCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]
  simp

/-- Pull count of the selected arm increments by `1` at step `t`. -/
@[simp, grind =]
lemma banditTraceCount_succ_self {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) :
    banditTraceCount π x (t + 1) (banditTraceArm π x t) =
      banditTraceCount π x t (banditTraceArm π x t) + 1 := by
  simp [banditTraceCount_succ]

/-- Pull count of any non-selected arm is unchanged at step `t`. -/
@[simp, grind =]
lemma banditTraceCount_succ_ne {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) {n : Fin N} (hn : n ≠ banditTraceArm π x t) :
    banditTraceCount π x (t + 1) n = banditTraceCount π x t n := by
  simp [banditTraceCount_succ, hn.symm]

/-- Total pull counts across all `N` arms prior to round `t` equal `t`. -/
lemma sum_banditTraceCount {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) :
    ∑ n : Fin N, banditTraceCount π x t n = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [banditTraceCount_succ, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
    simp

/-- Each arm's pull count prior to round `t` is bounded above by `t`. -/
lemma banditTraceCount_le {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) (n : Fin N) :
    banditTraceCount π x t n ≤ t :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin t)

/-- Pull counts along `banditTrace π x` are monotone nondecreasing in the horizon `t`. -/
lemma banditTraceCount_mono {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (n : Fin N) :
    Monotone (fun t ↦ banditTraceCount π x t n) :=
  monotone_nat_of_le_succ fun t ↦ by rw [banditTraceCount_succ]; omega

/-- Re-indexing cumulative rewards by arm and per-arm pull index:
$\sum_{t=0}^{T-1} R_t = \sum_{n} \sum_{j=0}^{N_n(T)-1} x_{n,j}$. -/
theorem sum_banditTraceReward_eq {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, banditTraceReward π x t =
      ∑ n : Fin N, ∑ j ∈ Finset.range (banditTraceCount π x T n), x n j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    set a := banditTraceArm π x T
    have hsplit_prev :
        ∑ n : Fin N, ∑ j ∈ Finset.range (banditTraceCount π x T n), x n j =
          (∑ j ∈ Finset.range (banditTraceCount π x T a), x a j) +
            ∑ n ∈ Finset.univ.erase a, ∑ j ∈ Finset.range (banditTraceCount π x T n), x n j :=
      (Finset.add_sum_erase Finset.univ
        (fun n ↦ ∑ j ∈ Finset.range (banditTraceCount π x T n), x n j) (Finset.mem_univ a)).symm
    have hsplit_next :
        ∑ n : Fin N, ∑ j ∈ Finset.range (banditTraceCount π x (T + 1) n), x n j =
          (∑ j ∈ Finset.range (banditTraceCount π x (T + 1) a), x a j) +
            ∑ n ∈ Finset.univ.erase a,
              ∑ j ∈ Finset.range (banditTraceCount π x (T + 1) n), x n j :=
      (Finset.add_sum_erase Finset.univ
        (fun n ↦ ∑ j ∈ Finset.range (banditTraceCount π x (T + 1) n), x n j)
        (Finset.mem_univ a)).symm
    rw [hsplit_prev, hsplit_next, banditTraceCount_succ_self, Finset.sum_range_succ,
      banditTraceReward_def]
    have herase :
        ∑ n ∈ Finset.univ.erase a, ∑ j ∈ Finset.range (banditTraceCount π x (T + 1) n), x n j =
          ∑ n ∈ Finset.univ.erase a, ∑ j ∈ Finset.range (banditTraceCount π x T n), x n j := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [banditTraceCount_succ_ne π x T (Finset.ne_of_mem_erase hn)]
    rw [herase]
    ring

/-- Prefix invariance of deterministic traces: if two reward tables `x` and `x'` agree on all
entries `(m, r)` with `r < banditTraceCount π x t m`, then they produce the exact same trace
`banditTrace π x t = banditTrace π x' t`. -/
theorem banditTrace_eq_of_eq_lt {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    {x x' : Fin N → ℕ → ℝ} {t : ℕ}
    (h : ∀ m r, r < banditTraceCount π x t m → x m r = x' m r) :
    banditTrace π x t = banditTrace π x' t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev : ∀ m r, r < banditTraceCount π x t m → x m r = x' m r := fun m r hr ↦
      h m r (hr.trans_le (banditTraceCount_mono π x m (Nat.le_succ t)))
    have htrace : banditTrace π x t = banditTrace π x' t := ih hprev
    have harm : banditTraceArm π x t = banditTraceArm π x' t := by
      rw [banditTraceArm_def, banditTraceArm_def, htrace]
    have hcount :
        banditTraceCount π x t (banditTraceArm π x t) =
          banditTraceCount π x' t (banditTraceArm π x' t) := by
      rw [banditTraceCount_def, banditTraceCount_def, htrace, harm]
    have hrew : banditTraceReward π x t = banditTraceReward π x' t := by
      rw [banditTraceReward_def, banditTraceReward_def]
      have hlt : banditTraceCount π x t (banditTraceArm π x t) <
          banditTraceCount π x (t + 1) (banditTraceArm π x t) := by
        rw [banditTraceCount_succ_self]; exact Nat.lt_succ_self _
      rw [h (banditTraceArm π x t) (banditTraceCount π x t (banditTraceArm π x t)) hlt]
      congr 1
    rw [banditTrace_succ, banditTrace_succ, htrace, harm, hrew]

private lemma lt_banditTraceCount_iff_of_eq_ne {N : ℕ}
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) {x x' : Fin N → ℕ → ℝ}
    (T : ℕ) (n : Fin N) (k : ℕ) (h : ∀ m r, (m, r) ≠ (n, k) → x m r = x' m r) :
    k < banditTraceCount π x T n ↔ k < banditTraceCount π x' T n := by
  suffices hle : ∀ y y' : Fin N → ℕ → ℝ,
      (∀ m r, (m, r) ≠ (n, k) → y m r = y' m r) →
      banditTraceCount π y T n ≤ k → banditTraceCount π y' T n ≤ k by
    rw [← not_le, ← not_le]
    exact ⟨fun h1 h2 ↦ h1 (hle x' x (fun m r hne ↦ (h m r hne).symm) h2),
      fun h1 h2 ↦ h1 (hle x x' h h2)⟩
  intro y y' hy hle
  have htrace : banditTrace π y T = banditTrace π y' T := by
    refine banditTrace_eq_of_eq_lt π fun m r hr ↦ hy m r ?_
    rintro ⟨rfl, rfl⟩
    exact absurd hr (not_lt.mpr hle)
  have hcount : banditTraceCount π y T n = banditTraceCount π y' T n := by
    rw [banditTraceCount_def, banditTraceCount_def, htrace]
  omega

/-- Number of pulls of arm `n` recorded in an explicit finite history `h : Fin t → Fin N × ℝ`. -/
def banditHistCount {N t : ℕ} (h : Fin t → Fin N × ℝ) (n : Fin N) : ℕ :=
  #{s : Fin t | (h s).1 = n}

/-- Empirical mean reward of arm `n` recorded in an explicit finite history
`h : Fin t → Fin N × ℝ` (with totalized value `0` when the pull count is `0`). -/
noncomputable def banditHistMean {N t : ℕ} (h : Fin t → Fin N × ℝ) (n : Fin N) : ℝ :=
  (banditHistCount h n : ℝ)⁻¹ *
    ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ (h s).1 = n), (h s).2

/-- Definitional unfolding of `ProbabilityTheory.banditHistCount`. -/
lemma banditHistCount_def {N t : ℕ} (h : Fin t → Fin N × ℝ) (n : Fin N) :
    banditHistCount h n = #{s : Fin t | (h s).1 = n} := by rfl

/-- Definitional unfolding of `ProbabilityTheory.banditHistMean`. -/
lemma banditHistMean_def {N t : ℕ} (h : Fin t → Fin N × ℝ) (n : Fin N) :
    banditHistMean h n =
      (banditHistCount h n : ℝ)⁻¹ *
        ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ (h s).1 = n), (h s).2 := by rfl

/-- Pull count extracted from `banditTrace π x t` equals `banditTraceCount π x t`. -/
@[simp, grind =]
lemma banditHistCount_banditTrace {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) (n : Fin N) :
    banditHistCount (banditTrace π x t) n = banditTraceCount π x t n := by rfl

private lemma sum_filter_banditTrace_eq {N : ℕ}
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (x : Fin N → ℕ → ℝ) (t : ℕ) (n : Fin N) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ (banditTrace π x t s).1 = n),
        (banditTrace π x t s).2 =
      ∑ j ∈ Finset.range (banditTraceCount π x t n), x n j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_filter, Fin.sum_univ_castSucc]
    simp only [banditTrace_castSucc, banditTrace_last]
    rw [← Finset.sum_filter, ih]
    by_cases h : banditTraceArm π x t = n
    · subst h
      rw [banditTraceCount_succ_self, Finset.sum_range_succ, banditTraceReward_def]
      simp
    · rw [banditTraceCount_succ_ne π x t (Ne.symm h)]
      simp [h]

/-- Empirical mean extracted from `banditTrace π x t` equals the average of the first
`banditTraceCount π x t n` rewards of arm `n`. -/
@[simp, grind =]
lemma banditHistMean_banditTrace {N : ℕ} (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (x : Fin N → ℕ → ℝ) (t : ℕ) (n : Fin N) :
    banditHistMean (banditTrace π x t) n =
      (banditTraceCount π x t n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (banditTraceCount π x t n), x n j := by
  rw [banditHistMean_def, banditHistCount_banditTrace, sum_filter_banditTrace_eq]

end DeterministicTrajectory

/-! ### Probabilistic Trajectories, Pre-Pull Independence, and Wald–Robbins Regret -/

section ProbabilisticTrajectory

variable {N : ℕ} {Ω : Type*}

/-- Random interaction history prior to step `t` under causal policy `π` and reward array `X`. -/
def banditHistory (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Fin t → Fin N × ℝ :=
  banditTrace π (fun n k ↦ X n k ω) t

/-- Random arm selected at step `t` under causal policy `π` and reward array `X`. -/
def banditArm (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Fin N :=
  banditTraceArm π (fun n k ↦ X n k ω) t

/-- Random pull count of arm `n` prior to step `t` under causal policy `π` and reward array `X`. -/
def banditPullCount (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) : ℕ :=
  banditTraceCount π (fun n k ↦ X n k ω) t n

/-- Random reward obtained at step `t` under causal policy `π` and reward array `X`. -/
def banditReward (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  banditTraceReward π (fun n k ↦ X n k ω) t

/-- Empirical mean reward of arm `n` over its first `k` pulls (with totalized value `0` at
`k = 0`). -/
noncomputable def banditEmpMean (X : Fin N → ℕ → Ω → ℝ) (n : Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, X n j ω

/-- Pointwise evaluation of `ProbabilityTheory.banditHistory`. -/
lemma banditHistory_apply (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    banditHistory π X t ω = banditTrace π (fun n k ↦ X n k ω) t := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.banditArm`. -/
lemma banditArm_apply (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    banditArm π X t ω = banditTraceArm π (fun n k ↦ X n k ω) t := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.banditPullCount`. -/
lemma banditPullCount_apply (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) :
    banditPullCount π X t n ω = banditTraceCount π (fun n k ↦ X n k ω) t n := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.banditReward`. -/
lemma banditReward_apply (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    banditReward π X t ω = banditTraceReward π (fun n k ↦ X n k ω) t := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.banditEmpMean`. -/
lemma banditEmpMean_apply (X : Fin N → ℕ → Ω → ℝ) (n : Fin N) (k : ℕ) (ω : Ω) :
    banditEmpMean X n k ω = (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, X n j ω := by rfl

/-- At horizon `0`, `banditHistory` is `Fin.elim0`. -/
@[simp, grind =]
lemma banditHistory_zero (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (ω : Ω) :
    banditHistory π X 0 ω = Fin.elim0 := by rfl

/-- Prior coordinates `s.castSucc` of `banditHistory π X (t + 1) ω` agree with
`banditHistory π X t ω s`. -/
@[simp, grind =]
lemma banditHistory_castSucc (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (s : Fin t) (ω : Ω) :
    banditHistory π X (t + 1) ω s.castSucc = banditHistory π X t ω s :=
  banditTrace_castSucc π (fun n k ↦ X n k ω) t s

/-- The final coordinate `Fin.last t` of `banditHistory π X (t + 1) ω` is
`(banditArm π X t ω, banditReward π X t ω)`. -/
@[simp, grind =]
lemma banditHistory_last (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    banditHistory π X (t + 1) ω (Fin.last t) = (banditArm π X t ω, banditReward π X t ω) :=
  banditTrace_last π (fun n k ↦ X n k ω) t

/-- Prior to round `0`, every arm has pull count `0`. -/
@[simp, grind =]
lemma banditPullCount_zero (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (n : Fin N) (ω : Ω) :
    banditPullCount π X 0 n ω = 0 :=
  banditTraceCount_zero π (fun m k ↦ X m k ω) n

/-- One-step update for `ProbabilityTheory.banditPullCount`. -/
lemma banditPullCount_succ (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) :
    banditPullCount π X (t + 1) n ω =
      banditPullCount π X t n ω + if banditArm π X t ω = n then 1 else 0 :=
  banditTraceCount_succ π (fun m k ↦ X m k ω) t n

/-- Pull count of the selected arm increments by `1` at step `t`. -/
@[simp, grind =]
lemma banditPullCount_succ_self (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    banditPullCount π X (t + 1) (banditArm π X t ω) ω =
      banditPullCount π X t (banditArm π X t ω) ω + 1 :=
  banditTraceCount_succ_self π (fun m k ↦ X m k ω) t

/-- Pull count of any non-selected arm is unchanged at step `t`. -/
@[simp, grind =]
lemma banditPullCount_succ_ne (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) {n : Fin N} (ω : Ω) (hn : n ≠ banditArm π X t ω) :
    banditPullCount π X (t + 1) n ω = banditPullCount π X t n ω :=
  banditTraceCount_succ_ne π (fun m k ↦ X m k ω) t hn

/-- Total pull counts across all `N` arms prior to round `t` equal `t`. -/
lemma sum_banditPullCount (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ∑ n : Fin N, banditPullCount π X t n ω = t :=
  sum_banditTraceCount π (fun n k ↦ X n k ω) t

/-- Each arm's pull count prior to round `t` is bounded above by `t`. -/
lemma banditPullCount_le (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) :
    banditPullCount π X t n ω ≤ t :=
  banditTraceCount_le π (fun m k ↦ X m k ω) t n

/-- Pull counts are monotone nondecreasing in the horizon `t`. -/
lemma banditPullCount_mono (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (n : Fin N) (ω : Ω) :
    Monotone (fun t ↦ banditPullCount π X t n ω) :=
  banditTraceCount_mono π (fun m k ↦ X m k ω) n

/-- Re-indexing cumulative random rewards by arm and per-arm pull index:
$\sum_{t=0}^{T-1} R_t(\omega) = \sum_{n} \sum_{j=0}^{N_n(T)(\omega)-1} X_{n,j}(\omega)$. -/
theorem sum_banditReward_eq (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range T, banditReward π X t ω =
      ∑ n : Fin N, ∑ j ∈ Finset.range (banditPullCount π X T n ω), X n j ω :=
  sum_banditTraceReward_eq π (fun n k ↦ X n k ω) T

/-- Empirical mean over `0` pulls is `0`. -/
@[simp, grind =]
lemma banditEmpMean_zero (X : Fin N → ℕ → Ω → ℝ) (n : Fin N) (ω : Ω) :
    banditEmpMean X n 0 ω = 0 := by
  simp [banditEmpMean_apply]

/-- Pull count extracted from `banditHistory π X t ω` equals `banditPullCount π X t n ω`. -/
@[simp, grind =]
lemma banditHistCount_banditHistory (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) :
    banditHistCount (banditHistory π X t ω) n = banditPullCount π X t n ω := by rfl

/-- Empirical mean extracted from `banditHistory π X t ω` equals
`banditEmpMean X n (banditPullCount π X t n ω) ω`. -/
@[simp, grind =]
lemma banditHistMean_banditHistory (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (t : ℕ) (n : Fin N) (ω : Ω) :
    banditHistMean (banditHistory π X t ω) n =
      banditEmpMean X n (banditPullCount π X t n ω) ω :=
  banditHistMean_banditTrace π (fun m k ↦ X m k ω) t n

section MeasurableAndRegret

variable [MeasurableSpace Ω]

private lemma measurable_table_comp {Ω' : Type*} [MeasurableSpace Ω']
    (X : Fin N → ℕ → Ω' → ℝ) (hX : ∀ n k, Measurable (X n k))
    {a : Ω' → Fin N} (ha : Measurable a) {c : Ω' → ℕ} (hc : Measurable c) :
    Measurable (fun ω ↦ X (a ω) (c ω) ω) := by
  intro B hB
  have hpre :
      (fun ω ↦ X (a ω) (c ω) ω) ⁻¹' B =
        ⋃ (m : Fin N) (k : ℕ), ({ω | a ω = m} ∩ {ω | c ω = k} ∩ (X m k ⁻¹' B)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨a ω, c ω, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨m, k, ⟨rfl, rfl⟩, h⟩
      exact h
  rw [hpre]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun k ↦ ?_
  exact ((ha (measurableSet_singleton m)).inter (hc (measurableSet_singleton k))).inter (hX m k hB)

private lemma measurable_banditPullCount_of_history {Ω' : Type*} [MeasurableSpace Ω']
    {t : ℕ} {h : Ω' → Fin t → Fin N × ℝ} (hh : Measurable h) (n : Fin N) :
    Measurable (fun ω ↦ #{s : Fin t | (h ω s).1 = n}) := by
  simp_rw [Finset.card_filter]
  refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
  have hs : Measurable (fun ω ↦ (h ω s).1) := measurable_fst.comp ((measurable_pi_apply s).comp hh)
  exact Measurable.ite (hs (measurableSet_singleton n)) measurable_const measurable_const

/-- Measurability of the interaction history `banditHistory π X t` when each step policy `π t`
and each reward variable `X n k` is measurable. -/
lemma measurable_banditHistory (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (t : ℕ) :
    Measurable (banditHistory π X t) := by
  induction t with
  | zero =>
    change Measurable (fun _ : Ω ↦ (Fin.elim0 : Fin 0 → Fin N × ℝ))
    exact measurable_const
  | succ t ih =>
    have harm : Measurable (banditArm π X t) := (hπ t).comp ih
    have hcount : Measurable (fun ω ↦ banditPullCount π X t (banditArm π X t ω) ω) := by
      have hsum :
          (fun ω ↦ banditPullCount π X t (banditArm π X t ω) ω) =
            fun ω ↦ ∑ m : Fin N,
              if banditArm π X t ω = m then banditPullCount π X t m ω else 0 := by
        ext ω
        simp
      rw [hsum]
      refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
      exact Measurable.ite (harm (measurableSet_singleton m))
        (measurable_banditPullCount_of_history ih m) measurable_const
    have hrew : Measurable (banditReward π X t) :=
      measurable_table_comp X hX harm hcount
    rw [measurable_pi_iff]
    intro s
    cases s using Fin.lastCases with
    | last =>
      have hlast : (fun ω ↦ banditHistory π X (t + 1) ω (Fin.last t)) =
          fun ω ↦ (banditArm π X t ω, banditReward π X t ω) := by
        funext ω
        exact banditHistory_last π X t ω
      rw [hlast]
      exact harm.prodMk hrew
    | cast s =>
      have hcast : (fun ω ↦ banditHistory π X (t + 1) ω s.castSucc) =
          fun ω ↦ banditHistory π X t ω s := by
        funext ω
        exact banditHistory_castSucc π X t s ω
      rw [hcast]
      exact (measurable_pi_apply s).comp ih

/-- Measurability of the selected arm `banditArm π X t`. -/
lemma measurable_banditArm (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (t : ℕ) :
    Measurable (banditArm π X t) :=
  (hπ t).comp (measurable_banditHistory π X hπ hX t)

/-- Measurability of the pull count `banditPullCount π X t n`. -/
lemma measurable_banditPullCount (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (t : ℕ) (n : Fin N) :
    Measurable (banditPullCount π X t n) :=
  measurable_banditPullCount_of_history (measurable_banditHistory π X hπ hX t) n

/-- Measurability of the round reward `banditReward π X t`. -/
lemma measurable_banditReward (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N)
    (X : Fin N → ℕ → Ω → ℝ) (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (t : ℕ) :
    Measurable (banditReward π X t) := by
  have hlast : banditReward π X t = fun ω ↦ (banditHistory π X (t + 1) ω (Fin.last t)).2 := by
    ext ω; simp
  rw [hlast]
  exact measurable_snd.comp
    ((measurable_pi_apply (Fin.last t)).comp (measurable_banditHistory π X hπ hX (t + 1)))

/-- Measurability of the empirical mean `banditEmpMean X n k`. -/
lemma measurable_banditEmpMean (X : Fin N → ℕ → Ω → ℝ) (hX : ∀ n k, Measurable (X n k))
    (n : Fin N) (k : ℕ) :
    Measurable (banditEmpMean X n k) := by
  have hdef : banditEmpMean X n k = fun ω ↦ (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, X n j ω := rfl
  rw [hdef]
  exact measurable_const.mul (Finset.measurable_sum (Finset.range k) fun j _ ↦ hX n j)

/-- Pre-pull independence: under mutually independent reward entries `Function.uncurry X`, the
indicator of `{ω | k < banditPullCount π X T n ω}` is independent of the `(k + 1)`-th reward
`X n k` of arm `n`. -/
theorem indepFun_indicator_lt_banditPullCount {μ : Measure Ω}
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (X : Fin N → ℕ → Ω → ℝ)
    (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (hind : iIndepFun (Function.uncurry X) μ) (T : ℕ) (n : Fin N) (k : ℕ) :
    IndepFun (Set.indicator {ω | k < banditPullCount π X T n ω} (fun _ ↦ (1 : ℝ)))
      (X n k) μ := by
  classical
  let S : Set (Fin N × ℕ) := {(n, k)}ᶜ
  let T₀ : Set (Fin N × ℕ) := {(n, k)}
  have hindST :
      IndepFun (fun ω (i : S) ↦ Function.uncurry X i ω)
        (fun ω (i : T₀) ↦ Function.uncurry X i ω) μ :=
    hind.indepFun_set S T₀ disjoint_compl_left (fun p ↦ hX p.1 p.2)
  let Y : Fin N → ℕ → (S → ℝ) → ℝ := fun m r y ↦
    if h : (m, r) ∈ S then y ⟨(m, r), h⟩ else 0
  have hY : ∀ m r, Measurable (Y m r) := by
    intro m r
    by_cases h : (m, r) ∈ S
    · simp only [Y, h, ↓reduceDIte]
      exact measurable_pi_apply (⟨(m, r), h⟩ : S)
    · simp only [Y, h, ↓reduceDIte]
      exact measurable_const
  let φ : (S → ℝ) → ℝ := fun y ↦ if k < banditPullCount π Y T n y then 1 else 0
  have hφ : Measurable φ :=
    Measurable.ite
      (measurableSet_lt measurable_const (measurable_banditPullCount π Y hπ hY T n))
      measurable_const measurable_const
  have hmem0 : (n, k) ∈ T₀ := Set.mem_singleton (n, k)
  let ψ : (T₀ → ℝ) → ℝ := fun z ↦ z ⟨(n, k), hmem0⟩
  have hψ : Measurable ψ := measurable_pi_apply _
  have hcomp := hindST.comp hφ hψ
  have hleft :
      (φ ∘ fun ω (i : S) ↦ Function.uncurry X i ω) =
        Set.indicator {ω | k < banditPullCount π X T n ω} (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp only [Function.comp_apply, φ]
    have hiff :
        k < banditPullCount π Y T n (fun i : S ↦ Function.uncurry X i ω) ↔
          k < banditPullCount π X T n ω := by
      rw [banditPullCount_apply, banditPullCount_apply]
      refine lt_banditTraceCount_iff_of_eq_ne π T n k fun m r hne ↦ ?_
      have hmem : (m, r) ∈ S := hne
      simp [Y, hmem]
    by_cases hlt : k < banditPullCount π X T n ω
    · simp [hlt, hiff.mpr hlt]
    · simp [hlt, mt hiff.mp hlt]
  have hright : (ψ ∘ fun ω (i : T₀) ↦ Function.uncurry X i ω) = X n k := by
    ext ω
    rfl
  rwa [hleft, hright] at hcomp

/-- Optimal arm mean $\max_{n \in \mathrm{Fin}\,N} \theta_n$ for a nonempty arm set. -/
def banditOptimalMean {N : ℕ} [NeZero N] (θ : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty θ

/-- Definitional unfolding of `ProbabilityTheory.banditOptimalMean`. -/
lemma banditOptimalMean_def {N : ℕ} [NeZero N] (θ : Fin N → ℝ) :
    banditOptimalMean θ = Finset.univ.sup' Finset.univ_nonempty θ := by rfl

/-- Every arm's mean reward is at most `banditOptimalMean θ`. -/
lemma le_banditOptimalMean {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (n : Fin N) :
    θ n ≤ banditOptimalMean θ :=
  Finset.le_sup' θ (Finset.mem_univ n)

/-- Some arm `i : Fin N` attains `banditOptimalMean θ`. -/
lemma exists_eq_banditOptimalMean {N : ℕ} [NeZero N] (θ : Fin N → ℝ) :
    ∃ i : Fin N, θ i = banditOptimalMean θ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty θ
  exact ⟨i, hi.symm⟩

/-- Expected cumulative pseudo-regret of causal policy `π` over horizon `T` under reward array `X`
with arm means `θ` and probability measure `μ`. -/
noncomputable def banditRegret {N : ℕ} [NeZero N]
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (X : Fin N → ℕ → Ω → ℝ)
    (θ : Fin N → ℝ) (T : ℕ) (μ : Measure Ω) : ℝ :=
  (T : ℝ) * banditOptimalMean θ - ∫ ω, ∑ t ∈ Finset.range T, banditReward π X t ω ∂μ

/-- Definitional unfolding of `ProbabilityTheory.banditRegret`. -/
lemma banditRegret_def {N : ℕ} [NeZero N]
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (X : Fin N → ℕ → Ω → ℝ)
    (θ : Fin N → ℝ) (T : ℕ) (μ : Measure Ω) :
    banditRegret π X θ T μ =
      (T : ℝ) * banditOptimalMean θ -
        ∫ ω, ∑ t ∈ Finset.range T, banditReward π X t ω ∂μ := by rfl

/-- Over horizon `0`, pseudo-regret is `0`. -/
@[simp, grind =]
lemma banditRegret_zero {N : ℕ} [NeZero N]
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (X : Fin N → ℕ → Ω → ℝ)
    (θ : Fin N → ℝ) (μ : Measure Ω) :
    banditRegret π X θ 0 μ = 0 := by
  simp [banditRegret_def]

private lemma sum_range_indicator_lt_eq {c T : ℕ} (hc : c ≤ T) :
    ∑ k ∈ Finset.range T, (if k < c then (1 : ℝ) else 0) = (c : ℝ) := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range T).filter (· < c) = Finset.range c := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hfilt]

private lemma sum_range_indicator_lt_mul_eq {c T : ℕ} (hc : c ≤ T) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range T, (if k < c then (1 : ℝ) else 0) * f k =
      ∑ k ∈ Finset.range c, f k := by
  have hite :
      ∑ k ∈ Finset.range T, (if k < c then (1 : ℝ) else 0) * f k =
        ∑ k ∈ Finset.range T, if k < c then f k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hite, ← Finset.sum_filter]
  have hfilt : (Finset.range T).filter (· < c) = Finset.range c := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

private lemma integrable_natCast_banditPullCount {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (X : Fin N → ℕ → Ω → ℝ)
    (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (T : ℕ) (n : Fin N) :
    Integrable (fun ω ↦ (banditPullCount π X T n ω : ℝ)) μ := by
  refine Integrable.of_bound
    (measurable_from_top.comp
      (measurable_banditPullCount π X hπ hX T n)).aestronglyMeasurable
    (T : ℝ) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast banditPullCount_le π X T n ω

/-- **Wald–Robbins Regret Decomposition**: for a causal measurable policy `π` and mutually
independent integrable reward array `X` with arm means `θ`,
$$R_T(\pi) = \sum_{n=0}^{N-1} (\mu^* - \theta_n)\,\mathbb{E}[N_n(T)].$$ -/
theorem banditRegret_eq_sum {N : ℕ} [NeZero N] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (X : Fin N → ℕ → Ω → ℝ)
    (θ : Fin N → ℝ) (T : ℕ)
    (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (hind : iIndepFun (Function.uncurry X) μ)
    (hint : ∀ n k, Integrable (X n k) μ)
    (hmean : ∀ n k, ∫ ω, X n k ω ∂μ = θ n) :
    banditRegret π X θ T μ =
      ∑ n : Fin N, (banditOptimalMean θ - θ n) * ∫ ω, (banditPullCount π X T n ω : ℝ) ∂μ := by
  let A : Fin N → ℕ → Set Ω := fun n k ↦ {ω | k < banditPullCount π X T n ω}
  have hA : ∀ n k, MeasurableSet (A n k) := fun n k ↦
    measurableSet_lt measurable_const (measurable_banditPullCount π X hπ hX T n)
  let ind : Fin N → ℕ → Ω → ℝ := fun n k ↦ (A n k).indicator (fun _ ↦ (1 : ℝ))
  have hind_meas : ∀ n k, Measurable (ind n k) := fun n k ↦
    measurable_const.indicator (hA n k)
  have hind_int : ∀ n k, Integrable (ind n k) μ := fun n k ↦
    (integrable_const (1 : ℝ)).indicator (hA n k)
  have hprod_int : ∀ n k, Integrable (fun ω ↦ ind n k ω * X n k ω) μ := by
    intro n k
    have heq : (fun ω ↦ ind n k ω * X n k ω) = (A n k).indicator (X n k) := by
      ext ω
      by_cases hω : ω ∈ A n k <;> simp [ind, hω]
    rw [heq]
    exact (hint n k).indicator (hA n k)
  have hrew_eq :
      (fun ω ↦ ∑ t ∈ Finset.range T, banditReward π X t ω) =
        fun ω ↦ ∑ n : Fin N, ∑ k ∈ Finset.range T, ind n k ω * X n k ω := by
    ext ω
    simp only [banditReward_apply]
    rw [sum_banditTraceReward_eq]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hle : banditTraceCount π (fun m r ↦ X m r ω) T n ≤ T :=
      banditTraceCount_le π (fun m r ↦ X m r ω) T n
    rw [← sum_range_indicator_lt_mul_eq hle (fun k ↦ X n k ω)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hω : k < banditTraceCount π (fun m r ↦ X m r ω) T n <;>
      simp [ind, A, banditPullCount_apply, hω]
  have hint_rew :
      ∫ ω, ∑ t ∈ Finset.range T, banditReward π X t ω ∂μ =
        ∑ n : Fin N, θ n * ∫ ω, (banditPullCount π X T n ω : ℝ) ∂μ := by
    rw [hrew_eq, integral_finsetSum Finset.univ (fun n _ ↦
      integrable_finsetSum (Finset.range T) fun k _ ↦ hprod_int n k)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum (Finset.range T) fun k _ ↦ hprod_int n k]
    have hterm : ∀ k ∈ Finset.range T,
        ∫ ω, ind n k ω * X n k ω ∂μ = (∫ ω, ind n k ω ∂μ) * θ n := by
      intro k _
      have hindep := indepFun_indicator_lt_banditPullCount π X hπ hX hind T n k
      rw [hindep.integral_fun_mul_eq_mul_integral (hind_meas n k).aestronglyMeasurable
        (hX n k).aestronglyMeasurable, hmean n k]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      ← integral_finsetSum (Finset.range T) fun k _ ↦ hind_int n k, mul_comm]
    congr 2
    ext ω
    have hle : banditPullCount π X T n ω ≤ T := banditPullCount_le π X T n ω
    rw [← sum_range_indicator_lt_eq hle]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hω : k < banditPullCount π X T n ω <;> simp [ind, A, hω]
  have hsum_count :
      ∑ n : Fin N, ∫ ω, (banditPullCount π X T n ω : ℝ) ∂μ = (T : ℝ) := by
    rw [← integral_finsetSum Finset.univ fun n _ ↦
      integrable_natCast_banditPullCount π X hπ hX T n]
    have hpt : (fun ω ↦ ∑ n : Fin N, (banditPullCount π X T n ω : ℝ)) = fun _ ↦ (T : ℝ) := by
      ext ω
      exact_mod_cast sum_banditPullCount π X T ω
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [banditRegret_def, hint_rew, ← hsum_count, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Suboptimal-arm restriction of the Wald–Robbins regret decomposition:
$$R_T(\pi) = \sum_{n : \theta_n < \mu^*} (\mu^* - \theta_n)\,\mathbb{E}[N_n(T)].$$ -/
theorem banditRegret_eq_sum_suboptimal {N : ℕ} [NeZero N] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (X : Fin N → ℕ → Ω → ℝ)
    (θ : Fin N → ℝ) (T : ℕ)
    (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (hind : iIndepFun (Function.uncurry X) μ)
    (hint : ∀ n k, Integrable (X n k) μ)
    (hmean : ∀ n k, ∫ ω, X n k ω ∂μ = θ n) :
    banditRegret π X θ T μ =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ θ n < banditOptimalMean θ),
        (banditOptimalMean θ - θ n) * ∫ ω, (banditPullCount π X T n ω : ℝ) ∂μ := by
  rw [banditRegret_eq_sum π X θ T hπ hX hind hint hmean, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hlt : θ n < banditOptimalMean θ
  · simp [hlt]
  · have heq : θ n = banditOptimalMean θ := le_antisymm (le_banditOptimalMean θ n) (not_lt.mp hlt)
    simp [heq]

/-- Nonnegativity of pseudo-regret for any causal measurable policy on an independent integrable
reward array. -/
theorem banditRegret_nonneg {N : ℕ} [NeZero N] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N) (X : Fin N → ℕ → Ω → ℝ)
    (θ : Fin N → ℝ) (T : ℕ)
    (hπ : ∀ t, Measurable (π t)) (hX : ∀ n k, Measurable (X n k))
    (hind : iIndepFun (Function.uncurry X) μ)
    (hint : ∀ n k, Integrable (X n k) μ)
    (hmean : ∀ n k, ∫ ω, X n k ω ∂μ = θ n) :
    0 ≤ banditRegret π X θ T μ := by
  rw [banditRegret_eq_sum_suboptimal π X θ T hπ hX hind hint hmean]
  refine Finset.sum_nonneg fun n hn ↦ ?_
  have hlt : θ n < banditOptimalMean θ := (Finset.mem_filter.mp hn).2
  exact mul_nonneg (sub_pos.mpr hlt).le (integral_nonneg fun _ ↦ Nat.cast_nonneg _)

end MeasurableAndRegret

end ProbabilisticTrajectory

/-! ### Constructive `argmaxFin`, Generic UCB Index Policies, and Union Bound -/

section IndexPolicies

private noncomputable def argmaxFinAux {N : ℕ} :
    (m : ℕ) → m < N → (Fin N → ℝ) → Fin N
  | 0, h0, _ => ⟨0, h0⟩
  | m + 1, hm, f =>
    let prev := argmaxFinAux m (Nat.lt_of_succ_lt hm) f
    let cur : Fin N := ⟨m + 1, hm⟩
    if f prev < f cur then cur else prev

/-- Constructive deterministic argmax over `Fin N` (`NeZero N`), breaking ties in favor of the
smaller arm index. -/
noncomputable def argmaxFin {N : ℕ} [NeZero N] (f : Fin N → ℝ) : Fin N :=
  argmaxFinAux (N - 1) (Nat.sub_lt (NeZero.pos N) Nat.one_pos) f

private lemma le_argmaxFinAux {N : ℕ} (f : Fin N → ℝ) :
    ∀ (m : ℕ) (hm : m < N) (j : ℕ) (hj : j ≤ m),
      f ⟨j, Nat.lt_of_le_of_lt hj hm⟩ ≤ f (argmaxFinAux m hm f)
  | 0, h0, j, hj => by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact le_rfl
  | m + 1, hm, j, hj => by
    dsimp only [argmaxFinAux]
    set prev := argmaxFinAux m (Nat.lt_of_succ_lt hm) f
    set cur : Fin N := ⟨m + 1, hm⟩
    have hprev_le : f prev ≤ f (if f prev < f cur then cur else prev) := by
      split_ifs with hlt
      · exact hlt.le
      · exact le_rfl
    have hcur_le : f cur ≤ f (if f prev < f cur then cur else prev) := by
      split_ifs with hlt
      · exact le_rfl
      · exact not_lt.mp hlt
    rcases Nat.of_le_succ hj with hjm | rfl
    · exact (le_argmaxFinAux f m (Nat.lt_of_succ_lt hm) j hjm).trans hprev_le
    · exact hcur_le

/-- Optimality of `ProbabilityTheory.argmaxFin`: `f n ≤ f (argmaxFin f)` for every `n : Fin N`. -/
lemma le_argmaxFin {N : ℕ} [NeZero N] (f : Fin N → ℝ) (n : Fin N) :
    f n ≤ f (argmaxFin f) :=
  le_argmaxFinAux f (N - 1) (Nat.sub_lt (NeZero.pos N) Nat.one_pos) n.val (Nat.le_pred_of_lt n.isLt)

private lemma measurable_argmaxFinAux {N : ℕ} :
    ∀ (m : ℕ) (hm : m < N), Measurable (argmaxFinAux m hm)
  | 0, h0 => measurable_const
  | m + 1, hm => by
    have hprev : Measurable (argmaxFinAux m (Nat.lt_of_succ_lt hm)) :=
      measurable_argmaxFinAux m (Nat.lt_of_succ_lt hm)
    have hfprev :
        Measurable (fun f : Fin N → ℝ ↦ f (argmaxFinAux m (Nat.lt_of_succ_lt hm) f)) := by
      have hsum :
          (fun f : Fin N → ℝ ↦ f (argmaxFinAux m (Nat.lt_of_succ_lt hm) f)) =
            fun f ↦ ∑ n : Fin N,
              if argmaxFinAux m (Nat.lt_of_succ_lt hm) f = n then f n else 0 := by
        ext f
        simp
      rw [hsum]
      refine Finset.measurable_sum Finset.univ fun n _ ↦ ?_
      exact Measurable.ite (hprev (measurableSet_singleton n))
        (measurable_pi_apply n) measurable_const
    have hfcur : Measurable (fun f : Fin N → ℝ ↦ f ⟨m + 1, hm⟩) :=
      measurable_pi_apply (⟨m + 1, hm⟩ : Fin N)
    exact Measurable.ite (measurableSet_lt hfprev hfcur) measurable_const hprev

/-- Measurability of `ProbabilityTheory.argmaxFin` from `Fin N → ℝ` (with product σ-algebra) to
`Fin N`. -/
lemma measurable_argmaxFin {N : ℕ} [NeZero N] :
    Measurable (argmaxFin (N := N)) :=
  measurable_argmaxFinAux (N - 1) (Nat.sub_lt (NeZero.pos N) Nat.one_pos)

/-- Generic upper-confidence-bound (UCB) index policy for `N` arms (`NeZero N`) with exploration
bonus `bonus (t + 1) k` at round `t` after `k` prior pulls: pulls each arm `0, ..., N - 1` once
during rounds `t < N`, and for `N ≤ t` selects
`argmaxFin (fun n ↦ banditHistMean h n + bonus (t + 1) (banditHistCount h n))`. -/
noncomputable def banditIndexPolicy (N : ℕ) [NeZero N] (bonus : ℕ → ℕ → ℝ) :
    (t : ℕ) → (Fin t → Fin N × ℝ) → Fin N
  | t, h =>
    if ht : t < N then ⟨t, ht⟩
    else argmaxFin (fun n ↦ banditHistMean h n + bonus (t + 1) (banditHistCount h n))

/-- Evaluation of `ProbabilityTheory.banditIndexPolicy` during the initialization phase `t < N`. -/
lemma banditIndexPolicy_of_lt {N : ℕ} [NeZero N] (bonus : ℕ → ℕ → ℝ)
    {t : ℕ} (ht : t < N) (h : Fin t → Fin N × ℝ) :
    banditIndexPolicy N bonus t h = ⟨t, ht⟩ := by
  simp [banditIndexPolicy, ht]

/-- Evaluation of `ProbabilityTheory.banditIndexPolicy` after initialization (`N ≤ t`). -/
lemma banditIndexPolicy_of_le {N : ℕ} [NeZero N] (bonus : ℕ → ℕ → ℝ)
    {t : ℕ} (ht : N ≤ t) (h : Fin t → Fin N × ℝ) :
    banditIndexPolicy N bonus t h =
      argmaxFin (fun n ↦ banditHistMean h n + bonus (t + 1) (banditHistCount h n)) := by
  simp [banditIndexPolicy, Nat.not_lt.mpr ht]

/-- Every round map `banditIndexPolicy N bonus t` is measurable. -/
lemma measurable_banditIndexPolicy (N : ℕ) [NeZero N] (bonus : ℕ → ℕ → ℝ) (t : ℕ) :
    Measurable (banditIndexPolicy N bonus t) := by
  by_cases ht : t < N
  · have hconst : banditIndexPolicy N bonus t = fun _ ↦ ⟨t, ht⟩ := by
      funext h
      exact banditIndexPolicy_of_lt bonus ht h
    rw [hconst]
    exact measurable_const
  · have hle : N ≤ t := Nat.not_lt.mp ht
    have hcomp :
        banditIndexPolicy N bonus t =
          argmaxFin ∘
            (fun (h : Fin t → Fin N × ℝ) (n : Fin N) ↦
              banditHistMean h n + bonus (t + 1) (banditHistCount h n)) := by
      funext h
      exact banditIndexPolicy_of_le bonus hle h
    rw [hcomp]
    refine measurable_argmaxFin.comp (measurable_pi_iff.mpr fun n ↦ ?_)
    have hcount : Measurable (fun h : Fin t → Fin N × ℝ ↦ banditHistCount h n) :=
      measurable_banditPullCount_of_history measurable_id n
    have hsum :
        Measurable (fun h : Fin t → Fin N × ℝ ↦
          ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ (h s).1 = n), (h s).2) := by
      simp_rw [Finset.sum_filter]
      refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
      have hs1 : Measurable (fun h : Fin t → Fin N × ℝ ↦ (h s).1) :=
        measurable_fst.comp (measurable_pi_apply s)
      have hs2 : Measurable (fun h : Fin t → Fin N × ℝ ↦ (h s).2) :=
        measurable_snd.comp (measurable_pi_apply s)
      exact Measurable.ite (hs1 (measurableSet_singleton n)) hs2 measurable_const
    have hmean : Measurable (fun h : Fin t → Fin N × ℝ ↦ banditHistMean h n) :=
      (measurable_from_top.comp hcount).inv.mul hsum
    have hbonus : Measurable (fun h : Fin t → Fin N × ℝ ↦ bonus (t + 1) (banditHistCount h n)) :=
      (measurable_of_countable (bonus (t + 1))).comp hcount
    exact hmean.add hbonus

/-- Exact deterministic pull counts during the initialization phase `t ≤ N`. -/
lemma banditTraceCount_banditIndexPolicy_of_le {N : ℕ} [NeZero N] (bonus : ℕ → ℕ → ℝ)
    (x : Fin N → ℕ → ℝ) {t : ℕ} (ht : t ≤ N) (n : Fin N) :
    banditTraceCount (banditIndexPolicy N bonus) x t n = if (n : ℕ) < t then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < N := ht
    have harm : banditTraceArm (banditIndexPolicy N bonus) x t = ⟨t, ht_lt⟩ := by
      rw [banditTraceArm_def, banditIndexPolicy_of_lt bonus ht_lt]
    rw [banditTraceCount_succ, ih (Nat.le_of_lt ht), harm]
    by_cases hnt : (n : ℕ) < t
    · have hne : (⟨t, ht_lt⟩ : Fin N) ≠ n := fun h ↦ by
        have hval : t = n.val := congrArg Fin.val h
        omega
      have hnt1 : (n : ℕ) < t + 1 := Nat.lt_succ_of_lt hnt
      simp [hnt, hne, hnt1]
    · by_cases hteq : t = (n : ℕ)
      · have heq : (⟨t, ht_lt⟩ : Fin N) = n := Fin.ext hteq
        have hnt1 : (n : ℕ) < t + 1 := by omega
        simp [hnt, heq, hnt1]
      · have hne : (⟨t, ht_lt⟩ : Fin N) ≠ n := fun h ↦ hteq (congrArg Fin.val h)
        have hnt1 : ¬ (n : ℕ) < t + 1 := by omega
        simp [hnt, hne, hnt1]

/-- Exact pull counts during the initialization phase `t ≤ N`. -/
lemma banditPullCount_banditIndexPolicy_of_le {N : ℕ} [NeZero N]
    {Ω : Type*} (bonus : ℕ → ℕ → ℝ) (X : Fin N → ℕ → Ω → ℝ)
    {t : ℕ} (ht : t ≤ N) (n : Fin N) (ω : Ω) :
    banditPullCount (banditIndexPolicy N bonus) X t n ω = if (n : ℕ) < t then 1 else 0 :=
  banditTraceCount_banditIndexPolicy_of_le bonus (fun m r ↦ X m r ω) ht n

/-- After initialization (`N ≤ t`), every arm has been pulled at least once. -/
lemma one_le_banditPullCount_banditIndexPolicy {N : ℕ} [NeZero N]
    {Ω : Type*} (bonus : ℕ → ℕ → ℝ) (X : Fin N → ℕ → Ω → ℝ)
    {t : ℕ} (ht : N ≤ t) (n : Fin N) (ω : Ω) :
    1 ≤ banditPullCount (banditIndexPolicy N bonus) X t n ω := by
  have hN : banditPullCount (banditIndexPolicy N bonus) X N n ω = 1 := by
    rw [banditPullCount_banditIndexPolicy_of_le bonus X le_rfl n ω]
    simp [n.isLt]
  exact hN ▸ banditPullCount_mono (banditIndexPolicy N bonus) X n ω ht

/-- When `2 ≤ N` and `N ≤ t`, every arm has at least one competing arm pulled at least once, so
its pull count prior to round `t` is at most `t - 1`. -/
lemma banditPullCount_banditIndexPolicy_le_sub {N : ℕ} [NeZero N]
    {Ω : Type*} (bonus : ℕ → ℕ → ℝ) (X : Fin N → ℕ → Ω → ℝ)
    {t : ℕ} (ht : N ≤ t) (hN : 2 ≤ N) (n : Fin N) (ω : Ω) :
    banditPullCount (banditIndexPolicy N bonus) X t n ω ≤ t - 1 := by
  have hsum :
      banditPullCount (banditIndexPolicy N bonus) X t n ω +
        ∑ m ∈ Finset.univ.erase n, banditPullCount (banditIndexPolicy N bonus) X t m ω = t := by
    rw [Finset.add_sum_erase Finset.univ
      (fun m ↦ banditPullCount (banditIndexPolicy N bonus) X t m ω) (Finset.mem_univ n)]
    exact sum_banditPullCount (banditIndexPolicy N bonus) X t ω
  have hcard : 1 ≤ (Finset.univ.erase n).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin]
    omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  have hm_le :
      banditPullCount (banditIndexPolicy N bonus) X t m ω ≤
        ∑ j ∈ Finset.univ.erase n, banditPullCount (banditIndexPolicy N bonus) X t j ω :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
  have hm_one : 1 ≤ banditPullCount (banditIndexPolicy N bonus) X t m ω :=
    one_le_banditPullCount_banditIndexPolicy bonus X ht m ω
  omega

private lemma banditPullCount_banditIndexPolicy_le_add_Ico {N : ℕ} [NeZero N]
    {Ω : Type*} (bonus : ℕ → ℕ → ℝ) (X : Fin N → ℕ → Ω → ℝ)
    (n : Fin N) {L : ℕ} (hL : 1 ≤ L) (T : ℕ) (ω : Ω) :
    banditPullCount (banditIndexPolicy N bonus) X T n ω ≤
      L + ∑ t ∈ Finset.Ico N T,
        if banditArm (banditIndexPolicy N bonus) X t ω = n ∧
          L ≤ banditPullCount (banditIndexPolicy N bonus) X t n ω then 1 else 0 := by
  by_cases hTN : T ≤ N
  · have hle1 : banditPullCount (banditIndexPolicy N bonus) X T n ω ≤ 1 := by
      rw [banditPullCount_banditIndexPolicy_of_le bonus X hTN n ω]
      split_ifs <;> omega
    exact hle1.trans (hL.trans (Nat.le_add_right L _))
  · have hNT : N ≤ T := Nat.le_of_not_ge hTN
    clear hTN
    induction T, hNT using Nat.le_induction with
    | base =>
      have hN : banditPullCount (banditIndexPolicy N bonus) X N n ω = 1 := by
        rw [banditPullCount_banditIndexPolicy_of_le bonus X le_rfl n ω]
        simp [n.isLt]
      rw [hN, Finset.Ico_self, Finset.sum_empty, add_zero]
      exact hL
    | succ T hNT ih =>
      rw [Nat.Ico_succ_right_eq_insert_Ico hNT,
        Finset.sum_insert Finset.right_notMem_Ico, banditPullCount_succ]
      by_cases harm : banditArm (banditIndexPolicy N bonus) X T ω = n
      · by_cases hcount : L ≤ banditPullCount (banditIndexPolicy N bonus) X T n ω
        · simp only [harm, hcount, and_self, ↓reduceIte]
          omega
        · have hlt : banditPullCount (banditIndexPolicy N bonus) X T n ω < L :=
            Nat.lt_of_not_ge hcount
          simp only [harm, hcount, and_false, ↓reduceIte, zero_add]
          omega
      · simp only [harm, false_and, ↓reduceIte, add_zero, zero_add]
        exact ih

/-- **Generic UCB Expected Pull-Count Union Bound**: for any exploration bonus schedule `bonus`,
optimal arm `iOpt` (`θ iOpt = banditOptimalMean θ`), suboptimal arm `n` (`θ n < θ iOpt`), integer
`L ≥ 1`, and horizon `T`, the expected number of pulls of `n` under `banditIndexPolicy N bonus` is
bounded by `L` plus the union-bound sum over `t ∈ [N, T)`, `s ∈ [1, t]`, `k ∈ [L, t]` of the upper
deviation event for `n`, the lower deviation event for `iOpt`, and the bonus-exceeds-gap
indicator. -/
theorem expected_banditPullCount_banditIndexPolicy_le {N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin N → ℕ → Ω → ℝ) (hX : ∀ m r, Measurable (X m r))
    (bonus : ℕ → ℕ → ℝ) (θ : Fin N → ℝ)
    (iOpt : Fin N) (hiOpt : θ iOpt = banditOptimalMean θ)
    (n : Fin N) (hn : θ n < θ iOpt)
    (L : ℕ) (hL : 1 ≤ L) (T : ℕ) :
    ∫ ω, (banditPullCount (banditIndexPolicy N bonus) X T n ω : ℝ) ∂μ ≤
      (L : ℝ) + ∑ t ∈ Finset.Ico N T, ∑ s ∈ Finset.Icc 1 t, ∑ k ∈ Finset.Icc L t,
        (μ.real {ω | θ n + bonus (t + 1) k ≤ banditEmpMean X n k ω} +
         μ.real {ω | banditEmpMean X iOpt s ω ≤ θ iOpt - bonus (t + 1) s} +
         if θ iOpt < θ n + 2 * bonus (t + 1) k then (1 : ℝ) else 0) := by
  classical
  let π := banditIndexPolicy N bonus
  have hπ : ∀ t, Measurable (π t) := measurable_banditIndexPolicy N bonus
  have hne : iOpt ≠ n := fun h ↦ by
    have h1 : θ n = banditOptimalMean θ := h ▸ hiOpt
    have h2 : θ n < banditOptimalMean θ := hiOpt ▸ hn
    exact lt_irrefl _ (h1 ▸ h2)
  have hN2 : 2 ≤ N := by
    have hcard : 2 ≤ (Finset.univ : Finset (Fin N)).card :=
      Finset.one_lt_card.mpr ⟨iOpt, Finset.mem_univ iOpt, n, Finset.mem_univ n, hne⟩
    simpa using hcard
  let E₁ : ℕ → ℕ → Set Ω := fun t k ↦ {ω | θ n + bonus (t + 1) k ≤ banditEmpMean X n k ω}
  let E₂ : ℕ → ℕ → Set Ω := fun t s ↦ {ω | banditEmpMean X iOpt s ω ≤ θ iOpt - bonus (t + 1) s}
  have hE₁ : ∀ t k, MeasurableSet (E₁ t k) := fun t k ↦
    measurableSet_le measurable_const (measurable_banditEmpMean X hX n k)
  have hE₂ : ∀ t s, MeasurableSet (E₂ t s) := fun t s ↦
    measurableSet_le (measurable_banditEmpMean X hX iOpt s) measurable_const
  let term : ℕ → ℕ → ℕ → Ω → ℝ := fun t s k ω ↦
    (E₁ t k).indicator (fun _ ↦ (1 : ℝ)) ω +
    (E₂ t s).indicator (fun _ ↦ (1 : ℝ)) ω +
    if θ iOpt < θ n + 2 * bonus (t + 1) k then (1 : ℝ) else 0
  have hterm_int : ∀ t s k, Integrable (term t s k) μ := fun t s k ↦
    (((integrable_const (1 : ℝ)).indicator (hE₁ t k)).add
      ((integrable_const (1 : ℝ)).indicator (hE₂ t s))).add
      (integrable_const _)
  have hterm_nonneg : ∀ t s k ω, 0 ≤ term t s k ω := by
    intro t s k ω
    have h1 : 0 ≤ (E₁ t k).indicator (fun _ ↦ (1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2 : 0 ≤ (E₂ t s).indicator (fun _ ↦ (1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h3 : 0 ≤ if θ iOpt < θ n + 2 * bonus (t + 1) k then (1 : ℝ) else 0 := by
      split_ifs <;> norm_num
    linarith
  have hpt : ∀ ω,
      (banditPullCount π X T n ω : ℝ) ≤
        (L : ℝ) + ∑ t ∈ Finset.Ico N T, ∑ s ∈ Finset.Icc 1 t, ∑ k ∈ Finset.Icc L t,
          term t s k ω := by
    intro ω
    have hdet :
        (banditPullCount π X T n ω : ℝ) ≤
          (L : ℝ) + ∑ t ∈ Finset.Ico N T,
            if banditArm π X t ω = n ∧ L ≤ banditPullCount π X t n ω then (1 : ℝ) else 0 := by
      exact_mod_cast banditPullCount_banditIndexPolicy_le_add_Ico bonus X n hL T ω
    refine hdet.trans (add_le_add_right (Finset.sum_le_sum fun t ht ↦ ?_) (L : ℝ))
    have htN : N ≤ t := (Finset.mem_Ico.mp ht).1
    by_cases hcond : banditArm π X t ω = n ∧ L ≤ banditPullCount π X t n ω
    · simp only [hcond]
      set s₀ := banditPullCount π X t iOpt ω
      set k₀ := banditPullCount π X t n ω
      have hs₀_mem : s₀ ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr
        ⟨one_le_banditPullCount_banditIndexPolicy bonus X htN iOpt ω,
         (banditPullCount_banditIndexPolicy_le_sub bonus X htN hN2 iOpt ω).trans (Nat.sub_le t 1)⟩
      have hk₀_mem : k₀ ∈ Finset.Icc L t := Finset.mem_Icc.mpr
        ⟨hcond.2,
         (banditPullCount_banditIndexPolicy_le_sub bonus X htN hN2 n ω).trans (Nat.sub_le t 1)⟩
      have hidx :
          banditEmpMean X iOpt s₀ ω + bonus (t + 1) s₀ ≤
            banditEmpMean X n k₀ ω + bonus (t + 1) k₀ := by
        have harm_eq :
            argmaxFin (fun m ↦ banditHistMean (banditHistory π X t ω) m +
              bonus (t + 1) (banditHistCount (banditHistory π X t ω) m)) = n := by
          rw [← banditIndexPolicy_of_le bonus htN (banditHistory π X t ω)]
          exact hcond.1
        have hle := le_argmaxFin
          (fun m ↦ banditHistMean (banditHistory π X t ω) m +
            bonus (t + 1) (banditHistCount (banditHistory π X t ω) m)) iOpt
        rw [harm_eq] at hle
        simpa [s₀, k₀] using hle
      have hcase : ω ∈ E₁ t k₀ ∨ ω ∈ E₂ t s₀ ∨ θ iOpt < θ n + 2 * bonus (t + 1) k₀ := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h1, h2, h3⟩
        simp only [E₁, Set.mem_ofPred_eq, not_le] at h1
        simp only [E₂, Set.mem_ofPred_eq, not_le] at h2
        linarith
      have hterm_ge : 1 ≤ term t s₀ k₀ ω := by
        have h1 : 0 ≤ (E₁ t k₀).indicator (fun _ ↦ (1 : ℝ)) ω :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have h2 : 0 ≤ (E₂ t s₀).indicator (fun _ ↦ (1 : ℝ)) ω :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have h3 : 0 ≤ if θ iOpt < θ n + 2 * bonus (t + 1) k₀ then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        rcases hcase with h1' | h2' | h3'
        · have h1eq : (E₁ t k₀).indicator (fun _ ↦ (1 : ℝ)) ω = 1 :=
            Set.indicator_of_mem h1' _
          dsimp only [term]
          linarith
        · have h2eq : (E₂ t s₀).indicator (fun _ ↦ (1 : ℝ)) ω = 1 :=
            Set.indicator_of_mem h2' _
          dsimp only [term]
          linarith
        · dsimp only [term]
          split_ifs
          linarith
      exact hterm_ge.trans (Finset.single_le_sum (fun k _ ↦ hterm_nonneg t s₀ k ω) hk₀_mem |>.trans
        (Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg t s k ω)
          hs₀_mem))
    · simp only [hcond]
      exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg t s k ω
  have hcount_int : Integrable (fun ω ↦ (banditPullCount π X T n ω : ℝ)) μ :=
    integrable_natCast_banditPullCount π X hπ hX T n
  have hrhs_int :
      Integrable (fun ω ↦ (L : ℝ) + ∑ t ∈ Finset.Ico N T,
        ∑ s ∈ Finset.Icc 1 t, ∑ k ∈ Finset.Icc L t, term t s k ω) μ :=
    (integrable_const (L : ℝ)).add
      (integrable_finsetSum _ fun t _ ↦
        integrable_finsetSum _ fun s _ ↦
          integrable_finsetSum _ fun k _ ↦ hterm_int t s k)
  refine (integral_mono hcount_int hrhs_int hpt).trans_eq ?_
  rw [integral_add (integrable_const (L : ℝ))
      (integrable_finsetSum _ fun t _ ↦
        integrable_finsetSum _ fun s _ ↦
          integrable_finsetSum _ fun k _ ↦ hterm_int t s k),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun s _ ↦
        integrable_finsetSum _ fun k _ ↦ hterm_int t s k]
  refine congrArg ((L : ℝ) + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int t s k]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hterm_int t s k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint12 :
      Integrable (fun ω ↦ (E₁ t k).indicator (fun _ ↦ (1 : ℝ)) ω +
        (E₂ t s).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator (hE₁ t k)).add
      ((integrable_const (1 : ℝ)).indicator (hE₂ t s))
  have hint3 :
      Integrable (fun _ : Ω ↦ if θ iOpt < θ n + 2 * bonus (t + 1) k then (1 : ℝ) else 0) μ :=
    integrable_const _
  change ∫ ω, ((E₁ t k).indicator (fun _ ↦ (1 : ℝ)) ω +
      (E₂ t s).indicator (fun _ ↦ (1 : ℝ)) ω) +
      (if θ iOpt < θ n + 2 * bonus (t + 1) k then (1 : ℝ) else 0) ∂μ = _
  rw [integral_add hint12 hint3,
    integral_add ((integrable_const (1 : ℝ)).indicator (hE₁ t k))
      ((integrable_const (1 : ℝ)).indicator (hE₂ t s))]
  simp [integral_indicator (hE₁ t k), integral_indicator (hE₂ t s),
    measureReal_restrict_apply, E₁, E₂]

/-- **Non-Vacuity Two-Arm Bernoulli Bandit Witness**: constructs an explicit product Bernoulli
probability space on `Fin 2 → ℕ → ℝ` with arm means `θ 0 = 3 / 4` and `θ 1 = 1 / 4`,
verifying independence, integrability, the Wald–Robbins regret identity `banditRegret_eq_sum`, and
the UCB pull-count union bound `expected_banditPullCount_banditIndexPolicy_le`. -/
theorem exists_nontrivial_banditRegret_witness (bonus : ℕ → ℕ → ℝ) (T : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ),
      IsProbabilityMeasure μ ∧
      ∃ (X : Fin 2 → ℕ → Ω → ℝ) (θ : Fin 2 → ℝ),
        (∀ i k, Measurable (X i k)) ∧
        iIndepFun (Function.uncurry X) μ ∧
        (∀ i k, Integrable (X i k) μ) ∧
        (∀ i k, ∫ ω, X i k ω ∂μ = θ i) ∧
        θ 0 = 3 / 4 ∧ θ 1 = 1 / 4 ∧
        banditOptimalMean θ = 3 / 4 ∧
        banditRegret (banditIndexPolicy 2 bonus) X θ T μ =
          ∑ n : Fin 2, (banditOptimalMean θ - θ n) *
            ∫ ω, (banditPullCount (banditIndexPolicy 2 bonus) X T n ω : ℝ) ∂μ ∧
        ∀ L : ℕ, 1 ≤ L →
          ∫ ω, (banditPullCount (banditIndexPolicy 2 bonus) X T 1 ω : ℝ) ∂μ ≤
            (L : ℝ) + ∑ t ∈ Finset.Ico 2 T, ∑ s ∈ Finset.Icc 1 t, ∑ k ∈ Finset.Icc L t,
              (μ.real {ω | θ 1 + bonus (t + 1) k ≤ banditEmpMean X 1 k ω} +
               μ.real {ω | banditEmpMean X 0 s ω ≤ θ 0 - bonus (t + 1) s} +
               if θ 0 < θ 1 + 2 * bonus (t + 1) k then (1 : ℝ) else 0) := by
  let p : Fin 2 → unitInterval := fun i ↦
    if i = 0 then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩
  let ν : Fin 2 → Measure ℝ := fun i ↦ bernoulliMeasure (1 : ℝ) 0 (p i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ inferInstance
  let u : Fin 2 → Measure (ℕ → ℝ) := fun i ↦ Measure.infinitePi (fun _ : ℕ ↦ ν i)
  have hu_prob : ∀ i, IsProbabilityMeasure (u i) := fun i ↦ inferInstance
  let Ω := Fin 2 → ℕ → ℝ
  let μ : Measure Ω := Measure.infinitePi u
  let X : Fin 2 → ℕ → Ω → ℝ := fun i k ω ↦ ω i k
  let θ : Fin 2 → ℝ := fun i ↦ (p i : ℝ)
  have hX_meas : ∀ i k, Measurable (X i k) := fun i k ↦
    (measurable_pi_apply k).comp (measurable_pi_apply i)
  have hX_ind : iIndepFun (Function.uncurry X) μ :=
    iIndepFun_uncurry_infinitePi'
      (X := fun (_ : Fin 2) (_ : ℕ) ↦ (id : ℝ → ℝ))
      (fun (i : Fin 2) (_ : ℕ) ↦ ν i) (fun _ _ ↦ measurable_id)
  have hcoord_int : ∀ i k, Integrable (fun v : ℕ → ℝ ↦ v k) (u i) := by
    intro i k
    have hid : Integrable id ((u i).map (fun v : ℕ → ℝ ↦ v k)) := by
      rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν i) k]
      exact integrable_bernoulliMeasure 1 0 (p i) id
    exact (integrable_map_measure (f := fun v : ℕ → ℝ ↦ v k) (g := id)
      hid.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).mp hid
  have hX_int : ∀ i k, Integrable (X i k) μ := by
    intro i k
    have h2 : Integrable (fun v : ℕ → ℝ ↦ v k) (μ.map (fun ω : Ω ↦ ω i)) := by
      rw [Measure.infinitePi_map_eval u i]
      exact hcoord_int i k
    exact (integrable_map_measure (f := fun ω : Ω ↦ ω i) (g := fun v : ℕ → ℝ ↦ v k)
      h2.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp h2
  have hX_mean : ∀ i k, ∫ ω, X i k ω ∂μ = θ i := by
    intro i k
    have hmap1 : μ.map (fun ω : Ω ↦ ω i) = u i := Measure.infinitePi_map_eval u i
    have hmap2 : (u i).map (fun v : ℕ → ℝ ↦ v k) = ν i :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν i) k
    have hint1 : Integrable (fun v : ℕ → ℝ ↦ v k) (μ.map (fun ω : Ω ↦ ω i)) := by
      rw [hmap1]
      exact hcoord_int i k
    calc
      ∫ ω, X i k ω ∂μ
        = ∫ ω, (fun v : ℕ → ℝ ↦ v k) (ω i) ∂μ := rfl
      _ = ∫ v, v k ∂(μ.map (fun ω : Ω ↦ ω i)) :=
        (integral_map (φ := fun ω : Ω ↦ ω i) (f := fun v : ℕ → ℝ ↦ v k)
          (measurable_pi_apply i).aemeasurable hint1.aestronglyMeasurable).symm
      _ = ∫ v, id (v k) ∂(u i) := by rw [hmap1]; rfl
      _ = ∫ z, z ∂((u i).map (fun v : ℕ → ℝ ↦ v k)) :=
        (integral_map (φ := fun v : ℕ → ℝ ↦ v k) (f := id)
          (measurable_pi_apply k).aemeasurable
          (by rw [hmap2]; exact measurable_id.aestronglyMeasurable)).symm
      _ = θ i := by simp [hmap2, ν, θ, integral_bernoulliMeasure]
  have hθ0 : θ 0 = 3 / 4 := by norm_num [θ, p]
  have hθ1 : θ 1 = 1 / 4 := by norm_num [θ, p]
  have hopt : banditOptimalMean θ = 3 / 4 :=
    le_antisymm
      (Finset.sup'_le Finset.univ_nonempty θ fun i _ ↦ by fin_cases i <;> norm_num [θ, p])
      (hθ0 ▸ le_banditOptimalMean θ 0)
  have hreg :
      banditRegret (banditIndexPolicy 2 bonus) X θ T μ =
        ∑ n : Fin 2, (banditOptimalMean θ - θ n) *
          ∫ ω, (banditPullCount (banditIndexPolicy 2 bonus) X T n ω : ℝ) ∂μ :=
    banditRegret_eq_sum (banditIndexPolicy 2 bonus) X θ T
      (measurable_banditIndexPolicy 2 bonus) hX_meas hX_ind hX_int hX_mean
  have hucb :
      ∀ L : ℕ, 1 ≤ L →
        ∫ ω, (banditPullCount (banditIndexPolicy 2 bonus) X T 1 ω : ℝ) ∂μ ≤
          (L : ℝ) + ∑ t ∈ Finset.Ico 2 T, ∑ s ∈ Finset.Icc 1 t, ∑ k ∈ Finset.Icc L t,
            (μ.real {ω | θ 1 + bonus (t + 1) k ≤ banditEmpMean X 1 k ω} +
             μ.real {ω | banditEmpMean X 0 s ω ≤ θ 0 - bonus (t + 1) s} +
             if θ 0 < θ 1 + 2 * bonus (t + 1) k then (1 : ℝ) else 0) :=
    fun L hL ↦ expected_banditPullCount_banditIndexPolicy_le X hX_meas bonus θ 0
      (hθ0.trans hopt.symm) 1 (by norm_num [hθ0, hθ1]) L hL T
  exact ⟨Ω, inferInstance, μ, inferInstance, X, θ,
    hX_meas, hX_ind, hX_int, hX_mean, hθ0, hθ1, hopt, hreg, hucb⟩

end IndexPolicies

end ProbabilityTheory
