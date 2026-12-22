module

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.StochasticApproximation.MartingaleNoise
public import PaperLib.Probability.StochasticApproximation.StepSize

import PaperLib.Probability.BorelCantelli.Conditional
import Mathlib.Data.Nat.Nth
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Asynchronous Tabular Q-Learning and Stochastic Contraction-Perturbation

This module establishes the deterministic asynchronous contraction-perturbation convergence
theorem of Bertsekas and Tsitsiklis, Tsitsiklis's almost-sure convergence theorem for
asynchronous tabular $Q$-learning in finite discounted Markov decision processes, visit-count
$1 / N(s, a)$ step-size schedules, eventual greedy policy optimality, uniform multi-step
reachability for adapted finite-state chains, and concrete nontrivial `Bool` witnesses:

1. **Deterministic asynchronous contraction-perturbation theorem**
   (`ProbabilityTheory.asyncLinearNoise`,
   `ProbabilityTheory.tendsto_asyncLinearNoise_zero_of_summable`,
   `ProbabilityTheory.tendsto_of_async_contraction_perturbation`): for an asynchronous linear
   noise-averaging sequence $W_{k+1} = (1 - \alpha_k) W_k + \alpha_k d_k$ starting at step $m$
   with $\alpha_k \in [0, 1]$, $\sum_k \alpha_k = \infty$, and convergent partial sums
   $\sum_{j < k} \alpha_j d_j$, Cauchy-tail decomposition and exponential product damping yield
   $W_k \to 0$. Combining this coordinatewise noise filter with Bertsekas–Tsitsiklis inductive
   bracketing at contraction factor $(1 + \beta) / 2$ yields $x_k(i) \to x^*(i)$ for bounded
   asynchronous iterates $x_{k+1}(i) = (1 - \alpha_k(i)) x_k(i) + \alpha_k(i)((T x_k)(i) + d_k(i))$
   of any $\beta$-contraction $T$ ($0 \le \beta < 1$) on $\iota \to \mathbb{R}$ for finite $\iota$.
2. **Asynchronous tabular $Q$-learning almost-sure convergence** (`ProbabilityTheory.qLearningIter`,
   `ProbabilityTheory.abs_qLearningIter_le`, `ProbabilityTheory.tendsto_qLearningIter_ae`): on
   finite nonempty state and action spaces $S, A$ with MDP transition kernel $P$, bounded costs
   $|c(s, a)| \le L$, discount $0 \le \beta < 1$, adapted step sizes $\alpha_k(s, a) \in [0, 1]$,
   and $\mathcal{F}_{k+1}$-measurable cost/next-state samples $(C_k, S'_k)$ unbiased on
   $\{0 < \alpha_k(s, a)\}$, the iterates $Q_k$ remain deterministically bounded by
   $\max(\|Q_0\|_\infty, L / (1 - \beta))$, the gated Bellman noise forms an $L^2$
   martingale-difference sequence whose weighted partial sums converge almost everywhere on
   $\{\sum_k \alpha_k(s, a)^2 < \infty\}$, and $Q_k \to Q^*$ almost surely on the Robbins–Monro
   step-size event.
3. **Visit-count $1 / N(s, a)$ schedules, greedy policy optimality, and uniform exploration**
   (`ProbabilityTheory.visitCount`, `ProbabilityTheory.visitStepSize`,
   `ProbabilityTheory.not_summable_visitStepSize`, `ProbabilityTheory.summable_visitStepSize_sq`,
   `ProbabilityTheory.tendsto_qLearningIter_visitCount_ae`,
   `ProbabilityTheory.eventually_mdpPolicyValue_greedy_eq_of_tendsto`,
   `ProbabilityTheory.ae_frequently_eq_of_uniform_reachability`): bridging visit-count step sizes to
   `ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ` via `Nat.nth`, proving eventual exact
   Bellman optimality of any greedy selector $d_k(s) \in \arg\min_a Q_k(s, a)$ once $Q_k \to Q^*$,
   deriving infinitely-often state visitation from uniform $m$-step conditional reachability via
   Lévy's conditional Borel–Cantelli dichotomy, and verifying non-vacuity on nontrivial `Bool` MDPs
   and infinite-horizon coin-flip trajectories.

## Main declarations

* `ProbabilityTheory.asyncLinearNoise`,
  `ProbabilityTheory.tendsto_asyncLinearNoise_zero_of_tendsto_sum`,
  `ProbabilityTheory.tendsto_asyncLinearNoise_zero_of_summable`,
  `ProbabilityTheory.tendsto_of_async_contraction_perturbation_of_tendsto_sum`,
  `ProbabilityTheory.tendsto_of_async_contraction_perturbation`,
  `ProbabilityTheory.tendsto_of_async_contraction_perturbation_contractingWith`: deterministic
  asynchronous linear noise filter and contraction-perturbation convergence theorem.
* `ProbabilityTheory.qLearningIter`, `ProbabilityTheory.abs_qLearningIter_le`,
  `ProbabilityTheory.tendsto_qLearningIter_ae`: asynchronous tabular $Q$-learning recursion,
  uniform deterministic bound, and Tsitsiklis almost-sure convergence theorem.
* `ProbabilityTheory.visitCount`, `ProbabilityTheory.visitStepSize`,
  `ProbabilityTheory.not_summable_visitStepSize`, `ProbabilityTheory.summable_visitStepSize_sq`,
  `ProbabilityTheory.tendsto_qLearningIter_visitCount_ae`: visit-count $1 / N(s, a)$ step sizes and
  almost-sure $Q$-learning convergence under infinitely-often state–action visits.
* `ProbabilityTheory.eventually_mdpPolicyValue_greedy_eq_of_tendsto`,
  `ProbabilityTheory.ae_frequently_eq_of_uniform_reachability`: eventual exact policy optimality of
  greedy selectors and almost-sure recurrence under uniform $m$-step reachability.
* `ProbabilityTheory.exists_nontrivial_qLearning_bool_mdp`,
  `ProbabilityTheory.exists_nontrivial_qLearning_visitCount_ae_bool`: nontrivial `Bool` MDP and
  stochastic $Q$-learning convergence witnesses.

## References

* Jalal Arabneydi, Aditya Mahajan, *Reinforcement Learning in Decentralized Stochastic Control
  Systems with Partial History Sharing*, arXiv:2012.02051 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Part 1: Deterministic Asynchronous Contraction-Perturbation Theorem -/

section DeterministicAsyncContraction

/-- Linear noise-averaging recursion starting at index `m`: `asyncLinearNoise α d m k = 0` for
`k ≤ m` and `asyncLinearNoise α d m (k + 1) = (1 - α k) * asyncLinearNoise α d m k + α k * d k`
for `k ≥ m`. -/
def asyncLinearNoise (α d : ℕ → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if k < m then 0 else (1 - α k) * asyncLinearNoise α d m k + α k * d k

/-- Structural pattern-matching equation for `ProbabilityTheory.asyncLinearNoise`. -/
lemma asyncLinearNoise_def (α d : ℕ → ℝ) (m k : ℕ) :
    asyncLinearNoise α d m k =
      match k with
      | 0 => 0
      | j + 1 => if j < m then 0 else (1 - α j) * asyncLinearNoise α d m j + α j * d j := by
  cases k <;> rfl

/-- At step `0`, `ProbabilityTheory.asyncLinearNoise` vanishes. -/
@[simp, grind =]
lemma asyncLinearNoise_zero (α d : ℕ → ℝ) (m : ℕ) :
    asyncLinearNoise α d m 0 = 0 := rfl

/-- One-step recurrence for `ProbabilityTheory.asyncLinearNoise`. -/
@[simp, grind =]
lemma asyncLinearNoise_succ (α d : ℕ → ℝ) (m k : ℕ) :
    asyncLinearNoise α d m (k + 1) =
      if k < m then 0 else (1 - α k) * asyncLinearNoise α d m k + α k * d k := rfl

/-- For every `k ≤ m`, `ProbabilityTheory.asyncLinearNoise α d m k` vanishes. -/
lemma asyncLinearNoise_of_le (α d : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    asyncLinearNoise α d m k = 0 := by
  cases k with
  | zero => rfl
  | succ j =>
    rw [asyncLinearNoise_succ]; split_ifs with h
    · rfl
    · exact absurd (Nat.lt_of_succ_le hk) h

/-- For every `k ≥ m`, `ProbabilityTheory.asyncLinearNoise` satisfies the linear update
`W (k + 1) = (1 - α k) * W k + α k * d k`. -/
lemma asyncLinearNoise_succ_of_le (α d : ℕ → ℝ) {m k : ℕ} (hk : m ≤ k) :
    asyncLinearNoise α d m (k + 1) =
      (1 - α k) * asyncLinearNoise α d m k + α k * d k := by
  rw [asyncLinearNoise_succ]; split_ifs with h
  · exact absurd hk (not_le_of_gt h)
  · rfl

/-- Convergence to `0` of `ProbabilityTheory.asyncLinearNoise` whenever `0 ≤ α k ≤ 1`,
`¬ Summable α`, and the weighted partial sums `k ↦ ∑ j ∈ Finset.range k, α j * d j` converge
in `ℝ`. -/
theorem tendsto_asyncLinearNoise_zero_of_tendsto_sum {α d : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) (hα_ns : ¬ Summable α) {L : ℝ}
    (hsum : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, α j * d j) atTop (𝓝 L)) (m : ℕ) :
    Tendsto (asyncLinearNoise α d m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, α j * d j
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hsum.cauchySeq (ε / 4) (by linarith)
  let N : ℕ := max m N₀
  have hmN : m ≤ N := le_max_left m N₀
  have hN₀N : N₀ ≤ N := le_max_right m N₀
  have hS_tail : ∀ k ≥ N, |S k - S N| ≤ ε / 4 := fun k hk ↦ by
    rw [← Real.dist_eq]; exact (hN₀ k (hN₀N.trans hk) N hN₀N).le
  let Z : ℕ → ℝ := fun k ↦ asyncLinearNoise α d m k - (S k - S N)
  let v : ℕ → ℝ := fun k ↦ max (|Z k| - ε / 4) 0
  have hv_step : ∀ k ≥ N, v (k + 1) ≤ (1 - α k) * v k := fun k hk ↦ by
    have h1α : 0 ≤ 1 - α k := sub_nonneg.mpr (hα k).2
    have hZ_rec : Z (k + 1) = (1 - α k) * Z k - α k * (S k - S N) := by
      dsimp only [Z, S]; rw [asyncLinearNoise_succ_of_le α d (hmN.trans hk), Finset.sum_range_succ]
      ring
    have hZ_abs : |Z (k + 1)| ≤ (1 - α k) * |Z k| + α k * (ε / 4) := by
      rw [hZ_rec]
      calc |(1 - α k) * Z k - α k * (S k - S N)|
          ≤ |(1 - α k) * Z k| + |α k * (S k - S N)| := abs_sub _ _
        _ = (1 - α k) * |Z k| + α k * |S k - S N| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα k).1]
        _ ≤ (1 - α k) * |Z k| + α k * (ε / 4) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hS_tail k hk) (hα k).1) _
    have hv_le : |Z (k + 1)| - ε / 4 ≤ (1 - α k) * v k := by
      calc |Z (k + 1)| - ε / 4
          ≤ (1 - α k) * |Z k| + α k * (ε / 4) - ε / 4 := sub_le_sub_right hZ_abs _
        _ = (1 - α k) * (|Z k| - ε / 4) := by ring
        _ ≤ (1 - α k) * v k := mul_le_mul_of_nonneg_left (le_max_left _ _) h1α
    exact max_le hv_le (mul_nonneg h1α (le_max_right _ _))
  have hv_prod : ∀ k ≥ N, v k ≤ v N * ∏ j ∈ Finset.Ico N k, (1 - α j) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      calc v (j + 1) ≤ (1 - α j) * v j := hv_step j hj
        _ ≤ (1 - α j) * (v N * ∏ i ∈ Finset.Ico N j, (1 - α i)) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα j).2)
        _ = v N * ∏ i ∈ Finset.Ico N (j + 1), (1 - α i) := by
            rw [Finset.prod_Ico_succ_top hj]; ring
  have hprod0 : Tendsto (fun k ↦ ∏ j ∈ Finset.Ico N k, (1 - α j)) atTop (𝓝 0) := by
    simpa only [one_mul] using
      tendsto_prod_one_sub_mul_zero (fun k ↦ (hα k).1) hα_ns one_pos (m := N)
        (fun k _ ↦ by simpa only [one_mul] using (hα k).2)
  have hmul0 : Tendsto (fun k ↦ v N * ∏ j ∈ Finset.Ico N k, (1 - α j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hprod0.const_mul (v N)
  obtain ⟨N₁, hN₁⟩ := (eventually_ge_atTop N |>.and
    (hmul0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4)))).exists_forall_of_atTop
  refine ⟨N₁, fun k hk₁ ↦ ?_⟩
  obtain ⟨hkN, hprod_lt⟩ := hN₁ k hk₁
  have hvk_lt : v k < ε / 4 := (hv_prod k hkN).trans_lt hprod_lt
  have hZk_lt : |Z k| < ε / 2 := by linarith [le_max_left (|Z k| - ε / 4) 0]
  rw [Real.dist_eq, sub_zero]
  calc |asyncLinearNoise α d m k|
      = |Z k + (S k - S N)| := by dsimp only [Z]; ring_nf
    _ ≤ |Z k| + |S k - S N| := abs_add_le _ _
    _ < ε / 2 + ε / 4 := add_lt_add_of_lt_of_le hZk_lt (hS_tail k hkN)
    _ < ε := by linarith

/-- Convergence to `0` of `ProbabilityTheory.asyncLinearNoise` under summable perturbations
`Summable (fun k ↦ α k * d k)`. -/
theorem tendsto_asyncLinearNoise_zero_of_summable {α d : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) (hα_ns : ¬ Summable α)
    (hsum : Summable (fun k ↦ α k * d k)) (m : ℕ) :
    Tendsto (asyncLinearNoise α d m) atTop (𝓝 0) :=
  tendsto_asyncLinearNoise_zero_of_tendsto_sum hα hα_ns hsum.hasSum.tendsto_sum_nat m

/-- **Deterministic asynchronous contraction-perturbation theorem (partial-sum form)**: for a
finite index type `ι`, a `β`-contraction `T : (ι → ℝ) → (ι → ℝ)` (`0 ≤ β < 1`) with fixed point
`xStar`, and bounded asynchronous iterates
`x (k + 1) i = (1 - α k i) * x k i + α k i * (T (x k) i + d k i)` with `0 ≤ α k i ≤ 1`,
`¬ Summable (fun k ↦ α k i)`, and convergent weighted noise partial sums
`∑_{j < k} α j i * d j i`, one has `x k i → xStar i` for every `i : ι`. -/
theorem tendsto_of_async_contraction_perturbation_of_tendsto_sum {ι : Type*} [Fintype ι]
    {T : (ι → ℝ) → (ι → ℝ)} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ u v : ι → ℝ, dist (T u) (T v) ≤ β * dist u v)
    {xStar : ι → ℝ} (hxStar : T xStar = xStar)
    {x α d : ℕ → ι → ℝ}
    (hrec : ∀ k i, x (k + 1) i = (1 - α k i) * x k i + α k i * (T (x k) i + d k i))
    (hα : ∀ k i, 0 ≤ α k i ∧ α k i ≤ 1)
    (hα_ns : ∀ i, ¬ Summable (fun k ↦ α k i))
    (hd_sum : ∀ i, ∃ L : ℝ, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, α j i * d j i) atTop (𝓝 L))
    (hbdd : ∃ M : ℝ, ∀ k i, |x k i| ≤ M) :
    ∀ i : ι, Tendsto (fun k ↦ x k i) atTop (𝓝 (xStar i)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro i; exact isEmptyElim i
  obtain ⟨M, hM⟩ := hbdd
  let Mstar : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |xStar i|)
  let D₀ : ℝ := max M 0 + Mstar
  have hD₀_nn : 0 ≤ D₀ := add_nonneg (le_max_right M 0)
    ((abs_nonneg (xStar (Classical.arbitrary ι))).trans
      (Finset.le_sup' (fun i ↦ |xStar i|) (Finset.mem_univ _)))
  have hinit : ∀ k i, |x k i - xStar i| ≤ D₀ := fun k i ↦
    (abs_sub _ _).trans (add_le_add ((hM k i).trans (le_max_left M 0))
      (Finset.le_sup' (fun j ↦ |xStar j|) (Finset.mem_univ i)))
  rcases eq_or_lt_of_le hD₀_nn with hD₀_zero | hD₀_pos
  · intro i
    have hconst : (fun k ↦ x k i) = fun _ ↦ xStar i := by
      ext k; exact sub_eq_zero.mp (abs_nonpos_iff.mp (hD₀_zero ▸ hinit k i))
    rw [hconst]; exact tendsto_const_nhds
  let γ : ℝ := (1 + β) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hβγ : β < γ := by dsimp only [γ]; linarith
  have hγ₁ : γ < 1 := by dsimp only [γ]; linarith
  let D : ℕ → ℝ := fun t ↦ γ ^ t * D₀
  have hD_pos : ∀ t, 0 < D t := fun t ↦ mul_pos (pow_pos hγ_pos t) hD₀_pos
  have hbracket : ∀ t : ℕ, ∃ m : ℕ, ∀ k ≥ m, ∀ i : ι, |x k i - xStar i| ≤ D t := by
    intro t
    induction t with
    | zero => exact ⟨0, fun k _ i ↦ by simpa only [D, pow_zero, one_mul] using hinit k i⟩
    | succ t ih =>
      obtain ⟨m, hm⟩ := ih
      have hT_bound : ∀ k ≥ m, ∀ i : ι, |T (x k) i - xStar i| ≤ β * D t := fun k hk i ↦ by
        have hdist_x : dist (x k) xStar ≤ D t :=
          (dist_pi_le_iff (hD_pos t).le).mpr fun j ↦ by rw [Real.dist_eq]; exact hm k hk j
        rw [← hxStar, ← Real.dist_eq]
        exact (dist_le_pi_dist (T (x k)) (T xStar) i).trans ((hT (x k) xStar).trans
          (mul_le_mul_of_nonneg_left hdist_x hβ₀))
      have hcoord : ∀ i : ι, ∃ N_i ≥ m, ∀ k ≥ N_i, |x k i - xStar i| ≤ D (t + 1) := by
        intro i
        let W : ℕ → ℝ := asyncLinearNoise (fun k ↦ α k i) (fun k ↦ d k i) m
        let Y : ℕ → ℝ := fun k ↦ |(x k i - xStar i) - W k|
        let U : ℕ → ℝ := fun k ↦ max (Y k - β * D t) 0
        have hU_step : ∀ k ≥ m, U (k + 1) ≤ (1 - α k i) * U k := fun k hk ↦ by
          have h1α : 0 ≤ 1 - α k i := sub_nonneg.mpr (hα k i).2
          have hdiff : (x (k + 1) i - xStar i) - W (k + 1) =
              (1 - α k i) * ((x k i - xStar i) - W k) + α k i * (T (x k) i - xStar i) := by
            dsimp only [W]; rw [hrec k i, asyncLinearNoise_succ_of_le _ _ hk]; ring
          have hY_le : Y (k + 1) ≤ (1 - α k i) * Y k + α k i * (β * D t) := by
            dsimp only [Y]; rw [hdiff]
            calc |(1 - α k i) * ((x k i - xStar i) - W k) + α k i * (T (x k) i - xStar i)|
                ≤ |(1 - α k i) * ((x k i - xStar i) - W k)| +
                    |α k i * (T (x k) i - xStar i)| := abs_add_le _ _
              _ = (1 - α k i) * |(x k i - xStar i) - W k| +
                    α k i * |T (x k) i - xStar i| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα k i).1]
              _ ≤ (1 - α k i) * |(x k i - xStar i) - W k| + α k i * (β * D t) :=
                  add_le_add_right (mul_le_mul_of_nonneg_left (hT_bound k hk i) (hα k i).1) _
          have hsub : Y (k + 1) - β * D t ≤ (1 - α k i) * U k := by
            calc Y (k + 1) - β * D t
                ≤ (1 - α k i) * Y k + α k i * (β * D t) - β * D t := sub_le_sub_right hY_le _
              _ = (1 - α k i) * (Y k - β * D t) := by ring
              _ ≤ (1 - α k i) * U k := mul_le_mul_of_nonneg_left (le_max_left _ _) h1α
          exact max_le hsub (mul_nonneg h1α (le_max_right _ _))
        have hU_prod : ∀ k ≥ m, U k ≤ D t * ∏ j ∈ Finset.Ico m k, (1 - α j i) := by
          have hUm : U m ≤ D t := by
            have hWm : W m = 0 := asyncLinearNoise_of_le _ _ le_rfl
            have hYm : Y m ≤ D t := by
              dsimp only [Y]; rw [hWm, sub_zero]; exact hm m le_rfl i
            exact max_le (by linarith [mul_nonneg hβ₀ (hD_pos t).le]) (hD_pos t).le
          have hU_le : ∀ k ≥ m, U k ≤ U m * ∏ j ∈ Finset.Ico m k, (1 - α j i) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => simp
            | succ j hj ih =>
              calc U (j + 1) ≤ (1 - α j i) * U j := hU_step j hj
                _ ≤ (1 - α j i) * (U m * ∏ l ∈ Finset.Ico m j, (1 - α l i)) :=
                    mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα j i).2)
                _ = U m * ∏ l ∈ Finset.Ico m (j + 1), (1 - α l i) := by
                    rw [Finset.prod_Ico_succ_top hj]; ring
          exact fun k hk ↦ (hU_le k hk).trans (mul_le_mul_of_nonneg_right hUm
            (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hα j i).2))
        have hprod0 : Tendsto (fun k ↦ ∏ j ∈ Finset.Ico m k, (1 - α j i)) atTop (𝓝 0) := by
          simpa only [one_mul] using
            tendsto_prod_one_sub_mul_zero (fun k ↦ (hα k i).1) (hα_ns i) one_pos (m := m)
              (fun k _ ↦ by simpa only [one_mul] using (hα k i).2)
        obtain ⟨L_i, hL_i⟩ := hd_sum i
        have hW0 : Tendsto W atTop (𝓝 0) :=
          tendsto_asyncLinearNoise_zero_of_tendsto_sum (fun k ↦ hα k i) (hα_ns i) hL_i m
        have herr0 : Tendsto (fun k ↦ D t * ∏ j ∈ Finset.Ico m k, (1 - α j i) + |W k|)
            atTop (𝓝 0) := by
          simpa only [mul_zero, abs_zero, add_zero] using (hprod0.const_mul (D t)).add hW0.abs
        have hgap : 0 < (γ - β) * D t := mul_pos (sub_pos.mpr hβγ) (hD_pos t)
        obtain ⟨N_i, hN_i⟩ := (eventually_ge_atTop m |>.and
          (herr0.eventually (gt_mem_nhds hgap))).exists_forall_of_atTop
        refine ⟨N_i, (hN_i N_i le_rfl).1, fun k hk ↦ ?_⟩
        obtain ⟨hkm, herr_lt⟩ := hN_i k hk
        have hY_le : Y k ≤ β * D t + D t * ∏ j ∈ Finset.Ico m k, (1 - α j i) := by
          linarith [le_max_left (Y k - β * D t) 0, hU_prod k hkm]
        have hx_le : |x k i - xStar i| ≤ Y k + |W k| := by
          rw [show x k i - xStar i = ((x k i - xStar i) - W k) + W k by ring]
          exact abs_add_le _ _
        have hDsucc : D (t + 1) = β * D t + (γ - β) * D t := by
          dsimp only [D]; rw [pow_succ']; ring
        linarith
      have hfin : ∀ s : Finset ι, ∃ m' ≥ m, ∀ i ∈ s, ∀ k ≥ m', |x k i - xStar i| ≤ D (t + 1) := by
        intro s; classical
        induction s using Finset.induction with
        | empty => exact ⟨m, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert i s _ ihs =>
          obtain ⟨m₁, hm₁, hs₁⟩ := ihs; obtain ⟨m₂, hm₂, hi₂⟩ := hcoord i
          refine ⟨max m₁ m₂, hm₁.trans (le_max_left m₁ m₂), fun j hj k hk ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact hi₂ k ((le_max_right m₁ m₂).trans hk)
          · exact hs₁ j hjs k ((le_max_left m₁ m₂).trans hk)
      obtain ⟨m', _, hm'⟩ := hfin Finset.univ
      exact ⟨m', fun k hk i ↦ hm' i (Finset.mem_univ i) k hk⟩
  intro i; rw [Metric.tendsto_atTop]; intro ε hε
  have hD0 : Tendsto D atTop (𝓝 0) := by
    simpa only [D, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_pos.le hγ₁).mul_const D₀
  obtain ⟨t, ht⟩ := (hD0.eventually (gt_mem_nhds hε)).exists
  obtain ⟨m, hm⟩ := hbracket t
  exact ⟨m, fun k hk ↦ by rw [Real.dist_eq]; exact (hm k hk i).trans_lt ht⟩

/-- **Deterministic asynchronous contraction-perturbation theorem**: for a finite index type `ι`,
a `β`-contraction `T : (ι → ℝ) → (ι → ℝ)` (`0 ≤ β < 1`) with fixed point `xStar`, and bounded
asynchronous iterates `x (k + 1) i = (1 - α k i) * x k i + α k i * (T (x k) i + d k i)` with
`0 ≤ α k i ≤ 1`, `¬ Summable (fun k ↦ α k i)`, and `Summable (fun k ↦ α k i * d k i)`, one has
`Tendsto (fun k ↦ x k i) atTop (𝓝 (xStar i))` for every `i : ι`. -/
theorem tendsto_of_async_contraction_perturbation {ι : Type*} [Fintype ι]
    {T : (ι → ℝ) → (ι → ℝ)} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ u v : ι → ℝ, dist (T u) (T v) ≤ β * dist u v)
    {xStar : ι → ℝ} (hxStar : T xStar = xStar)
    {x α d : ℕ → ι → ℝ}
    (hrec : ∀ k i, x (k + 1) i = (1 - α k i) * x k i + α k i * (T (x k) i + d k i))
    (hα : ∀ k i, 0 ≤ α k i ∧ α k i ≤ 1)
    (hα_ns : ∀ i, ¬ Summable (fun k ↦ α k i))
    (hd_sum : ∀ i, Summable (fun k ↦ α k i * d k i))
    (hbdd : ∃ M : ℝ, ∀ k i, |x k i| ≤ M) :
    ∀ i : ι, Tendsto (fun k ↦ x k i) atTop (𝓝 (xStar i)) :=
  tendsto_of_async_contraction_perturbation_of_tendsto_sum hβ₀ hβ₁ hT hxStar hrec hα hα_ns
    (fun i ↦ ⟨_, (hd_sum i).hasSum.tendsto_sum_nat⟩) hbdd

/-- `ContractingWith` specialization of
`ProbabilityTheory.tendsto_of_async_contraction_perturbation`. -/
theorem tendsto_of_async_contraction_perturbation_contractingWith {ι : Type*} [Fintype ι]
    {T : (ι → ℝ) → (ι → ℝ)} {β : ℝ≥0} (hT : ContractingWith β T)
    {xStar : ι → ℝ} (hxStar : T xStar = xStar)
    {x α d : ℕ → ι → ℝ}
    (hrec : ∀ k i, x (k + 1) i = (1 - α k i) * x k i + α k i * (T (x k) i + d k i))
    (hα : ∀ k i, 0 ≤ α k i ∧ α k i ≤ 1)
    (hα_ns : ∀ i, ¬ Summable (fun k ↦ α k i))
    (hd_sum : ∀ i, Summable (fun k ↦ α k i * d k i))
    (hbdd : ∃ M : ℝ, ∀ k i, |x k i| ≤ M) :
    ∀ i : ι, Tendsto (fun k ↦ x k i) atTop (𝓝 (xStar i)) :=
  tendsto_of_async_contraction_perturbation β.coe_nonneg hT.1 hT.2.dist_le_mul hxStar hrec hα
    hα_ns hd_sum hbdd

end DeterministicAsyncContraction

/-! ### Part 2: Asynchronous Tabular Q-Learning Almost-Sure Convergence -/

section AsynchronousQLearning

/-- Asynchronous tabular $Q$-learning iterate sequence on $S \times A$:
`qLearningIter Q₀ α C S' β 0 ω sa = Q₀ sa` and
`qLearningIter Q₀ α C S' β (k + 1) ω sa` updates entry `sa` with step size `α k ω sa` toward
`C k ω + β * min_b Q k ω (S' k ω, b)`. -/
noncomputable def qLearningIter {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (α : ℕ → Ω → S × A → ℝ) (C : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (β : ℝ) :
    ℕ → Ω → S × A → ℝ
  | 0, _, sa => Q₀ sa
  | k + 1, ω, sa =>
    let Qk := qLearningIter Q₀ α C S' β k ω
    (1 - α k ω sa) * Qk sa +
      α k ω sa * (C k ω + β * Finset.univ.inf' Finset.univ_nonempty fun b ↦ Qk (S' k ω, b))

/-- Structural pattern-matching equation for `ProbabilityTheory.qLearningIter`. -/
lemma qLearningIter_def {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (α : ℕ → Ω → S × A → ℝ) (C : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (β : ℝ)
    (k : ℕ) (ω : Ω) (sa : S × A) :
    qLearningIter Q₀ α C S' β k ω sa =
      match k with
      | 0 => Q₀ sa
      | j + 1 =>
        let Qj := qLearningIter Q₀ α C S' β j ω
        (1 - α j ω sa) * Qj sa +
          α j ω sa *
            (C j ω + β * Finset.univ.inf' Finset.univ_nonempty fun b ↦ Qj (S' j ω, b)) := by
  cases k <;> rfl

/-- At step `0`, `ProbabilityTheory.qLearningIter` equals the initial table `Q₀`. -/
@[simp, grind =]
lemma qLearningIter_zero {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (α : ℕ → Ω → S × A → ℝ) (C : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (β : ℝ)
    (ω : Ω) (sa : S × A) :
    qLearningIter Q₀ α C S' β 0 ω sa = Q₀ sa := rfl

/-- One-step recursion for `ProbabilityTheory.qLearningIter`. -/
@[simp, grind =]
lemma qLearningIter_succ {S A Ω : Type*} [Fintype A] [Nonempty A]
    (Q₀ : S × A → ℝ) (α : ℕ → Ω → S × A → ℝ) (C : ℕ → Ω → ℝ) (S' : ℕ → Ω → S) (β : ℝ)
    (k : ℕ) (ω : Ω) (sa : S × A) :
    qLearningIter Q₀ α C S' β (k + 1) ω sa =
      (1 - α k ω sa) * qLearningIter Q₀ α C S' β k ω sa +
        α k ω sa * (C k ω + β * Finset.univ.inf' Finset.univ_nonempty
          fun b ↦ qLearningIter Q₀ α C S' β k ω (S' k ω, b)) := rfl

private lemma abs_inf'_le {A : Type*} [Fintype A] [Nonempty A] {g : A → ℝ} {M : ℝ}
    (hg : ∀ b : A, |g b| ≤ M) :
    |Finset.univ.inf' Finset.univ_nonempty g| ≤ M :=
  abs_le.mpr ⟨(Finset.le_inf'_iff Finset.univ_nonempty g).mpr fun b _ ↦ (abs_le.mp (hg b)).1,
    (Finset.inf'_le g (Finset.mem_univ (Classical.arbitrary A))).trans (abs_le.mp (hg _)).2⟩

private lemma stronglyMeasurable_finset_inf' {Ω A : Type*} {m : MeasurableSpace Ω}
    [Fintype A] [Nonempty A] {f : A → Ω → ℝ} (hf : ∀ a : A, StronglyMeasurable[m] (f a)) :
    StronglyMeasurable[m] (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun a ↦ f a ω) := by
  let : MeasurableSpace Ω := m
  have hfn : (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun a ↦ f a ω) =
      Finset.univ.inf' Finset.univ_nonempty f := by ext ω; simp only [Finset.inf'_apply]
  rw [hfn]
  exact Finset.inf'_induction (p := fun (g : Ω → ℝ) ↦ StronglyMeasurable g)
    Finset.univ_nonempty f (fun _ h₁ _ h₂ ↦ h₁.inf h₂) fun a _ ↦ hf a

/-- Uniform deterministic bound on `ProbabilityTheory.qLearningIter`: whenever `0 ≤ β < 1`,
`0 ≤ α k ω sa ≤ 1`, and `|C k ω| ≤ L`, every iterate satisfies
`|qLearningIter Q₀ α C S' β k ω sa| ≤ max (sup_{p} |Q₀ p|) (L / (1 - β))`. -/
theorem abs_qLearningIter_le {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {Q₀ : S × A → ℝ} {α : ℕ → Ω → S × A → ℝ} {C : ℕ → Ω → ℝ} {S' : ℕ → Ω → S}
    {β L : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hα : ∀ k ω sa, 0 ≤ α k ω sa ∧ α k ω sa ≤ 1)
    (hC : ∀ k ω, |C k ω| ≤ L) (k : ℕ) (ω : Ω) (sa : S × A) :
    |qLearningIter Q₀ α C S' β k ω sa| ≤
      max (Finset.univ.sup' Finset.univ_nonempty fun p ↦ |Q₀ p|) (L / (1 - β)) := by
  let M : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun p ↦ |Q₀ p|) (L / (1 - β))
  suffices h : ∀ n : ℕ, ∀ p : S × A, |qLearningIter Q₀ α C S' β n ω p| ≤ M from h k sa
  intro n
  induction n with
  | zero =>
    intro p
    exact (Finset.le_sup' (fun q ↦ |Q₀ q|) (Finset.mem_univ p)).trans (le_max_left _ _)
  | succ j ih =>
    intro p; rw [qLearningIter_succ]
    have h1α : 0 ≤ 1 - α j ω p := sub_nonneg.mpr (hα j ω p).2
    have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
    have hLM : L + β * M ≤ M := by
      have hdiv : L ≤ M * (1 - β) := (div_le_iff₀ h1β).mp (le_max_right _ _)
      linarith
    have hinf : |Finset.univ.inf' Finset.univ_nonempty
        fun b ↦ qLearningIter Q₀ α C S' β j ω (S' j ω, b)| ≤ M :=
      abs_inf'_le fun b ↦ ih (S' j ω, b)
    calc |(1 - α j ω p) * qLearningIter Q₀ α C S' β j ω p +
          α j ω p * (C j ω + β * Finset.univ.inf' Finset.univ_nonempty
            fun b ↦ qLearningIter Q₀ α C S' β j ω (S' j ω, b))|
        ≤ |(1 - α j ω p) * qLearningIter Q₀ α C S' β j ω p| +
            |α j ω p * (C j ω + β * Finset.univ.inf' Finset.univ_nonempty
              fun b ↦ qLearningIter Q₀ α C S' β j ω (S' j ω, b))| := abs_add_le _ _
      _ = (1 - α j ω p) * |qLearningIter Q₀ α C S' β j ω p| +
            α j ω p * |C j ω + β * Finset.univ.inf' Finset.univ_nonempty
              fun b ↦ qLearningIter Q₀ α C S' β j ω (S' j ω, b)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα j ω p).1]
      _ ≤ (1 - α j ω p) * M + α j ω p * (L + β * M) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (ih p) h1α)
            (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hC j ω) ?_))
              (hα j ω p).1)
          rw [abs_mul, abs_of_nonneg hβ₀]
          exact mul_le_mul_of_nonneg_left hinf hβ₀
      _ ≤ (1 - α j ω p) * M + α j ω p * M :=
          add_le_add_right (mul_le_mul_of_nonneg_left hLM (hα j ω p).1) _
      _ = M := by ring

private lemma stronglyMeasurable_qLearningIter {S A Ω : Type*}
    [Finite S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (Q₀ : S × A → ℝ) {α : ℕ → Ω → S × A → ℝ}
    (hα_meas : ∀ k sa, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω sa))
    {C : ℕ → Ω → ℝ} (hC_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (C k))
    {S' : ℕ → Ω → S} (hS'_meas : ∀ k (s' : S), MeasurableSet[ℱ (k + 1)] {ω | S' k ω = s'})
    (β : ℝ) (k : ℕ) :
    ∀ sa : S × A, StronglyMeasurable[ℱ k] (fun ω ↦ qLearningIter Q₀ α C S' β k ω sa) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  induction k with
  | zero => intro sa; simpa only [qLearningIter_zero] using stronglyMeasurable_const
  | succ j ih =>
    intro sa
    let Vj : S → Ω → ℝ := fun s' ω ↦
      Finset.univ.inf' Finset.univ_nonempty fun b ↦ qLearningIter Q₀ α C S' β j ω (s', b)
    have hVj_meas : ∀ s' : S, StronglyMeasurable[ℱ j] (Vj s') := fun s' ↦
      stronglyMeasurable_finset_inf' fun b ↦ ih (s', b)
    have hVS'_eq : (fun ω ↦ Vj (S' j ω) ω) =
        ∑ s' ∈ Finset.univ, fun ω ↦
          ({ω' | S' j ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω) * Vj s' ω := by
      ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (S' j ω)]
      · simp
      · intro s' _ hs'; simp [hs'.symm]
      · intro hmem; exact absurd (Finset.mem_univ (S' j ω)) hmem
    have hVS'_meas : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ Vj (S' j ω) ω) := by
      rw [hVS'_eq]
      exact Finset.stronglyMeasurable_sum Finset.univ fun s' _ ↦
        (stronglyMeasurable_const.indicator (hS'_meas j s')).mul
          ((hVj_meas s').mono (ℱ.mono (Nat.le_succ j)))
    have hα_succ : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ α j ω sa) :=
      (hα_meas j sa).mono (ℱ.mono (Nat.le_succ j))
    have hQ_succ : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ qLearningIter Q₀ α C S' β j ω sa) :=
      (ih sa).mono (ℱ.mono (Nat.le_succ j))
    simp_rw [qLearningIter_succ]
    exact ((stronglyMeasurable_const.sub hα_succ).mul hQ_succ).add
      (hα_succ.mul ((hC_meas j).add (hVS'_meas.const_mul β)))

/-- **Tsitsiklis's asynchronous tabular $Q$-learning almost-sure convergence theorem**:
for finite nonempty state and action spaces $S, A$, an MDP transition kernel $P$, bounded costs
$|c(s, a)| \le L$, discount $0 \le \beta < 1$, adapted step sizes $\alpha_k(s, a) \in [0, 1]$,
and $\mathcal{F}_{k+1}$-measurable cost and next-state samples $(C_k, S'_k)$ with $|C_k| \le L$
whose conditional expectations given $\mathcal{F}_k$ match $c(s, a)$ and $P(s, a, \cdot)$ on
$\{0 < \alpha_k(s, a)\}$, almost surely on the Robbins–Monro step-size event
`∀ sa, ¬ Summable (fun k ↦ α k ω sa) ∧ Summable (fun k ↦ α k ω sa ^ 2)`, the $Q$-learning
iterates converge to `ProbabilityTheory.mdpOptimalQValue P c β`. -/
theorem tendsto_qLearningIter_ae {S A Ω : Type*}
    [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {c : S → A → ℝ} {L : ℝ} (hc : ∀ s a, |c s a| ≤ L)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (Q₀ : S × A → ℝ)
    {α : ℕ → Ω → S × A → ℝ}
    (hα_meas : ∀ k sa, StronglyMeasurable[ℱ k] (fun ω ↦ α k ω sa))
    (hα : ∀ k ω sa, 0 ≤ α k ω sa ∧ α k ω sa ≤ 1)
    {C : ℕ → Ω → ℝ} (hC_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (C k))
    (hC : ∀ k ω, |C k ω| ≤ L)
    {S' : ℕ → Ω → S} (hS'_meas : ∀ k (s' : S), MeasurableSet[ℱ (k + 1)] {ω | S' k ω = s'})
    (hC_cond : ∀ k sa, ∀ᵐ ω ∂μ, 0 < α k ω sa → μ[C k | ℱ k] ω = c sa.1 sa.2)
    (hS'_cond : ∀ k sa s', ∀ᵐ ω ∂μ, 0 < α k ω sa →
      μ[{ω' | S' k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω = P sa.1 sa.2 s') :
    ∀ᵐ ω ∂μ,
      (∀ sa, ¬ Summable (fun k ↦ α k ω sa) ∧ Summable (fun k ↦ α k ω sa ^ 2)) →
      ∀ sa, Tendsto (fun k ↦ qLearningIter Q₀ α C S' β k ω sa) atTop
        (𝓝 (mdpOptimalQValue P c β sa)) := by
  classical
  let Q : ℕ → Ω → S × A → ℝ := qLearningIter Q₀ α C S' β
  have hQ_meas : ∀ k sa, StronglyMeasurable[ℱ k] (fun ω ↦ Q k ω sa) :=
    stronglyMeasurable_qLearningIter Q₀ hα_meas hC_meas hS'_meas β
  let M : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun p ↦ |Q₀ p|) (L / (1 - β))
  have hQ_bdd : ∀ k ω sa, |Q k ω sa| ≤ M := abs_qLearningIter_le hβ₀ hβ₁ hα hC
  let s₀ : S := Classical.arbitrary S
  let a₀ : A := Classical.arbitrary A
  have hL_nn : 0 ≤ L := (abs_nonneg (c s₀ a₀)).trans (hc s₀ a₀)
  have hM_nn : 0 ≤ M := (div_nonneg hL_nn (sub_pos.mpr hβ₁).le).trans (le_max_right _ _)
  let V : ℕ → Ω → S → ℝ := fun k ω s' ↦
    Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q k ω (s', b)
  have hV_meas : ∀ k s', StronglyMeasurable[ℱ k] (fun ω ↦ V k ω s') := fun k s' ↦
    stronglyMeasurable_finset_inf' fun b ↦ hQ_meas k (s', b)
  have hV_bdd : ∀ k ω s', |V k ω s'| ≤ M := fun k ω s' ↦ abs_inf'_le fun b ↦ hQ_bdd k ω (s', b)
  let d : (S × A) → ℕ → Ω → ℝ := fun sa k ω ↦
    {ω' | 0 < α k ω' sa}.indicator
      (fun ω' ↦ (C k ω' - c sa.1 sa.2) +
        β * ∑ s' : S, ({ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' - P sa.1 sa.2 s') *
          V k ω' s') ω
  have hd_eq_sub : ∀ sa k ω,
      d sa k ω = {ω' | 0 < α k ω' sa}.indicator
        (fun ω' ↦ (C k ω' - c sa.1 sa.2) +
          β * (V k ω' (S' k ω') - ∑ s' : S, P sa.1 sa.2 s' * V k ω' s')) ω := by
    intro sa k ω; dsimp only [d]; congr 1; ext ω'; congr 2
    simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_eq_single (S' k ω')]
    · simp
    · intro s' _ hs'; simp [hs'.symm]
    · intro hmem; exact absurd (Finset.mem_univ (S' k ω')) hmem
  have hrec_Q : ∀ k ω sa,
      Q (k + 1) ω sa = (1 - α k ω sa) * Q k ω sa +
        α k ω sa * (mdpBellmanQOp P c β (Q k ω) sa + d sa k ω) := by
    intro k ω sa; dsimp only [Q]
    rw [hd_eq_sub sa k ω, qLearningIter_succ, mdpBellmanQOp_apply]
    by_cases hpos : 0 < α k ω sa
    · have hmem : ω ∈ {ω' | 0 < α k ω' sa} := hpos
      simp only [Set.indicator_of_mem hmem]; ring
    · have hzero : α k ω sa = 0 := le_antisymm (not_lt.mp hpos) (hα k ω sa).1
      simp [hzero]
  let Kd : ℝ := 2 * L + 2 * β * M
  have hind_le : ∀ {A' : Set Ω} (u : Ω → ℝ) (ω : Ω), |A'.indicator u ω| ≤ |u ω| :=
    fun {A'} u ω ↦ by
      by_cases hω : ω ∈ A'
      · rw [Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg _
  have hd_bdd : ∀ sa k ω, |d sa k ω| ≤ Kd := fun sa k ω ↦ by
    rw [hd_eq_sub sa k ω]; refine (hind_le _ ω).trans ?_
    have h1 : |C k ω - c sa.1 sa.2| ≤ 2 * L :=
      (abs_sub _ _).trans (by linarith [hC k ω, hc sa.1 sa.2])
    have h2 : |V k ω (S' k ω) - ∑ s' : S, P sa.1 sa.2 s' * V k ω s'| ≤ 2 * M := by
      refine (abs_sub _ _).trans ?_
      have hsum_le : |∑ s' : S, P sa.1 sa.2 s' * V k ω s'| ≤ M :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| by
          calc ∑ s' : S, |P sa.1 sa.2 s' * V k ω s'|
              = ∑ s' : S, P sa.1 sa.2 s' * |V k ω s'| :=
                Finset.sum_congr rfl fun s' _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hP.nonneg sa.1 sa.2 s')]
            _ ≤ ∑ s' : S, P sa.1 sa.2 s' * M :=
                Finset.sum_le_sum fun s' _ ↦
                  mul_le_mul_of_nonneg_left (hV_bdd k ω s') (hP.nonneg sa.1 sa.2 s')
            _ = M := by rw [← Finset.sum_mul, hP.sum_eq_one sa.1 sa.2, one_mul]
      linarith [hV_bdd k ω (S' k ω)]
    calc |(C k ω - c sa.1 sa.2) +
          β * (V k ω (S' k ω) - ∑ s' : S, P sa.1 sa.2 s' * V k ω s')|
        ≤ |C k ω - c sa.1 sa.2| +
            |β * (V k ω (S' k ω) - ∑ s' : S, P sa.1 sa.2 s' * V k ω s')| := abs_add_le _ _
      _ = |C k ω - c sa.1 sa.2| +
            β * |V k ω (S' k ω) - ∑ s' : S, P sa.1 sa.2 s' * V k ω s'| := by
          rw [abs_mul, abs_of_nonneg hβ₀]
      _ ≤ 2 * L + β * (2 * M) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hβ₀)
      _ = Kd := by ring
  have hd_md : ∀ sa : S × A, IsMartingaleDifference (d sa) ℱ μ := fun sa ↦ by
    have hsm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d sa k) := fun k ↦ by
      have hE : MeasurableSet[ℱ (k + 1)] {ω | 0 < α k ω sa} :=
        ℱ.mono (Nat.le_succ k) _ (stronglyMeasurable_const.measurableSet_lt (hα_meas k sa))
      refine StronglyMeasurable.indicator ?_ hE
      have hsum_sm : StronglyMeasurable[ℱ (k + 1)]
          (fun ω' ↦ ∑ s' : S,
            ({ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' - P sa.1 sa.2 s') *
              V k ω' s') := by
        rw [show (fun ω' ↦ ∑ s' : S,
            ({ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' - P sa.1 sa.2 s') *
              V k ω' s') = ∑ s' ∈ Finset.univ, fun ω' ↦
            ({ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' - P sa.1 sa.2 s') *
              V k ω' s' by ext ω'; simp only [Finset.sum_apply]]
        exact Finset.stronglyMeasurable_sum Finset.univ fun s' _ ↦
          ((stronglyMeasurable_const.indicator (hS'_meas k s')).sub
            stronglyMeasurable_const).mul ((hV_meas k s').mono (ℱ.mono (Nat.le_succ k)))
      exact ((hC_meas k).sub stronglyMeasurable_const).add (hsum_sm.const_mul β)
    have hint : ∀ k, Integrable (d sa k) μ := fun k ↦
      Integrable.of_bound ((hsm k).mono (ℱ.le (k + 1))).aestronglyMeasurable Kd
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hd_bdd sa k ω)
    rw [isMartingaleDifference_iff]
    refine ⟨hsm, hint, fun k ↦ ?_⟩
    let E : Set Ω := {ω | 0 < α k ω sa}
    have hE_fk : MeasurableSet[ℱ k] E :=
      stronglyMeasurable_const.measurableSet_lt (hα_meas k sa)
    have hE_fk1 : MeasurableSet[ℱ (k + 1)] E := ℱ.mono (Nat.le_succ k) _ hE_fk
    let f₀ : Ω → ℝ := E.indicator (fun ω' ↦ C k ω' - c sa.1 sa.2)
    let g : S → Ω → ℝ := fun s' ω' ↦ E.indicator (fun ω'' ↦ β * V k ω'' s') ω'
    let h : S → Ω → ℝ := fun s' ω' ↦
      {ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' - P sa.1 sa.2 s'
    have hf₀_int : Integrable f₀ μ := by
      have hf₀_sm : StronglyMeasurable f₀ :=
        (((hC_meas k).sub stronglyMeasurable_const).indicator hE_fk1).mono (ℱ.le (k + 1))
      exact Integrable.of_bound hf₀_sm.aestronglyMeasurable (2 * L) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (hind_le _ ω).trans ((abs_sub _ _).trans (by linarith [hC k ω, hc sa.1 sa.2])))
    have hg_meas : ∀ s', StronglyMeasurable[ℱ k] (g s') := fun s' ↦
      ((hV_meas k s').const_mul β).indicator hE_fk
    have hh_int : ∀ s', Integrable (h s') μ := fun s' ↦ by
      have hh_sm : StronglyMeasurable (h s') :=
        ((stronglyMeasurable_const.indicator (hS'_meas k s')).sub stronglyMeasurable_const).mono
          (ℱ.le (k + 1))
      exact Integrable.of_bound hh_sm.aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |{ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 :=
          (hind_le _ ω).trans (by norm_num)
        have h2 : |P sa.1 sa.2 s'| ≤ 1 := by
          rw [abs_of_nonneg (hP.nonneg sa.1 sa.2 s')]
          exact (Finset.single_le_sum (fun u _ ↦ hP.nonneg sa.1 sa.2 u)
            (Finset.mem_univ s')).trans_eq (hP.sum_eq_one sa.1 sa.2)
        exact (abs_sub _ _).trans (by linarith))
    have hgh_int : ∀ s', Integrable (g s' * h s') μ := fun s' ↦
      (hh_int s').bdd_mul ((hg_meas s').mono (ℱ.le k)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; refine (hind_le _ ω).trans ?_
          rw [abs_mul, abs_of_nonneg hβ₀]
          exact mul_le_mul_of_nonneg_left (hV_bdd k ω s') hβ₀)
    let Sgh : Ω → ℝ := ∑ s' ∈ Finset.univ, g s' * h s'
    have hd_split : d sa k = f₀ + Sgh := by
      ext ω
      change E.indicator (fun ω' ↦ (C k ω' - c sa.1 sa.2) +
          β * ∑ s' : S, ({ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' - P sa.1 sa.2 s') *
            V k ω' s') ω = f₀ ω + Sgh ω
      simp only [f₀, Sgh, g, h, Finset.sum_apply, Pi.mul_apply]
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s' _ ↦ by ring
      · simp only [Set.indicator_of_notMem hω, zero_mul, Finset.sum_const_zero, add_zero]
    have hf₀_ce : μ[f₀ | ℱ k] =ᵐ[μ] 0 := by
      have hC_int : Integrable (C k) μ :=
        Integrable.of_bound ((hC_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable L
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC k ω)
      have hind := condExp_indicator (μ := μ)
        (hC_int.sub (integrable_const (c sa.1 sa.2))) hE_fk
      have hsub := condExp_sub hC_int (integrable_const (c sa.1 sa.2)) (ℱ k)
      have hconst : μ[fun _ : Ω ↦ c sa.1 sa.2 | ℱ k] = fun _ ↦ c sa.1 sa.2 :=
        condExp_const (ℱ.le k) (c sa.1 sa.2)
      have hf₀_eq : f₀ = E.indicator (C k - fun _ ↦ c sa.1 sa.2) := rfl
      filter_upwards [hind, hsub, hC_cond k sa] with ω h1 h2 h4
      simp only [Pi.zero_apply]; rw [hf₀_eq, h1]
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, h2]; simp only [Pi.sub_apply]; rw [hconst, h4 hω, sub_self]
      · exact Set.indicator_of_notMem hω _
    have hgh_ce : ∀ s' : S, μ[g s' * h s' | ℱ k] =ᵐ[μ] 0 := fun s' ↦ by
      have hmul := condExp_mul_of_stronglyMeasurable_left (hg_meas s') (hgh_int s') (hh_int s')
      have hind_int : Integrable ({ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hS'_meas k s'))
      have hh_eq : h s' = ({ω'' | S' k ω'' = s'}.indicator (fun _ ↦ (1 : ℝ))) -
          (fun _ ↦ P sa.1 sa.2 s') := rfl
      have hsub := condExp_sub hind_int (integrable_const (P sa.1 sa.2 s')) (ℱ k)
      have hconst : μ[fun _ : Ω ↦ P sa.1 sa.2 s' | ℱ k] = fun _ ↦ P sa.1 sa.2 s' :=
        condExp_const (ℱ.le k) (P sa.1 sa.2 s')
      filter_upwards [hmul, hsub, hS'_cond k sa s'] with ω h1 h2 h4
      simp only [Pi.zero_apply]; rw [h1]; simp only [Pi.mul_apply]
      by_cases hω : ω ∈ E
      · rw [hh_eq, h2]; simp only [Pi.sub_apply]; rw [hconst, h4 hω, sub_self, mul_zero]
      · have hg0 : g s' ω = 0 := Set.indicator_of_notMem hω _; rw [hg0, zero_mul]
    have hsum_ce : μ[Sgh | ℱ k] =ᵐ[μ] 0 := by
      have hlin := condExp_finsetSum (s := Finset.univ) (fun s' _ ↦ hgh_int s') (ℱ k)
      filter_upwards [hlin, ae_all_iff.mpr hgh_ce] with ω h1 h2
      simp only [Pi.zero_apply]
      rw [h1, Finset.sum_apply]
      exact Finset.sum_eq_zero fun s' _ ↦ h2 s'
    have hSgh_int : Integrable Sgh μ := by
      rw [show Sgh = fun ω ↦ ∑ s' ∈ Finset.univ, (g s' * h s') ω by ext ω; simp [Sgh]]
      exact integrable_finsetSum Finset.univ fun s' _ ↦ hgh_int s'
    rw [hd_split]
    filter_upwards [condExp_add hf₀_int hSgh_int (ℱ k), hf₀_ce, hsum_ce] with ω hadd h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2 ⊢
    rw [hadd, h1, h2, add_zero]
  have hd_L2 : ∀ sa k, MemLp (d sa k) 2 μ := fun sa k ↦
    MemLp.of_bound (((hd_md sa).stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      Kd (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hd_bdd sa k ω)
  have hcond_sq : ∀ sa k, μ[fun ω' ↦ ‖d sa k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ Kd ^ 2 := by
    intro sa k
    have hKd_nn : 0 ≤ Kd := by dsimp only [Kd]; positivity
    simp_rw [Real.norm_eq_abs, sq_abs]
    have hle : (fun ω' ↦ d sa k ω' ^ 2) ≤ᵐ[μ] fun _ ↦ Kd ^ 2 :=
      ae_of_all _ fun ω' ↦ by
        dsimp only; rw [← sq_abs (d sa k ω')]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd sa k ω') 2
    have hint_sq : Integrable (fun ω' ↦ d sa k ω' ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hd_L2 sa k).integrable_sq
    have hmono := condExp_mono (m := ℱ k) hint_sq (integrable_const (Kd ^ 2)) hle
    rwa [condExp_const (ℱ.le k) (Kd ^ 2)] at hmono
  have hcond_nn : ∀ sa k, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖d sa k ω'‖ ^ 2 | ℱ k] := fun sa k ↦
    condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg ‖d sa k ω'‖)
  have hnoise_conv : ∀ sa : S × A, ∀ᵐ ω ∂μ,
      Summable (fun k ↦ α k ω sa ^ 2) →
      ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, α k ω sa * d sa k ω) atTop (𝓝 s) := by
    intro sa
    have hae := (hd_md sa).ae_exists_tendsto_weightedNoiseSum_on_event (hd_L2 sa)
      (w := fun k ω ↦ α k ω sa) (fun k ↦ hα_meas k sa)
    filter_upwards [hae, ae_all_iff.mpr (hcond_sq sa),
      ae_all_iff.mpr (hcond_nn sa)] with ω hω hsq hnn hsum_α2
    have hsum_var : Summable (fun k ↦
        α k ω sa ^ 2 * μ[fun ω' ↦ ‖d sa k ω'‖ ^ 2 | ℱ k] ω) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (hnn k))
        (fun k ↦ mul_le_mul_of_nonneg_left (hsq k) (sq_nonneg _)) (hsum_α2.mul_right (Kd ^ 2))
    obtain ⟨s, hs⟩ := hω hsum_var
    exact ⟨s, hs.congr fun n ↦ by simp [weightedNoiseSum_def, smul_eq_mul]⟩
  filter_upwards [ae_all_iff.mpr hnoise_conv] with ω hω hRM
  refine tendsto_of_async_contraction_perturbation_of_tendsto_sum hβ₀ hβ₁
    (contractingWith_mdpBellmanQOp hP c hβ₀ hβ₁).2.dist_le_mul
    (mdpBellmanQOp_mdpOptimalQValue hP c hβ₀ hβ₁) (fun k sa ↦ hrec_Q k ω sa)
    (fun k sa ↦ hα k ω sa) (fun sa ↦ (hRM sa).1) (fun sa ↦ hω sa (hRM sa).2)
    ⟨M, fun k sa ↦ hQ_bdd k ω sa⟩

end AsynchronousQLearning

/-! ### Part 3: Visit-Count Step Sizes, Greedy Policy Optimality, and Uniform Exploration -/

section VisitCountGreedyAndExploration

/-- Cumulative visit count `1 + #{j < k | (S_proc j ω, A_proc j ω) = sa}` up to step `k`. -/
def visitCount {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (S_proc : ℕ → Ω → S) (A_proc : ℕ → Ω → A) (k : ℕ) (ω : Ω) (sa : S × A) : ℕ :=
  1 + ((Finset.range k).filter fun j ↦ (S_proc j ω, A_proc j ω) = sa).card

/-- Definitional formula for `ProbabilityTheory.visitCount`. -/
lemma visitCount_def {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (S_proc : ℕ → Ω → S) (A_proc : ℕ → Ω → A) :
    visitCount S_proc A_proc =
      fun k ω sa ↦ 1 + ((Finset.range k).filter fun j ↦ (S_proc j ω, A_proc j ω) = sa).card :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.visitCount`. -/
@[simp, grind =]
lemma visitCount_apply {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (S_proc : ℕ → Ω → S) (A_proc : ℕ → Ω → A) (k : ℕ) (ω : Ω) (sa : S × A) :
    visitCount S_proc A_proc k ω sa =
      1 + ((Finset.range k).filter fun j ↦ (S_proc j ω, A_proc j ω) = sa).card := rfl

/-- Asynchronous `1 / N(s, a)` visit-count step size: `(visitCount S_proc A_proc k ω sa : ℝ)⁻¹`
when `(S_proc k ω, A_proc k ω) = sa`, and `0` otherwise. -/
noncomputable def visitStepSize {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (S_proc : ℕ → Ω → S) (A_proc : ℕ → Ω → A) (k : ℕ) (ω : Ω) (sa : S × A) : ℝ :=
  if (S_proc k ω, A_proc k ω) = sa then
    (visitCount S_proc A_proc k ω sa : ℝ)⁻¹
  else 0

/-- Definitional formula for `ProbabilityTheory.visitStepSize`. -/
lemma visitStepSize_def {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (S_proc : ℕ → Ω → S) (A_proc : ℕ → Ω → A) :
    visitStepSize S_proc A_proc = fun k ω sa ↦
      if (S_proc k ω, A_proc k ω) = sa then
        (visitCount S_proc A_proc k ω sa : ℝ)⁻¹
      else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.visitStepSize`. -/
@[simp, grind =]
lemma visitStepSize_apply {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (S_proc : ℕ → Ω → S) (A_proc : ℕ → Ω → A) (k : ℕ) (ω : Ω) (sa : S × A) :
    visitStepSize S_proc A_proc k ω sa =
      if (S_proc k ω, A_proc k ω) = sa then
        (visitCount S_proc A_proc k ω sa : ℝ)⁻¹
      else 0 := rfl

/-- Pointwise `[0, 1]` bounds for `ProbabilityTheory.visitStepSize`. -/
lemma visitStepSize_nonneg_and_le_one {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (S_proc : ℕ → Ω → S) (A_proc : ℕ → Ω → A) (k : ℕ) (ω : Ω) (sa : S × A) :
    0 ≤ visitStepSize S_proc A_proc k ω sa ∧ visitStepSize S_proc A_proc k ω sa ≤ 1 := by
  rw [visitStepSize_apply]; split_ifs
  · exact ⟨inv_nonneg.mpr (by positivity),
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_right 1 _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Positivity of `ProbabilityTheory.visitStepSize` characterizes visiting `(s, a)` at step `k`. -/
lemma visitStepSize_pos_iff {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (S_proc : ℕ → Ω → S) (A_proc : ℕ → Ω → A) (k : ℕ) (ω : Ω) (sa : S × A) :
    0 < visitStepSize S_proc A_proc k ω sa ↔ (S_proc k ω, A_proc k ω) = sa := by
  rw [visitStepSize_apply]; split_ifs with h
  · have hpos : (0 : ℝ) < visitCount S_proc A_proc k ω sa := by
      rw [visitCount_apply]
      exact_mod_cast Nat.add_pos_left Nat.one_pos
        ((Finset.range k).filter fun j ↦ (S_proc j ω, A_proc j ω) = sa).card
    exact iff_of_true (inv_pos.mpr hpos) h
  · exact iff_of_false (lt_irrefl 0) h

private lemma stronglyMeasurable_visitStepSize {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {S_proc : ℕ → Ω → S} {A_proc : ℕ → Ω → A}
    (hS_meas : ∀ k (s : S), MeasurableSet[ℱ k] {ω | S_proc k ω = s})
    (hA_meas : ∀ k (a : A), MeasurableSet[ℱ k] {ω | A_proc k ω = a})
    (k : ℕ) (sa : S × A) :
    StronglyMeasurable[ℱ k] (fun ω ↦ visitStepSize S_proc A_proc k ω sa) := by
  classical
  have hpair_meas : ∀ j ≤ k, MeasurableSet[ℱ k] {ω | (S_proc j ω, A_proc j ω) = sa} := by
    intro j hj
    have heq : {ω | (S_proc j ω, A_proc j ω) = sa} =
        {ω | S_proc j ω = sa.1} ∩ {ω | A_proc j ω = sa.2} := by ext ω; simp [Prod.ext_iff]
    rw [heq]; exact ℱ.mono hj _ ((hS_meas j sa.1).inter (hA_meas j sa.2))
  have hcount_eq : (fun ω ↦ (visitCount S_proc A_proc k ω sa : ℝ)) =
      fun ω ↦ 1 + ∑ j ∈ Finset.range k,
        ({ω' | (S_proc j ω', A_proc j ω') = sa}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω; simp only [visitCount_apply, Nat.cast_add, Nat.cast_one]
    congr 1; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (S_proc j ω, A_proc j ω) = sa <;> simp [hj]
  have hcount_meas : StronglyMeasurable[ℱ k] (fun ω ↦ (visitCount S_proc A_proc k ω sa : ℝ)) := by
    rw [hcount_eq]; refine stronglyMeasurable_const.add ?_
    rw [show (fun ω ↦ ∑ j ∈ Finset.range k,
        {ω' | (S_proc j ω', A_proc j ω') = sa}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ∑ j ∈ Finset.range k, fun ω ↦
          {ω' | (S_proc j ω', A_proc j ω') = sa}.indicator (fun _ ↦ (1 : ℝ)) ω by
      ext ω; simp only [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum (Finset.range k) fun j hj ↦
      stronglyMeasurable_const.indicator (hpair_meas j (Finset.mem_range.mp hj).le)
  have hstep_eq : (fun ω ↦ visitStepSize S_proc A_proc k ω sa) =
      {ω' | (S_proc k ω', A_proc k ω') = sa}.indicator
        (fun ω ↦ (visitCount S_proc A_proc k ω sa : ℝ)⁻¹) := by
    ext ω; by_cases hk : (S_proc k ω, A_proc k ω) = sa <;> simp [visitStepSize_apply, hk]
  rw [hstep_eq]
  exact hcount_meas.measurable.inv.stronglyMeasurable.indicator (hpair_meas k le_rfl)

/-- Whenever `(S_proc j ω, A_proc j ω) = sa` for infinitely many `j : ℕ`, the visit-count step
size `k ↦ visitStepSize S_proc A_proc k ω sa` is not summable in `ℝ`. -/
theorem not_summable_visitStepSize {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    {S_proc : ℕ → Ω → S} {A_proc : ℕ → Ω → A} {ω : Ω} {sa : S × A}
    (hinf : {j : ℕ | (S_proc j ω, A_proc j ω) = sa}.Infinite) :
    ¬ Summable (fun k ↦ visitStepSize S_proc A_proc k ω sa) := by
  let p : ℕ → Prop := fun j ↦ (S_proc j ω, A_proc j ω) = sa
  have hp_inf : (Set.ofPred p).Infinite := hinf
  let e : ℕ → ℕ := Nat.nth p
  have he_eval : ∀ n : ℕ, visitStepSize S_proc A_proc (e n) ω sa = 1 / ((n : ℝ) + 1) := by
    intro n
    have hmem : p (e n) := Nat.nth_mem_of_infinite hp_inf n
    have hcnt : ((Finset.range (e n)).filter p).card = n := by
      rw [← Nat.count_eq_card_filter_range]; exact Nat.count_nth_of_infinite hp_inf n
    rw [visitStepSize_apply]; split_ifs with h
    · rw [visitCount_apply]
      have hcnt' : ((Finset.range (e n)).filter fun j ↦ (S_proc j ω, A_proc j ω) = sa).card = n :=
        hcnt
      rw [hcnt']; push_cast; rw [add_comm (1 : ℝ) (n : ℝ), one_div]
    · exact absurd hmem h
  intro hsum; apply isRobbinsMonroStepSize_one_div_succ.not_summable
  exact (hsum.comp_injective (Nat.nth_strictMono hp_inf).injective).congr he_eval

/-- Whenever `(S_proc j ω, A_proc j ω) = sa` for infinitely many `j : ℕ`, the squared visit-count
step size `k ↦ visitStepSize S_proc A_proc k ω sa ^ 2` is summable in `ℝ`. -/
theorem summable_visitStepSize_sq {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    {S_proc : ℕ → Ω → S} {A_proc : ℕ → Ω → A} {ω : Ω} {sa : S × A}
    (hinf : {j : ℕ | (S_proc j ω, A_proc j ω) = sa}.Infinite) :
    Summable (fun k ↦ visitStepSize S_proc A_proc k ω sa ^ 2) := by
  let p : ℕ → Prop := fun j ↦ (S_proc j ω, A_proc j ω) = sa
  have hp_inf : (Set.ofPred p).Infinite := hinf
  let e : ℕ → ℕ := Nat.nth p
  have he_eval : ∀ n : ℕ,
      visitStepSize S_proc A_proc (e n) ω sa ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hmem : p (e n) := Nat.nth_mem_of_infinite hp_inf n
    have hcnt : ((Finset.range (e n)).filter p).card = n := by
      rw [← Nat.count_eq_card_filter_range]; exact Nat.count_nth_of_infinite hp_inf n
    rw [visitStepSize_apply]; split_ifs with h
    · rw [visitCount_apply]
      have hcnt' : ((Finset.range (e n)).filter fun j ↦ (S_proc j ω, A_proc j ω) = sa).card = n :=
        hcnt
      rw [hcnt']; push_cast; rw [add_comm (1 : ℝ) (n : ℝ), one_div]
    · exact absurd hmem h
  have hout : ∀ k ∉ Set.range e, visitStepSize S_proc A_proc k ω sa ^ 2 = 0 := by
    intro k hk; rw [Nat.range_nth_of_infinite hp_inf, Set.mem_ofPred_eq] at hk
    rw [visitStepSize_apply]; simp [hk]
  rw [← (Nat.nth_strictMono hp_inf).injective.summable_iff hout]
  exact isRobbinsMonroStepSize_one_div_succ.summable_sq.congr fun n ↦ (he_eval n).symm

/-- Almost-sure convergence of asynchronous tabular $Q$-learning with visit-count $1 / N(s, a)$
step sizes on the event where every state–action pair `(s, a)` is visited infinitely often. -/
theorem tendsto_qLearningIter_visitCount_ae {S A Ω : Type*}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {c : S → A → ℝ} {L : ℝ} (hc : ∀ s a, |c s a| ≤ L)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (Q₀ : S × A → ℝ)
    {S_proc : ℕ → Ω → S} {A_proc : ℕ → Ω → A}
    (hS_meas : ∀ k (s : S), MeasurableSet[ℱ k] {ω | S_proc k ω = s})
    (hA_meas : ∀ k (a : A), MeasurableSet[ℱ k] {ω | A_proc k ω = a})
    {C : ℕ → Ω → ℝ} (hC_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (C k))
    (hC : ∀ k ω, |C k ω| ≤ L)
    {S' : ℕ → Ω → S} (hS'_meas : ∀ k (s' : S), MeasurableSet[ℱ (k + 1)] {ω | S' k ω = s'})
    (hC_cond : ∀ k sa, ∀ᵐ ω ∂μ, (S_proc k ω, A_proc k ω) = sa → μ[C k | ℱ k] ω = c sa.1 sa.2)
    (hS'_cond : ∀ k sa s', ∀ᵐ ω ∂μ, (S_proc k ω, A_proc k ω) = sa →
      μ[{ω' | S' k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω = P sa.1 sa.2 s') :
    ∀ᵐ ω ∂μ,
      (∀ sa, {j : ℕ | (S_proc j ω, A_proc j ω) = sa}.Infinite) →
      ∀ sa, Tendsto (fun k ↦ qLearningIter Q₀ (visitStepSize S_proc A_proc) C S' β k ω sa)
        atTop (𝓝 (mdpOptimalQValue P c β sa)) := by
  have hae := tendsto_qLearningIter_ae hP hc hβ₀ hβ₁ Q₀
    (stronglyMeasurable_visitStepSize hS_meas hA_meas)
    (visitStepSize_nonneg_and_le_one S_proc A_proc) hC_meas hC hS'_meas
    (fun k sa ↦ (hC_cond k sa).mono fun ω hω hpos ↦
      hω ((visitStepSize_pos_iff S_proc A_proc k ω sa).mp hpos))
    (fun k sa s' ↦ (hS'_cond k sa s').mono fun ω hω hpos ↦
      hω ((visitStepSize_pos_iff S_proc A_proc k ω sa).mp hpos))
  filter_upwards [hae] with ω hω hinf
  exact hω fun sa ↦ ⟨not_summable_visitStepSize (hinf sa), summable_visitStepSize_sq (hinf sa)⟩

/-- **Eventual greedy policy optimality**: if `Q k sa → mdpOptimalQValue P c β sa` for every
state–action pair `sa : S × A`, then any sequence of greedy deterministic decision rules `d k`
attaining `min_{a ∈ A} Q k (s, a)` at each state `s : S` eventually achieves exact optimal policy
value `mdpPolicyValue P c β (deterministicPolicyMatrix (d k)) = mdpOptimalValue P c β`. -/
theorem eventually_mdpPolicyValue_greedy_eq_of_tendsto {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {Q : ℕ → S × A → ℝ}
    (hQ : ∀ sa, Tendsto (fun k ↦ Q k sa) atTop (𝓝 (mdpOptimalQValue P c β sa)))
    {d : ℕ → S → A}
    (hd : ∀ k s, Q k (s, d k s) = Finset.univ.inf' Finset.univ_nonempty fun a ↦ Q k (s, a)) :
    ∀ᶠ k in atTop,
      mdpPolicyValue P c β (deterministicPolicyMatrix (d k)) = mdpOptimalValue P c β := by
  classical
  let Qstar : S × A → ℝ := mdpOptimalQValue P c β
  let Vstar : S → ℝ := fun s ↦ Finset.univ.inf' Finset.univ_nonempty fun a ↦ Qstar (s, a)
  let Bad : Finset (S × A) := Finset.univ.filter fun sa ↦ Vstar sa.1 < Qstar sa
  suffices hgreedy : ∀ᶠ k in atTop, ∀ s : S, Qstar (s, d k s) = Vstar s by
    filter_upwards [hgreedy] with k hk
    exact mdpPolicyValue_deterministicPolicyMatrix_of_greedy hP c hβ₀ hβ₁ hk
  rcases Bad.eq_empty_or_nonempty with hBad_empty | hBad_ne
  · refine Eventually.of_forall fun k s ↦ ?_
    have hnot : ¬ (Vstar s < Qstar (s, d k s)) := fun hlt ↦ by
      have hmem : (s, d k s) ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [hBad_empty] at hmem; exact Finset.notMem_empty _ hmem
    exact le_antisymm (not_lt.mp hnot) (Finset.inf'_le (fun a ↦ Qstar (s, a)) (Finset.mem_univ _))
  · let Δ : ℝ := Bad.inf' hBad_ne fun sa ↦ Qstar sa - Vstar sa.1
    have hΔ_pos : 0 < Δ :=
      (Finset.lt_inf'_iff hBad_ne (f := fun sa ↦ Qstar sa - Vstar sa.1)).mpr fun sa hsa ↦
        sub_pos.mpr (Finset.mem_filter.mp hsa).2
    have hconv : ∀ sa : S × A, ∀ᶠ k in atTop, |Q k sa - Qstar sa| < Δ / 2 := fun sa ↦ by
      rw [eventually_atTop]
      simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp (hQ sa) (Δ / 2) (half_pos hΔ_pos)
    filter_upwards [eventually_all.mpr hconv] with k hk s
    have hle : Vstar s ≤ Qstar (s, d k s) :=
      Finset.inf'_le (fun a ↦ Qstar (s, a)) (Finset.mem_univ _)
    refine le_antisymm ?_ hle
    by_contra! hlt
    have hmem : (s, d k s) ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hΔ_le : Δ ≤ Qstar (s, d k s) - Vstar s :=
      Finset.inf'_le (fun sa ↦ Qstar sa - Vstar sa.1) hmem
    let aStar : A := mdpGreedyRule P c β s
    have haStar : Qstar (s, aStar) = Vstar s := mdpOptimalQValue_mdpGreedyRule P c β s
    have h1 : Q k (s, aStar) < Vstar s + Δ / 2 := by
      linarith [(abs_lt.mp (hk (s, aStar))).2, haStar]
    have h2 : Vstar s + Δ / 2 < Q k (s, d k s) := by
      linarith [(abs_lt.mp (hk (s, d k s))).1, hΔ_le]
    have hinf : Q k (s, d k s) ≤ Q k (s, aStar) := by
      rw [hd k s]; exact Finset.inf'_le (fun a ↦ Q k (s, a)) (Finset.mem_univ aStar)
    linarith

/-- **Uniform $m$-step reachability implies infinitely-often visitation of every state**:
if an adapted finite-state chain `X : ℕ → Ω → E` (`[Finite E]`) satisfies
`∃ m ≥ 1, ∃ δ > 0, ∀ k y, (fun _ ↦ δ) ≤ᵐ[μ] μ[{ω | X (k + m) ω = y}.indicator 1 | ℱ k]`,
then `μ`-almost surely every state `y : E` is visited infinitely often
(`∃ᶠ k in atTop, X k ω = y`). -/
theorem ae_frequently_eq_of_uniform_reachability {Ω E : Type*} [Finite E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → E} (hX : ∀ k (y : E), MeasurableSet[ℱ k] {ω | X k ω = y})
    (hreach : ∃ m ≥ 1, ∃ δ > 0, ∀ k (y : E),
      (fun _ ↦ δ) ≤ᵐ[μ] μ[{ω | X (k + m) ω = y}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k]) :
    ∀ᵐ ω ∂μ, ∀ y : E, ∃ᶠ k in atTop, X k ω = y := by
  obtain ⟨m, hm, δ, hδ, hcond⟩ := hreach
  rw [ae_all_iff]; intro y
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun j ↦ ℱ (j * m)
      mono' := fun i j hij ↦ ℱ.mono (Nat.mul_le_mul_right m hij)
      le' := fun j ↦ ℱ.le (j * m) }
  let s : ℕ → Set Ω := fun j ↦ {ω | X (j * m) ω = y}
  have hs_meas : ∀ j, MeasurableSet[𝒢 j] (s j) := fun j ↦ hX (j * m) y
  have hlevy := ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hs_meas
  have hlow : ∀ j : ℕ, ∀ᵐ ω ∂μ, δ ≤ condEventProb 𝒢 μ s j ω := fun j ↦ by
    filter_upwards [hcond (j * m) y] with ω hω
    rw [condEventProb_apply]
    have hind_eq : (s (j + 1)).indicator (1 : Ω → ℝ) =
        {ω | X (j * m + m) ω = y}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; simp only [s, Nat.succ_mul]; rfl
    change δ ≤ μ[(s (j + 1)).indicator (1 : Ω → ℝ) | ℱ (j * m)] ω
    rw [hind_eq]
    exact hω
  filter_upwards [hlevy, ae_all_iff.mpr hlow] with ω hlim hδ_le
  have hnsum : ¬ Summable (fun j ↦ condEventProb 𝒢 μ s j ω) := by
    intro hsum
    obtain ⟨j, hj⟩ := (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hδ)).exists
    linarith [hδ_le j]
  have hfreq_j : ∃ᶠ j in atTop, ω ∈ s j := mem_limsup_iff_frequently_mem.mp (hlim.mpr hnsum)
  rw [frequently_atTop] at hfreq_j ⊢
  intro N; obtain ⟨j, hjN, hjs⟩ := hfreq_j N
  exact ⟨j * m, hjN.trans (Nat.le_mul_of_pos_right j hm), hjs⟩

end VisitCountGreedyAndExploration

/-! ### Nontrivial `Bool` Witnesses -/

section Witnesses

private noncomputable def boolFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_boolFairCoinMeasure :
    IsProbabilityMeasure boolFairCoinMeasure where
  measure_univ := by
    simp only [boolFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_boolFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂boolFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [boolFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private noncomputable def boolQLearningKernel : Bool → Bool → Bool → ℝ
  | s, false, s' => if s' = s then 1 else 0
  | _, true, _ => 1 / 2

private noncomputable def boolQLearningCost : Bool → Bool → ℝ
  | false, false => 0
  | false, true => 1 / 2
  | true, false => 1
  | true, true => 1 / 4

private noncomputable def boolOptimalQ : Bool × Bool → ℝ
  | (false, false) => 0
  | (false, true) => 7 / 12
  | (true, false) => 7 / 6
  | (true, true) => 1 / 3

private noncomputable def boolOptimalV : Bool → ℝ
  | false => 0
  | true => 1 / 3

private lemma isMDPTransitionKernel_boolQLearningKernel :
    IsMDPTransitionKernel boolQLearningKernel := by
  rw [isMDPTransitionKernel_iff]; intro a
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · cases a <;> cases s <;> cases s' <;> norm_num [boolQLearningKernel]
  · cases a <;> cases s <;> norm_num [boolQLearningKernel, Fintype.sum_bool]

/-- Non-vacuity witness for the finite-state MDP Bellman optimal value, optimal $Q$-function, and
unique greedy policy on `Bool`: constructs a nontrivial 2-state, 2-action MDP `(P, c)` with
`β = 1 / 2` and evaluates `mdpOptimalQValue`, `mdpOptimalValue`, and `mdpGreedyRule` in exact
closed form. -/
theorem exists_nontrivial_qLearning_bool_mdp :
    ∃ (P : Bool → Bool → Bool → ℝ) (c : Bool → Bool → ℝ),
      IsMDPTransitionKernel P ∧ P false true true ≠ P false false true ∧
      (∀ s a, |c s a| ≤ 2) ∧
      mdpOptimalValue P c (1 / 2) false = 0 ∧
      mdpOptimalValue P c (1 / 2) true = 1 / 3 ∧
      mdpOptimalQValue P c (1 / 2) (false, false) = 0 ∧
      mdpOptimalQValue P c (1 / 2) (false, true) = 7 / 12 ∧
      mdpOptimalQValue P c (1 / 2) (true, false) = 7 / 6 ∧
      mdpOptimalQValue P c (1 / 2) (true, true) = 1 / 3 ∧
      mdpGreedyRule P c (1 / 2) = id := by
  have hP := isMDPTransitionKernel_boolQLearningKernel
  have hQ_fp : mdpBellmanQOp boolQLearningKernel boolQLearningCost (1 / 2) boolOptimalQ =
      boolOptimalQ := by
    ext ⟨s, a⟩
    cases s <;> cases a <;>
      simp [mdpBellmanQOp_apply, boolQLearningKernel, boolQLearningCost, boolOptimalQ] <;>
      norm_num
  have hQ_eq : mdpOptimalQValue boolQLearningKernel boolQLearningCost (1 / 2) = boolOptimalQ :=
    (eq_mdpOptimalQValue_of_fixedPt hP boolQLearningCost (by norm_num) (by norm_num) hQ_fp).symm
  have hV_eq : mdpOptimalValue boolQLearningKernel boolQLearningCost (1 / 2) = boolOptimalV := by
    ext s
    rw [mdpOptimalValue_eq_inf_mdpOptimalQValue hP boolQLearningCost (by norm_num) (by norm_num) s,
      hQ_eq]
    refine le_antisymm ?_ ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun a _ ↦ ?_)
    · cases s
      · exact (Finset.inf'_le (fun a ↦ boolOptimalQ (false, a))
          (Finset.mem_univ false)).trans_eq rfl
      · exact (Finset.inf'_le (fun a ↦ boolOptimalQ (true, a))
          (Finset.mem_univ true)).trans_eq rfl
    · cases s <;> cases a <;> norm_num [boolOptimalQ, boolOptimalV]
  have hgreedy : mdpGreedyRule boolQLearningKernel boolQLearningCost (1 / 2) = id := by
    ext s
    have hmin := mdpOptimalQValue_mdpGreedyRule boolQLearningKernel boolQLearningCost (1 / 2) s
    rw [hQ_eq] at hmin
    cases s <;> cases hga : mdpGreedyRule boolQLearningKernel boolQLearningCost (1 / 2) _
    · rfl
    · rw [hga] at hmin; norm_num [boolOptimalQ] at hmin
    · rw [hga] at hmin; norm_num [boolOptimalQ] at hmin
    · rfl
  refine ⟨boolQLearningKernel, boolQLearningCost, hP, by norm_num [boolQLearningKernel],
    fun s a ↦ by cases s <;> cases a <;> norm_num [boolQLearningCost], ?_, ?_, ?_, ?_, ?_, ?_,
    hgreedy⟩
  · rw [hV_eq]; rfl
  · rw [hV_eq]; rfl
  · rw [hQ_eq]; rfl
  · rw [hQ_eq]; rfl
  · rw [hQ_eq]; rfl
  · rw [hQ_eq]; rfl

private noncomputable def boolPathMeasure : Measure (ℕ → Bool) :=
  let : IsProbabilityMeasure boolFairCoinMeasure := isProbabilityMeasure_boolFairCoinMeasure
  Measure.infinitePi fun _ : ℕ ↦ boolFairCoinMeasure

private lemma isProbabilityMeasure_boolPathMeasure :
    IsProbabilityMeasure boolPathMeasure := by
  let : IsProbabilityMeasure boolFairCoinMeasure := isProbabilityMeasure_boolFairCoinMeasure
  dsimp only [boolPathMeasure]; infer_instance

@[instance_reducible]
private def boolCoordMeas (j : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω j) inferInstance

private lemma boolCoordMeas_le (j : ℕ) :
    boolCoordMeas j ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  (measurable_pi_apply j).comap_le

private lemma iIndep_boolCoordMeas : iIndep boolCoordMeas boolPathMeasure := by
  let : IsProbabilityMeasure boolFairCoinMeasure := isProbabilityMeasure_boolFairCoinMeasure
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)

private def boolPathFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq k := ⨆ j ∈ Set.Iic (4 * k + 1), boolCoordMeas j
  mono' _ _ hab := biSup_mono fun _ hj ↦ (Set.mem_Iic.mp hj).trans (by omega)
  le' _ := iSup₂_le fun j _ ↦ boolCoordMeas_le j

private lemma measurable_boolCoord_filtration {k j : ℕ} (hj : j ≤ 4 * k + 1) :
    Measurable[boolPathFiltration k] (fun ω : ℕ → Bool ↦ ω j) :=
  (comap_measurable (fun ω : ℕ → Bool ↦ ω j)).mono
    (le_biSup boolCoordMeas (show j ∈ Set.Iic (4 * k + 1) from hj)) le_rfl

private def boolSProc (k : ℕ) (ω : ℕ → Bool) : Bool := ω (4 * k)

private def boolAProc (k : ℕ) (ω : ℕ → Bool) : Bool := ω (4 * k + 1)

private noncomputable def boolCostProc (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  boolQLearningCost (boolSProc k ω) (boolAProc k ω) + if ω (4 * k + 2) then 1 / 4 else -(1 / 4)

private def boolNextStateProc (k : ℕ) (ω : ℕ → Bool) : Bool :=
  if boolAProc k ω then ω (4 * k + 3) else boolSProc k ω

private lemma indep_boolCoord_filtration {k j : ℕ} (hj : 4 * k + 1 < j) :
    Indep (boolCoordMeas j) (boolPathFiltration k) boolPathMeasure := by
  have hdisj : Disjoint ({j} : Set ℕ) (Set.Iic (4 * k + 1)) := by
    rw [Set.disjoint_singleton_left, Set.mem_Iic]; omega
  have hind := indep_iSup_of_disjoint boolCoordMeas_le iIndep_boolCoordMeas hdisj
  rwa [_root_.iSup_singleton] at hind

private lemma condExp_boolCostProc (k : ℕ) (sa : Bool × Bool) :
    ∀ᵐ ω ∂boolPathMeasure, (boolSProc k ω, boolAProc k ω) = sa →
      boolPathMeasure[boolCostProc k | boolPathFiltration k] ω = boolQLearningCost sa.1 sa.2 := by
  let : IsProbabilityMeasure boolFairCoinMeasure := isProbabilityMeasure_boolFairCoinMeasure
  let : IsProbabilityMeasure boolPathMeasure := isProbabilityMeasure_boolPathMeasure
  let base : (ℕ → Bool) → ℝ := fun ω ↦ boolQLearningCost (boolSProc k ω) (boolAProc k ω)
  let noise : (ℕ → Bool) → ℝ := fun ω ↦ if ω (4 * k + 2) then 1 / 4 else -(1 / 4)
  have hbase_meas : StronglyMeasurable[boolPathFiltration k] base :=
    ((@Measurable.of_discrete (Bool × Bool) ℝ _ _ _ (fun p ↦ boolQLearningCost p.1 p.2)).comp
      ((measurable_boolCoord_filtration (by omega : 4 * k ≤ 4 * k + 1)).prodMk
        (measurable_boolCoord_filtration le_rfl))).stronglyMeasurable
  have hbase_int : Integrable base boolPathMeasure :=
    Integrable.of_bound (hbase_meas.mono (boolPathFiltration.le k)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [base]
        cases boolSProc k ω <;> cases boolAProc k ω <;> norm_num [boolQLearningCost])
  have hnoise_meas : StronglyMeasurable[boolCoordMeas (4 * k + 2)] noise :=
    ((@Measurable.of_discrete Bool ℝ _ _ _ (fun b ↦ if b then (1 / 4 : ℝ) else -(1 / 4))).comp
      (comap_measurable (fun ω : ℕ → Bool ↦ ω (4 * k + 2)))).stronglyMeasurable
  have hnoise_int : Integrable noise boolPathMeasure :=
    Integrable.of_bound (hnoise_meas.mono (boolCoordMeas_le _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [noise]; cases ω (4 * k + 2) <;> norm_num)
  have hnoise_ce : boolPathMeasure[noise | boolPathFiltration k] =ᵐ[boolPathMeasure] fun _ ↦ 0 := by
    refine (condExp_indep_eq (boolCoordMeas_le (4 * k + 2)) (boolPathFiltration.le k) hnoise_meas
      (indep_boolCoord_filtration (by omega))).trans (ae_of_all _ fun _ ↦ ?_)
    have hmap : boolPathMeasure.map (fun ω : ℕ → Bool ↦ ω (4 * k + 2)) = boolFairCoinMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ boolFairCoinMeasure) (4 * k + 2)
    rw [show ∫ ω, noise ω ∂boolPathMeasure =
        ∫ b : Bool, (if b then (1 / 4 : ℝ) else -(1 / 4)) ∂boolFairCoinMeasure by
      rw [← hmap, integral_map (measurable_pi_apply (4 * k + 2)).aemeasurable
        (@Measurable.of_discrete Bool ℝ _ _ _ _).aestronglyMeasurable],
      integral_boolFairCoinMeasure]; norm_num
  rw [show boolCostProc k = base + noise from rfl]
  filter_upwards [condExp_add hbase_int hnoise_int (boolPathFiltration k),
    (condExp_of_stronglyMeasurable (boolPathFiltration.le k) hbase_meas hbase_int).eventuallyEq,
    hnoise_ce] with ω hadd h1 h2 hpair
  simp only [Pi.add_apply] at hadd h1 ⊢
  rw [hadd, h1, h2, add_zero]; dsimp only [base]; rw [← hpair]

private lemma condExp_boolNextStateProc (k : ℕ) (sa : Bool × Bool) (s' : Bool) :
    ∀ᵐ ω ∂boolPathMeasure, (boolSProc k ω, boolAProc k ω) = sa →
      boolPathMeasure[{ω' | boolNextStateProc k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) |
        boolPathFiltration k] ω = boolQLearningKernel sa.1 sa.2 s' := by
  let : IsProbabilityMeasure boolFairCoinMeasure := isProbabilityMeasure_boolFairCoinMeasure
  let : IsProbabilityMeasure boolPathMeasure := isProbabilityMeasure_boolPathMeasure
  let indA : (ℕ → Bool) → ℝ := fun ω ↦ if boolAProc k ω then 1 else 0
  let ind3 : (ℕ → Bool) → ℝ := fun ω ↦ if ω (4 * k + 3) = s' then 1 else 0
  let indStay : (ℕ → Bool) → ℝ := fun ω ↦
    (if boolAProc k ω then (0 : ℝ) else 1) * (if boolSProc k ω = s' then 1 else 0)
  have hindA_meas : StronglyMeasurable[boolPathFiltration k] indA :=
    ((@Measurable.of_discrete Bool ℝ _ _ _ (fun b ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_boolCoord_filtration le_rfl)).stronglyMeasurable
  have hind3_meas : StronglyMeasurable[boolCoordMeas (4 * k + 3)] ind3 :=
    ((@Measurable.of_discrete Bool ℝ _ _ _ (fun b ↦ if b = s' then (1 : ℝ) else 0)).comp
      (comap_measurable (fun ω : ℕ → Bool ↦ ω (4 * k + 3)))).stronglyMeasurable
  have hindStay_meas : StronglyMeasurable[boolPathFiltration k] indStay :=
    ((@Measurable.of_discrete (Bool × Bool) ℝ _ _ _
      (fun p ↦ (if p.2 then (0 : ℝ) else 1) * (if p.1 = s' then 1 else 0))).comp
      ((measurable_boolCoord_filtration (by omega : 4 * k ≤ 4 * k + 1)).prodMk
        (measurable_boolCoord_filtration le_rfl))).stronglyMeasurable
  have hind3_int : Integrable ind3 boolPathMeasure :=
    Integrable.of_bound (hind3_meas.mono (boolCoordMeas_le _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; dsimp only [ind3]; split_ifs <;> norm_num)
  have hindA3_int : Integrable (indA * ind3) boolPathMeasure :=
    Integrable.of_bound ((hindA_meas.mono (boolPathFiltration.le k)).mul
      (hind3_meas.mono (boolCoordMeas_le _))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, indA, ind3]; split_ifs <;> norm_num)
  have hindStay_int : Integrable indStay boolPathMeasure :=
    Integrable.of_bound (hindStay_meas.mono (boolPathFiltration.le k)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [indStay]; split_ifs <;> norm_num)
  have hind3_ce : boolPathMeasure[ind3 | boolPathFiltration k] =ᵐ[boolPathMeasure]
      fun _ ↦ (1 / 2 : ℝ) := by
    refine (condExp_indep_eq (boolCoordMeas_le (4 * k + 3)) (boolPathFiltration.le k) hind3_meas
      (indep_boolCoord_filtration (by omega))).trans (ae_of_all _ fun _ ↦ ?_)
    have hmap : boolPathMeasure.map (fun ω : ℕ → Bool ↦ ω (4 * k + 3)) = boolFairCoinMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ boolFairCoinMeasure) (4 * k + 3)
    rw [show ∫ ω, ind3 ω ∂boolPathMeasure =
        ∫ b : Bool, (if b = s' then (1 : ℝ) else 0) ∂boolFairCoinMeasure by
      rw [← hmap, integral_map (measurable_pi_apply (4 * k + 3)).aemeasurable
        (@Measurable.of_discrete Bool ℝ _ _ _ _).aestronglyMeasurable],
      integral_boolFairCoinMeasure]; cases s' <;> norm_num
  have hdecomp : {ω' | boolNextStateProc k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) =
      indA * ind3 + indStay := by
    ext ω; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.add_apply, Pi.mul_apply,
      boolNextStateProc, indA, ind3, indStay]
    by_cases hA : boolAProc k ω = true <;> simp [hA]
  rw [hdecomp]
  filter_upwards [condExp_add hindA3_int hindStay_int (boolPathFiltration k),
    condExp_mul_of_stronglyMeasurable_left hindA_meas hindA3_int hind3_int, hind3_ce,
    (condExp_of_stronglyMeasurable (boolPathFiltration.le k) hindStay_meas
      hindStay_int).eventuallyEq] with ω hadd hmul h3 hstay hpair
  simp only [Pi.add_apply, Pi.mul_apply] at hadd hmul hstay ⊢
  rw [hadd, hmul, h3, hstay]
  have hS_eq : boolSProc k ω = sa.1 := congrArg Prod.fst hpair
  have hA_eq : boolAProc k ω = sa.2 := congrArg Prod.snd hpair
  dsimp only [indA, indStay]; rw [hS_eq, hA_eq]
  cases sa.2 <;> simp [boolQLearningKernel, eq_comm]

@[instance_reducible]
private def boolFutureMeas (k : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ j ∈ ({4 * (k + 1), 4 * (k + 1) + 1} : Set ℕ), boolCoordMeas j

private lemma boolFutureMeas_le (k : ℕ) :
    boolFutureMeas k ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  iSup₂_le fun j _ ↦ boolCoordMeas_le j

private lemma boolPathMeasure_pair_eq (j₁ j₂ : ℕ) (hne : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    boolPathMeasure (Set.pi ({j₁, j₂} : Finset ℕ) (fun j ↦ if j = j₁ then {b₁} else {b₂})) =
      (1 / 4 : ℝ≥0∞) := by
  let : IsProbabilityMeasure boolFairCoinMeasure := isProbabilityMeasure_boolFairCoinMeasure
  dsimp only [boolPathMeasure]
  rw [Measure.infinitePi_pi (fun _ : ℕ ↦ boolFairCoinMeasure) (fun _ _ ↦ by measurability),
    Finset.prod_pair hne]
  have hhalf : ∀ b : Bool, boolFairCoinMeasure {b} = 2⁻¹ := fun b ↦ by
    cases b <;> simp [boolFairCoinMeasure]
  simp only [↓reduceIte, hne.symm, hhalf b₁, hhalf b₂]
  rw [one_div, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  norm_num

private lemma uniformReachability_boolPair :
    ∃ m ≥ 1, ∃ δ > 0, ∀ k (sa : Bool × Bool),
      (fun _ ↦ δ) ≤ᵐ[boolPathMeasure]
        boolPathMeasure[{ω | (boolSProc (k + m) ω, boolAProc (k + m) ω) = sa}.indicator
          (fun _ ↦ (1 : ℝ)) | boolPathFiltration k] := by
  classical
  let : IsProbabilityMeasure boolFairCoinMeasure := isProbabilityMeasure_boolFairCoinMeasure
  let : IsProbabilityMeasure boolPathMeasure := isProbabilityMeasure_boolPathMeasure
  refine ⟨1, le_rfl, 1 / 4, by norm_num, fun k sa ↦ ?_⟩
  let j₁ : ℕ := 4 * (k + 1)
  let j₂ : ℕ := 4 * (k + 1) + 1
  have hmFuture_indep : Indep (boolFutureMeas k) (boolPathFiltration k) boolPathMeasure :=
    indep_iSup_of_disjoint boolCoordMeas_le iIndep_boolCoordMeas
      (Set.disjoint_left.mpr fun j hj ↦ by rcases hj with rfl | rfl <;> simp; omega)
  let E_pair : Set (ℕ → Bool) := {ω | (boolSProc (k + 1) ω, boolAProc (k + 1) ω) = sa}
  have hE_mFuture : MeasurableSet[boolFutureMeas k] E_pair := by
    rw [show E_pair = {ω : ℕ → Bool | ω j₁ = sa.1} ∩ {ω : ℕ → Bool | ω j₂ = sa.2} by
      ext ω; simp [E_pair, boolSProc, boolAProc, j₁, j₂, Prod.ext_iff]]
    exact ((le_biSup boolCoordMeas (by simp [j₁] : j₁ ∈ ({j₁, j₂} : Set ℕ))) _
      ((comap_measurable (fun ω : ℕ → Bool ↦ ω j₁)) (MeasurableSet.singleton sa.1))).inter
      ((le_biSup boolCoordMeas (by simp [j₂] : j₂ ∈ ({j₁, j₂} : Set ℕ))) _
        ((comap_measurable (fun ω : ℕ → Bool ↦ ω j₂)) (MeasurableSet.singleton sa.2)))
  have hind_meas : StronglyMeasurable[boolFutureMeas k] (E_pair.indicator (fun _ ↦ (1 : ℝ))) :=
    (@stronglyMeasurable_const (ℕ → Bool) ℝ (boolFutureMeas k) _ 1).indicator hE_mFuture
  have hce := condExp_indep_eq (boolFutureMeas_le k) (boolPathFiltration.le k) hind_meas
    hmFuture_indep
  have hint_val : ∫ ω, E_pair.indicator (fun _ ↦ (1 : ℝ)) ω ∂boolPathMeasure = (1 / 4 : ℝ) := by
    rw [show (fun ω ↦ E_pair.indicator (fun _ ↦ (1 : ℝ)) ω) = E_pair.indicator 1 from rfl,
      integral_indicator_one (boolFutureMeas_le k _ hE_mFuture), measureReal_def]
    have hne : j₁ ≠ j₂ := by omega
    have hpi_eq : E_pair =
        Set.pi ({j₁, j₂} : Finset ℕ) (fun j ↦ if j = j₁ then {sa.1} else {sa.2}) := by
      ext ω
      simp only [E_pair, boolSProc, boolAProc, Set.mem_ofPred_eq, Prod.ext_iff, Set.mem_pi,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun h ↦ ⟨by simpa using h j₁ (Or.inl rfl),
        by simpa [hne.symm] using h j₂ (Or.inr rfl)⟩⟩
      rcases hj with rfl | rfl
      · simp only [↓reduceIte, Set.mem_singleton_iff]; exact h1
      · simp only [hne.symm, ↓reduceIte, Set.mem_singleton_iff]; exact h2
    rw [hpi_eq, boolPathMeasure_pair_eq j₁ j₂ hne sa.1 sa.2]
    norm_num
  filter_upwards [hce] with ω hω
  change (1 / 4 : ℝ) ≤ boolPathMeasure[E_pair.indicator (fun _ ↦ (1 : ℝ)) | boolPathFiltration k] ω
  rw [hω, hint_val]

private lemma infinite_of_frequently {P : ℕ → Prop}
    (hfreq : ∃ᶠ k in atTop, P k) : {j : ℕ | P j}.Infinite := by
  rw [frequently_atTop] at hfreq
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  obtain ⟨k, hk, hPk⟩ := hfreq (n + 1)
  exact ⟨k, hPk, Nat.lt_of_succ_le hk⟩

/-- End-to-end stochastic $Q$-learning convergence witness on the infinite-horizon `Bool` coin-flip
probability space `(ℕ → Bool, Measure.infinitePi (fun _ ↦ boolFairCoinMeasure))`: establishes
uniform 1-step reachability (`m = 1, δ = 1 / 4`), almost-sure infinite visitation of all
`Bool × Bool` pairs, almost-sure convergence of visit-count $Q$-learning iterates with non-zero
martingale noise to `mdpOptimalQValue`, and eventual exact policy optimality of greedy selectors. -/
theorem exists_nontrivial_qLearning_visitCount_ae_bool :
    ∃ (μ : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Bool → Bool → Bool → ℝ) (c : Bool → Bool → ℝ)
      (S_proc : ℕ → (ℕ → Bool) → Bool) (A_proc : ℕ → (ℕ → Bool) → Bool)
      (C : ℕ → (ℕ → Bool) → ℝ) (S' : ℕ → (ℕ → Bool) → Bool),
      IsProbabilityMeasure μ ∧ IsMDPTransitionKernel P ∧
      (∀ s a, |c s a| ≤ 2) ∧
      (∀ k s, MeasurableSet[ℱ k] {ω | S_proc k ω = s}) ∧
      (∀ k a, MeasurableSet[ℱ k] {ω | A_proc k ω = a}) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (C k)) ∧
      (∀ k ω, |C k ω| ≤ 2) ∧
      (∀ k s', MeasurableSet[ℱ (k + 1)] {ω | S' k ω = s'}) ∧
      (∀ k sa, ∀ᵐ ω ∂μ, (S_proc k ω, A_proc k ω) = sa → μ[C k | ℱ k] ω = c sa.1 sa.2) ∧
      (∀ k sa s', ∀ᵐ ω ∂μ, (S_proc k ω, A_proc k ω) = sa →
        μ[{ω' | S' k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω = P sa.1 sa.2 s') ∧
      (∀ᵐ ω ∂μ, ∀ sa : Bool × Bool, ∃ᶠ k in atTop, (S_proc k ω, A_proc k ω) = sa) ∧
      (∀ᵐ ω ∂μ, ∀ sa : Bool × Bool,
        Tendsto (fun k ↦
          qLearningIter (fun _ ↦ 0) (visitStepSize S_proc A_proc) C S' (1 / 2) k ω sa)
          atTop (𝓝 (mdpOptimalQValue P c (1 / 2) sa))) ∧
      (∀ᵐ ω ∂μ, ∀ (d : ℕ → Bool → Bool),
        (∀ k s,
          qLearningIter (fun _ ↦ 0) (visitStepSize S_proc A_proc) C S' (1 / 2) k ω (s, d k s) =
            Finset.univ.inf' Finset.univ_nonempty fun a ↦
              qLearningIter (fun _ ↦ 0) (visitStepSize S_proc A_proc) C S' (1 / 2) k ω (s, a)) →
        ∀ᶠ k in atTop,
          mdpPolicyValue P c (1 / 2) (deterministicPolicyMatrix (d k)) =
            mdpOptimalValue P c (1 / 2)) := by
  let : IsProbabilityMeasure boolPathMeasure := isProbabilityMeasure_boolPathMeasure
  have hS_meas : ∀ k s, MeasurableSet[boolPathFiltration k] {ω | boolSProc k ω = s} :=
    fun k s ↦ measurable_boolCoord_filtration (by omega) (MeasurableSet.singleton s)
  have hA_meas : ∀ k a, MeasurableSet[boolPathFiltration k] {ω | boolAProc k ω = a} :=
    fun k a ↦ measurable_boolCoord_filtration le_rfl (MeasurableSet.singleton a)
  have hC_meas : ∀ k, StronglyMeasurable[boolPathFiltration (k + 1)] (boolCostProc k) := fun k ↦
    ((@Measurable.of_discrete (Bool × Bool) ℝ _ _ _ (fun p ↦ boolQLearningCost p.1 p.2)).comp
      ((measurable_boolCoord_filtration (by omega)).prodMk
        (measurable_boolCoord_filtration (by omega)))).stronglyMeasurable.add
      ((@Measurable.of_discrete Bool ℝ _ _ _ (fun b ↦ if b then (1 / 4 : ℝ) else -(1 / 4))).comp
        (measurable_boolCoord_filtration (by omega))).stronglyMeasurable
  have hC_bdd : ∀ k ω, |boolCostProc k ω| ≤ 2 := fun k ω ↦ by
    dsimp only [boolCostProc, boolSProc, boolAProc]
    cases ω (4 * k) <;> cases ω (4 * k + 1) <;> cases ω (4 * k + 2) <;> norm_num [boolQLearningCost]
  have hS'_meas : ∀ k s', MeasurableSet[boolPathFiltration (k + 1)]
      {ω | boolNextStateProc k ω = s'} := fun k s' ↦
    (Measurable.ite ((measurable_boolCoord_filtration (by omega)) (MeasurableSet.singleton true))
      (measurable_boolCoord_filtration (by omega))
      (measurable_boolCoord_filtration (by omega))) (MeasurableSet.singleton s')
  have hpair_meas : ∀ k (sa : Bool × Bool),
      MeasurableSet[boolPathFiltration k] {ω | (boolSProc k ω, boolAProc k ω) = sa} := fun k sa ↦ by
    rw [show {ω | (boolSProc k ω, boolAProc k ω) = sa} =
        {ω | boolSProc k ω = sa.1} ∩ {ω | boolAProc k ω = sa.2} by ext ω; simp [Prod.ext_iff]]
    exact (hS_meas k sa.1).inter (hA_meas k sa.2)
  have hfreq := ae_frequently_eq_of_uniform_reachability hpair_meas uniformReachability_boolPair
  have hQ_conv : ∀ᵐ ω ∂boolPathMeasure, ∀ sa : Bool × Bool,
      Tendsto (fun k ↦ qLearningIter (fun _ ↦ 0) (visitStepSize boolSProc boolAProc)
        boolCostProc boolNextStateProc (1 / 2) k ω sa)
        atTop (𝓝 (mdpOptimalQValue boolQLearningKernel boolQLearningCost (1 / 2) sa)) := by
    filter_upwards [hfreq, tendsto_qLearningIter_visitCount_ae
      isMDPTransitionKernel_boolQLearningKernel
      (fun s a ↦ by cases s <;> cases a <;> norm_num [boolQLearningCost])
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (fun _ ↦ 0)
      hS_meas hA_meas hC_meas hC_bdd hS'_meas condExp_boolCostProc condExp_boolNextStateProc]
      with ω hfreq_ω hQ_ω
    exact hQ_ω fun sa ↦ infinite_of_frequently (hfreq_ω sa)
  refine ⟨boolPathMeasure, boolPathFiltration, boolQLearningKernel, boolQLearningCost,
    boolSProc, boolAProc, boolCostProc, boolNextStateProc,
    isProbabilityMeasure_boolPathMeasure, isMDPTransitionKernel_boolQLearningKernel,
    fun s a ↦ by cases s <;> cases a <;> norm_num [boolQLearningCost],
    hS_meas, hA_meas, hC_meas, hC_bdd, hS'_meas, condExp_boolCostProc, condExp_boolNextStateProc,
    hfreq, hQ_conv, hQ_conv.mono fun ω hQ_ω d hd ↦
      eventually_mdpPolicyValue_greedy_eq_of_tendsto isMDPTransitionKernel_boolQLearningKernel
        boolQLearningCost (by norm_num) (by norm_num) hQ_ω hd⟩

end Witnesses

end ProbabilityTheory
end
