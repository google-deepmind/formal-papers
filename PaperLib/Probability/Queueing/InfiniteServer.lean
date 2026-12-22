module

public import PaperLib.Probability.Queueing.MehlerKernel

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.Kernel.Invariance

/-!
# $M/M/\infty$ Infinite-Server Queues, Mehler Semigroups, and Kolmogorov Equations

This module formalizes the birth-and-death generator, survival probability, filtered-arrival mean,
Mehler transition probabilities, countable-state Markov transition kernel, and Markov semigroup of
the continuous-time $M/M/\infty$ infinite-server queue on $\mathbb{N}$, building on
`PaperLib.Probability.Queueing.MehlerKernel` and `TauCeti`'s countable kernel API. We prove
generator drift and stationary Poisson generator invariance, reversible detailed balance and Poisson
stationarity, pointwise and bounded-observable ergodic convergence as $t \to \infty$, the
filtered-arrival integral and affine cocycle identity, Chapman–Kolmogorov semigroup and kernel
composition laws, and one-sided and two-sided Kolmogorov backward differential equations.

## Main declarations

- `ProbabilityTheory.mmInfGenerator`: infinitesimal birth-and-death generator
  $(\mathcal{M}_{\lambda, \mu} f)(n) = \lambda(f(n + 1) - f(n)) + n\mu(f(n - 1) - f(n))$.
- `ProbabilityTheory.mmInfTrafficIntensity`: traffic intensity $\rho(\lambda, \mu) = \lambda / \mu$.
- `ProbabilityTheory.mmInfSurvivalProb`: single-customer survival probability $p_t = e^{-\mu t}$.
- `ProbabilityTheory.mmInfArrivalMean`: surviving new-arrival mean $b_t(\lambda, \mu)$ on $[0, t]$.
- `ProbabilityTheory.mmInfTransitionProb`: Mehler transition probability
  $P_t(k, n) = H_k(p_t, b_t(\lambda, \mu), n)$.
- `ProbabilityTheory.mmInfSemigroup`: Markov semigroup
  $(A_t f)(k) = \sum_{n=0}^\infty f(n)\,P_t(k, n)$ on observables $f : \mathbb{N} \to \mathbb{R}$.
- `ProbabilityTheory.mmInfKernel`: countable-state Markov transition kernel on $\mathbb{N}$, with
  composition `ProbabilityTheory.mmInfKernel_add`, reversibility
  `ProbabilityTheory.isReversible_mmInfKernel`, and stationarity
  `ProbabilityTheory.invariant_mmInfKernel` with respect to `ProbabilityTheory.poissonMeasure`.

## References

* Liuquan Yao, Pei Yang, Zhichao Liu, Wenyan Li, Jianghua Liu, et al., *Erlang Model for
  Multi-type Data Flow*, arXiv:2411.00792 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Filter MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section GeneratorAndParameters

/-- The infinitesimal birth-and-death generator $\mathcal{M}_{\lambda, \mu}$ of the $M/M/\infty$
queue with arrival rate $\lambda$ and per-customer service rate $\mu$, acting on
$f : \mathbb{N} \to \mathbb{R}$ by
$(\mathcal{M}_{\lambda, \mu} f)(n) = \lambda(f(n + 1) - f(n)) + n\mu(f(n - 1) - f(n))$. -/
def mmInfGenerator (lam mu : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  lam * (f (n + 1) - f n) + (n : ℝ) * mu * (f (n - 1) - f n)

/-- Definitional evaluation of `ProbabilityTheory.mmInfGenerator` at state $n$. -/
@[simp, grind =]
lemma mmInfGenerator_apply (lam mu : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    mmInfGenerator lam mu f n = lam * (f (n + 1) - f n) + (n : ℝ) * mu * (f (n - 1) - f n) := rfl

/-- The $M/M/\infty$ generator vanishes on the zero observable. -/
lemma mmInfGenerator_zero (lam mu : ℝ) (n : ℕ) : mmInfGenerator lam mu 0 n = 0 := by simp

/-- Pointwise additivity of `ProbabilityTheory.mmInfGenerator` in the observable. -/
lemma mmInfGenerator_add (lam mu : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    mmInfGenerator lam mu (f + g) n = mmInfGenerator lam mu f n + mmInfGenerator lam mu g n := by
  simp only [mmInfGenerator_apply, Pi.add_apply]; ring

/-- Pointwise homogeneity of `ProbabilityTheory.mmInfGenerator` under scalar multiplication. -/
lemma mmInfGenerator_smul (lam mu c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    mmInfGenerator lam mu (c • f) n = c * mmInfGenerator lam mu f n := by
  simp only [mmInfGenerator_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The $M/M/\infty$ generator vanishes on every constant observable $m \mapsto c$. -/
theorem mmInfGenerator_const (lam mu c : ℝ) (n : ℕ) :
    mmInfGenerator lam mu (fun _ ↦ c) n = 0 := by simp

/-- Mean-drift identity $(\mathcal{M}_{\lambda, \mu} g)(n) = \lambda - n\mu$ on the customer-count
observable $g(m) = m$. -/
theorem mmInfGenerator_cast_id (lam mu : ℝ) (n : ℕ) :
    mmInfGenerator lam mu (fun m : ℕ ↦ (m : ℝ)) n = lam - (n : ℝ) * mu := by
  rcases n with _ | m
  · simp
  · simp only [mmInfGenerator_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- The traffic intensity $\rho(\lambda, \mu) = \lambda / \mu$ of the $M/M/\infty$ queue. -/
noncomputable def mmInfTrafficIntensity (lam mu : ℝ) : ℝ := lam / mu

/-- Definitional evaluation of `ProbabilityTheory.mmInfTrafficIntensity`. -/
@[simp, grind =]
lemma mmInfTrafficIntensity_apply (lam mu : ℝ) : mmInfTrafficIntensity lam mu = lam / mu := rfl

/-- The single-customer survival probability $p_t = e^{-\mu t}$ over duration $t$ under per-customer
service rate $\mu$. -/
noncomputable def mmInfSurvivalProb (mu t : ℝ) : ℝ := exp (-mu * t)

/-- Definitional evaluation of `ProbabilityTheory.mmInfSurvivalProb`. -/
@[simp, grind =]
lemma mmInfSurvivalProb_apply (mu t : ℝ) : mmInfSurvivalProb mu t = exp (-mu * t) := rfl

/-- At time $t = 0$, the single-customer survival probability equals $1$. -/
@[grind =]
theorem mmInfSurvivalProb_zero (mu : ℝ) : mmInfSurvivalProb mu 0 = 1 := by simp

/-- Exponential semigroup law $p_{s + t} = p_s p_t$ for `ProbabilityTheory.mmInfSurvivalProb`. -/
theorem mmInfSurvivalProb_add (mu s t : ℝ) :
    mmInfSurvivalProb mu (s + t) = mmInfSurvivalProb mu s * mmInfSurvivalProb mu t := by
  rw [mmInfSurvivalProb_apply, mmInfSurvivalProb_apply, mmInfSurvivalProb_apply, ← exp_add]
  congr 1; ring

/-- For all $\mu, t \in \mathbb{R}$, the survival factor $e^{-\mu t}$ is strictly positive. -/
theorem mmInfSurvivalProb_pos (mu t : ℝ) : 0 < mmInfSurvivalProb mu t := exp_pos _

/-- For all $\mu, t \in \mathbb{R}$, the survival factor $e^{-\mu t}$ is nonnegative. -/
lemma mmInfSurvivalProb_nonneg (mu t : ℝ) : 0 ≤ mmInfSurvivalProb mu t :=
  (mmInfSurvivalProb_pos mu t).le

/-- For $\mu, t \ge 0$, the single-customer survival probability satisfies $p_t \le 1$. -/
theorem mmInfSurvivalProb_le_one {mu t : ℝ} (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    mmInfSurvivalProb mu t ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu) ht)

/-- For $\mu, t > 0$, the single-customer survival probability satisfies $p_t < 1$. -/
lemma mmInfSurvivalProb_lt_one {mu t : ℝ} (hmu : 0 < mu) (ht : 0 < t) :
    mmInfSurvivalProb mu t < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hmu) ht)

/-- Mean Poisson count $b_t(\lambda, \mu)$ of new customers arriving during $(0, t]$ and surviving
to time $t$, equal to $\lambda t$ for $\mu = 0$ and $(\lambda / \mu)(1 - e^{-\mu t})$ for
$\mu \ne 0$. -/
noncomputable def mmInfArrivalMean (lam mu t : ℝ) : ℝ :=
  if mu = 0 then lam * t else mmInfTrafficIntensity lam mu * (1 - mmInfSurvivalProb mu t)

/-- Definitional equation for `ProbabilityTheory.mmInfArrivalMean`. -/
lemma mmInfArrivalMean_def (lam mu t : ℝ) :
    mmInfArrivalMean lam mu t =
      if mu = 0 then lam * t
      else mmInfTrafficIntensity lam mu * (1 - mmInfSurvivalProb mu t) := rfl

/-- Evaluation of `ProbabilityTheory.mmInfArrivalMean` in the zero-service-rate regime $\mu = 0$. -/
lemma mmInfArrivalMean_of_eq_zero {mu : ℝ} (hmu : mu = 0) (lam t : ℝ) :
    mmInfArrivalMean lam mu t = lam * t := by simp [mmInfArrivalMean_def, hmu]

/-- Evaluation of `ProbabilityTheory.mmInfArrivalMean` for nonzero service rate $\mu \ne 0$. -/
lemma mmInfArrivalMean_of_ne_zero {mu : ℝ} (hmu : mu ≠ 0) (lam t : ℝ) :
    mmInfArrivalMean lam mu t = (lam / mu) * (1 - exp (-mu * t)) := by
  simp [mmInfArrivalMean_def, hmu]

/-- At time $t = 0$, the surviving new-arrival mean $b_0(\lambda, \mu)$ vanishes. -/
@[simp, grind =]
lemma mmInfArrivalMean_zero_right (lam mu : ℝ) : mmInfArrivalMean lam mu 0 = 0 := by
  simp [mmInfArrivalMean_def]

/-- Under zero arrival rate $\lambda = 0$, the surviving new-arrival mean vanishes. -/
@[simp, grind =]
lemma mmInfArrivalMean_zero_left (mu t : ℝ) : mmInfArrivalMean 0 mu t = 0 := by
  simp [mmInfArrivalMean_def]

/-- For $\lambda, \mu, t \ge 0$, the surviving new-arrival mean $b_t(\lambda, \mu)$ is
nonnegative. -/
theorem mmInfArrivalMean_nonneg {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    0 ≤ mmInfArrivalMean lam mu t := by
  rw [mmInfArrivalMean_def]
  split_ifs with h0
  · exact mul_nonneg hlam ht
  · exact mul_nonneg (div_nonneg hlam hmu) (sub_nonneg.mpr (mmInfSurvivalProb_le_one hmu ht))

/-- For $\lambda, \mu, t > 0$, the surviving new-arrival mean $b_t(\lambda, \mu)$ is strictly
positive. -/
theorem mmInfArrivalMean_pos {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 < t) :
    0 < mmInfArrivalMean lam mu t := by
  rw [mmInfArrivalMean_of_ne_zero hmu.ne']
  exact mul_pos (div_pos hlam hmu) (sub_pos.mpr (mmInfSurvivalProb_lt_one hmu ht))

/-- Monotonicity of $t \mapsto b_t(\lambda, \mu)$ for nonnegative rates $\lambda, \mu \ge 0$. -/
lemma mmInfArrivalMean_mono {lam mu s t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hst : s ≤ t) :
    mmInfArrivalMean lam mu s ≤ mmInfArrivalMean lam mu t := by
  by_cases h0 : mu = 0
  · rw [mmInfArrivalMean_of_eq_zero h0, mmInfArrivalMean_of_eq_zero h0]
    exact mul_le_mul_of_nonneg_left hst hlam
  · rw [mmInfArrivalMean_of_ne_zero h0, mmInfArrivalMean_of_ne_zero h0]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (exp_le_exp.mpr (by nlinarith)) 1)
      (div_nonneg hlam hmu)

end GeneratorAndParameters

section TransitionAndSemigroup

/-- The Mehler transition probability $P_t(k, n) = H_k(p_t, b_t(\lambda, \mu), n)$ of the
$M/M/\infty$ queue from state $k$ to state $n$ in time $t$. -/
noncomputable def mmInfTransitionProb (lam mu t : ℝ) (k n : ℕ) : ℝ :=
  mmInfBinomPoissonConv k (mmInfSurvivalProb mu t) (mmInfArrivalMean lam mu t) n

/-- Definitional evaluation of `ProbabilityTheory.mmInfTransitionProb` via the Binomial–Poisson
convolution. -/
@[grind =]
lemma mmInfTransitionProb_apply (lam mu t : ℝ) (k n : ℕ) :
    mmInfTransitionProb lam mu t k n =
      mmInfBinomPoissonConv k (mmInfSurvivalProb mu t) (mmInfArrivalMean lam mu t) n := rfl

/-- Explicit exponential evaluation of `ProbabilityTheory.mmInfTransitionProb` for $\mu \ne 0$. -/
lemma mmInfTransitionProb_of_ne_zero {mu : ℝ} (hmu : mu ≠ 0) (lam t : ℝ) (k n : ℕ) :
    mmInfTransitionProb lam mu t k n =
      mmInfBinomPoissonConv k (exp (-mu * t)) ((lam / mu) * (1 - exp (-mu * t))) n := by
  rw [mmInfTransitionProb_apply, mmInfSurvivalProb_apply, mmInfArrivalMean_of_ne_zero hmu]

/-- Initial condition at $t = 0$: $P_0(k, n) = \delta_{n, k}$. -/
@[simp, grind =]
theorem mmInfTransitionProb_zero (lam mu : ℝ) (k n : ℕ) :
    mmInfTransitionProb lam mu 0 k n = if n = k then 1 else 0 := by
  rw [mmInfTransitionProb_apply, mmInfSurvivalProb_zero, mmInfArrivalMean_zero_right]
  exact mmInfBinomPoissonConv_one_zero k n

/-- For $\mu, t \ge 0$, the transition probability $P_t(k, n)$ is nonnegative. -/
theorem mmInfTransitionProb_nonneg (lam : ℝ) {mu t : ℝ} (hmu : 0 ≤ mu) (ht : 0 ≤ t) (k n : ℕ) :
    0 ≤ mmInfTransitionProb lam mu t k n :=
  mmInfBinomPoissonConv_nonneg k (mmInfSurvivalProb_nonneg mu t) (mmInfSurvivalProb_le_one hmu ht)
    _ n

/-- For $\lambda, \mu, t > 0$, every transition probability $P_t(k, n)$ is strictly positive. -/
theorem mmInfTransitionProb_pos {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 < t)
    (k n : ℕ) : 0 < mmInfTransitionProb lam mu t k n :=
  mmInfBinomPoissonConv_pos k (mmInfSurvivalProb_nonneg mu t) (mmInfSurvivalProb_lt_one hmu ht)
    (mmInfArrivalMean_pos hlam hmu ht) n

/-- Summability of the transition probabilities $n \mapsto P_t(k, n)$ over $\mathbb{N}$. -/
lemma summable_mmInfTransitionProb (lam mu t : ℝ) (k : ℕ) :
    Summable (mmInfTransitionProb lam mu t k) :=
  summable_mmInfBinomPoissonConv k (mmInfSurvivalProb mu t) (mmInfArrivalMean lam mu t)

/-- For $\lambda, \mu, t \ge 0$, the transition probabilities $n \mapsto P_t(k, n)$ sum to $1$
over $n \in \mathbb{N}$. -/
theorem hasSum_mmInfTransitionProb {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    (k : ℕ) : HasSum (mmInfTransitionProb lam mu t k) 1 :=
  hasSum_mmInfBinomPoissonConv k (mmInfSurvivalProb mu t) (mmInfArrivalMean_nonneg hlam hmu ht)

/-- For $\lambda, \mu, t \ge 0$, the total transition mass $\sum_{n=0}^\infty P_t(k, n)$ equals
$1$. -/
theorem tsum_mmInfTransitionProb {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    (k : ℕ) : (∑' n : ℕ, mmInfTransitionProb lam mu t k n) = 1 :=
  (hasSum_mmInfTransitionProb hlam hmu ht k).tsum_eq

/-- For $\lambda, \mu, t \ge 0$, every transition probability satisfies $P_t(k, n) \le 1$. -/
lemma mmInfTransitionProb_le_one {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    (k n : ℕ) : mmInfTransitionProb lam mu t k n ≤ 1 := by
  rw [← tsum_mmInfTransitionProb hlam hmu ht k]
  exact (summable_mmInfTransitionProb lam mu t k).le_tsum n
    fun m _ ↦ mmInfTransitionProb_nonneg lam hmu ht k m

/-- The Markov semigroup $(A_t f)(k) = \sum_{n=0}^\infty f(n)\,P_t(k, n)$ of the $M/M/\infty$ queue
acting on an observable $f : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def mmInfSemigroup (lam mu t : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, f n * mmInfTransitionProb lam mu t k n

/-- Definitional evaluation of `ProbabilityTheory.mmInfSemigroup` as an infinite series. -/
@[grind =]
lemma mmInfSemigroup_apply (lam mu t : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    mmInfSemigroup lam mu t f k = ∑' n : ℕ, f n * mmInfTransitionProb lam mu t k n := rfl

/-- Initial condition at $t = 0$: $(A_0 f)(k) = f(k)$ for every observable
$f : \mathbb{N} \to \mathbb{R}$. -/
@[simp, grind =]
theorem mmInfSemigroup_zero (lam mu : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    mmInfSemigroup lam mu 0 f k = f k := by
  rw [mmInfSemigroup_apply]
  simp_rw [mmInfTransitionProb_zero, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single k fun n hnk ↦ by simp [hnk]]; simp

/-- Mass-conservation identity $(A_t c)(k) = c$ on constant observables when
$\lambda, \mu, t \ge 0$. -/
theorem mmInfSemigroup_const {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    (c : ℝ) (k : ℕ) : mmInfSemigroup lam mu t (fun _ ↦ c) k = c := by
  rw [mmInfSemigroup_apply, tsum_mul_left, tsum_mmInfTransitionProb hlam hmu ht k, mul_one]

/-- The single-customer survival probability $e^{-\mu t}$ bundled in the unit interval $[0, 1]$ for
$\mu, t \in \mathbb{R}_{\ge 0}$. -/
noncomputable def mmInfSurvivalUnit (mu t : NNReal) : unitInterval :=
  ⟨mmInfSurvivalProb (mu : ℝ) (t : ℝ),
    ⟨mmInfSurvivalProb_nonneg (mu : ℝ) (t : ℝ),
      mmInfSurvivalProb_le_one mu.coe_nonneg t.coe_nonneg⟩⟩

/-- Definitional equation for `ProbabilityTheory.mmInfSurvivalUnit`. -/
lemma mmInfSurvivalUnit_def (mu t : NNReal) :
    mmInfSurvivalUnit mu t =
      ⟨mmInfSurvivalProb (mu : ℝ) (t : ℝ), (mmInfSurvivalUnit mu t).property⟩ := rfl

/-- Real coercion of `ProbabilityTheory.mmInfSurvivalUnit`. -/
@[simp, grind =]
lemma coe_mmInfSurvivalUnit (mu t : NNReal) :
    (mmInfSurvivalUnit mu t : ℝ) = mmInfSurvivalProb (mu : ℝ) (t : ℝ) := rfl

/-- The mean surviving new-arrival count $b_t(\lambda, \mu)$ bundled in $\mathbb{R}_{\ge 0}$ for
$\lambda, \mu, t \in \mathbb{R}_{\ge 0}$. -/
noncomputable def mmInfArrivalMeanNNReal (lam mu t : NNReal) : NNReal :=
  ⟨mmInfArrivalMean (lam : ℝ) (mu : ℝ) (t : ℝ),
    mmInfArrivalMean_nonneg lam.coe_nonneg mu.coe_nonneg t.coe_nonneg⟩

/-- Definitional equation for `ProbabilityTheory.mmInfArrivalMeanNNReal`. -/
lemma mmInfArrivalMeanNNReal_def (lam mu t : NNReal) :
    mmInfArrivalMeanNNReal lam mu t =
      ⟨mmInfArrivalMean (lam : ℝ) (mu : ℝ) (t : ℝ),
          (mmInfArrivalMeanNNReal lam mu t).val_nonneg⟩ := rfl

/-- Real coercion of `ProbabilityTheory.mmInfArrivalMeanNNReal`. -/
@[simp, grind =]
lemma coe_mmInfArrivalMeanNNReal (lam mu t : NNReal) :
    (mmInfArrivalMeanNNReal lam mu t : ℝ) = mmInfArrivalMean (lam : ℝ) (mu : ℝ) (t : ℝ) := rfl

/-- The countable-state Mehler Markov transition kernel on $\mathbb{N}$ of the $M/M/\infty$ queue
at time $t \in \mathbb{R}_{\ge 0}$ with arrival rate $\lambda \in \mathbb{R}_{\ge 0}$ and
per-customer service rate $\mu \in \mathbb{R}_{\ge 0}$. -/
noncomputable def mmInfKernel (lam mu t : NNReal) : Kernel ℕ ℕ :=
  binomPoissonKernel (mmInfSurvivalUnit mu t) (mmInfArrivalMeanNNReal lam mu t)

/-- Definitional equation for `ProbabilityTheory.mmInfKernel`. -/
lemma mmInfKernel_def (lam mu t : NNReal) :
    mmInfKernel lam mu t =
      binomPoissonKernel (mmInfSurvivalUnit mu t) (mmInfArrivalMeanNNReal lam mu t) := rfl

/-- Row measure of `ProbabilityTheory.mmInfKernel` at initial state $k \in \mathbb{N}$. -/
lemma mmInfKernel_apply (lam mu t : NNReal) (k : ℕ) :
    mmInfKernel lam mu t k =
      (binomPoissonPMF (mmInfSurvivalUnit mu t) (mmInfArrivalMeanNNReal lam mu t) k).toMeasure := by
  rw [mmInfKernel_def, binomPoissonKernel_apply]

/-- `ProbabilityTheory.mmInfKernel` is a Markov transition kernel on $\mathbb{N}$. -/
instance instIsMarkovKernelMmInfKernel (lam mu t : NNReal) :
    IsMarkovKernel (mmInfKernel lam mu t) := by
  rw [mmInfKernel_def]; infer_instance

/-- Singleton extended-real mass of `ProbabilityTheory.mmInfKernel` at $(k, \{n\})$. -/
@[simp, grind =]
lemma mmInfKernel_apply_singleton (lam mu t : NNReal) (k n : ℕ) :
    mmInfKernel lam mu t k {n} =
      ENNReal.ofReal (mmInfTransitionProb (lam : ℝ) (mu : ℝ) (t : ℝ) k n) := by
  rw [mmInfKernel_def, binomPoissonKernel_apply_singleton, coe_mmInfSurvivalUnit,
    coe_mmInfArrivalMeanNNReal, mmInfTransitionProb_apply]

/-- Singleton real-mass evaluation of `ProbabilityTheory.mmInfKernel`, recovering
`ProbabilityTheory.mmInfTransitionProb`. -/
@[simp, grind =]
theorem mmInfKernel_real_singleton (lam mu t : NNReal) (k n : ℕ) :
    (mmInfKernel lam mu t k).real {n} = mmInfTransitionProb (lam : ℝ) (mu : ℝ) (t : ℝ) k n := by
  rw [mmInfKernel_def, binomPoissonKernel_real_singleton, coe_mmInfSurvivalUnit,
    coe_mmInfArrivalMeanNNReal, mmInfTransitionProb_apply]

end TransitionAndSemigroup

section ReversibilityAndErgodicity

private lemma mul_mu_mmInfPoissonPMF_succ {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * mu * mmInfPoissonPMF (lam / mu) (n + 1) =
      lam * mmInfPoissonPMF (lam / mu) n := by
  have h := congrArg (· * mu) (mmInfPoissonPMF_succ_mul (div_nonneg hlam hmu.le) n)
  linear_combination h + mmInfPoissonPMF (lam / mu) n * div_mul_cancel₀ lam hmu.ne'

/-- Finite-horizon telescoping identity for the $M/M/\infty$ generator against the Poisson weights
$\pi_{\lambda / \mu}$ when $\lambda \ge 0$ and $\mu > 0$:
$\sum_{n=0}^N \pi_{\lambda / \mu}(n)\,(\mathcal{M}_{\lambda, \mu} f)(n) =
\lambda\,\pi_{\lambda / \mu}(N)(f(N + 1) - f(N))$. -/
theorem sum_range_succ_mmInfPoissonPMF_mul_mmInfGenerator {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ range (N + 1), mmInfPoissonPMF (lam / mu) n * mmInfGenerator lam mu f n) =
      lam * mmInfPoissonPMF (lam / mu) N * (f (N + 1) - f N) := by
  induction N with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, mmInfGenerator_apply, Nat.cast_zero, zero_mul,
      add_zero]; ring
  | succ m ih =>
    rw [sum_range_succ _ (m + 1), ih, mmInfGenerator_apply, Nat.add_sub_cancel]
    linear_combination (f m - f (m + 1)) * mul_mu_mmInfPoissonPMF_succ hlam hmu m

/-- Stationary generator invariance of $\pi_{\lambda / \mu}$ on bounded observables: when
$\lambda \ge 0$, $\mu > 0$, and $|f(n)| \le C$ for all $n \in \mathbb{N}$, the series
$\sum_{n=0}^\infty \pi_{\lambda / \mu}(n)\,(\mathcal{M}_{\lambda, \mu} f)(n)$ converges to $0$. -/
theorem hasSum_mmInfPoissonPMF_mul_mmInfGenerator_of_bdd {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    HasSum (fun n : ℕ ↦ mmInfPoissonPMF (lam / mu) n * mmInfGenerator lam mu f n) 0 := by
  rcases hf with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hdiff : ∀ n : ℕ, |f (n + 1) - f n| ≤ 2 * C' := fun n ↦ by
    linarith [abs_sub (f (n + 1)) (f n), (hC (n + 1)).trans (le_max_left C 0),
      (hC n).trans (le_max_left C 0)]
  set ρ : ℝ := lam / mu
  have h_pois_norm := summable_norm_mmInfPoissonPMF ρ
  have h_bound : ∀ n : ℕ,
      ‖mmInfPoissonPMF ρ n * (lam * (f (n + 1) - f n))‖ ≤
        2 * |lam| * C' * ‖mmInfPoissonPMF ρ n‖ := fun n ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |mmInfPoissonPMF ρ n| * (|lam| * |f (n + 1) - f n|)
      _ ≤ |mmInfPoissonPMF ρ n| * (|lam| * (2 * C')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiff n) (abs_nonneg lam))
          (abs_nonneg _)
      _ = 2 * |lam| * C' * |mmInfPoissonPMF ρ n| := by ring
  have h_sum1 : Summable fun n : ℕ ↦ mmInfPoissonPMF ρ n * (lam * (f (n + 1) - f n)) :=
    Summable.of_norm_bounded (h_pois_norm.mul_left (2 * |lam| * C')) h_bound
  have h_sum2 :
      Summable fun n : ℕ ↦ mmInfPoissonPMF ρ n * ((n : ℝ) * mu * (f (n - 1) - f n)) := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.add_sub_cancel]
    exact h_sum1.neg.congr fun m ↦ by
      linear_combination (f (m + 1) - f m) * mul_mu_mmInfPoissonPMF_succ hlam hmu m
  have h_sum : Summable fun n : ℕ ↦ mmInfPoissonPMF ρ n * mmInfGenerator lam mu f n :=
    (h_sum1.add h_sum2).congr fun n ↦ by rw [mmInfGenerator_apply]; ring
  rw [h_sum.hasSum_iff_tendsto_nat]
  have h_tail :
      Tendsto (fun N : ℕ ↦ lam * mmInfPoissonPMF ρ N * (f (N + 1) - f N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa using h_pois_norm.tendsto_atTop_zero.const_mul (2 * |lam| * C'))
    have hb := h_bound N
    have hcomm : lam * mmInfPoissonPMF ρ N * (f (N + 1) - f N) =
        mmInfPoissonPMF ρ N * (lam * (f (N + 1) - f N)) := by ring
    rwa [hcomm]
  exact (tendsto_add_atTop_iff_nat 1).mp <| h_tail.congr fun N ↦
    (sum_range_succ_mmInfPoissonPMF_mul_mmInfGenerator hlam hmu f N).symm

/-- For $\lambda \ge 0$, $\mu > 0$, and bounded $f : \mathbb{N} \to \mathbb{R}$,
$\sum_{n=0}^\infty \pi_{\lambda / \mu}(n)\,(\mathcal{M}_{\lambda, \mu} f)(n) = 0$. -/
theorem tsum_mmInfPoissonPMF_mul_mmInfGenerator_of_bdd {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    (∑' n : ℕ, mmInfPoissonPMF (lam / mu) n * mmInfGenerator lam mu f n) = 0 :=
  (hasSum_mmInfPoissonPMF_mul_mmInfGenerator_of_bdd hlam hmu hf).tsum_eq

/-- Detailed balance (reversibility) of the $M/M/\infty$ transition probabilities with respect to
the stationary Poisson distribution $\pi_{\lambda / \mu}$ for $\lambda \ge 0$, $\mu > 0$, and
$t \ge 0$: $P_t(j, i)\,\pi_{\lambda / \mu}(j) = P_t(i, j)\,\pi_{\lambda / \mu}(i)$. -/
theorem mmInfTransitionProb_reversible {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (ht : 0 ≤ t) (i j : ℕ) :
    mmInfTransitionProb lam mu t j i * mmInfPoissonPMF (lam / mu) j =
      mmInfTransitionProb lam mu t i j * mmInfPoissonPMF (lam / mu) i := by
  rw [mmInfTransitionProb_of_ne_zero hmu.ne', mmInfTransitionProb_of_ne_zero hmu.ne']
  exact mmInfBinomPoissonConv_reversible (mmInfSurvivalProb_le_one hmu.le ht)
    (div_nonneg hlam hmu.le) i j

/-- Stationarity of the Poisson distribution $\pi_{\lambda / \mu}$ under the $M/M/\infty$
transition kernel for $\lambda \ge 0$, $\mu > 0$, and $t \ge 0$:
$\sum_{k=0}^\infty \pi_{\lambda / \mu}(k)\,P_t(k, n) = \pi_{\lambda / \mu}(n)$. -/
theorem tsum_mmInfPoissonPMF_mul_mmInfTransitionProb {lam mu t : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (ht : 0 ≤ t) (n : ℕ) :
    (∑' k : ℕ, mmInfPoissonPMF (lam / mu) k * mmInfTransitionProb lam mu t k n) =
      mmInfPoissonPMF (lam / mu) n := by
  have h_rev : ∀ k : ℕ, mmInfPoissonPMF (lam / mu) k * mmInfTransitionProb lam mu t k n =
      mmInfPoissonPMF (lam / mu) n * mmInfTransitionProb lam mu t n k := fun k ↦ by
    rw [mul_comm, mmInfTransitionProb_reversible hlam hmu ht, mul_comm]
  simp_rw [h_rev, tsum_mul_left, tsum_mmInfTransitionProb hlam hmu.le ht, mul_one]

/-- Reversibility (detailed balance) of `ProbabilityTheory.mmInfKernel` with respect to
`ProbabilityTheory.poissonMeasure (lam / mu)` when $\mu > 0$. -/
theorem isReversible_mmInfKernel (lam mu t : NNReal) (hmu : 0 < (mu : ℝ)) :
    (mmInfKernel lam mu t).IsReversible (poissonMeasure (lam / mu)) := by
  have hmean : mmInfArrivalMeanNNReal lam mu t =
      (lam / mu) * ⟨1 - (mmInfSurvivalUnit mu t : ℝ),
        unitInterval.one_sub_nonneg (mmInfSurvivalUnit mu t)⟩ := by
    apply NNReal.eq
    have hcoe : (((lam / mu) * ⟨1 - (mmInfSurvivalUnit mu t : ℝ),
        unitInterval.one_sub_nonneg (mmInfSurvivalUnit mu t)⟩ : NNReal) : ℝ) =
        ((lam / mu : NNReal) : ℝ) * (1 - (mmInfSurvivalUnit mu t : ℝ)) :=
      NNReal.coe_mul (lam / mu) ⟨1 - (mmInfSurvivalUnit mu t : ℝ),
        unitInterval.one_sub_nonneg (mmInfSurvivalUnit mu t)⟩
    rw [hcoe, NNReal.coe_div, coe_mmInfArrivalMeanNNReal, mmInfArrivalMean_of_ne_zero hmu.ne',
      coe_mmInfSurvivalUnit, mmInfSurvivalProb_apply]
  rw [mmInfKernel_def, hmean]
  exact isReversible_binomPoissonKernel (mmInfSurvivalUnit mu t) (lam / mu)

/-- Stationarity (invariance) of `ProbabilityTheory.poissonMeasure (lam / mu)` under
`ProbabilityTheory.mmInfKernel` when $\mu > 0$. -/
theorem invariant_mmInfKernel (lam mu t : NNReal) (hmu : 0 < (mu : ℝ)) :
    (mmInfKernel lam mu t).Invariant (poissonMeasure (lam / mu)) :=
  (isReversible_mmInfKernel lam mu t hmu).invariant

/-- Non-vacuity and sharpness witness for `ProbabilityTheory.isReversible_mmInfKernel`: for
$(\lambda, \mu, t) = (1, 1, 1)$ the kernel `mmInfKernel 1 1 1` is reversible with respect to
`poissonMeasure (1 / 1)`, whereas at zero service rate $(\lambda, \mu, t) = (1, 0, 1)$ the pure
arrival kernel `mmInfKernel 1 0 1` does not leave `poissonMeasure (1 / 0)` invariant. -/
theorem exists_isReversible_and_not_invariant_mmInfKernel :
    (mmInfKernel 1 1 1).IsReversible (poissonMeasure (1 / 1)) ∧
      ¬ (mmInfKernel 1 0 1).Invariant (poissonMeasure (1 / 0)) := by
  refine ⟨isReversible_mmInfKernel 1 1 1 zero_lt_one, fun hinv ↦ ?_⟩
  rw [div_zero, Kernel.invariant_iff_singleton] at hinv
  have h1 := hinv 1
  rw [poissonMeasure_singleton] at h1
  simp only [NNReal.coe_zero, neg_zero, exp_zero, ne_eq, one_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Nat.factorial_one, Nat.cast_one, div_one, ENNReal.ofReal_zero] at h1
  have h0 := tsum_eq_zero_iff.mp h1 0
  rw [poissonMeasure_singleton, mmInfKernel_apply_singleton] at h0
  simp only [NNReal.coe_zero, neg_zero, exp_zero, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_eq_zero,
    NNReal.coe_one] at h0
  have hpos : 0 < mmInfTransitionProb (1 : ℝ) (0 : ℝ) (1 : ℝ) 0 1 := by
    simp only [mmInfTransitionProb_apply, mmInfBinomPoissonConv_apply, sum_range_succ, range_one,
      sum_singleton, mmInfBinomialPMF_zero_left, ↓reduceIte, one_mul, Nat.sub_zero,
      one_ne_zero, zero_mul, add_zero, mmInfArrivalMean_of_eq_zero rfl]
    exact mmInfPoissonPMF_pos zero_lt_one 1
  linarith

/-- Pointwise ergodic convergence of the $M/M/\infty$ transition probabilities: for $\lambda \ge 0$,
$\mu > 0$, and $k, n \in \mathbb{N}$, $\lim_{t \to \infty} P_t(k, n) = \pi_{\lambda / \mu}(n)$. -/
theorem tendsto_mmInfTransitionProb_atTop {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (k n : ℕ) :
    Tendsto (fun t : ℝ ↦ mmInfTransitionProb lam mu t k n) atTop
      (𝓝 (mmInfPoissonPMF (lam / mu) n)) := by
  have hρ : 0 ≤ lam / mu := div_nonneg hlam hmu.le
  have h_exp : Tendsto (mmInfSurvivalProb mu) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hmu))
  have h_rate : Tendsto (fun t : ℝ ↦ (lam / mu) * (1 - exp (-mu * t))) atTop (𝓝 (lam / mu)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp).const_mul (lam / mu)
  let poisRaw : ℕ → ℝ → ℝ := fun m b ↦ b ^ m / (m.factorial : ℝ) * exp (-b)
  have h_cont_pois : ∀ m : ℕ, Continuous (poisRaw m) := fun m ↦ by fun_prop
  have h_lim_sum :
      (∑ j ∈ range (n + 1), mmInfBinomialPMF k 0 j * poisRaw (n - j) (lam / mu)) =
        mmInfPoissonPMF (lam / mu) n := by
    have hpois : ∀ j : ℕ, poisRaw (n - j) (lam / mu) = mmInfPoissonPMF (lam / mu) (n - j) :=
      fun j ↦ (mmInfPoissonPMF_of_nonneg hρ (n - j)).symm
    simp_rw [hpois, ← mmInfBinomPoissonConv_apply, mmInfBinomPoissonConv_zero_left]
  have h_tend : Tendsto (fun t : ℝ ↦ ∑ j ∈ range (n + 1),
        mmInfBinomialPMF k (mmInfSurvivalProb mu t) j *
          poisRaw (n - j) ((lam / mu) * (1 - exp (-mu * t)))) atTop
      (𝓝 (mmInfPoissonPMF (lam / mu) n)) := by
    rw [← h_lim_sum]
    exact tendsto_finsetSum (range (n + 1)) fun j _ ↦
      ((continuous_mmInfBinomialPMF k j).tendsto 0 |>.comp h_exp).mul
        ((h_cont_pois (n - j)).tendsto (lam / mu) |>.comp h_rate)
  refine h_tend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hb : 0 ≤ (lam / mu) * (1 - exp (-mu * t)) :=
    mul_nonneg hρ (sub_nonneg.mpr (mmInfSurvivalProb_le_one hmu.le ht))
  rw [mmInfTransitionProb_of_ne_zero hmu.ne', mmInfBinomPoissonConv_apply]
  exact sum_congr rfl fun j _ ↦ by rw [mmInfSurvivalProb_apply, mmInfPoissonPMF_of_nonneg hb]

/-- Ergodic convergence of the $M/M/\infty$ semigroup on bounded observables: for
$\lambda, \mu > 0$, any bounded $f : \mathbb{N} \to \mathbb{R}$, and every initial state
$k \in \mathbb{N}$,
$\lim_{t \to \infty} (A_t f)(k) = \sum_{n=0}^\infty f(n)\,\pi_{\lambda / \mu}(n)$. -/
theorem tendsto_mmInfSemigroup_of_bdd {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ mmInfSemigroup lam mu t f k) atTop
      (𝓝 (∑' n : ℕ, f n * mmInfPoissonPMF (lam / mu) n)) := by
  rcases hf with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC' : ∀ n : ℕ, |f n| ≤ C' := fun n ↦ (hC n).trans (le_max_left C 0)
  have h_sum_bound :
      Summable fun n : ℕ ↦ C' * (mmInfPoissonPMF (lam / mu) n / mmInfPoissonPMF (lam / mu) k) :=
    ((summable_mmInfPoissonPMF (lam / mu)).div_const (mmInfPoissonPMF (lam / mu) k)).mul_left C'
  refine tendsto_tsum_of_dominated_convergence h_sum_bound
    (fun n ↦ (tendsto_mmInfTransitionProb_atTop hlam.le hmu k n).const_mul (f n)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht n
  have hdom : mmInfTransitionProb lam mu t k n ≤
      mmInfPoissonPMF (lam / mu) n / mmInfPoissonPMF (lam / mu) k := by
    have h_pk : 0 < mmInfPoissonPMF (lam / mu) k := mmInfPoissonPMF_pos (div_pos hlam hmu) k
    have h_pn : 0 ≤ mmInfPoissonPMF (lam / mu) n := mmInfPoissonPMF_nonneg (lam / mu) n
    rw [le_div_iff₀ h_pk, mmInfTransitionProb_reversible hlam.le hmu ht]
    nlinarith [mmInfTransitionProb_le_one hlam.le hmu.le ht n k]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mmInfTransitionProb_nonneg lam hmu.le ht k n)]
  exact mul_le_mul (hC' n) hdom (mmInfTransitionProb_nonneg lam hmu.le ht k n) (le_max_right C 0)

end ReversibilityAndErgodicity

section SemigroupLaw

/-- Time derivative of the single-customer survival probability $p_t = e^{-\mu t}$:
$\frac{\mathrm{d}}{\mathrm{d}t} p_t = -\mu p_t$. -/
theorem hasDerivAt_mmInfSurvivalProb (mu t : ℝ) :
    HasDerivAt (mmInfSurvivalProb mu) (-mu * mmInfSurvivalProb mu t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -mu * s) (-mu) t := by
    simpa using (hasDerivAt_id t).const_mul (-mu)
  have h2 := h1.exp
  rw [mul_comm] at h2
  exact h2

/-- Time derivative of the surviving new-arrival mean $b_t(\lambda, \mu)$:
$\frac{\mathrm{d}}{\mathrm{d}t} b_t(\lambda, \mu) = \lambda p_t$. -/
theorem hasDerivAt_mmInfArrivalMean (lam mu t : ℝ) :
    HasDerivAt (mmInfArrivalMean lam mu) (lam * mmInfSurvivalProb mu t) t := by
  by_cases hmu : mu = 0
  · subst hmu
    rw [show mmInfArrivalMean lam 0 = fun s : ℝ ↦ lam * s from
      funext (mmInfArrivalMean_of_eq_zero rfl lam)]
    simpa using (hasDerivAt_id t).const_mul lam
  · have hfn : mmInfArrivalMean lam mu =
        fun s : ℝ ↦ (lam / mu) * (1 - mmInfSurvivalProb mu s) := by
      ext s; simp [mmInfArrivalMean_def, hmu]
    rw [hfn]
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - mmInfSurvivalProb mu s)
        (mu * mmInfSurvivalProb mu t) t := by
      simpa using (hasDerivAt_mmInfSurvivalProb mu t).const_sub 1
    have hmul := hsub.const_mul (lam / mu)
    have heq : (lam / mu) * (mu * mmInfSurvivalProb mu t) = lam * mmInfSurvivalProb mu t := by
      field_simp [hmu]
    rwa [heq] at hmul

/-- Filtered-arrival integral representation of `ProbabilityTheory.mmInfArrivalMean`: for all
$\lambda, \mu, t \in \mathbb{R}$, $\int_0^t \lambda p_u\,\mathrm{d}u = b_t(\lambda, \mu)$. -/
theorem integral_mul_mmInfSurvivalProb (lam mu t : ℝ) :
    (∫ u in (0 : ℝ)..t, lam * mmInfSurvivalProb mu u) = mmInfArrivalMean lam mu t := by
  have hcont : Continuous fun u : ℝ ↦ lam * mmInfSurvivalProb mu u := by
    simp only [mmInfSurvivalProb_apply]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_mmInfArrivalMean lam mu u) (hcont.intervalIntegrable 0 t),
    mmInfArrivalMean_zero_right, sub_zero]

/-- Affine cocycle identity for `ProbabilityTheory.mmInfArrivalMean`:
$b_{s + t}(\lambda, \mu) = b_s(\lambda, \mu)\,p_t + b_t(\lambda, \mu)$. -/
theorem mmInfArrivalMean_add (lam mu s t : ℝ) :
    mmInfArrivalMean lam mu (s + t) =
      mmInfArrivalMean lam mu s * mmInfSurvivalProb mu t + mmInfArrivalMean lam mu t := by
  by_cases hmu : mu = 0
  · subst hmu; simp [mmInfArrivalMean_def, mul_add]
  · simp only [mmInfArrivalMean_def, hmu, ↓reduceIte, mmInfSurvivalProb_add]; ring

/-- Chapman–Kolmogorov series convergence for `ProbabilityTheory.mmInfTransitionProb`: for
$\lambda, \mu, s, t \ge 0$, the series $\sum_{m=0}^\infty P_s(k, m)\,P_t(m, n)$ converges to
$P_{s + t}(k, n)$. -/
theorem hasSum_mmInfTransitionProb_mul {lam mu s t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (k n : ℕ) :
    HasSum (fun m : ℕ ↦ mmInfTransitionProb lam mu s k m * mmInfTransitionProb lam mu t m n)
      (mmInfTransitionProb lam mu (s + t) k n) := by
  simpa only [mmInfTransitionProb_apply, mmInfSurvivalProb_add, mmInfArrivalMean_add] using
    hasSum_mmInfBinomPoissonConv_mul k (mmInfSurvivalProb mu s)
      (mmInfArrivalMean_nonneg hlam hmu hs) (mmInfSurvivalProb_nonneg mu t)
      (mmInfSurvivalProb_le_one hmu ht) (mmInfArrivalMean_nonneg hlam hmu ht) n

/-- Chapman–Kolmogorov identity for `ProbabilityTheory.mmInfTransitionProb`: for
$\lambda, \mu, s, t \ge 0$, $\sum_{m=0}^\infty P_s(k, m)\,P_t(m, n) = P_{s + t}(k, n)$. -/
theorem tsum_mmInfTransitionProb_mul {lam mu s t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (k n : ℕ) :
    (∑' m : ℕ, mmInfTransitionProb lam mu s k m * mmInfTransitionProb lam mu t m n) =
      mmInfTransitionProb lam mu (s + t) k n :=
  (hasSum_mmInfTransitionProb_mul hlam hmu hs ht k n).tsum_eq

/-- Chapman–Kolmogorov kernel-composition law for `ProbabilityTheory.mmInfKernel` on $\mathbb{N}$:
`mmInfKernel lam mu (s + t) = mmInfKernel lam mu t ∘ₖ mmInfKernel lam mu s`. -/
theorem mmInfKernel_add (lam mu s t : NNReal) :
    mmInfKernel lam mu (s + t) = mmInfKernel lam mu t ∘ₖ mmInfKernel lam mu s := by
  ext k : 1
  rw [Measure.ext_iff_singleton]
  intro n
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton n), lintegral_countable']
  simp_rw [mmInfKernel_apply_singleton]
  have hsum := hasSum_mmInfTransitionProb_mul lam.coe_nonneg mu.coe_nonneg s.coe_nonneg
    t.coe_nonneg k n
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (mmInfTransitionProb (lam : ℝ) (mu : ℝ) (t : ℝ) m n) *
        ENNReal.ofReal (mmInfTransitionProb (lam : ℝ) (mu : ℝ) (s : ℝ) k m) =
      ENNReal.ofReal (mmInfTransitionProb (lam : ℝ) (mu : ℝ) (s : ℝ) k m *
        mmInfTransitionProb (lam : ℝ) (mu : ℝ) (t : ℝ) m n) := fun m ↦ by
    rw [mul_comm, ← ENNReal.ofReal_mul
      (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg s.coe_nonneg k m)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg s.coe_nonneg k m)
      (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg t.coe_nonneg m n))
    hsum.summable, hsum.tsum_eq, NNReal.coe_add]

/-- Chapman–Kolmogorov semigroup law for `ProbabilityTheory.mmInfSemigroup`: when
$\lambda, \mu, s, t \ge 0$ and $\sum_{n=0}^\infty |f(n)|\,P_{s + t}(k, n) < \infty$,
$(A_{s + t} f)(k) = (A_s(A_t f))(k)$. -/
theorem mmInfSemigroup_add {lam mu s t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hs : 0 ≤ s)
    (ht : 0 ≤ t) {f : ℕ → ℝ} (k : ℕ)
    (hf : Summable fun n : ℕ ↦ |f n| * mmInfTransitionProb lam mu (s + t) k n) :
    mmInfSemigroup lam mu (s + t) f k =
      mmInfSemigroup lam mu s (mmInfSemigroup lam mu t f) k := by
  let g : ℕ → ℕ → ℝ := fun n m ↦
    f n * (mmInfTransitionProb lam mu s k m * mmInfTransitionProb lam mu t m n)
  have hg_norm : Summable fun p : ℕ × ℕ ↦ ‖Function.uncurry g p‖ := by
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    have hrow : ∀ n : ℕ, HasSum (fun m : ℕ ↦ ‖Function.uncurry g (n, m)‖)
        (|f n| * mmInfTransitionProb lam mu (s + t) k n) := fun n ↦ by
      have heq : (fun m : ℕ ↦ ‖Function.uncurry g (n, m)‖) = fun m : ℕ ↦
          |f n| * (mmInfTransitionProb lam mu s k m * mmInfTransitionProb lam mu t m n) := by
        ext m
        simp only [Function.uncurry_apply_pair, g]
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (mmInfTransitionProb_nonneg lam hmu hs k m),
          abs_of_nonneg (mmInfTransitionProb_nonneg lam hmu ht m n)]
      rw [heq]
      exact (hasSum_mmInfTransitionProb_mul hlam hmu hs ht k n).mul_left |f n|
    exact ⟨fun n ↦ (hrow n).summable, hf.congr fun n ↦ ((hrow n).tsum_eq).symm⟩
  have hlhs : mmInfSemigroup lam mu (s + t) f k = ∑' n : ℕ, ∑' m : ℕ, g n m := by
    rw [mmInfSemigroup_apply]
    exact tsum_congr fun n ↦ by
      rw [← tsum_mmInfTransitionProb_mul hlam hmu hs ht k n, ← tsum_mul_left]
  rw [hlhs, hg_norm.of_norm.tsum_comm.symm, mmInfSemigroup_apply]
  refine tsum_congr fun m ↦ ?_
  rw [mmInfSemigroup_apply, ← tsum_mul_right]
  exact tsum_congr fun n ↦ by simp only [g]; ring

/-- Summability of $n \mapsto f(n)\,P_t(k, n)$ for any bounded observable $f : \mathbb{N} \to
\mathbb{R}$ when $\lambda, \mu, t \ge 0$. -/
lemma summable_mul_mmInfTransitionProb_of_bdd {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    Summable fun n : ℕ ↦ f n * mmInfTransitionProb lam mu t k n := by
  rcases hf with ⟨C, hC⟩
  refine Summable.of_norm_bounded
    (((hasSum_mmInfTransitionProb hlam hmu ht k).mul_left (max C 0)).summable) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mmInfTransitionProb_nonneg lam hmu ht k n)]
  exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0))
    (mmInfTransitionProb_nonneg lam hmu ht k n)

/-- Semigroup law for `ProbabilityTheory.mmInfSemigroup` on bounded observables: for
$\lambda, \mu, s, t \ge 0$ and bounded $f : \mathbb{N} \to \mathbb{R}$,
$(A_{s + t} f)(k) = (A_s(A_t f))(k)$. -/
theorem mmInfSemigroup_add_of_bdd {lam mu s t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hs : 0 ≤ s)
    (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    mmInfSemigroup lam mu (s + t) f k =
      mmInfSemigroup lam mu s (mmInfSemigroup lam mu t f) k := by
  rcases hf with ⟨C, hC⟩
  exact mmInfSemigroup_add hlam hmu hs ht k <|
    summable_mul_mmInfTransitionProb_of_bdd hlam hmu (add_nonneg hs ht)
      ⟨C, fun n ↦ by rw [abs_abs]; exact hC n⟩ k

end SemigroupLaw

section KolmogorovBackward

/-- Time derivative of the surviving-customer binomial mass $\mathcal{B}(k, p_t)(j)$:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{B}(k, p_t)(j) =
k\mu(\mathcal{B}(k - 1, p_t)(j) - \mathcal{B}(k, p_t)(j))$. -/
theorem hasDerivAt_mmInfBinomialPMF_survivalProb (mu t : ℝ) (k j : ℕ) :
    HasDerivAt (fun s : ℝ ↦ mmInfBinomialPMF k (mmInfSurvivalProb mu s) j)
      ((k : ℝ) * mu * (mmInfBinomialPMF (k - 1) (mmInfSurvivalProb mu t) j -
        mmInfBinomialPMF k (mmInfSurvivalProb mu t) j)) t := by
  induction k generalizing j with
  | zero =>
    rcases j with _ | j
    · rw [show (fun s ↦ mmInfBinomialPMF 0 (mmInfSurvivalProb mu s) 0) = fun _ ↦ 1 by ext; simp]
      simpa using hasDerivAt_const t (1 : ℝ)
    · rw [show (fun s ↦ mmInfBinomialPMF 0 (mmInfSurvivalProb mu s) (j + 1)) = fun _ ↦ 0 by
        ext; simp]
      simpa using hasDerivAt_const t (0 : ℝ)
  | succ k ih =>
    have hp := hasDerivAt_mmInfSurvivalProb mu t
    have h1p : HasDerivAt (fun s ↦ 1 - mmInfSurvivalProb mu s)
        (mu * mmInfSurvivalProb mu t) t := by simpa using hp.const_sub 1
    rcases j with _ | j
    · rw [show (fun s ↦ mmInfBinomialPMF (k + 1) (mmInfSurvivalProb mu s) 0) =
          fun s ↦ (1 - mmInfSurvivalProb mu s) * mmInfBinomialPMF k (mmInfSurvivalProb mu s) 0 from
        funext fun _ ↦ mmInfBinomialPMF_succ_zero k _]
      convert h1p.mul (ih 0) using 1
      rcases k with _ | m
      · rw [mmInfBinomialPMF_succ_zero]; simp
      · simp only [Nat.add_sub_cancel]
        rw [mmInfBinomialPMF_succ_zero (m + 1), mmInfBinomialPMF_succ_zero m]
        push_cast; ring
    · rw [show (fun s ↦ mmInfBinomialPMF (k + 1) (mmInfSurvivalProb mu s) (j + 1)) =
          fun s ↦ mmInfSurvivalProb mu s * mmInfBinomialPMF k (mmInfSurvivalProb mu s) j +
            (1 - mmInfSurvivalProb mu s) * mmInfBinomialPMF k (mmInfSurvivalProb mu s) (j + 1) from
        funext fun _ ↦ mmInfBinomialPMF_succ_succ k j _]
      convert (hp.mul (ih j)).add (h1p.mul (ih (j + 1))) using 1
      rcases k with _ | m
      · rw [mmInfBinomialPMF_succ_succ]; rcases j with _ | j <;> simp
      · simp only [Nat.add_sub_cancel]
        rw [mmInfBinomialPMF_succ_succ (m + 1) j, mmInfBinomialPMF_succ_succ m j]
        push_cast; ring

/-- Right-hand Kolmogorov backward differential equation for
`ProbabilityTheory.mmInfTransitionProb` on $[0, \infty)$: for $\lambda, \mu, t \ge 0$,
$s \mapsto P_s(k, n)$ has right-hand derivative $(\mathcal{M}_{\lambda, \mu}(P_t(\cdot, n)))(k)$
at $t$. -/
theorem hasDerivWithinAt_mmInfTransitionProb {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (ht : 0 ≤ t) (k n : ℕ) :
    HasDerivWithinAt (fun s ↦ mmInfTransitionProb lam mu s k n)
      (mmInfGenerator lam mu (fun m ↦ mmInfTransitionProb lam mu t m n) k) (Set.Ici 0) t := by
  let q : ℝ → ℕ → ℝ := fun b m ↦ b ^ m / (m.factorial : ℝ) * exp (-b)
  let F : ℕ → ℝ → ℝ := fun m s ↦
    ∑ j ∈ range (n + 1), mmInfBinomialPMF m (mmInfSurvivalProb mu s) j *
      q (mmInfArrivalMean lam mu s) (n - j)
  have hF_eq : ∀ m : ℕ, ∀ s ∈ Set.Ici (0 : ℝ), mmInfTransitionProb lam mu s m n = F m s :=
    fun m s hs ↦ by
      rw [mmInfTransitionProb_apply, mmInfBinomPoissonConv_apply]
      exact sum_congr rfl fun j _ ↦ by
        rw [mmInfPoissonPMF_of_nonneg (mmInfArrivalMean_nonneg hlam hmu hs)]
  have hd : HasDerivAt (F k)
      (lam * (F (k + 1) t - F k t) + (k : ℝ) * mu * (F (k - 1) t - F k t)) t := by
    have hsum : HasDerivAt (F k) (∑ j ∈ range (n + 1),
        (((k : ℝ) * mu * (mmInfBinomialPMF (k - 1) (mmInfSurvivalProb mu t) j -
          mmInfBinomialPMF k (mmInfSurvivalProb mu t) j)) *
            q (mmInfArrivalMean lam mu t) (n - j) +
        mmInfBinomialPMF k (mmInfSurvivalProb mu t) j *
          (((if n - j = 0 then 0 else q (mmInfArrivalMean lam mu t) (n - j - 1)) -
            q (mmInfArrivalMean lam mu t) (n - j)) * (lam * mmInfSurvivalProb mu t)))) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_mmInfBinomialPMF_survivalProb mu t k j).mul
        ((hasDerivAt_pow_div_factorial_mul_exp (mmInfArrivalMean lam mu t) (n - j)).comp t
          (hasDerivAt_mmInfArrivalMean lam mu t))
    convert hsum using 1
    have hsplit : (∑ j ∈ range (n + 1),
        (((k : ℝ) * mu * (mmInfBinomialPMF (k - 1) (mmInfSurvivalProb mu t) j -
          mmInfBinomialPMF k (mmInfSurvivalProb mu t) j)) *
            q (mmInfArrivalMean lam mu t) (n - j) +
        mmInfBinomialPMF k (mmInfSurvivalProb mu t) j *
          (((if n - j = 0 then 0 else q (mmInfArrivalMean lam mu t) (n - j - 1)) -
            q (mmInfArrivalMean lam mu t) (n - j)) * (lam * mmInfSurvivalProb mu t)))) =
        (k : ℝ) * mu * (F (k - 1) t - F k t) +
          lam * (∑ j ∈ range (n + 1), mmInfBinomialPMF k (mmInfSurvivalProb mu t) j *
            (mmInfSurvivalProb mu t *
              ((if n - j = 0 then 0 else q (mmInfArrivalMean lam mu t) (n - j - 1)) -
                q (mmInfArrivalMean lam mu t) (n - j)))) := by
      simp only [F, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, sum_binom_poisson_increment_identity]; ring
  have hgen : lam * (F (k + 1) t - F k t) + (k : ℝ) * mu * (F (k - 1) t - F k t) =
      mmInfGenerator lam mu (fun m ↦ mmInfTransitionProb lam mu t m n) k := by
    rw [mmInfGenerator_apply, hF_eq (k + 1) t ht, hF_eq k t ht, hF_eq (k - 1) t ht]
  rw [hgen] at hd
  exact hd.hasDerivWithinAt.congr (hF_eq k) (hF_eq k t ht)

/-- Two-sided Kolmogorov backward differential equation for
`ProbabilityTheory.mmInfTransitionProb`: for $\lambda, \mu \ge 0$ and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t} P_t(k, n) = (\mathcal{M}_{\lambda, \mu}(P_t(\cdot, n)))(k)$. -/
theorem hasDerivAt_mmInfTransitionProb {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (ht : 0 < t) (k n : ℕ) :
    HasDerivAt (fun s ↦ mmInfTransitionProb lam mu s k n)
      (mmInfGenerator lam mu (fun m ↦ mmInfTransitionProb lam mu t m n) k) t :=
  (hasDerivWithinAt_mmInfTransitionProb hlam hmu ht.le k n).hasDerivAt (Ici_mem_nhds ht)

/-- Uniform finite-horizon majorant for `ProbabilityTheory.mmInfTransitionProb`: when
$\lambda, \mu \ge 0$ and $0 \le s \le T$,
$P_s(m, n) \le 2^m e^{b_T(\lambda, \mu)}\,H_m(1 / 2, b_T(\lambda, \mu), n)$. -/
theorem mmInfTransitionProb_le_binomPoissonConv {lam mu s T : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (m n : ℕ) :
    mmInfTransitionProb lam mu s m n ≤
      2 ^ m * exp (mmInfArrivalMean lam mu T) *
        mmInfBinomPoissonConv m (1 / 2) (mmInfArrivalMean lam mu T) n :=
  mmInfBinomPoissonConv_le_two_pow_mul_exp_mul m
    ⟨mmInfSurvivalProb_nonneg mu s, mmInfSurvivalProb_le_one hmu hs0⟩
    (mmInfArrivalMean_nonneg hlam hmu hs0) (mmInfArrivalMean_mono hlam hmu hsT) n

/-- Continuity of `ProbabilityTheory.mmInfSemigroup` on $[0, \infty)$ for bounded observables when
$\lambda, \mu \ge 0$. -/
theorem continuousOn_mmInfSemigroup_of_bdd {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    ContinuousOn (fun s : ℝ ↦ mmInfSemigroup lam mu s f k) (Set.Ici 0) := by
  intro t ht
  rcases hf with ⟨C, hC⟩
  let C' : ℝ := max C 0
  let T : ℝ := t + 1
  have hbound_sum : Summable fun n ↦ C' * ((2 ^ k * exp (mmInfArrivalMean lam mu T)) *
      mmInfBinomPoissonConv k (1 / 2) (mmInfArrivalMean lam mu T) n) :=
    ((summable_mmInfBinomPoissonConv k (1 / 2)
      (mmInfArrivalMean lam mu T)).mul_left _).mul_left C'
  rw [ContinuousWithinAt, mmInfSemigroup_apply]
  refine tendsto_tsum_of_dominated_convergence hbound_sum
    (fun n ↦ (hasDerivWithinAt_mmInfTransitionProb hlam hmu ht k n).continuousWithinAt.const_mul
      (f n)) ?_
  have hmem : Set.Ico 0 T ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, lt_add_one t, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
  filter_upwards [hmem] with s hs n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mmInfTransitionProb_nonneg lam hmu hs.1 k n)]
  exact mul_le_mul ((hC n).trans (le_max_left C 0))
    (mmInfTransitionProb_le_binomPoissonConv hlam hmu hs.1 hs.2.le k n)
    (mmInfTransitionProb_nonneg lam hmu hs.1 k n) (le_max_right C 0)

/-- Two-sided Kolmogorov backward differential equation for `ProbabilityTheory.mmInfSemigroup` on
bounded observables: for $\lambda, \mu \ge 0$ and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}(A_t f)(k) = (\mathcal{M}_{\lambda, \mu}(A_t f))(k)$. -/
theorem hasDerivAt_mmInfSemigroup_of_bdd {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (ht : 0 < t) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    HasDerivAt (fun s : ℝ ↦ mmInfSemigroup lam mu s f k)
      (mmInfGenerator lam mu (mmInfSemigroup lam mu t f) k) t := by
  rcases hf with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC' : ∀ n : ℕ, |f n| ≤ C' := fun n ↦ (hC n).trans (le_max_left C 0)
  let M : ℕ → ℕ → ℝ := fun m n ↦ (2 ^ m * exp (mmInfArrivalMean lam mu (t + 1))) *
    mmInfBinomPoissonConv m (1 / 2) (mmInfArrivalMean lam mu (t + 1)) n
  have hM : ∀ m : ℕ, Summable (M m) := fun m ↦
    (summable_mmInfBinomPoissonConv m (1 / 2) (mmInfArrivalMean lam mu (t + 1))).mul_left _
  have hu : Summable fun n ↦
      C' * (lam * (M (k + 1) n + M k n) + (k : ℝ) * mu * (M (k - 1) n + M k n)) :=
    (((hM (k + 1)).add (hM k)).mul_left lam |>.add
      (((hM (k - 1)).add (hM k)).mul_left ((k : ℝ) * mu))).mul_left C'
  have ht_mem : t ∈ Set.Ioo 0 (t + 1) := ⟨ht, lt_add_one t⟩
  simp_rw [mmInfSemigroup_apply]
  convert hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo 0 (t + 1))
    (g := fun n s ↦ f n * mmInfTransitionProb lam mu s k n)
    (g' := fun n y ↦ f n * mmInfGenerator lam mu (fun m ↦ mmInfTransitionProb lam mu y m n) k)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n y hy ↦ (hasDerivAt_mmInfTransitionProb hlam hmu hy.1 k n).const_mul (f n))
    (fun n y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, mmInfGenerator_apply]
      have hbd (j : ℕ) : 0 ≤ mmInfTransitionProb lam mu y j n ∧
          mmInfTransitionProb lam mu y j n ≤ M j n :=
        ⟨mmInfTransitionProb_nonneg lam hmu hy.1.le j n,
          mmInfTransitionProb_le_binomPoissonConv hlam hmu hy.1.le hy.2.le j n⟩
      have hd (m : ℕ) : |mmInfTransitionProb lam mu y m n - mmInfTransitionProb lam mu y k n| ≤
          M m n + M k n :=
        abs_le.mpr ⟨by linarith [hbd m, hbd k], by linarith [hbd m, hbd k]⟩
      have ht1 := abs_add_le
        (lam * (mmInfTransitionProb lam mu y (k + 1) n - mmInfTransitionProb lam mu y k n))
        ((k : ℝ) * mu * (mmInfTransitionProb lam mu y (k - 1) n -
          mmInfTransitionProb lam mu y k n))
      rw [abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg (mul_nonneg k.cast_nonneg hmu)] at ht1
      exact mul_le_mul (hC' n) (by nlinarith [hd (k + 1), hd (k - 1), mul_nonneg k.cast_nonneg hmu])
        (abs_nonneg _) (le_max_right C 0))
    ht_mem (summable_mul_mmInfTransitionProb_of_bdd hlam hmu ht.le ⟨C, hC⟩ k) ht_mem using 1
  have hs : ∀ m : ℕ, Summable fun n ↦ f n * mmInfTransitionProb lam mu t m n :=
    fun m ↦ summable_mul_mmInfTransitionProb_of_bdd hlam hmu ht.le ⟨C, hC⟩ m
  have hgen_eq : (fun n : ℕ ↦
      f n * mmInfGenerator lam mu (fun m ↦ mmInfTransitionProb lam mu t m n) k) =
      fun n : ℕ ↦ lam * (f n * mmInfTransitionProb lam mu t (k + 1) n -
          f n * mmInfTransitionProb lam mu t k n) +
        (k : ℝ) * mu * (f n * mmInfTransitionProb lam mu t (k - 1) n -
          f n * mmInfTransitionProb lam mu t k n) := by ext n; rw [mmInfGenerator_apply]; ring
  rw [hgen_eq, Summable.tsum_add (((hs (k + 1)).sub (hs k)).mul_left lam)
    (((hs (k - 1)).sub (hs k)).mul_left ((k : ℝ) * mu)), tsum_mul_left, tsum_mul_left,
    (hs (k + 1)).tsum_sub (hs k), (hs (k - 1)).tsum_sub (hs k), mmInfGenerator_apply]
  simp only [mmInfSemigroup_apply]

/-- Right-hand Kolmogorov backward differential equation for `ProbabilityTheory.mmInfSemigroup` on
$[0, \infty)$: for $\lambda, \mu, t \ge 0$ and bounded $f : \mathbb{N} \to \mathbb{R}$,
$s \mapsto (A_s f)(k)$ has right-hand derivative $(\mathcal{M}_{\lambda, \mu}(A_t f))(k)$ at $t$. -/
theorem hasDerivWithinAt_mmInfSemigroup_of_bdd {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    HasDerivWithinAt (fun s : ℝ ↦ mmInfSemigroup lam mu s f k)
      (mmInfGenerator lam mu (mmInfSemigroup lam mu t f) k) (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hcont : ∀ m : ℕ, ContinuousOn (fun s ↦ mmInfSemigroup lam mu s f m) (Set.Ici 0) :=
      continuousOn_mmInfSemigroup_of_bdd hlam hmu hf
    have hcont_gen : ContinuousOn
        (fun s ↦ mmInfGenerator lam mu (mmInfSemigroup lam mu s f) k) (Set.Ici 0) :=
      (((hcont (k + 1)).sub (hcont k)).const_mul lam).add
        (((hcont (k - 1)).sub (hcont k)).const_mul ((k : ℝ) * mu))
    exact hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun y hy ↦ (hasDerivAt_mmInfSemigroup_of_bdd hlam hmu hy hf k).differentiableAt
        |>.differentiableWithinAt)
      ((hcont k 0 le_rfl).mono Set.Ioi_subset_Ici_self) self_mem_nhdsWithin
      (((hcont_gen 0 le_rfl).mono Set.Ioi_subset_Ici_self).congr' <| by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hasDerivAt_mmInfSemigroup_of_bdd hlam hmu hy hf k).deriv.symm)
  · exact (hasDerivAt_mmInfSemigroup_of_bdd hlam hmu hpos hf k).hasDerivWithinAt

/-- Strong generator identity at $t = 0$: for $\lambda, \mu \ge 0$ and bounded
$f : \mathbb{N} \to \mathbb{R}$, $s \mapsto (A_s f)(k)$ has right-hand derivative
$(\mathcal{M}_{\lambda, \mu} f)(k)$ on $[0, \infty)$ at $0$. -/
theorem hasDerivWithinAt_mmInfSemigroup_zero_of_bdd {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    HasDerivWithinAt (fun s : ℝ ↦ mmInfSemigroup lam mu s f k)
      (mmInfGenerator lam mu f k) (Set.Ici 0) 0 := by
  have hd := hasDerivWithinAt_mmInfSemigroup_of_bdd hlam hmu le_rfl hf k
  have h0 : mmInfSemigroup lam mu 0 f = f := funext (mmInfSemigroup_zero lam mu f)
  rwa [h0] at hd

end KolmogorovBackward

end ProbabilityTheory
