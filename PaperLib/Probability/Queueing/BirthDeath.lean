module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Pure-Death Clearing Times, $M/M/1$ Busy Periods, and Two-Sided Birth-and-Death Queues

This module develops expected holding, threshold-clearing, and complete emptying times for
pure-death Markov processes on $\mathbb{N}$, extended and real-valued $M/M/1$ mean busy periods via
first-step renewal equations and minimal nonnegative solutions of birth-and-death hitting-time
equations, and state-dependent as well as piecewise-constant two-sided birth-and-death Markov
generators on $\mathbb{Z}$ with half-line Poisson excursion potentials and alternating-renewal
positive-half-line sharing probabilities.

## Main declarations

- `ProbabilityTheory.pureDeathHoldingTime`, `ProbabilityTheory.pureDeathClearingTime`,
  `ProbabilityTheory.pureDeathEmptyingTime`: expected state holding time, threshold clearing time,
  and complete emptying time of a pure-death process, with improper exponential tail-integral
  bridges, two-sided harmonic-logarithmic bounds, and fluid-scaling limits.
- `ProbabilityTheory.mm1ENNRealMeanBusyPeriod`, `ProbabilityTheory.mm1MeanBusyPeriod`: extended and
  real-valued expected single-customer busy periods of an $M/M/1$ queue, with renewal minimality
  `ProbabilityTheory.mm1ENNRealMeanBusyPeriod_le_of_first_step_renewal` and multi-state hitting-time
  minimality `ProbabilityTheory.mul_mm1MeanBusyPeriod_le_of_birth_death_hitting_eq`.
- `ProbabilityTheory.intBirthDeathGen`, `ProbabilityTheory.twoSidedBirthRate`,
  `ProbabilityTheory.twoSidedDeathRate`, `ProbabilityTheory.twoSidedBirthDeathGen`: general
  state-dependent birth-and-death generator on $\mathbb{Z}$ and its piecewise-constant half-line
  specialization.
- `ProbabilityTheory.IsTwoSidedErgodic`, `ProbabilityTheory.twoSidedPosPotential`,
  `ProbabilityTheory.twoSidedNegPotential`: two-sided drift ergodicity predicate and half-line
  Poisson excursion hitting potentials with minimal nonnegative solution bounds.
- `ProbabilityTheory.twoSidedErgodicPosProb`, `ProbabilityTheory.twoSidedBoundaryPosProb`:
  alternating-renewal and full boundary positive-half-line occupation probabilities.

## References

* Wentao Weng, Yang Yu, *Labor-right Protecting Dispatch of Meal Delivery Platforms*,
  arXiv:2109.14156 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

section PureDeathQueue

/-- Expected holding time $h_\mu(j) = \frac{1}{j\mu}$ in state $j$ of a pure-death Markov process
where $j$ customers depart independently at per-customer rate $\mu$. -/
noncomputable def pureDeathHoldingTime (μ : ℝ) (j : ℕ) : ℝ := 1 / ((j : ℝ) * μ)

/-- Definitional evaluation of `ProbabilityTheory.pureDeathHoldingTime`. -/
@[simp, grind =] lemma pureDeathHoldingTime_apply (μ : ℝ) (j : ℕ) :
    pureDeathHoldingTime μ j = 1 / ((j : ℝ) * μ) := rfl

/-- At state $0$, the conventional holding time vanishes. -/
@[grind =] lemma pureDeathHoldingTime_zero_right (μ : ℝ) : pureDeathHoldingTime μ 0 = 0 := by simp

/-- For every positive state $j \ge 1$ and positive per-customer departure rate $\mu > 0$, the
exponential survival tail $t \mapsto e^{-j\mu t}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_exp_neg_natCast_mul {μ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hμ : 0 < μ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-((j : ℝ) * μ) * t)) (Set.Ioi 0) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hj_pos hμ)) 0

/-- Improper real integral bridge identifying `ProbabilityTheory.pureDeathHoldingTime` as the
expected minimum of $j \ge 1$ independent rate-$\mu$ exponential clocks: $\int_0^\infty e^{-j\mu
t}\,\mathrm{d}t = \frac{1}{j\mu}$. -/
theorem integral_Ioi_exp_neg_mul_eq_pureDeathHoldingTime {μ : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hμ : 0 < μ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-((j : ℝ) * μ) * t)) = pureDeathHoldingTime μ j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hneg : -((j : ℝ) * μ) < 0 := neg_lt_zero.mpr (mul_pos hj_pos hμ)
  rw [integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero, pureDeathHoldingTime_apply]
  ring

/-- Extended-real Lebesgue tail-integral bridge identifying
`ProbabilityTheory.pureDeathHoldingTime` via $\int_0^\infty e^{-j\mu t}\,\mathrm{d}t =
\frac{1}{j\mu}$ in $[0, \infty]$ for $j \ge 1$ and $\mu > 0$. -/
theorem lintegral_Ioi_ofReal_exp_neg_mul_eq_pureDeathHoldingTime {μ : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hμ : 0 < μ) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((j : ℝ) * μ) * t))) =
      ENNReal.ofReal (pureDeathHoldingTime μ j) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_exp_neg_natCast_mul hj hμ)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_Ioi_exp_neg_mul_eq_pureDeathHoldingTime hj hμ]

/-- Expected clearing time $T^{\mathrm{clear}}_\mu(N, K) = \sum_{j=K+1}^N h_\mu(j)$ for a
pure-death Markov process with per-customer departure rate $\mu$ starting at state $N$ to reach a
release threshold $K$. -/
noncomputable def pureDeathClearingTime (μ : ℝ) (N K : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc K N, pureDeathHoldingTime μ j

/-- Definitional evaluation of `ProbabilityTheory.pureDeathClearingTime`. -/
@[simp, grind =] lemma pureDeathClearingTime_apply (μ : ℝ) (N K : ℕ) :
    pureDeathClearingTime μ N K = ∑ j ∈ Finset.Ioc K N, pureDeathHoldingTime μ j := rfl

/-- When $N \le K$, the clearing time from $N$ down to threshold $K$ vanishes. -/
lemma pureDeathClearingTime_of_le {μ : ℝ} {N K : ℕ} (h : N ≤ K) :
    pureDeathClearingTime μ N K = 0 := by simp [h]

/-- The clearing time from $N$ to $N$ vanishes. -/
@[grind =]
lemma pureDeathClearingTime_self (μ : ℝ) (N : ℕ) : pureDeathClearingTime μ N N = 0 := by simp

/-- Step recurrence adding state $N + 1$ to `ProbabilityTheory.pureDeathClearingTime` for
$K \le N$. -/
lemma pureDeathClearingTime_succ_left {μ : ℝ} {N K : ℕ} (h : K ≤ N) :
    pureDeathClearingTime μ (N + 1) K =
      pureDeathClearingTime μ N K + 1 / (((N + 1 : ℕ) : ℝ) * μ) := by
  simp [Finset.sum_Ioc_succ_top h]

/-- Expected complete emptying time $T^{\mathrm{empty}}_\mu(N) = \sum_{j=1}^N h_\mu(j)$ for a
pure-death Markov process with per-customer departure rate $\mu$ starting at state $N$ to reach
state $0$. -/
noncomputable def pureDeathEmptyingTime (μ : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, pureDeathHoldingTime μ j

/-- Definitional evaluation of `ProbabilityTheory.pureDeathEmptyingTime`. -/
@[simp, grind =] lemma pureDeathEmptyingTime_apply (μ : ℝ) (N : ℕ) :
    pureDeathEmptyingTime μ N = ∑ j ∈ Finset.Icc 1 N, pureDeathHoldingTime μ j := rfl

/-- At initial state $0$, the complete emptying time vanishes. -/
@[grind =] lemma pureDeathEmptyingTime_zero (μ : ℝ) : pureDeathEmptyingTime μ 0 = 0 := by simp

/-- Identification of `ProbabilityTheory.pureDeathEmptyingTime` with threshold-$0$ clearing time. -/
lemma pureDeathEmptyingTime_eq_clearingTime_zero (μ : ℝ) (N : ℕ) :
    pureDeathEmptyingTime μ N = pureDeathClearingTime μ N 0 := rfl

/-- Threshold-saving decomposition: for any release threshold $K \le N$, the complete emptying
time from $N$ to $0$ equals the clearing time from $N$ to $K$ plus the complete emptying time from
$K$ to $0$. -/
theorem pureDeathEmptyingTime_eq_clearingTime_add_emptyingTime {μ : ℝ} {N K : ℕ} (hKN : K ≤ N) :
    pureDeathEmptyingTime μ N = pureDeathClearingTime μ N K + pureDeathEmptyingTime μ K := by
  rw [pureDeathEmptyingTime_eq_clearingTime_zero, pureDeathEmptyingTime_eq_clearingTime_zero μ K,
    pureDeathClearingTime_apply, pureDeathClearingTime_apply, pureDeathClearingTime_apply, add_comm,
    Finset.sum_Ioc_consecutive _ (Nat.zero_le K) hKN]

/-- For $K \le N$, the clearing time from $N$ down to threshold $K$ equals the complete emptying
time from $N$ minus the complete emptying time from $K$. -/
theorem pureDeathClearingTime_eq_emptyingTime_sub {μ : ℝ} {N K : ℕ} (hKN : K ≤ N) :
    pureDeathClearingTime μ N K = pureDeathEmptyingTime μ N - pureDeathEmptyingTime μ K := by
  linarith [pureDeathEmptyingTime_eq_clearingTime_add_emptyingTime (μ := μ) hKN]

/-- Introducing a positive release threshold $1 \le K \le N$ makes the expected clearing time
strictly smaller than the expected complete emptying time whenever $\mu > 0$. -/
theorem pureDeathClearingTime_lt_emptyingTime {μ : ℝ} {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (hμ : 0 < μ) :
    pureDeathClearingTime μ N K < pureDeathEmptyingTime μ N := by
  have hpos : 0 < pureDeathEmptyingTime μ K := by
    rw [pureDeathEmptyingTime_eq_clearingTime_zero, pureDeathClearingTime_apply]
    refine Finset.sum_pos (fun j hj ↦ ?_) (Finset.nonempty_Ioc.mpr hK)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hj).1
    rw [pureDeathHoldingTime_apply]
    positivity
  rw [pureDeathEmptyingTime_eq_clearingTime_add_emptyingTime hKN]
  linarith

/-- Lower harmonic-logarithmic comparison bound for `ProbabilityTheory.pureDeathClearingTime`: for
$K \le N$ and $\mu > 0$, $\frac{1}{\mu}\log\!\left(\frac{N + 1}{K + 1}\right) \le
T^{\mathrm{clear}}_\mu(N, K)$. -/
theorem log_div_le_pureDeathClearingTime {μ : ℝ} {N K : ℕ} (hKN : K ≤ N) (hμ : 0 < μ) :
    Real.log (((N : ℝ) + 1) / ((K : ℝ) + 1)) / μ ≤ pureDeathClearingTime μ N K := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ n hKn ih =>
    rw [pureDeathClearingTime_succ_left hKn]
    have hstep : Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have h1 : (0 : ℝ) < ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by positivity
      have hlog := Real.log_le_sub_one_of_pos h1
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hsub : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hstep_div : (Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1)) / μ ≤
        1 / (((n + 1 : ℕ) : ℝ) * μ) := by
      rw [Nat.cast_add, Nat.cast_one, ← div_div]
      exact div_le_div_of_nonneg_right hstep hμ.le
    have hlog_eq : Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((K : ℝ) + 1)) / μ =
        Real.log (((n : ℝ) + 1) / ((K : ℝ) + 1)) / μ +
          (Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1)) / μ := by
      rw [Nat.cast_add, Nat.cast_one, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      ring
    linarith

/-- Lower harmonic-logarithmic comparison bound for `ProbabilityTheory.pureDeathEmptyingTime`: for
any $N \in \mathbb{N}$ and $\mu > 0$, $\frac{\log(N + 1)}{\mu} \le T^{\mathrm{empty}}_\mu(N)$. -/
theorem log_succ_div_le_pureDeathEmptyingTime {μ : ℝ} {N : ℕ} (hμ : 0 < μ) :
    Real.log ((N : ℝ) + 1) / μ ≤ pureDeathEmptyingTime μ N := by
  rw [pureDeathEmptyingTime_eq_clearingTime_zero]
  simpa using log_div_le_pureDeathClearingTime (N := N) (K := 0) (Nat.zero_le N) hμ

/-- Upper harmonic-logarithmic comparison bound for `ProbabilityTheory.pureDeathClearingTime`: for
$1 \le K \le N$ and $\mu > 0$, $T^{\mathrm{clear}}_\mu(N, K) \le
\frac{1}{\mu}\log\!\left(\frac{N}{K}\right)$. -/
theorem pureDeathClearingTime_le_log_div {μ : ℝ} {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (hμ : 0 < μ) :
    pureDeathClearingTime μ N K ≤ Real.log ((N : ℝ) / (K : ℝ)) / μ := by
  induction N, hKN using Nat.le_induction with
  | base =>
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    simp [div_self hK_pos.ne']
  | succ n hKn ih =>
    rw [pureDeathClearingTime_succ_left hKn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : 1 / (((n + 1 : ℕ) : ℝ)) ≤
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have h1 : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos h1
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
    have hstep_div : 1 / (((n + 1 : ℕ) : ℝ) * μ) ≤
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / μ := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hstep hμ.le
    have hlog_eq : Real.log (((n + 1 : ℕ) : ℝ) / (K : ℝ)) / μ =
        Real.log ((n : ℝ) / (K : ℝ)) / μ +
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / μ := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      ring
    linarith

/-- Upper harmonic-logarithmic comparison bound for `ProbabilityTheory.pureDeathEmptyingTime`: for
$N \ge 1$ and $\mu > 0$, $T^{\mathrm{empty}}_\mu(N) \le \frac{1 + \log N}{\mu}$. -/
theorem pureDeathEmptyingTime_le_one_add_log_div {μ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hμ : 0 < μ) :
    pureDeathEmptyingTime μ N ≤ (1 + Real.log (N : ℝ)) / μ := by
  have h1_emp : pureDeathEmptyingTime μ 1 = 1 / μ := by simp
  rw [pureDeathEmptyingTime_eq_clearingTime_add_emptyingTime hN, h1_emp]
  have h := pureDeathClearingTime_le_log_div le_rfl hN hμ
  simp only [Nat.cast_one, div_one] at h
  linarith [add_div (1 : ℝ) (Real.log (N : ℝ)) μ]

/-- Absolute difference bound between `ProbabilityTheory.pureDeathEmptyingTime` at $(\mu, N)$ and
$\frac{\log N}{\mu}$: for $N \ge 1$ and $\mu > 0$, $\left|T^{\mathrm{empty}}_\mu(N) - \frac{\log
N}{\mu}\right| \le \frac{1}{\mu}$. -/
theorem abs_pureDeathEmptyingTime_sub_log_div_le {μ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hμ : 0 < μ) :
    |pureDeathEmptyingTime μ N - Real.log (N : ℝ) / μ| ≤ 1 / μ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_div_le : Real.log (N : ℝ) / μ ≤ Real.log ((N : ℝ) + 1) / μ :=
    div_le_div_of_nonneg_right (Real.log_le_log hN_pos (by linarith)) hμ.le
  have h_low := log_succ_div_le_pureDeathEmptyingTime (N := N) hμ
  have h_high := pureDeathEmptyingTime_le_one_add_log_div hN hμ
  rw [add_div] at h_high
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_natCast_atTop_of_tendsto_div_pos {Z : ℕ → ℕ} {z₀ : ℝ}
    (hZ : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ)) atTop (𝓝 z₀)) (hz₀ : 0 < z₀) :
    Tendsto (fun n : ℕ ↦ (Z n : ℝ)) atTop atTop := by
  have hev : ∀ᶠ n : ℕ in atTop, z₀ / 2 < (Z n : ℝ) / (n : ℝ) :=
    hZ.eventually (eventually_gt_nhds (half_lt_self hz₀))
  have hn_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact Nat.cast_pos.mpr hn
  have hle : ∀ᶠ n : ℕ in atTop, (z₀ / 2) * (n : ℝ) ≤ (Z n : ℝ) := by
    filter_upwards [hev, hn_pos] with n h1 h2
    exact le_of_lt ((lt_div_iff₀ h2).mp h1)
  exact tendsto_atTop_mono' atTop hle
    (Tendsto.const_mul_atTop (half_pos hz₀) tendsto_natCast_atTop_atTop)

/-- If a sequence $Z_n \in \mathbb{N}$ satisfies $Z_n / n \to z_0 > 0$ as $n \to \infty$, then for
every $\mu > 0$ the complete emptying time $T^{\mathrm{empty}}_\mu(Z_n)$ diverges to $+\infty$. -/
theorem tendsto_pureDeathEmptyingTime_atTop {Z : ℕ → ℕ} {z₀ μ : ℝ}
    (hZ : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ)) atTop (𝓝 z₀)) (hz₀ : 0 < z₀) (hμ : 0 < μ) :
    Tendsto (fun n ↦ pureDeathEmptyingTime μ (Z n)) atTop atTop := by
  have hZ1_top : Tendsto (fun n : ℕ ↦ (Z n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_of_tendsto_div_pos hZ hz₀)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((Z n : ℝ) + 1) / μ) atTop atTop :=
    (Real.tendsto_log_atTop.comp hZ1_top).atTop_div_const hμ
  exact tendsto_atTop_mono (fun n ↦ log_succ_div_le_pureDeathEmptyingTime hμ) hlog_top

/-- Fluid-scaling convergence of `ProbabilityTheory.pureDeathClearingTime`: if $Z_n / n \to z_0$
and $\tau_n / n \to \tau$ as $n \to \infty$ with $0 < \tau < z_0$ and $\mu > 0$, then $\lim_{n \to
\infty} T^{\mathrm{clear}}_\mu(Z_n, \tau_n) = \frac{1}{\mu}\log(z_0 / \tau)$. -/
theorem tendsto_pureDeathClearingTime_of_tendsto_div {Z τ_seq : ℕ → ℕ} {z₀ τ μ : ℝ}
    (hZ : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ)) atTop (𝓝 z₀))
    (hτ : Tendsto (fun n : ℕ ↦ (τ_seq n : ℝ) / (n : ℝ)) atTop (𝓝 τ))
    (hτ_pos : 0 < τ) (hτz : τ < z₀) (hμ : 0 < μ) :
    Tendsto (fun n ↦ pureDeathClearingTime μ (Z n) (τ_seq n)) atTop
      (𝓝 (Real.log (z₀ / τ) / μ)) := by
  have hz₀_pos : 0 < z₀ := hτ_pos.trans hτz
  have h_inv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hZ_shift : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) atTop (𝓝 z₀) := by
    simpa using hZ.add h_inv_n
  have hτ_shift : Tendsto (fun n : ℕ ↦ (τ_seq n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) atTop (𝓝 τ) := by
    simpa using hτ.add h_inv_n
  have h_ratio_shift : Tendsto (fun n : ℕ ↦ ((Z n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) /
      ((τ_seq n : ℝ) / (n : ℝ) + 1 / (n : ℝ))) atTop (𝓝 (z₀ / τ)) :=
    hZ_shift.div hτ_shift hτ_pos.ne'
  have h_ratio : Tendsto (fun n : ℕ ↦ ((Z n : ℝ) / (n : ℝ)) / ((τ_seq n : ℝ) / (n : ℝ)))
      atTop (𝓝 (z₀ / τ)) := hZ.div hτ hτ_pos.ne'
  have h_ratio_ne : z₀ / τ ≠ 0 := (div_pos hz₀_pos hτ_pos).ne'
  have h_low_lim : Tendsto (fun n : ℕ ↦ Real.log (((Z n : ℝ) + 1) / ((τ_seq n : ℝ) + 1)) / μ)
      atTop (𝓝 (Real.log (z₀ / τ) / μ)) := by
    refine (((Real.continuousAt_log h_ratio_ne).tendsto.comp h_ratio_shift).div_const μ).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact congr_arg (fun x ↦ Real.log x / μ) (by field_simp)
  have h_high_lim : Tendsto (fun n : ℕ ↦ Real.log ((Z n : ℝ) / (τ_seq n : ℝ)) / μ)
      atTop (𝓝 (Real.log (z₀ / τ) / μ)) := by
    refine (((Real.continuousAt_log h_ratio_ne).tendsto.comp h_ratio).div_const μ).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact congr_arg (fun x ↦ Real.log x / μ)
      (div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) (Z n : ℝ) (τ_seq n : ℝ))
  have hev_τ1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (τ_seq n : ℝ) :=
    (tendsto_natCast_atTop_of_tendsto_div_pos hτ hτ_pos).eventually (eventually_ge_atTop 1)
  have hev_mid1 : ∀ᶠ n : ℕ in atTop, (τ_seq n : ℝ) / (n : ℝ) < (τ + z₀) / 2 :=
    hτ.eventually (eventually_lt_nhds (by linarith))
  have hev_mid2 : ∀ᶠ n : ℕ in atTop, (τ + z₀) / 2 < (Z n : ℝ) / (n : ℝ) :=
    hZ.eventually (eventually_gt_nhds (by linarith))
  have hev_le : ∀ᶠ n : ℕ in atTop, τ_seq n ≤ Z n := by
    filter_upwards [hev_mid1, hev_mid2, eventually_ge_atTop (1 : ℕ)] with n h1 h2 hn
    have hlt : (τ_seq n : ℝ) < (Z n : ℝ) :=
      (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp (h1.trans h2)
    exact_mod_cast hlt.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_lim h_high_lim ?_ ?_
  · filter_upwards [hev_le] with n hle
    exact log_div_le_pureDeathClearingTime hle hμ
  · filter_upwards [hev_τ1, hev_le] with n h1 hle
    exact pureDeathClearingTime_le_log_div (by exact_mod_cast h1) hle hμ

end PureDeathQueue

section MM1BusyPeriod

/-- Extended expected busy period $\widehat{E}_{\mathrm{busy}}(\lambda, \mu) \in [0, \infty]$
initiated by a single customer in an $M/M/1$ queue with arrival rate $\lambda$ and service rate
$\mu$: equal to $\frac{1}{\mu - \lambda}$ when $\lambda < \mu$ and $\infty$ when $\lambda \ge
\mu$. -/
noncomputable def mm1ENNRealMeanBusyPeriod (lam mu : ℝ) : ℝ≥0∞ :=
  if lam < mu then ENNReal.ofReal (1 / (mu - lam)) else ⊤

/-- Definitional evaluation of `ProbabilityTheory.mm1ENNRealMeanBusyPeriod`. -/
@[simp, grind =] lemma mm1ENNRealMeanBusyPeriod_apply (lam mu : ℝ) :
    mm1ENNRealMeanBusyPeriod lam mu =
      if lam < mu then ENNReal.ofReal (1 / (mu - lam)) else ⊤ := rfl

/-- Evaluation of `ProbabilityTheory.mm1ENNRealMeanBusyPeriod` in the subcritical regime
$\lambda < \mu$. -/
lemma mm1ENNRealMeanBusyPeriod_of_lt {lam mu : ℝ} (h : lam < mu) :
    mm1ENNRealMeanBusyPeriod lam mu = ENNReal.ofReal (1 / (mu - lam)) := by simp [h]

/-- Divergence of `ProbabilityTheory.mm1ENNRealMeanBusyPeriod` to $\infty$ when $\mu \le \lambda$.
-/
lemma mm1ENNRealMeanBusyPeriod_of_le {lam mu : ℝ} (h : mu ≤ lam) :
    mm1ENNRealMeanBusyPeriod lam mu = ⊤ := by simp [not_lt.mpr h]

/-- Real-valued subcritical expected busy period $E_{\mathrm{busy}}(\lambda, \mu)$ initiated by a
single customer in an $M/M/1$ queue with arrival rate $\lambda$ and service rate $\mu$: equal to
$\frac{1}{\mu - \lambda}$ in the subcritical regime $\lambda < \mu$ and $0$ when $\lambda \ge
\mu$. -/
noncomputable def mm1MeanBusyPeriod (lam mu : ℝ) : ℝ := if lam < mu then 1 / (mu - lam) else 0

/-- Definitional evaluation of `ProbabilityTheory.mm1MeanBusyPeriod`. -/
@[simp, grind =] lemma mm1MeanBusyPeriod_apply (lam mu : ℝ) :
    mm1MeanBusyPeriod lam mu = if lam < mu then 1 / (mu - lam) else 0 := rfl

/-- Evaluation of `ProbabilityTheory.mm1MeanBusyPeriod` in the subcritical regime
$\lambda < \mu$. -/
lemma mm1MeanBusyPeriod_of_lt {lam mu : ℝ} (h : lam < mu) :
    mm1MeanBusyPeriod lam mu = 1 / (mu - lam) := by simp [h]

/-- Vanishing of the real projection `ProbabilityTheory.mm1MeanBusyPeriod` when $\mu \le \lambda$.
-/
lemma mm1MeanBusyPeriod_of_le {lam mu : ℝ} (h : mu ≤ lam) :
    mm1MeanBusyPeriod lam mu = 0 := by simp [not_lt.mpr h]

/-- For all $\lambda, \mu \in \mathbb{R}$, `ProbabilityTheory.mm1MeanBusyPeriod` is nonnegative.
-/
lemma mm1MeanBusyPeriod_nonneg (lam mu : ℝ) : 0 ≤ mm1MeanBusyPeriod lam mu := by
  by_cases h : lam < mu
  · rw [mm1MeanBusyPeriod_of_lt h]
    exact one_div_nonneg.mpr (sub_nonneg.mpr h.le)
  · rw [mm1MeanBusyPeriod_of_le (not_lt.mp h)]

/-- In the subcritical regime $\lambda < \mu$, `ProbabilityTheory.mm1MeanBusyPeriod` is strictly
positive. -/
lemma mm1MeanBusyPeriod_pos {lam mu : ℝ} (h : lam < mu) : 0 < mm1MeanBusyPeriod lam mu := by
  rw [mm1MeanBusyPeriod_of_lt h]
  exact one_div_pos.mpr (sub_pos.mpr h)

/-- Bridge identifying `ProbabilityTheory.mm1MeanBusyPeriod` as the real projection `.toReal` of
`ProbabilityTheory.mm1ENNRealMeanBusyPeriod`. -/
theorem toReal_mm1ENNRealMeanBusyPeriod (lam mu : ℝ) :
    (mm1ENNRealMeanBusyPeriod lam mu).toReal = mm1MeanBusyPeriod lam mu := by
  by_cases h : lam < mu
  · rw [mm1ENNRealMeanBusyPeriod_of_lt h, mm1MeanBusyPeriod_of_lt h]
    exact ENNReal.toReal_ofReal (one_div_nonneg.mpr (sub_nonneg.mpr h.le))
  · rw [mm1ENNRealMeanBusyPeriod_of_le (not_lt.mp h), mm1MeanBusyPeriod_of_le (not_lt.mp h)]
    simp

/-- For all $\lambda, \mu \in \mathbb{R}$ and $k \in \mathbb{N}$, the linear hitting-time profile
$h^*(k) = k\,E_{\mathrm{busy}}(\lambda, \mu)$ is nonnegative. -/
theorem mul_mm1MeanBusyPeriod_nonneg (lam mu : ℝ) (k : ℕ) :
    0 ≤ (k : ℝ) * mm1MeanBusyPeriod lam mu :=
  mul_nonneg (Nat.cast_nonneg k) (mm1MeanBusyPeriod_nonneg lam mu)

/-- Extended first-step renewal identity in $[0, \infty]$: for all $\lambda \ge 0$ and $\mu > 0$,
$(\lambda + \mu)\,\widehat{E}_{\mathrm{busy}}(\lambda, \mu) = 1 +
2\lambda\,\widehat{E}_{\mathrm{busy}}(\lambda, \mu)$. -/
theorem mm1ENNRealMeanBusyPeriod_first_step_renewal {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ENNReal.ofReal (lam + mu) * mm1ENNRealMeanBusyPeriod lam mu =
      1 + 2 * ENNReal.ofReal lam * mm1ENNRealMeanBusyPeriod lam mu := by
  by_cases hlt : lam < mu
  · rw [mm1ENNRealMeanBusyPeriod_of_lt hlt]
    have hpos : 0 < 1 / (mu - lam) := one_div_pos.mpr (sub_pos.mpr hlt)
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
    rw [h2, h1, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    congr 1
    have hsub : mu - lam ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hsub]; ring
  · rw [mm1ENNRealMeanBusyPeriod_of_le (not_lt.mp hlt)]
    have hlam_pos : 0 < lam := hmu.trans_le (not_lt.mp hlt)
    have hsum_ne : ENNReal.ofReal (lam + mu) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have h2lam_ne : 2 * ENNReal.ofReal lam ≠ 0 :=
      mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr hlam_pos).ne'
    rw [ENNReal.mul_top hsum_ne, ENNReal.mul_top h2lam_ne]
    simp

/-- Minimality in $[0, \infty]$ of `ProbabilityTheory.mm1ENNRealMeanBusyPeriod` among solutions of
the first-step renewal inequality $1 + 2\lambda b \le (\lambda + \mu)b$ when $\lambda \ge 0$ and
$\mu > 0$. -/
theorem mm1ENNRealMeanBusyPeriod_le_of_first_step_renewal {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) {b : ℝ≥0∞}
    (hb : 1 + 2 * ENNReal.ofReal lam * b ≤ ENNReal.ofReal (lam + mu) * b) :
    mm1ENNRealMeanBusyPeriod lam mu ≤ b := by
  by_cases htop : b = ⊤
  · rw [htop]
    exact le_top
  · have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal htop).symm
    have hreal : 1 + 2 * lam * b.toReal ≤ (lam + mu) * b.toReal := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
      rw [hb_eq, h2, h1, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_mul (by linarith)] at hb
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) ENNReal.toReal_nonneg)).mp hb
    have hlt : lam < mu := by
      by_contra hge
      have hnp : (mu - lam) * b.toReal ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hge)) ENNReal.toReal_nonneg
      linarith
    rw [mm1ENNRealMeanBusyPeriod_of_lt hlt, hb_eq]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' (sub_pos.mpr hlt)).mpr (by linarith))

/-- Subcritical real first-step renewal identity for an $M/M/1$ busy period: when $\lambda < \mu$,
$(\lambda + \mu)\,E_{\mathrm{busy}}(\lambda, \mu) = 1 + 2\lambda\,E_{\mathrm{busy}}(\lambda,
\mu)$. -/
theorem mm1MeanBusyPeriod_first_step_renewal {lam mu : ℝ} (hlt : lam < mu) :
    (lam + mu) * mm1MeanBusyPeriod lam mu = 1 + 2 * lam * mm1MeanBusyPeriod lam mu := by
  have hsub : mu - lam ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [mm1MeanBusyPeriod_of_lt hlt]
  field_simp [hsub]; ring

/-- Unique subcritical real solution of the first-step renewal equation: when $\lambda < \mu$, a
real scalar $b \in \mathbb{R}$ satisfies $(\lambda + \mu)b = 1 + 2\lambda b$ if and only if $b =
E_{\mathrm{busy}}(\lambda, \mu)$. -/
theorem eq_mm1MeanBusyPeriod_iff_first_step_renewal {lam mu b : ℝ} (hlt : lam < mu) :
    b = mm1MeanBusyPeriod lam mu ↔ (lam + mu) * b = 1 + 2 * lam * b := by
  refine ⟨fun hb ↦ hb ▸ mm1MeanBusyPeriod_first_step_renewal hlt, fun hb ↦ ?_⟩
  have hdiff : (mu - lam) * b = 1 := by linarith
  rw [mm1MeanBusyPeriod_of_lt hlt, eq_div_iff (sub_pos.mpr hlt).ne']
  linarith

/-- Nonexistence of nonnegative real solutions to the first-step renewal equation in the critical
and supercritical regimes $\lambda \ge \mu$. -/
theorem not_exists_nonneg_first_step_renewal_of_le {lam mu : ℝ} (hle : mu ≤ lam) :
    ¬ ∃ b : ℝ, 0 ≤ b ∧ (lam + mu) * b = 1 + 2 * lam * b := by
  rintro ⟨b, hb, heq⟩
  have hnp : (mu - lam) * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hb
  linarith

/-- In the subcritical regime $\lambda < \mu$, the linear hitting-time profile $h^*(k) =
k\,E_{\mathrm{busy}}(\lambda, \mu)$ satisfies the multi-state birth-and-death hitting-time
equation $(\lambda + \mu)h^*(k) = 1 + \lambda h^*(k + 1) + \mu h^*(k - 1)$ for all $k \ge 1$. -/
theorem birth_death_hitting_eq_mul_mm1MeanBusyPeriod {lam mu : ℝ} (hlt : lam < mu) {k : ℕ}
    (hk : 1 ≤ k) :
    (lam + mu) * ((k : ℝ) * mm1MeanBusyPeriod lam mu) =
      1 + lam * (((k + 1 : ℕ) : ℝ) * mm1MeanBusyPeriod lam mu) +
        mu * (((k - 1 : ℕ) : ℝ) * mm1MeanBusyPeriod lam mu) := by
  have hren := mm1MeanBusyPeriod_first_step_renewal hlt
  rw [Nat.cast_sub hk]
  push_cast
  linear_combination hren

private lemma birth_death_hitting_step_eq {lam mu : ℝ} (hlt : lam < mu) {h : ℕ → ℝ}
    (heq : ∀ k : ℕ, 1 ≤ k → (lam + mu) * h k = 1 + lam * h (k + 1) + mu * h (k - 1)) (m : ℕ) :
    lam * (h (m + 2) - h (m + 1) - mm1MeanBusyPeriod lam mu) =
      mu * (h (m + 1) - h m - mm1MeanBusyPeriod lam mu) := by
  have hb_def : (mu - lam) * mm1MeanBusyPeriod lam mu = 1 := by
    rw [mm1MeanBusyPeriod_of_lt hlt]
    exact mul_one_div_cancel (sub_pos.mpr hlt).ne'
  have hm := heq (m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at hm
  linear_combination -hm + hb_def

/-- Minimal nonnegative solution characterization of the multi-state birth-and-death hitting-time
equation: if $0 \le \lambda < \mu$ and $h : \mathbb{N} \to \mathbb{R}$ is any nonnegative function
satisfying $h(0) = 0$ and $(\lambda + \mu)h(k) = 1 + \lambda h(k + 1) + \mu h(k - 1)$ for all $k
\ge 1$, then $k\,E_{\mathrm{busy}}(\lambda, \mu) \le h(k)$ for every $k \in \mathbb{N}$. -/
theorem mul_mm1MeanBusyPeriod_le_of_birth_death_hitting_eq {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hlt : lam < mu) {h : ℕ → ℝ} (h0 : h 0 = 0) (hnn : ∀ k : ℕ, 0 ≤ h k)
    (heq : ∀ k : ℕ, 1 ≤ k → (lam + mu) * h k = 1 + lam * h (k + 1) + mu * h (k - 1)) (k : ℕ) :
    (k : ℝ) * mm1MeanBusyPeriod lam mu ≤ h k := by
  have hmu : 0 < mu := hlam.trans_lt hlt
  set b : ℝ := mm1MeanBusyPeriod lam mu
  have hstep := birth_death_hitting_step_eq hlt heq
  have h1_ge : b ≤ h 1 := by
    by_cases hlam0 : lam = 0
    · subst hlam0
      have hm := hstep 0
      rw [zero_mul, h0, sub_zero] at hm
      linarith [(mul_eq_zero.mp hm.symm).resolve_left hmu.ne']
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      set r : ℝ := mu / lam
      have hr_gt : 1 < r := (one_lt_div hlam_pos).mpr hlt
      have hpow : ∀ m : ℕ, h (m + 1) - h m - b = r ^ m * (h 1 - b) := by
        intro m
        induction m with
        | zero => simp [h0]
        | succ m ih =>
          have hdiv : h (m + 2) - h (m + 1) - b = r * (h (m + 1) - h m - b) := by
            rw [eq_comm, mul_comm r, ← mul_div_assoc, div_eq_iff hlam_pos.ne']
            linarith [hstep m]
          rw [hdiv, ih, pow_succ']; ring
      by_contra hlt1
      push Not at hlt1
      have hc_pos : 0 < b - h 1 := sub_pos.mpr hlt1
      rcases (((tendsto_pow_atTop_atTop_of_one_lt hr_gt).atTop_mul_const hc_pos).eventually
        (eventually_ge_atTop (b + 1))).exists with ⟨M, hM⟩
      have hdec : ∀ N : ℕ, h (M + N) ≤ h M - (N : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          have hMN : r ^ M * (b - h 1) ≤ r ^ (M + N) * (b - h 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_gt.le (Nat.le_add_right M N)) hc_pos.le
          rw [← Nat.add_assoc]; push_cast; linarith [hpow (M + N)]
      obtain ⟨N, hN⟩ := exists_nat_gt (h M)
      linarith [hdec N, hnn (M + N)]
  have hdiff_ge : ∀ m : ℕ, b ≤ h (m + 1) - h m := by
    intro m
    induction m with
    | zero => linarith [h0]
    | succ m ih =>
      by_cases hlam0 : lam = 0
      · subst hlam0
        have hm1 := hstep (m + 1)
        rw [zero_mul] at hm1
        linarith [(mul_eq_zero.mp hm1.symm).resolve_left hmu.ne']
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
        have hnn_rhs : 0 ≤ mu * (h (m + 1) - h m - b) := mul_nonneg hmu.le (by linarith)
        rw [← hstep m] at hnn_rhs
        linarith [nonneg_of_mul_nonneg_right hnn_rhs hlam_pos]
  induction k with
  | zero => simp [hnn 0]
  | succ k ih => push_cast; linarith [hdiff_ge k]

/-- Minimal single-step hitting-time bound for a subcritical birth-and-death queue: if $0 \le
\lambda < \mu$ and $h : \mathbb{N} \to \mathbb{R}$ is any nonnegative function satisfying $h(0) =
0$ and $(\lambda + \mu)h(k) = 1 + \lambda h(k + 1) + \mu h(k - 1)$ for all $k \ge 1$, then
$E_{\mathrm{busy}}(\lambda, \mu) \le h(1)$. -/
theorem mm1MeanBusyPeriod_le_of_birth_death_hitting_eq {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hlt : lam < mu) {h : ℕ → ℝ} (h0 : h 0 = 0) (hnn : ∀ k : ℕ, 0 ≤ h k)
    (heq : ∀ k : ℕ, 1 ≤ k → (lam + mu) * h k = 1 + lam * h (k + 1) + mu * h (k - 1)) :
    mm1MeanBusyPeriod lam mu ≤ h 1 := by
  simpa using mul_mm1MeanBusyPeriod_le_of_birth_death_hitting_eq hlam hlt h0 hnn heq 1

end MM1BusyPeriod

section TwoSidedBirthDeath

/-- Infinitesimal generator $\mathcal{L}_{\lambda, \mu}$ of a general state-dependent
birth-and-death process on $\mathbb{Z}$ with birth rate $\lambda : \mathbb{Z} \to \mathbb{R}$ and
death rate function $\mu : \mathbb{Z} \to \mathbb{R}$, acting on $f : \mathbb{Z} \to \mathbb{R}$
by $(\mathcal{L}_{\lambda, \mu} f)(m) = \lambda(m)(f(m + 1) - f(m)) + \mu(m)(f(m - 1) - f(m))$. -/
def intBirthDeathGen (lam mu : ℤ → ℝ) (f : ℤ → ℝ) (m : ℤ) : ℝ :=
  lam m * (f (m + 1) - f m) + mu m * (f (m - 1) - f m)

/-- Definitional evaluation of `ProbabilityTheory.intBirthDeathGen` at state $m \in \mathbb{Z}$. -/
@[simp, grind =] lemma intBirthDeathGen_apply (lam mu : ℤ → ℝ) (f : ℤ → ℝ) (m : ℤ) :
    intBirthDeathGen lam mu f m = lam m * (f (m + 1) - f m) + mu m * (f (m - 1) - f m) := rfl

/-- The state-dependent birth-and-death generator vanishes on constant observables. -/
lemma intBirthDeathGen_const (lam mu : ℤ → ℝ) (c : ℝ) (m : ℤ) :
    intBirthDeathGen lam mu (fun _ ↦ c) m = 0 := by simp

/-- Pointwise additivity of `ProbabilityTheory.intBirthDeathGen` in the observable. -/
lemma intBirthDeathGen_add (lam mu : ℤ → ℝ) (f g : ℤ → ℝ) (m : ℤ) :
    intBirthDeathGen lam mu (f + g) m =
      intBirthDeathGen lam mu f m + intBirthDeathGen lam mu g m := by
  simp only [intBirthDeathGen_apply, Pi.add_apply]
  ring

/-- Pointwise homogeneity of `ProbabilityTheory.intBirthDeathGen` under scalar multiplication. -/
lemma intBirthDeathGen_smul (lam mu : ℤ → ℝ) (c : ℝ) (f : ℤ → ℝ) (m : ℤ) :
    intBirthDeathGen lam mu (c • f) m = c * intBirthDeathGen lam mu f m := by
  simp only [intBirthDeathGen_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Coordinate drift identity $(\mathcal{L}_{\lambda, \mu} \mathrm{id})(m) = \lambda(m) - \mu(m)$
on $\mathbb{Z}$. -/
@[grind =] theorem intBirthDeathGen_intCast (lam mu : ℤ → ℝ) (m : ℤ) :
    intBirthDeathGen lam mu (fun n : ℤ ↦ (n : ℝ)) m = lam m - mu m := by
  rw [intBirthDeathGen_apply]
  push_cast; ring

/-- Piecewise-constant birth rate on $\mathbb{Z}$, equal to $\lambda^+$ on $\{m \in \mathbb{Z} : m
> 0\}$ and $\lambda^-$ on $\{m \in \mathbb{Z} : m \le 0\}$. -/
def twoSidedBirthRate (lamPos lamNeg : ℝ) (m : ℤ) : ℝ := if 0 < m then lamPos else lamNeg

/-- Definitional evaluation of `ProbabilityTheory.twoSidedBirthRate`. -/
@[simp, grind =] lemma twoSidedBirthRate_apply (lamPos lamNeg : ℝ) (m : ℤ) :
    twoSidedBirthRate lamPos lamNeg m = if 0 < m then lamPos else lamNeg := rfl

/-- Evaluation of `ProbabilityTheory.twoSidedBirthRate` on $\{m \in \mathbb{Z} : m > 0\}$. -/
lemma twoSidedBirthRate_of_pos (lamPos lamNeg : ℝ) {m : ℤ} (hm : 0 < m) :
    twoSidedBirthRate lamPos lamNeg m = lamPos := by simp [hm]

/-- Evaluation of `ProbabilityTheory.twoSidedBirthRate` on $\{m \in \mathbb{Z} : m \le 0\}$. -/
lemma twoSidedBirthRate_of_nonpos (lamPos lamNeg : ℝ) {m : ℤ} (hm : m ≤ 0) :
    twoSidedBirthRate lamPos lamNeg m = lamNeg := by simp [not_lt.mpr hm]

/-- Piecewise-constant death rate on $\mathbb{Z}$, equal to $\mu^+$ on $\{m \in \mathbb{Z} : m >
0\}$ and $\mu^-$ on $\{m \in \mathbb{Z} : m \le 0\}$. -/
def twoSidedDeathRate (muPos muNeg : ℝ) (m : ℤ) : ℝ := if 0 < m then muPos else muNeg

/-- Definitional evaluation of `ProbabilityTheory.twoSidedDeathRate`. -/
@[simp, grind =] lemma twoSidedDeathRate_apply (muPos muNeg : ℝ) (m : ℤ) :
    twoSidedDeathRate muPos muNeg m = if 0 < m then muPos else muNeg := rfl

/-- Evaluation of `ProbabilityTheory.twoSidedDeathRate` on $\{m \in \mathbb{Z} : m > 0\}$. -/
lemma twoSidedDeathRate_of_pos (muPos muNeg : ℝ) {m : ℤ} (hm : 0 < m) :
    twoSidedDeathRate muPos muNeg m = muPos := by simp [hm]

/-- Evaluation of `ProbabilityTheory.twoSidedDeathRate` on $\{m \in \mathbb{Z} : m \le 0\}$. -/
lemma twoSidedDeathRate_of_nonpos (muPos muNeg : ℝ) {m : ℤ} (hm : m ≤ 0) :
    twoSidedDeathRate muPos muNeg m = muNeg := by simp [not_lt.mpr hm]

/-- Infinitesimal generator $\mathcal{L}_{\lambda^+, \mu^+, \lambda^-, \mu^-}$ of the two-sided
piecewise-constant birth-and-death process on $\mathbb{Z}$ with positive-half-line rates
$(\lambda^+, \mu^+)$ and non-positive-half-line rates $(\lambda^-, \mu^-)$. -/
def twoSidedBirthDeathGen (lamPos muPos lamNeg muNeg : ℝ) (f : ℤ → ℝ) (m : ℤ) : ℝ :=
  intBirthDeathGen (twoSidedBirthRate lamPos lamNeg) (twoSidedDeathRate muPos muNeg) f m

/-- Definitional evaluation of `ProbabilityTheory.twoSidedBirthDeathGen`. -/
@[simp, grind =]
lemma twoSidedBirthDeathGen_apply (lamPos muPos lamNeg muNeg : ℝ) (f : ℤ → ℝ) (m : ℤ) :
    twoSidedBirthDeathGen lamPos muPos lamNeg muNeg f m =
      intBirthDeathGen (twoSidedBirthRate lamPos lamNeg) (twoSidedDeathRate muPos muNeg) f m := rfl

/-- The two-sided piecewise-constant generator vanishes on constant observables. -/
lemma twoSidedBirthDeathGen_const (lamPos muPos lamNeg muNeg c : ℝ) (m : ℤ) :
    twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (fun _ ↦ c) m = 0 := by simp

/-- Pointwise additivity of `ProbabilityTheory.twoSidedBirthDeathGen` in the observable. -/
lemma twoSidedBirthDeathGen_add (lamPos muPos lamNeg muNeg : ℝ) (f g : ℤ → ℝ) (m : ℤ) :
    twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (f + g) m =
      twoSidedBirthDeathGen lamPos muPos lamNeg muNeg f m +
        twoSidedBirthDeathGen lamPos muPos lamNeg muNeg g m :=
  intBirthDeathGen_add _ _ f g m

/-- Pointwise homogeneity of `ProbabilityTheory.twoSidedBirthDeathGen` under scalar
multiplication. -/
lemma twoSidedBirthDeathGen_smul (lamPos muPos lamNeg muNeg c : ℝ) (f : ℤ → ℝ) (m : ℤ) :
    twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (c • f) m =
      c * twoSidedBirthDeathGen lamPos muPos lamNeg muNeg f m :=
  intBirthDeathGen_smul _ _ c f m

/-- On $\{m \in \mathbb{Z} : m > 0\}$, the generator drift of $n \mapsto (n : \mathbb{R})$ under
`ProbabilityTheory.twoSidedBirthDeathGen` equals $\lambda^+ - \mu^+$. -/
theorem twoSidedBirthDeathGen_intCast_of_pos (lamPos muPos lamNeg muNeg : ℝ) {m : ℤ} (hm : 0 < m) :
    twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (fun n : ℤ ↦ (n : ℝ)) m = lamPos - muPos := by
  rw [twoSidedBirthDeathGen_apply, intBirthDeathGen_intCast, twoSidedBirthRate_of_pos _ _ hm,
    twoSidedDeathRate_of_pos _ _ hm]

/-- On $\{m \in \mathbb{Z} : m \le 0\}$, the generator drift of $n \mapsto (n : \mathbb{R})$ under
`ProbabilityTheory.twoSidedBirthDeathGen` equals $\lambda^- - \mu^-$. -/
theorem twoSidedBirthDeathGen_intCast_of_nonpos (lamPos muPos lamNeg muNeg : ℝ) {m : ℤ}
    (hm : m ≤ 0) :
    twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (fun n : ℤ ↦ (n : ℝ)) m = lamNeg - muNeg := by
  rw [twoSidedBirthDeathGen_apply, intBirthDeathGen_intCast, twoSidedBirthRate_of_nonpos _ _ hm,
    twoSidedDeathRate_of_nonpos _ _ hm]

/-- Ergodicity (two-sided inward drift) condition $\lambda^+ - \mu^+ < 0 < \lambda^- - \mu^-$ for
a piecewise-constant birth-and-death process on $\mathbb{Z}$. -/
def IsTwoSidedErgodic (lamPos muPos lamNeg muNeg : ℝ) : Prop :=
  lamPos - muPos < 0 ∧ 0 < lamNeg - muNeg

/-- Definitional characterization of `ProbabilityTheory.IsTwoSidedErgodic`. -/
@[simp, grind =] lemma isTwoSidedErgodic_iff {lamPos muPos lamNeg muNeg : ℝ} :
    IsTwoSidedErgodic lamPos muPos lamNeg muNeg ↔ lamPos - muPos < 0 ∧ 0 < lamNeg - muNeg :=
  Iff.rfl

/-- Generator-drift characterization of `ProbabilityTheory.IsTwoSidedErgodic` on $\mathbb{Z}$:
$(\lambda^+, \mu^+, \lambda^-, \mu^-)$ is ergodic if and only if $(\mathcal{L}_{\lambda^+, \mu^+,
\lambda^-, \mu^-} \mathrm{id})(m) < 0$ for all $m > 0$ and $(\mathcal{L}_{\lambda^+, \mu^+,
\lambda^-, \mu^-} \mathrm{id})(m) > 0$ for all $m \le 0$. -/
theorem isTwoSidedErgodic_iff_twoSidedBirthDeathGen_intCast (lamPos muPos lamNeg muNeg : ℝ) :
    IsTwoSidedErgodic lamPos muPos lamNeg muNeg ↔
      (∀ m : ℤ, 0 < m →
        twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (fun n : ℤ ↦ (n : ℝ)) m < 0) ∧
      (∀ m : ℤ, m ≤ 0 →
        0 < twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (fun n : ℤ ↦ (n : ℝ)) m) := by
  rw [isTwoSidedErgodic_iff]
  refine ⟨fun ⟨hp, hn⟩ ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩, fun ⟨hp, hn⟩ ↦ ⟨?_, ?_⟩⟩
  · rwa [twoSidedBirthDeathGen_intCast_of_pos _ _ _ _ hm]
  · rwa [twoSidedBirthDeathGen_intCast_of_nonpos _ _ _ _ hm]
  · have h1 := hp 1 Int.zero_lt_one
    rwa [twoSidedBirthDeathGen_intCast_of_pos _ _ _ _ Int.zero_lt_one] at h1
  · have h0 := hn 0 (le_refl 0)
    rwa [twoSidedBirthDeathGen_intCast_of_nonpos _ _ _ _ (le_refl 0)] at h0

/-- Non-vacuity witness: there exist strictly positive rates $\lambda^+, \mu^+, \lambda^-, \mu^- >
0$ satisfying `ProbabilityTheory.IsTwoSidedErgodic`. -/
theorem exists_pos_rates_isTwoSidedErgodic :
    ∃ lamPos > (0 : ℝ), ∃ muPos > (0 : ℝ), ∃ lamNeg > (0 : ℝ), ∃ muNeg > (0 : ℝ),
      IsTwoSidedErgodic lamPos muPos lamNeg muNeg :=
  ⟨1, by norm_num, 2, by norm_num, 2, by norm_num, 1, by norm_num, by norm_num⟩

/-- Non-tautology witness: there exist strictly positive rates $\lambda^+, \mu^+, \lambda^-, \mu^-
> 0$ not satisfying `ProbabilityTheory.IsTwoSidedErgodic`. -/
theorem exists_pos_rates_not_isTwoSidedErgodic :
    ∃ lamPos > (0 : ℝ), ∃ muPos > (0 : ℝ), ∃ lamNeg > (0 : ℝ), ∃ muNeg > (0 : ℝ),
      ¬ IsTwoSidedErgodic lamPos muPos lamNeg muNeg :=
  ⟨2, by norm_num, 1, by norm_num, 1, by norm_num, 2, by norm_num, by norm_num⟩

/-- Expected hitting-time potential $h^{+*}_{\lambda^+, \mu^+} : \mathbb{Z} \to \mathbb{R}$ of the
non-positive half-line $\{m \in \mathbb{Z} : m \le 0\}$, equal to $m\,E_{\mathrm{busy}}(\lambda^+,
\mu^+)$ for $m > 0$ and $0$ for $m \le 0$. -/
noncomputable def twoSidedPosPotential (lamPos muPos : ℝ) (m : ℤ) : ℝ :=
  if 0 < m then (m : ℝ) * mm1MeanBusyPeriod lamPos muPos else 0

/-- Definitional evaluation of `ProbabilityTheory.twoSidedPosPotential`. -/
@[simp, grind =] lemma twoSidedPosPotential_apply (lamPos muPos : ℝ) (m : ℤ) :
    twoSidedPosPotential lamPos muPos m =
      if 0 < m then (m : ℝ) * mm1MeanBusyPeriod lamPos muPos else 0 := rfl

/-- Linear formula for `ProbabilityTheory.twoSidedPosPotential` on $\{m \in \mathbb{Z} : m \ge 0\}$.
-/
lemma twoSidedPosPotential_of_nonneg (lamPos muPos : ℝ) {m : ℤ} (hm : 0 ≤ m) :
    twoSidedPosPotential lamPos muPos m = (m : ℝ) * mm1MeanBusyPeriod lamPos muPos := by
  rw [twoSidedPosPotential_apply]
  rcases eq_or_lt_of_le hm with rfl | hpos
  · simp
  · simp [hpos]

/-- Evaluation of `ProbabilityTheory.twoSidedPosPotential` at state $1$. -/
lemma twoSidedPosPotential_one (lamPos muPos : ℝ) :
    twoSidedPosPotential lamPos muPos 1 = mm1MeanBusyPeriod lamPos muPos := by simp

/-- When $\lambda^+ - \mu^+ < 0$, the positive-excursion potential
`ProbabilityTheory.twoSidedPosPotential` solves the Poisson hitting-time equation
$(\mathcal{L}_{\lambda^+, \mu^+, \lambda^-, \mu^-} h^{+*}_{\lambda^+, \mu^+})(m) = -1$ on $\{m \in
\mathbb{Z} : m > 0\}$. -/
theorem twoSidedBirthDeathGen_twoSidedPosPotential_of_pos {lamPos muPos : ℝ} (lamNeg muNeg : ℝ)
    (hd : lamPos - muPos < 0) {m : ℤ} (hm : 0 < m) :
    twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (twoSidedPosPotential lamPos muPos) m = -1 := by
  have hm0 : 0 ≤ m := hm.le
  have hm1 : 0 ≤ m + 1 := by omega
  have hm_sub : 0 ≤ m - 1 := by omega
  have hlt : lamPos < muPos := sub_neg.mp hd
  rw [twoSidedBirthDeathGen_apply, intBirthDeathGen_apply, twoSidedBirthRate_of_pos _ _ hm,
    twoSidedDeathRate_of_pos _ _ hm, twoSidedPosPotential_of_nonneg _ _ hm1,
    twoSidedPosPotential_of_nonneg _ _ hm0, twoSidedPosPotential_of_nonneg _ _ hm_sub,
    mm1MeanBusyPeriod_of_lt hlt]
  have hsub : muPos - lamPos ≠ 0 := (sub_pos.mpr hlt).ne'
  push_cast
  field_simp [hsub]; ring

/-- Minimality of `ProbabilityTheory.twoSidedPosPotential` among nonnegative solutions on $\{m \in
\mathbb{Z} : m \ge 0\}$ of the positive-half-line Poisson hitting equation: if $0 \le \lambda^+$,
$\lambda^+ - \mu^+ < 0$, $h(0) = 0$, $h(m) \ge 0$ for $m \ge 0$, and $(\mathcal{L}_{\lambda^+,
\mu^+, \lambda^-, \mu^-} h)(m) = -1$ for all $m > 0$, then $h^{+*}_{\lambda^+, \mu^+}(m) \le h(m)$
for every $m \ge 0$. -/
theorem twoSidedPosPotential_le_of_twoSidedBirthDeathGen_eq_neg_one {lamPos muPos lamNeg muNeg : ℝ}
    (hlam : 0 ≤ lamPos) (hd : lamPos - muPos < 0) {h : ℤ → ℝ} (h0 : h 0 = 0)
    (hnn : ∀ m : ℤ, 0 ≤ m → 0 ≤ h m)
    (hgen : ∀ m : ℤ, 0 < m → twoSidedBirthDeathGen lamPos muPos lamNeg muNeg h m = -1)
    {m : ℤ} (hm : 0 ≤ m) :
    twoSidedPosPotential lamPos muPos m ≤ h m := by
  let hNat : ℕ → ℝ := fun k ↦ h (k : ℤ)
  have heq : ∀ k : ℕ, 1 ≤ k →
      (lamPos + muPos) * hNat k = 1 + lamPos * hNat (k + 1) + muPos * hNat (k - 1) := by
    intro k hk
    have hk_pos : 0 < (k : ℤ) := by omega
    have hg := hgen (k : ℤ) hk_pos
    rw [twoSidedBirthDeathGen_apply, intBirthDeathGen_apply, twoSidedBirthRate_of_pos _ _ hk_pos,
      twoSidedDeathRate_of_pos _ _ hk_pos] at hg
    have hkp1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_add_one k
    have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk
    dsimp only [hNat]
    rw [hkp1, hkm1]
    linarith
  lift m to ℕ using hm
  rw [twoSidedPosPotential_of_nonneg _ _ (Int.natCast_nonneg m), Int.cast_natCast]
  exact mul_mm1MeanBusyPeriod_le_of_birth_death_hitting_eq hlam (sub_neg.mp hd) h0
    (fun k ↦ hnn k (Int.natCast_nonneg k)) heq m

/-- Expected hitting-time potential $h^{-*}_{\lambda^-, \mu^-} : \mathbb{Z} \to \mathbb{R}$ of the
positive half-line $\{m \in \mathbb{Z} : m > 0\}$, equal to $(1 - m)\,E_{\mathrm{busy}}(\mu^-,
\lambda^-)$ for $m \le 0$ and $0$ for $m > 0$. -/
noncomputable def twoSidedNegPotential (lamNeg muNeg : ℝ) (m : ℤ) : ℝ :=
  if m ≤ 0 then ((1 - m : ℤ) : ℝ) * mm1MeanBusyPeriod muNeg lamNeg else 0

/-- Definitional evaluation of `ProbabilityTheory.twoSidedNegPotential`. -/
@[simp, grind =] lemma twoSidedNegPotential_apply (lamNeg muNeg : ℝ) (m : ℤ) :
    twoSidedNegPotential lamNeg muNeg m =
      if m ≤ 0 then ((1 - m : ℤ) : ℝ) * mm1MeanBusyPeriod muNeg lamNeg else 0 := rfl

/-- Linear formula for `ProbabilityTheory.twoSidedNegPotential` on $\{m \in \mathbb{Z} : m \le 1\}$.
-/
lemma twoSidedNegPotential_of_le_one (lamNeg muNeg : ℝ) {m : ℤ} (hm : m ≤ 1) :
    twoSidedNegPotential lamNeg muNeg m = (1 - (m : ℝ)) * mm1MeanBusyPeriod muNeg lamNeg := by
  rw [twoSidedNegPotential_apply]
  by_cases hm0 : m ≤ 0
  · simp [hm0]
  · have hm1 : m = 1 := by omega
    subst hm1
    simp

/-- Evaluation of `ProbabilityTheory.twoSidedNegPotential` at state $0$. -/
lemma twoSidedNegPotential_zero (lamNeg muNeg : ℝ) :
    twoSidedNegPotential lamNeg muNeg 0 = mm1MeanBusyPeriod muNeg lamNeg := by simp

/-- When $\lambda^- - \mu^- > 0$, the non-positive-excursion potential
`ProbabilityTheory.twoSidedNegPotential` solves the Poisson hitting-time equation
$(\mathcal{L}_{\lambda^+, \mu^+, \lambda^-, \mu^-} h^{-*}_{\lambda^-, \mu^-})(m) = -1$ on $\{m \in
\mathbb{Z} : m \le 0\}$. -/
theorem twoSidedBirthDeathGen_twoSidedNegPotential_of_nonpos (lamPos muPos : ℝ)
    {lamNeg muNeg : ℝ} (hd : 0 < lamNeg - muNeg) {m : ℤ} (hm : m ≤ 0) :
    twoSidedBirthDeathGen lamPos muPos lamNeg muNeg (twoSidedNegPotential lamNeg muNeg) m = -1 := by
  have hm1 : m ≤ 1 := by omega
  have hmp1 : m + 1 ≤ 1 := by omega
  have hms1 : m - 1 ≤ 1 := by omega
  have hlt : muNeg < lamNeg := sub_pos.mp hd
  rw [twoSidedBirthDeathGen_apply, intBirthDeathGen_apply, twoSidedBirthRate_of_nonpos _ _ hm,
    twoSidedDeathRate_of_nonpos _ _ hm, twoSidedNegPotential_of_le_one _ _ hmp1,
    twoSidedNegPotential_of_le_one _ _ hm1, twoSidedNegPotential_of_le_one _ _ hms1,
    mm1MeanBusyPeriod_of_lt hlt]
  have hsub : lamNeg - muNeg ≠ 0 := hd.ne'
  push_cast
  field_simp [hsub]; ring

/-- Minimality of `ProbabilityTheory.twoSidedNegPotential` among nonnegative solutions on $\{m \in
\mathbb{Z} : m \le 1\}$ of the non-positive-half-line Poisson hitting equation: if $0 \le \mu^-$,
$\lambda^- - \mu^- > 0$, $h(1) = 0$, $h(m) \ge 0$ for $m \le 1$, and $(\mathcal{L}_{\lambda^+,
\mu^+, \lambda^-, \mu^-} h)(m) = -1$ for all $m \le 0$, then $h^{-*}_{\lambda^-, \mu^-}(m) \le
h(m)$ for every $m \le 1$. -/
theorem twoSidedNegPotential_le_of_twoSidedBirthDeathGen_eq_neg_one {lamPos muPos lamNeg muNeg : ℝ}
    (hmu : 0 ≤ muNeg) (hd : 0 < lamNeg - muNeg) {h : ℤ → ℝ} (h1 : h 1 = 0)
    (hnn : ∀ m : ℤ, m ≤ 1 → 0 ≤ h m)
    (hgen : ∀ m : ℤ, m ≤ 0 → twoSidedBirthDeathGen lamPos muPos lamNeg muNeg h m = -1)
    {m : ℤ} (hm : m ≤ 1) :
    twoSidedNegPotential lamNeg muNeg m ≤ h m := by
  let hNat : ℕ → ℝ := fun k ↦ h (1 - (k : ℤ))
  have heq : ∀ k : ℕ, 1 ≤ k →
      (muNeg + lamNeg) * hNat k = 1 + muNeg * hNat (k + 1) + lamNeg * hNat (k - 1) := by
    intro k hk
    have hk_np : 1 - (k : ℤ) ≤ 0 := by omega
    have hg := hgen (1 - (k : ℤ)) hk_np
    rw [twoSidedBirthDeathGen_apply, intBirthDeathGen_apply, twoSidedBirthRate_of_nonpos _ _ hk_np,
      twoSidedDeathRate_of_nonpos _ _ hk_np] at hg
    have hkp1 : 1 - ((k + 1 : ℕ) : ℤ) = 1 - (k : ℤ) - 1 := by omega
    have hkm1 : 1 - ((k - 1 : ℕ) : ℤ) = 1 - (k : ℤ) + 1 := by omega
    dsimp only [hNat]
    rw [hkp1, hkm1]
    linarith
  have hm_nn : 0 ≤ 1 - m := by omega
  lift (1 - m) to ℕ using hm_nn with k hk
  have hm_eq : m = 1 - (k : ℤ) := by omega
  rw [twoSidedNegPotential_of_le_one _ _ hm, hm_eq]
  have hcast : 1 - (1 - (k : ℝ)) = (k : ℝ) := by ring
  push_cast
  rw [hcast]
  exact mul_mm1MeanBusyPeriod_le_of_birth_death_hitting_eq hmu (sub_pos.mp hd)
    (by simp [h1]) (fun n ↦ hnn (1 - (n : ℤ)) (by omega)) heq k

/-- Alternating-renewal positive-half-line sharing probability $\pi^{\mathrm{erg}}(\lambda^+,
\mu^+, \lambda^-, \mu^-) = \frac{E_{\mathrm{busy}}(\lambda^+, \mu^+)}{E_{\mathrm{busy}}(\lambda^+,
\mu^+) + E_{\mathrm{busy}}(\mu^-, \lambda^-)}$ on $\mathbb{Z}$. -/
noncomputable def twoSidedErgodicPosProb (lamPos muPos lamNeg muNeg : ℝ) : ℝ :=
  mm1MeanBusyPeriod lamPos muPos /
    (mm1MeanBusyPeriod lamPos muPos + mm1MeanBusyPeriod muNeg lamNeg)

/-- Definitional evaluation of `ProbabilityTheory.twoSidedErgodicPosProb`. -/
@[simp, grind =] lemma twoSidedErgodicPosProb_apply (lamPos muPos lamNeg muNeg : ℝ) :
    twoSidedErgodicPosProb lamPos muPos lamNeg muNeg =
      mm1MeanBusyPeriod lamPos muPos /
        (mm1MeanBusyPeriod lamPos muPos + mm1MeanBusyPeriod muNeg lamNeg) := rfl

/-- Under `ProbabilityTheory.IsTwoSidedErgodic`, `ProbabilityTheory.twoSidedErgodicPosProb` is
strictly positive. -/
theorem twoSidedErgodicPosProb_pos {lamPos muPos lamNeg muNeg : ℝ}
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    0 < twoSidedErgodicPosProb lamPos muPos lamNeg muNeg := by
  have hp : 0 < mm1MeanBusyPeriod lamPos muPos := mm1MeanBusyPeriod_pos (sub_neg.mp hr.1)
  have hn : 0 < mm1MeanBusyPeriod muNeg lamNeg := mm1MeanBusyPeriod_pos (sub_pos.mp hr.2)
  rw [twoSidedErgodicPosProb_apply]
  positivity

/-- Under `ProbabilityTheory.IsTwoSidedErgodic`, `ProbabilityTheory.twoSidedErgodicPosProb` is
strictly less than $1$. -/
theorem twoSidedErgodicPosProb_lt_one {lamPos muPos lamNeg muNeg : ℝ}
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    twoSidedErgodicPosProb lamPos muPos lamNeg muNeg < 1 := by
  have hp : 0 < mm1MeanBusyPeriod lamPos muPos := mm1MeanBusyPeriod_pos (sub_neg.mp hr.1)
  have hn : 0 < mm1MeanBusyPeriod muNeg lamNeg := mm1MeanBusyPeriod_pos (sub_pos.mp hr.2)
  rw [twoSidedErgodicPosProb_apply, div_lt_one (add_pos hp hn)]
  linarith

/-- Under `ProbabilityTheory.IsTwoSidedErgodic`, the alternating-renewal positive-half-line
probability equals $\frac{\lambda^- - \mu^-}{(\lambda^- - \mu^-) - (\lambda^+ - \mu^+)}$. -/
theorem twoSidedErgodicPosProb_eq_div {lamPos muPos lamNeg muNeg : ℝ}
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    twoSidedErgodicPosProb lamPos muPos lamNeg muNeg =
      (lamNeg - muNeg) / ((lamNeg - muNeg) - (lamPos - muPos)) := by
  have hp : 0 < mm1MeanBusyPeriod lamPos muPos := mm1MeanBusyPeriod_pos (sub_neg.mp hr.1)
  have hn : 0 < mm1MeanBusyPeriod muNeg lamNeg := mm1MeanBusyPeriod_pos (sub_pos.mp hr.2)
  have hbp : mm1MeanBusyPeriod lamPos muPos = -1 / (lamPos - muPos) := by
    rw [mm1MeanBusyPeriod_of_lt (sub_neg.mp hr.1), ← neg_sub lamPos muPos, div_neg, neg_div]
  have hbn : mm1MeanBusyPeriod muNeg lamNeg = 1 / (lamNeg - muNeg) :=
    mm1MeanBusyPeriod_of_lt (sub_pos.mp hr.2)
  rw [twoSidedErgodicPosProb_apply,
    div_eq_div_iff (add_pos hp hn).ne' (sub_pos.mpr (hr.1.trans hr.2)).ne', hbp, hbn]
  set dp : ℝ := lamPos - muPos
  set dn : ℝ := lamNeg - muNeg
  calc (-1 / dp) * (dn - dp)
      = -(dn / dp) + dp / dp := by ring
    _ = -(dn / dp) + 1 := by rw [div_self hr.1.ne]
    _ = -(dn / dp) + dn / dn := by rw [div_self hr.2.ne']
    _ = dn * (-1 / dp + 1 / dn) := by ring

/-- Full boundary positive-half-line probability $\pi(\lambda^+, \mu^+, \lambda^-, \mu^-)$: equal
to $1$ when $\lambda^+ - \mu^+ \ge 0$, $0$ when $\lambda^+ - \mu^+ < 0$ and $\lambda^- - \mu^- \le
0$, and `ProbabilityTheory.twoSidedErgodicPosProb` when $\lambda^+ - \mu^+ < 0 < \lambda^- -
\mu^-$. -/
noncomputable def twoSidedBoundaryPosProb (lamPos muPos lamNeg muNeg : ℝ) : ℝ :=
  if 0 ≤ lamPos - muPos then 1
  else if lamNeg - muNeg ≤ 0 then 0
  else twoSidedErgodicPosProb lamPos muPos lamNeg muNeg

/-- Definitional evaluation of `ProbabilityTheory.twoSidedBoundaryPosProb`. -/
@[simp, grind =] lemma twoSidedBoundaryPosProb_apply (lamPos muPos lamNeg muNeg : ℝ) :
    twoSidedBoundaryPosProb lamPos muPos lamNeg muNeg =
      if 0 ≤ lamPos - muPos then 1
      else if lamNeg - muNeg ≤ 0 then 0
      else twoSidedErgodicPosProb lamPos muPos lamNeg muNeg := rfl

/-- For all real rates $(\lambda^+, \mu^+, \lambda^-, \mu^-)$,
`ProbabilityTheory.twoSidedBoundaryPosProb` is nonnegative. -/
theorem twoSidedBoundaryPosProb_nonneg (lamPos muPos lamNeg muNeg : ℝ) :
    0 ≤ twoSidedBoundaryPosProb lamPos muPos lamNeg muNeg := by
  rw [twoSidedBoundaryPosProb_apply]
  split_ifs with hpos hneg
  · norm_num
  · rfl
  · exact (twoSidedErgodicPosProb_pos ⟨not_le.mp hpos, not_le.mp hneg⟩).le

/-- For all real rates $(\lambda^+, \mu^+, \lambda^-, \mu^-)$,
`ProbabilityTheory.twoSidedBoundaryPosProb` is at most $1$. -/
theorem twoSidedBoundaryPosProb_le_one (lamPos muPos lamNeg muNeg : ℝ) :
    twoSidedBoundaryPosProb lamPos muPos lamNeg muNeg ≤ 1 := by
  rw [twoSidedBoundaryPosProb_apply]
  split_ifs with hpos hneg
  · rfl
  · norm_num
  · exact (twoSidedErgodicPosProb_lt_one ⟨not_le.mp hpos, not_le.mp hneg⟩).le

/-- The full boundary positive-half-line probability lies strictly in $(0, 1)$ if and only if
`ProbabilityTheory.IsTwoSidedErgodic` holds. -/
theorem twoSidedBoundaryPosProb_mem_Ioo_iff_isTwoSidedErgodic (lamPos muPos lamNeg muNeg : ℝ) :
    twoSidedBoundaryPosProb lamPos muPos lamNeg muNeg ∈ Set.Ioo 0 1 ↔
      IsTwoSidedErgodic lamPos muPos lamNeg muNeg := by
  rw [Set.mem_Ioo, twoSidedBoundaryPosProb_apply]
  split_ifs with hpos hneg
  · exact ⟨fun h ↦ absurd h.2 (lt_irrefl 1), fun h ↦ absurd h.1 (not_lt_of_ge hpos)⟩
  · exact ⟨fun h ↦ absurd h.1 (lt_irrefl 0), fun h ↦ absurd h.2 (not_lt_of_ge hneg)⟩
  · have hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg := ⟨not_le.mp hpos, not_le.mp hneg⟩
    exact ⟨fun _ ↦ hr, fun _ ↦ ⟨twoSidedErgodicPosProb_pos hr, twoSidedErgodicPosProb_lt_one hr⟩⟩

end TwoSidedBirthDeath

end ProbabilityTheory
