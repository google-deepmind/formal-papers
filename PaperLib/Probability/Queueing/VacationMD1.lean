module

public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import PaperLib.Probability.Queueing.BatchWakeupMD1
public import PaperLib.Probability.Queueing.PollaczekKhinchin

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Classical, $M$-Threshold Startup, and Multiple-Vacation $M/D/1$ Queues

Specializes the embedded departure-epoch batch-wakeup $M/D/1$ Markov chain of
`PaperLib.Probability.Queueing.BatchWakeupMD1` to three classical initial batch-wakeup laws on
$\mathbb{N}_{\ge 1}$:

1. **Classical $M/D/1$ queue ($\nu = \delta_1$)**: `md1DepartureStationary`, stationary probability
   and invariance, empty-system atom $1 - r$, Pollaczek--Khinchin generating function, mean queue
   length $r + r^2 / (2(1 - r))$, and Little's law equivalence
   `md1_meanQueueLength_eq_mul_meanResponseTime` with `mg1StationaryWait`.
2. **$M$-threshold startup $M/D/1$ queue ($\nu = \delta_M$, $M \ge 1$)**: `thresholdMD1Step`,
   `thresholdMD1Trans`, `thresholdMD1Kernel`, `thresholdMD1Stationary`, empty-system probability
   $(1 - r)/M$, factored generating function, and mean queue length
   $r + r^2 / (2(1 - r)) + (M - 1)/2$.
3. **Multiple-vacation $M/D/1$ queue ($\nu = \mathrm{ZTP}(\alpha)$,
   $\alpha \in \mathbb{R}_{\ge 0}$)**: reuses `ztPoissonMeasure α` from `MixedZTPoisson.Basic` to
   specialize `batchWakeupMD1Stationary`, establishing `mvMD1Stationary`, Fuhrmann--Cooper
   factorization `pgf_mvMD1Stationary_eq_mul`, closed-form generating function
   `pgf_mvMD1Stationary_eq`, and mean queue length $r + r^2 / (2(1 - r)) + \alpha / 2$.

## Main declarations

- **Classical $M/D/1$ & Little's law**: `ProbabilityTheory.md1DepartureStationary`,
  `ProbabilityTheory.isProbabilityMeasure_md1DepartureStationary`,
  `ProbabilityTheory.invariant_md1DepartureStationary`,
  `ProbabilityTheory.md1DepartureStationary_real_singleton_zero`,
  `ProbabilityTheory.pgf_md1DepartureStationary_eq`,
  `ProbabilityTheory.integral_natCast_md1DepartureStationary`,
  `ProbabilityTheory.md1_meanQueueLength_eq_mul_meanResponseTime`,
  `ProbabilityTheory.md1_meanQueueLength_div_eq`.
- **$M$-threshold startup $M/D/1$**: `ProbabilityTheory.thresholdMD1Step`,
  `ProbabilityTheory.thresholdMD1Step_eq_max`, `ProbabilityTheory.thresholdMD1Trans`,
  `ProbabilityTheory.thresholdMD1Kernel`, `ProbabilityTheory.isMarkovKernel_thresholdMD1Kernel`,
  `ProbabilityTheory.thresholdMD1Stationary`,
  `ProbabilityTheory.isProbabilityMeasure_thresholdMD1Stationary`,
  `ProbabilityTheory.invariant_thresholdMD1Stationary`,
  `ProbabilityTheory.thresholdMD1Stationary_real_singleton_zero`,
  `ProbabilityTheory.pgf_thresholdMD1Stationary_mul_eq`,
  `ProbabilityTheory.pgf_thresholdMD1Stationary_eq`,
  `ProbabilityTheory.pgf_thresholdMD1Stationary_eq_mul_md1`,
  `ProbabilityTheory.integral_natCast_thresholdMD1Stationary`.
- **Multiple-vacation $M/D/1$**: `ProbabilityTheory.mvMD1Stationary`,
  `ProbabilityTheory.mvMD1Stationary_zero`,
  `ProbabilityTheory.isProbabilityMeasure_mvMD1Stationary`,
  `ProbabilityTheory.invariant_mvMD1Stationary`,
  `ProbabilityTheory.mvMD1Stationary_real_singleton_zero`,
  `ProbabilityTheory.pgf_mvMD1Stationary_eq_mul`,
  `ProbabilityTheory.pgf_mvMD1Stationary_eq`,
  `ProbabilityTheory.integral_natCast_mvMD1Stationary`,
  `ProbabilityTheory.integral_natCast_mvMD1Stationary_eq_div`.

## References

* Zhengru Fang, Jingjing Wang, Yong Ren, Zhu Han, H. Vincent Poor, et al., *Age of Information
  in Energy Harvesting Aided Massive Multiple Access Networks*, arXiv:2112.12326 (2021) (source
  licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory

private lemma one_sub_exp_neg_pos {α : ℝ} (hα : 0 < α) : 0 < 1 - Real.exp (-α) := by
  rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]; exact hα

private lemma exp_sub_one_pos {α : ℝ} (hα : 0 < α) : 0 < Real.exp α - 1 := by
  linarith [Real.add_one_lt_exp hα.ne']

private lemma integrable_natCast_pow_ztPoissonMeasure (α : ℝ≥0) (d : ℕ) :
    Integrable (fun b : ℕ ↦ (b : ℝ) ^ d) (ztPoissonMeasure α) := by
  have hmem : MemLp (fun b : ℕ ↦ (b : ℝ)) (d : ℕ) (ztPoissonMeasure α) :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp
      (by simpa using memLp_id_map_cast_ztPoissonMeasure α (d : ℝ≥0))
  exact hmem.integrable_norm_pow'.congr (ae_of_all _ fun b ↦ by
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg b)])

private lemma integrable_dirac_natCast_pow (M d : ℕ) :
    Integrable (fun b : ℕ ↦ (b : ℝ) ^ d) (Measure.dirac M) :=
  integrable_dirac (by simp)

private lemma dirac_singleton_zero_of_one_le {M : ℕ} (hM : 1 ≤ M) :
    (Measure.dirac M : Measure ℕ) {0} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
  simp [show M ≠ 0 by omega]

/-! ### 1. Classical $M/D/1$ Departure Specialization and Pollaczek–Khinchin Bridge -/

/-- The classical $M/D/1$ departure-epoch stationary distribution on `ℕ` with mean arrivals
`r : ℝ≥0` per service slot, obtained by specializing `batchWakeupMD1Stationary` to single-customer
wakeups `Measure.dirac 1`. -/
def md1DepartureStationary (r : ℝ≥0) : Measure ℕ :=
  batchWakeupMD1Stationary r (Measure.dirac 1)

/-- Definitional expansion of `ProbabilityTheory.md1DepartureStationary`. -/
theorem md1DepartureStationary_def (r : ℝ≥0) :
    md1DepartureStationary r = batchWakeupMD1Stationary r (Measure.dirac 1) := by rfl

/-- Evaluation of `ProbabilityTheory.md1DepartureStationary` on a measurable set `s`. -/
@[simp, grind =]
theorem md1DepartureStationary_apply (r : ℝ≥0) (s : Set ℕ) :
    md1DepartureStationary r s = batchWakeupMD1Stationary r (Measure.dirac 1) s := by rfl

/-- In the subcritical regime `0 < r < 1`, `md1DepartureStationary r` is a probability measure on
`ℕ`. -/
theorem isProbabilityMeasure_md1DepartureStationary (r : ℝ≥0) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) : IsProbabilityMeasure (md1DepartureStationary r) := by
  rw [md1DepartureStationary_def]
  exact isProbabilityMeasure_batchWakeupMD1Stationary r (Measure.dirac 1)
    (dirac_singleton_zero_of_one_le le_rfl)
    (by simpa only [pow_one] using integrable_dirac_natCast_pow 1 1) hr0 hr1

/-- For `0 < r < 1`, `md1DepartureStationary r` is invariant under
`batchWakeupMD1Kernel r (Measure.dirac 1)`. -/
theorem invariant_md1DepartureStationary (r : ℝ≥0) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    (batchWakeupMD1Kernel r (Measure.dirac 1)).Invariant (md1DepartureStationary r) := by
  rw [md1DepartureStationary_def]
  exact invariant_batchWakeupMD1Stationary r (Measure.dirac 1)
    (dirac_singleton_zero_of_one_le le_rfl)
    (by simpa only [pow_one] using integrable_dirac_natCast_pow 1 1) hr0 hr1

/-- For `0 < r < 1`, the stationary empty-system probability at departures of the classical $M/D/1$
queue is `(md1DepartureStationary r).real {0} = 1 - (r : ℝ)`. -/
theorem md1DepartureStationary_real_singleton_zero (r : ℝ≥0) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) : (md1DepartureStationary r).real {0} = 1 - (r : ℝ) := by
  rw [md1DepartureStationary_def, batchWakeupMD1Stationary_real_singleton_zero r (Measure.dirac 1)
    (dirac_singleton_zero_of_one_le le_rfl) (integrable_dirac_natCast_pow 1 2) hr0 hr1]
  simp

/-- Closed-form Pollaczek--Khinchin probability generating function of `md1DepartureStationary r`
for `0 < r < 1`, `|z| ≤ 1`, and `z ≠ 1`. -/
theorem pgf_md1DepartureStationary_eq (r : ℝ≥0) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1)
    {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (md1DepartureStationary r) z =
      ((1 - (r : ℝ)) * (1 - z) * Real.exp ((r : ℝ) * (z - 1))) /
        (Real.exp ((r : ℝ) * (z - 1)) - z) := by
  rw [md1DepartureStationary_def, pgf_batchWakeupMD1Stationary_eq r (Measure.dirac 1)
    (dirac_singleton_zero_of_one_le le_rfl) (integrable_dirac_natCast_pow 1 2) hr0 hr1 hz hz1]
  have hpgf : pgf id (Measure.dirac 1) z = z := by simp [pgf_def]
  simp [hpgf]

/-- Exact stationary mean departure-epoch queue length of the classical $M/D/1$ queue for
`0 < r < 1`: `∫ k, (k : ℝ) ∂md1DepartureStationary r = r + r ^ 2 / (2 * (1 - r))`. -/
theorem integral_natCast_md1DepartureStationary (r : ℝ≥0) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) :
    ∫ k : ℕ, (k : ℝ) ∂md1DepartureStationary r =
      (r : ℝ) + (r : ℝ) ^ 2 / (2 * (1 - (r : ℝ))) := by
  rw [md1DepartureStationary_def, integral_natCast_batchWakeupMD1Stationary r (Measure.dirac 1)
    (dirac_singleton_zero_of_one_le le_rfl) (integrable_dirac_natCast_pow 1 3) hr0 hr1,
    batchWakeupMD1MeanQueueLength_dirac_one]

/-- **Little's law / Pollaczek--Khinchin equivalence for $M/D/1$:** dividing the discrete-time
stationary mean departure-epoch queue length at `r = lam * d` by `lam` recovers the continuous-time
Pollaczek--Khinchin mean response time `(∫ w, w ∂mg1StationaryWait lam (Measure.dirac d)) +
∫ s, s ∂Measure.dirac d`. -/
theorem md1_meanQueueLength_eq_mul_meanResponseTime {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d)
    (hrho : lam * d < 1) :
    (∫ k : ℕ, (k : ℝ) ∂md1DepartureStationary ⟨lam * d, mul_nonneg hlam.le hd.le⟩) / lam =
      (∫ w, w ∂mg1StationaryWait lam (Measure.dirac d)) + (∫ s, s ∂Measure.dirac d) := by
  set r : ℝ≥0 := ⟨lam * d, mul_nonneg hlam.le hd.le⟩
  have hr_coe : (r : ℝ) = lam * d := rfl
  have hr0 : 0 < (r : ℝ) := hr_coe ▸ mul_pos hlam hd
  have hr1 : (r : ℝ) < 1 := hr_coe ▸ hrho
  rw [integral_natCast_md1DepartureStationary r hr0 hr1, hr_coe,
    integral_id_mg1StationaryWait_dirac hlam hd.le hrho]
  simp only [integral_dirac]
  have h1 : 1 - lam * d ≠ 0 := sub_ne_zero.mpr hrho.ne'
  field_simp [hlam.ne', h1]
  ring

/-- Explicit closed form for `(∫ k, (k : ℝ) ∂md1DepartureStationary ⟨lam * d, _⟩) / lam` when
`0 < lam`, `0 < d`, and `lam * d < 1`, matching `d + (lam * d) ^ 2 / (2 * lam * (1 - lam * d))`. -/
theorem md1_meanQueueLength_div_eq {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d)
    (hrho : lam * d < 1) :
    (∫ k : ℕ, (k : ℝ) ∂md1DepartureStationary ⟨lam * d, mul_nonneg hlam.le hd.le⟩) / lam =
      d + (lam * d) ^ 2 / (2 * lam * (1 - lam * d)) := by
  set r : ℝ≥0 := ⟨lam * d, mul_nonneg hlam.le hd.le⟩
  have hr_coe : (r : ℝ) = lam * d := rfl
  have hr0 : 0 < (r : ℝ) := hr_coe ▸ mul_pos hlam hd
  have hr1 : (r : ℝ) < 1 := hr_coe ▸ hrho
  rw [integral_natCast_md1DepartureStationary r hr0 hr1, hr_coe]
  have h1 : 1 - lam * d ≠ 0 := sub_ne_zero.mpr hrho.ne'
  field_simp [hlam.ne', h1]

/-! ### 2. $M$-Threshold Startup $M/D/1$ Queue ($\nu = \mathrm{Measure.dirac}\ M$, $M \ge 1$) -/

/-- One-step departure-epoch queue-length update for the $M$-threshold startup $M/D/1$ queue from
state `n` with `a` Poisson arrivals during service. -/
def thresholdMD1Step (M n a : ℕ) : ℕ := batchWakeupMD1Step n M a

/-- Definitional expansion of `ProbabilityTheory.thresholdMD1Step`. -/
theorem thresholdMD1Step_def (M n a : ℕ) :
    thresholdMD1Step M n a = batchWakeupMD1Step n M a := by rfl

/-- Evaluation of `thresholdMD1Step` from the empty state `0`. -/
@[simp, grind =]
theorem thresholdMD1Step_zero (M a : ℕ) : thresholdMD1Step M 0 a = M - 1 + a := by
  rw [thresholdMD1Step_def, batchWakeupMD1Step_zero]

/-- Evaluation of `thresholdMD1Step` from a positive state `m + 1`. -/
@[simp, grind =]
theorem thresholdMD1Step_succ (M m a : ℕ) : thresholdMD1Step M (m + 1) a = m + a := by
  rw [thresholdMD1Step_def, batchWakeupMD1Step_succ]

/-- Characterization of `thresholdMD1Step M n a` via `max` and an indicator at `n = 0`:
`thresholdMD1Step M n a = max n 0 + (if n = 0 then M else 0) - 1 + a`. -/
theorem thresholdMD1Step_eq_max (M n a : ℕ) :
    thresholdMD1Step M n a = max n 0 + (if n = 0 then M else 0) - 1 + a := by
  cases n with
  | zero => simp
  | succ m => simp

/-- One-step transition probability from state `n` to state `k` in the $M$-threshold startup
$M/D/1$ queue with mean slot arrivals `r`. -/
def thresholdMD1Trans (r : ℝ≥0) (M n k : ℕ) : ℝ :=
  batchWakeupMD1Trans r (Measure.dirac M) n k

/-- Definitional expansion of `ProbabilityTheory.thresholdMD1Trans`. -/
theorem thresholdMD1Trans_def (r : ℝ≥0) (M n k : ℕ) :
    thresholdMD1Trans r M n k = batchWakeupMD1Trans r (Measure.dirac M) n k := by rfl

/-- Transition probability from the empty state `0` to `k` under startup threshold `M ≥ 1`. -/
@[simp, grind =]
theorem thresholdMD1Trans_zero (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    thresholdMD1Trans r M 0 k =
      if k + 1 < M then 0 else (poissonMeasure r).real {k + 1 - M} := by
  rw [thresholdMD1Trans_def, batchWakeupMD1Trans_zero]
  have hterm (b : ℕ) :
      (Measure.dirac M : Measure ℕ).real {b} * (poissonMeasure r).real {k + 1 - b} =
        if b = M then (poissonMeasure r).real {k + 1 - M} else 0 := by
    by_cases hb : b = M
    · subst hb; simp
    · simp [Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton b), hb]
  simp_rw [hterm]
  split_ifs with hlt
  · exact Finset.sum_eq_zero fun b hb ↦ by
      rw [Finset.mem_Icc] at hb; exact ite_eq_right fun hbm ↦ by omega
  · have hmem : M ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨hM, by omega⟩
    rw [Finset.sum_eq_single M (fun b _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hmem h)]
    exact ite_eq_left rfl

/-- Transition probability from a positive state `m + 1` to `k` in the $M$-threshold startup
$M/D/1$ queue. -/
@[simp, grind =]
theorem thresholdMD1Trans_succ (r : ℝ≥0) (M m k : ℕ) :
    thresholdMD1Trans r M (m + 1) k = if k < m then 0 else (poissonMeasure r).real {k - m} := by
  rw [thresholdMD1Trans_def, batchWakeupMD1Trans_succ]

/-- Every transition probability `thresholdMD1Trans r M n k` is nonnegative. -/
theorem thresholdMD1Trans_nonneg (r : ℝ≥0) (M n k : ℕ) : 0 ≤ thresholdMD1Trans r M n k :=
  batchWakeupMD1Trans_nonneg r (Measure.dirac M) n k

/-- Embedded departure-epoch Markov kernel of the $M$-threshold startup $M/D/1$ queue. -/
def thresholdMD1Kernel (r : ℝ≥0) (M : ℕ) : Kernel ℕ ℕ :=
  batchWakeupMD1Kernel r (Measure.dirac M)

/-- Definitional expansion of `ProbabilityTheory.thresholdMD1Kernel`. -/
theorem thresholdMD1Kernel_def (r : ℝ≥0) (M : ℕ) :
    thresholdMD1Kernel r M = batchWakeupMD1Kernel r (Measure.dirac M) := by rfl

/-- For `1 ≤ M`, `thresholdMD1Kernel r M` is a Markov kernel on `ℕ`. -/
theorem isMarkovKernel_thresholdMD1Kernel (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) :
    IsMarkovKernel (thresholdMD1Kernel r M) := by
  rw [thresholdMD1Kernel_def]
  exact isMarkovKernel_batchWakeupMD1Kernel r (Measure.dirac M) (dirac_singleton_zero_of_one_le hM)

/-- Singleton transition mass of `thresholdMD1Kernel r M` from state `n` to `k` for `1 ≤ M`. -/
@[simp, grind =]
theorem thresholdMD1Kernel_apply_singleton (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (n k : ℕ) :
    thresholdMD1Kernel r M n {k} = ENNReal.ofReal (thresholdMD1Trans r M n k) := by
  rw [thresholdMD1Kernel_def, thresholdMD1Trans_def]
  exact batchWakeupMD1Kernel_apply_singleton r (Measure.dirac M)
    (dirac_singleton_zero_of_one_le hM) n k

/-- Singleton transition mass of `thresholdMD1Kernel r M` from state `0` to `k` for `1 ≤ M`. -/
theorem thresholdMD1Kernel_apply_singleton_zero (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    thresholdMD1Kernel r M 0 {k} =
      ENNReal.ofReal (if k + 1 < M then 0 else (poissonMeasure r).real {k + 1 - M}) := by
  rw [thresholdMD1Kernel_apply_singleton r hM, thresholdMD1Trans_zero r hM]

/-- Singleton transition mass of `thresholdMD1Kernel r M` from state `m + 1` to `k` for `1 ≤ M`.
-/
theorem thresholdMD1Kernel_apply_singleton_succ (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (m k : ℕ) :
    thresholdMD1Kernel r M (m + 1) {k} =
      ENNReal.ofReal (if k < m then 0 else (poissonMeasure r).real {k - m}) := by
  rw [thresholdMD1Kernel_apply_singleton r hM, thresholdMD1Trans_succ]

/-- Stationary departure-epoch queue-length law of the $M$-threshold startup $M/D/1$ queue. -/
def thresholdMD1Stationary (r : ℝ≥0) (M : ℕ) : Measure ℕ :=
  batchWakeupMD1Stationary r (Measure.dirac M)

/-- Definitional expansion of `ProbabilityTheory.thresholdMD1Stationary`. -/
theorem thresholdMD1Stationary_def (r : ℝ≥0) (M : ℕ) :
    thresholdMD1Stationary r M = batchWakeupMD1Stationary r (Measure.dirac M) := by rfl

/-- Evaluation of `ProbabilityTheory.thresholdMD1Stationary` on a measurable set `s`. -/
@[simp, grind =]
theorem thresholdMD1Stationary_apply (r : ℝ≥0) (M : ℕ) (s : Set ℕ) :
    thresholdMD1Stationary r M s = batchWakeupMD1Stationary r (Measure.dirac M) s := by rfl

/-- For `1 ≤ M` and `0 < r < 1`, `thresholdMD1Stationary r M` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_thresholdMD1Stationary (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    IsProbabilityMeasure (thresholdMD1Stationary r M) := by
  rw [thresholdMD1Stationary_def]
  exact isProbabilityMeasure_batchWakeupMD1Stationary r (Measure.dirac M)
    (dirac_singleton_zero_of_one_le hM)
    (by simpa only [pow_one] using integrable_dirac_natCast_pow M 1) hr0 hr1

/-- For `1 ≤ M` and `0 < r < 1`, `thresholdMD1Stationary r M` is invariant under
`thresholdMD1Kernel r M`. -/
theorem invariant_thresholdMD1Stationary (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) :
    (thresholdMD1Kernel r M).Invariant (thresholdMD1Stationary r M) := by
  rw [thresholdMD1Kernel_def, thresholdMD1Stationary_def]
  exact invariant_batchWakeupMD1Stationary r (Measure.dirac M)
    (dirac_singleton_zero_of_one_le hM)
    (by simpa only [pow_one] using integrable_dirac_natCast_pow M 1) hr0 hr1

/-- For `1 ≤ M` and `0 < r < 1`, the stationary empty-system probability under $M$-threshold
startup is `(1 - r) / M`. -/
theorem thresholdMD1Stationary_real_singleton_zero (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    (thresholdMD1Stationary r M).real {0} = (1 - (r : ℝ)) / (M : ℝ) := by
  rw [thresholdMD1Stationary_def, batchWakeupMD1Stationary_real_singleton_zero r (Measure.dirac M)
    (dirac_singleton_zero_of_one_le hM) (integrable_dirac_natCast_pow M 2) hr0 hr1]
  simp

/-- PGF functional equation for `thresholdMD1Stationary r M` across all `|z| ≤ 1` when `1 ≤ M`
and `0 < r < 1`. -/
theorem pgf_thresholdMD1Stationary_mul_eq (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) {z : ℝ} (hz : |z| ≤ 1) :
    (Real.exp ((r : ℝ) * (z - 1)) - z) * pgf id (thresholdMD1Stationary r M) z =
      ((1 - (r : ℝ)) / (M : ℝ)) * (1 - z ^ M) * Real.exp ((r : ℝ) * (z - 1)) := by
  have hprob : IsProbabilityMeasure (thresholdMD1Stationary r M) :=
    isProbabilityMeasure_thresholdMD1Stationary r hM hr0 hr1
  have hinv := invariant_thresholdMD1Stationary r hM hr0 hr1
  rw [thresholdMD1Kernel_def] at hinv
  have hfe := pgf_batchWakeupMD1Stationary_mul_eq r (Measure.dirac M)
    (dirac_singleton_zero_of_one_le hM) hinv hz
  rw [thresholdMD1Stationary_real_singleton_zero r hM hr0 hr1] at hfe
  have hpgf : pgf id (Measure.dirac M) z = z ^ M := by simp [pgf_def]
  simpa [thresholdMD1Stationary_def, hpgf] using hfe

/-- Closed-form stationary PGF of the $M$-threshold startup $M/D/1$ queue for `1 ≤ M`, `0 < r < 1`,
`|z| ≤ 1`, and `z ≠ 1`. -/
theorem pgf_thresholdMD1Stationary_eq (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (thresholdMD1Stationary r M) z =
      ((1 - (r : ℝ)) * (1 - z ^ M) * Real.exp ((r : ℝ) * (z - 1))) /
        ((M : ℝ) * (Real.exp ((r : ℝ) * (z - 1)) - z)) := by
  rw [thresholdMD1Stationary_def, pgf_batchWakeupMD1Stationary_eq r (Measure.dirac M)
    (dirac_singleton_zero_of_one_le hM) (integrable_dirac_natCast_pow M 2) hr0 hr1 hz hz1]
  have hpgf : pgf id (Measure.dirac M) z = z ^ M := by simp [pgf_def]
  simp [hpgf]

/-- Product factorization of the $M$-threshold startup PGF in terms of the classical $M/D/1$ PGF
for `1 ≤ M`, `0 < r < 1`, `|z| ≤ 1`, and `z ≠ 1`. -/
theorem pgf_thresholdMD1Stationary_eq_mul_md1 (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (thresholdMD1Stationary r M) z =
      pgf id (md1DepartureStationary r) z * ((1 - z ^ M) / ((M : ℝ) * (1 - z))) := by
  rw [pgf_thresholdMD1Stationary_eq r hM hr0 hr1 hz hz1,
    pgf_md1DepartureStationary_eq r hr0 hr1 hz hz1]
  have hz_lt1 : z < 1 := lt_of_le_of_ne (abs_le.mp hz).2 hz1
  have hexp_gt : z < Real.exp ((r : ℝ) * (z - 1)) := by
    have h1 := Real.add_one_le_exp ((r : ℝ) * (z - 1)); nlinarith
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hden_ne : Real.exp ((r : ℝ) * (z - 1)) - z ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
  field_simp [hM_ne, h1z_ne, hden_ne]

/-- Explicitly factored rational-exponential form of the $M$-threshold startup PGF for `1 ≤ M`,
`0 < r < 1`, `|z| ≤ 1`, and `z ≠ 1`. -/
theorem pgf_thresholdMD1Stationary_eq_factored (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (thresholdMD1Stationary r M) z =
      ((1 - (r : ℝ)) * (1 - z) * Real.exp ((r : ℝ) * (z - 1)) * (1 - z ^ M)) /
        ((M : ℝ) * (Real.exp ((r : ℝ) * (z - 1)) - z) * (1 - z)) := by
  rw [pgf_thresholdMD1Stationary_eq_mul_md1 r hM hr0 hr1 hz hz1,
    pgf_md1DepartureStationary_eq r hr0 hr1 hz hz1]
  have hz_lt1 : z < 1 := lt_of_le_of_ne (abs_le.mp hz).2 hz1
  have hexp_gt : z < Real.exp ((r : ℝ) * (z - 1)) := by
    have h1 := Real.add_one_le_exp ((r : ℝ) * (z - 1)); nlinarith
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hden_ne : Real.exp ((r : ℝ) * (z - 1)) - z ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
  field_simp [hM_ne, h1z_ne, hden_ne]

/-- Exact stationary mean departure-epoch queue length of the $M$-threshold startup $M/D/1$ queue
for `1 ≤ M` and `0 < r < 1`:
`∫ k, (k : ℝ) ∂thresholdMD1Stationary r M = r + r ^ 2 / (2 * (1 - r)) + (M - 1) / 2`. -/
theorem integral_natCast_thresholdMD1Stationary (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ∫ k : ℕ, (k : ℝ) ∂thresholdMD1Stationary r M =
      (r : ℝ) + (r : ℝ) ^ 2 / (2 * (1 - (r : ℝ))) + ((M : ℝ) - 1) / 2 := by
  rw [thresholdMD1Stationary_def, integral_natCast_batchWakeupMD1Stationary r (Measure.dirac M)
    (dirac_singleton_zero_of_one_le hM) (integrable_dirac_natCast_pow M 3) hr0 hr1,
    batchWakeupMD1MeanQueueLength_def]
  simp only [integral_dirac, sq]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hM_ne]

/-! ### 3. Multiple-Vacation $M/D/1$ Queue ($\nu = \mathrm{ztPoissonMeasure}\ \alpha$) -/

/-- Stationary departure-epoch queue-length distribution of the multiple-vacation $M/D/1$ queue
with slot arrival mean `r : ℝ≥0` and vacation arrival mean `α : ℝ≥0`, defined by specializing
`batchWakeupMD1Stationary` to the canonical zero-truncated Poisson law `ztPoissonMeasure α`. -/
def mvMD1Stationary (r α : ℝ≥0) : Measure ℕ :=
  batchWakeupMD1Stationary r (ztPoissonMeasure α)

/-- Definitional expansion of `ProbabilityTheory.mvMD1Stationary`. -/
theorem mvMD1Stationary_def (r α : ℝ≥0) :
    mvMD1Stationary r α = batchWakeupMD1Stationary r (ztPoissonMeasure α) := by rfl

/-- Evaluation of `ProbabilityTheory.mvMD1Stationary` on a measurable set `s`. -/
@[simp, grind =]
theorem mvMD1Stationary_apply (r α : ℝ≥0) (s : Set ℕ) :
    mvMD1Stationary r α s = batchWakeupMD1Stationary r (ztPoissonMeasure α) s := by rfl

/-- At zero vacation intensity `α = 0`, `mvMD1Stationary r 0` reduces to the classical $M/D/1$
departure stationary law `md1DepartureStationary r`. -/
@[simp]
theorem mvMD1Stationary_zero (r : ℝ≥0) : mvMD1Stationary r 0 = md1DepartureStationary r := by
  rw [mvMD1Stationary_def, ztPoissonMeasure_zero, md1DepartureStationary_def]

/-- For `0 < r < 1` and any `α : ℝ≥0`, `mvMD1Stationary r α` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_mvMD1Stationary (r α : ℝ≥0) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    IsProbabilityMeasure (mvMD1Stationary r α) := by
  rw [mvMD1Stationary_def]
  exact isProbabilityMeasure_batchWakeupMD1Stationary r (ztPoissonMeasure α)
    (ztPoissonMeasure_singleton_zero α) (integrable_natCast_ztPoissonMeasure α) hr0 hr1

/-- For `0 < r < 1` and any `α : ℝ≥0`, `mvMD1Stationary r α` is invariant under
`batchWakeupMD1Kernel r (ztPoissonMeasure α)`. -/
theorem invariant_mvMD1Stationary (r α : ℝ≥0) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    (batchWakeupMD1Kernel r (ztPoissonMeasure α)).Invariant (mvMD1Stationary r α) := by
  rw [mvMD1Stationary_def]
  exact invariant_batchWakeupMD1Stationary r (ztPoissonMeasure α)
    (ztPoissonMeasure_singleton_zero α) (integrable_natCast_ztPoissonMeasure α) hr0 hr1

/-- Stationary empty-system probability at departures of the multiple-vacation $M/D/1$ queue for
`0 < α` and `0 < r < 1`:
`(mvMD1Stationary r α).real {0} = (1 - r) * (1 - Real.exp (-α)) / α`. -/
theorem mvMD1Stationary_real_singleton_zero (r α : ℝ≥0) (hα : 0 < (α : ℝ)) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) :
    (mvMD1Stationary r α).real {0} = (1 - (r : ℝ)) * (1 - Real.exp (-(α : ℝ))) / (α : ℝ) := by
  rw [mvMD1Stationary_def, batchWakeupMD1Stationary_real_singleton_zero r (ztPoissonMeasure α)
      (ztPoissonMeasure_singleton_zero α) (integrable_natCast_pow_ztPoissonMeasure α 2) hr0 hr1,
    integral_natCast_ztPoissonMeasure, ztpMean_of_pos hα]
  have hE : 1 - Real.exp (-(α : ℝ)) ≠ 0 := (one_sub_exp_neg_pos hα).ne'
  field_simp [hα.ne', hE]

/-- **Fuhrmann--Cooper PGF factorization** for the multiple-vacation $M/D/1$ queue: for `α : ℝ≥0`,
`0 < r < 1`, `|z| ≤ 1`, and `z ≠ 1`, `pgf id (mvMD1Stationary r α) z` factors as
`pgf id (md1DepartureStationary r) z` times the normalized residual-vacation generating function.
-/
theorem pgf_mvMD1Stationary_eq_mul (r α : ℝ≥0) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1)
    {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (mvMD1Stationary r α) z =
      pgf id (md1DepartureStationary r) z *
        ((1 - pgf id (ztPoissonMeasure α) z) /
          ((∫ b : ℕ, (b : ℝ) ∂ztPoissonMeasure α) * (1 - z))) := by
  rw [mvMD1Stationary_def, pgf_batchWakeupMD1Stationary_eq r (ztPoissonMeasure α)
      (ztPoissonMeasure_singleton_zero α) (integrable_natCast_pow_ztPoissonMeasure α 2)
      hr0 hr1 hz hz1,
    pgf_md1DepartureStationary_eq r hr0 hr1 hz hz1]
  have hz_lt1 : z < 1 := lt_of_le_of_ne (abs_le.mp hz).2 hz1
  have hexp_gt : z < Real.exp ((r : ℝ) * (z - 1)) := by
    have h1 := Real.add_one_le_exp ((r : ℝ) * (z - 1)); nlinarith
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hden_ne : Real.exp ((r : ℝ) * (z - 1)) - z ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
  have hB_pos : 0 < ∫ b : ℕ, (b : ℝ) ∂ztPoissonMeasure α := by
    rw [integral_natCast_ztPoissonMeasure]; exact ztpMean_pos _
  field_simp [hB_pos.ne', h1z_ne, hden_ne]

/-- Closed-form exponential probability generating function of `mvMD1Stationary r α` for `0 < α`,
`0 < r < 1`, `|z| ≤ 1`, and `z ≠ 1`. -/
theorem pgf_mvMD1Stationary_eq (r α : ℝ≥0) (hα : 0 < (α : ℝ)) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) {z : ℝ} (hz : |z| ≤ 1) (hz1 : z ≠ 1) :
    pgf id (mvMD1Stationary r α) z =
      ((1 - (r : ℝ)) * (1 - Real.exp ((α : ℝ) * (z - 1))) * Real.exp ((r : ℝ) * (z - 1))) /
        ((α : ℝ) * (Real.exp ((r : ℝ) * (z - 1)) - z)) := by
  rw [mvMD1Stationary_def, pgf_batchWakeupMD1Stationary_eq r (ztPoissonMeasure α)
      (ztPoissonMeasure_singleton_zero α) (integrable_natCast_pow_ztPoissonMeasure α 2)
      hr0 hr1 hz hz1,
    pgf_ztPoissonMeasure α z, ztpPgfFun_of_ne_zero hα.ne',
    integral_natCast_ztPoissonMeasure, ztpMean_of_pos hα]
  have hz_lt1 : z < 1 := lt_of_le_of_ne (abs_le.mp hz).2 hz1
  have hexp_gt : z < Real.exp ((r : ℝ) * (z - 1)) := by
    have h1 := Real.add_one_le_exp ((r : ℝ) * (z - 1)); nlinarith
  have hden_ne : Real.exp ((r : ℝ) * (z - 1)) - z ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
  have hE1 : Real.exp (α : ℝ) - 1 ≠ 0 := (exp_sub_one_pos hα).ne'
  have hE2 : 1 - Real.exp (-(α : ℝ)) ≠ 0 := (one_sub_exp_neg_pos hα).ne'
  have hexp_a : Real.exp (α : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : Real.exp ((α : ℝ) * (z - 1)) = Real.exp ((α : ℝ) * z) * Real.exp (-(α : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hmul, Real.exp_neg]
  field_simp [hα.ne', hden_ne, hE1, hE2, hexp_a]
  ring

/-- Exact stationary mean departure-epoch queue length of the multiple-vacation $M/D/1$ queue for
`0 < r < 1` and any `α : ℝ≥0`:
`∫ k, (k : ℝ) ∂mvMD1Stationary r α = r + r ^ 2 / (2 * (1 - r)) + α / 2`. -/
theorem integral_natCast_mvMD1Stationary (r α : ℝ≥0) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary r α =
      (r : ℝ) + (r : ℝ) ^ 2 / (2 * (1 - (r : ℝ))) + (α : ℝ) / 2 := by
  rw [mvMD1Stationary_def, integral_natCast_batchWakeupMD1Stationary r (ztPoissonMeasure α)
      (ztPoissonMeasure_singleton_zero α) (integrable_natCast_pow_ztPoissonMeasure α 3) hr0 hr1,
    batchWakeupMD1MeanQueueLength_def, integral_natCast_ztPoissonMeasure,
    integral_natCast_sq_ztPoissonMeasure]
  have hne : ztpMean (α : ℝ) ≠ 0 := ztpMean_ne_zero _
  field_simp [hne]
  ring

/-- Combined rational expression for the stationary mean departure-epoch queue length of the
multiple-vacation $M/D/1$ queue for `0 < r < 1` and any `α : ℝ≥0`:
`(2 * r + α * (1 - r) - r ^ 2) / (2 * (1 - r))`. -/
theorem integral_natCast_mvMD1Stationary_eq_div (r α : ℝ≥0) (hr0 : 0 < (r : ℝ))
    (hr1 : (r : ℝ) < 1) :
    ∫ k : ℕ, (k : ℝ) ∂mvMD1Stationary r α =
      (2 * (r : ℝ) + (α : ℝ) * (1 - (r : ℝ)) - (r : ℝ) ^ 2) / (2 * (1 - (r : ℝ))) := by
  rw [integral_natCast_mvMD1Stationary r α hr0 hr1]
  have h1r : 1 - (r : ℝ) ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [h1r]
  ring

end ProbabilityTheory
