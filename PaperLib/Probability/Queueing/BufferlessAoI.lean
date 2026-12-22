module

public import PaperLib.Probability.Queueing.AgeOfInformation.ContinuousAoI
public import PaperLib.Probability.Queueing.CumulativeAoI
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.StrongLaw

/-!
# Stationary and Time-Average Age of Information of the Bufferless $M/M/1/1$ Queue

This module establishes the exact stationary and time-average Age of Information (AoI) analysis of
the bufferless FCFS $M/M/1/1$ status-update queue, building on the cumulative continuous-time AoI
framework in `PaperLib.Probability.Queueing.CumulativeAoI`:

1. **Closed-form $M/M/1/1$ stationary average AoI**: `ProbabilityTheory.mm1BufferOneAverageAoI`
   and `ProbabilityTheory.mm1BufferOneAverageAoIByLoad`, algebraic rational identities, and strict
   positivity for $\lambda, \mu > 0$.
2. **Bufferless $M/M/1/1$ stochastic process and convergence**:
   `ProbabilityTheory.IsMM1BufferOneQueue`, generation and delivery epochs
   `ProbabilityTheory.mm1BufferOneGenTime` and `ProbabilityTheory.mm1BufferOneDelivTime`, exact
   expected trapezoid area, almost-sure strong-law convergence, expected time-average convergence,
   canonical product path measure `ProbabilityTheory.mm1BufferOnePathMeasure`, and benchmark
   evaluation at $(\lambda, \mu) = (1/2, 1)$.

## Main declarations

- `ProbabilityTheory.mm1BufferOneAverageAoI`, `ProbabilityTheory.mm1BufferOneAverageAoIByLoad`,
  `ProbabilityTheory.mm1BufferOneAverageAoI_eq_mm1BufferOneAverageAoIByLoad`,
  `ProbabilityTheory.mm1BufferOneAverageAoI_eq_div`, `ProbabilityTheory.mm1BufferOneAverageAoI_pos`.
- `ProbabilityTheory.IsMM1BufferOneQueue`, `ProbabilityTheory.mm1BufferOneGenTime`,
  `ProbabilityTheory.mm1BufferOneDelivTime`,
  `ProbabilityTheory.IsMM1BufferOneQueue.integral_aoiTrapezoidArea`,
  `ProbabilityTheory.IsMM1BufferOneQueue.ae_tendsto_timeAvg_ageOfInformation`,
  `ProbabilityTheory.IsMM1BufferOneQueue.tendsto_integral_timeAvg_ageOfInformation`,
  `ProbabilityTheory.mm1BufferOnePathMeasure`,
  `ProbabilityTheory.tendsto_integral_timeAvg_mm1BufferOnePathMeasure`,
  `ProbabilityTheory.mm1BufferOneAverageAoI_half_one`.

## References

* Jixiang Zhang, Yinfei Xu, *On Discrete Age of Information of Infinite Size Status Updating
  System*, arXiv:2204.11532 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Closed-Form Stationary Average AoI of $M/M/1/1$ -/

section AverageAoIDefinition

/-- Stationary average Age of Information
$\mu^{-1}(1 + \mu / \lambda + (\lambda / \mu) / (1 + \lambda / \mu))$ of a bufferless
FCFS $M/M/1/1$ queue with arrival rate $\lambda$ and service rate $\mu$. -/
@[expose] def mm1BufferOneAverageAoI (lam mu : ℝ) : ℝ :=
  mu⁻¹ * (1 + mu / lam + (lam / mu) / (1 + lam / mu))

/-- Definitional formula for `ProbabilityTheory.mm1BufferOneAverageAoI`. -/
theorem mm1BufferOneAverageAoI_def (lam mu : ℝ) :
    mm1BufferOneAverageAoI lam mu =
      mu⁻¹ * (1 + mu / lam + (lam / mu) / (1 + lam / mu)) := rfl

/-- Stationary average Age of Information of an $M/M/1/1$ queue parameterized by service rate
$\mu$ and offered load $\rho = \lambda / \mu$. -/
@[expose] def mm1BufferOneAverageAoIByLoad (mu ρ : ℝ) : ℝ :=
  mu⁻¹ * (1 + ρ⁻¹ + ρ / (1 + ρ))

/-- Definitional formula for `ProbabilityTheory.mm1BufferOneAverageAoIByLoad`. -/
theorem mm1BufferOneAverageAoIByLoad_def (mu ρ : ℝ) :
    mm1BufferOneAverageAoIByLoad mu ρ = mu⁻¹ * (1 + ρ⁻¹ + ρ / (1 + ρ)) := rfl

/-- Load-factor identity $\Delta_{M/M/1/1}(\lambda, \mu) = \Delta_{M/M/1/1}(\mu, \lambda/\mu)$. -/
theorem mm1BufferOneAverageAoI_eq_mm1BufferOneAverageAoIByLoad (lam mu : ℝ) :
    mm1BufferOneAverageAoI lam mu = mm1BufferOneAverageAoIByLoad mu (lam / mu) := by
  rw [mm1BufferOneAverageAoI_def, mm1BufferOneAverageAoIByLoad_def, inv_div]

/-- Single-fraction representation
$\Delta_{M/M/1/1}(\lambda, \mu) = (2\lambda^2 + 2\lambda\mu + \mu^2) / (\lambda\mu(\lambda + \mu))$
for $\lambda \ne 0$, $\mu \ne 0$, and $\lambda + \mu \ne 0$. -/
theorem mm1BufferOneAverageAoI_eq_div {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hsum : lam + mu ≠ 0) :
    mm1BufferOneAverageAoI lam mu =
      (2 * lam ^ 2 + 2 * lam * mu + mu ^ 2) / (lam * mu * (lam + mu)) := by
  rw [mm1BufferOneAverageAoI_def, one_add_div hmu, div_div_div_cancel_right₀ hmu, add_comm mu lam]
  field_simp [hlam, hmu, hsum]; ring

/-- Strict positivity of `mm1BufferOneAverageAoI lam mu` for `0 < lam` and `0 < mu`. -/
theorem mm1BufferOneAverageAoI_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    0 < mm1BufferOneAverageAoI lam mu := by
  rw [mm1BufferOneAverageAoI_def]
  exact mul_pos (inv_pos.mpr hmu)
    (add_pos (add_pos zero_lt_one (div_pos hmu hlam))
      (div_pos (div_pos hlam hmu) (add_pos zero_lt_one (div_pos hlam hmu))))

end AverageAoIDefinition

/-! ### 2. Bufferless $M/M/1/1$ Stochastic Process and AoI Convergence -/

section BufferlessProcess

/-- Canonical probabilistic specification of a bufferless FCFS $M/M/1/1$ queue on `(Ω, P)` with
arrival rate `lam`, service rate `mu`, service-time sequence `S : ℕ → Ω → ℝ`, and post-departure
idle-time sequence `I : ℕ → Ω → ℝ`. -/
structure IsMM1BufferOneQueue {Ω : Type*} [MeasurableSpace Ω] (lam mu : ℝ)
    (S I : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Every service time `S n` is measurable. -/
  measurable_service : ∀ n, Measurable (S n)
  /-- Every post-departure idle time `I n` is measurable. -/
  measurable_idle : ∀ n, Measurable (I n)
  /-- Every service time `S n` has law `expMeasure mu` under `P`. -/
  hasLaw_service : ∀ n, HasLaw (S n) (expMeasure mu) P
  /-- Every post-departure idle time `I n` has law `expMeasure lam` under `P`. -/
  hasLaw_idle : ∀ n, HasLaw (I n) (expMeasure lam) P
  /-- Within each cycle `n`, `S n` and `I n` are independent under `P`. -/
  indepFun_step : ∀ n, IndepFun (S n) (I n) P
  /-- Across cycles `n : ℕ`, the pairs `(S n, I n)` are mutually independent under `P`. -/
  iIndepFun_pair : iIndepFun (fun n ω ↦ (S n ω, I n ω)) P

/-- Unfolding characterization of `ProbabilityTheory.IsMM1BufferOneQueue`. -/
theorem isMM1BufferOneQueue_iff {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ}
    {S I : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsMM1BufferOneQueue lam mu S I P ↔
      (∀ n, Measurable (S n)) ∧ (∀ n, Measurable (I n)) ∧
      (∀ n, HasLaw (S n) (expMeasure mu) P) ∧ (∀ n, HasLaw (I n) (expMeasure lam) P) ∧
      (∀ n, IndepFun (S n) (I n) P) ∧ iIndepFun (fun n ω ↦ (S n ω, I n ω)) P :=
  ⟨fun h ↦ ⟨h.measurable_service, h.measurable_idle, h.hasLaw_service, h.hasLaw_idle,
      h.indepFun_step, h.iIndepFun_pair⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Packet generation epochs `t_0 = 0`, `t_{k+1} = t_k + S_k + I_k` of a bufferless $M/M/1/1$
queue with service times `S : ℕ → ℝ` and post-departure idle times `I : ℕ → ℝ`. -/
@[expose] def mm1BufferOneGenTime (S I : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => mm1BufferOneGenTime S I k + S k + I k

/-- Definitional case split for `ProbabilityTheory.mm1BufferOneGenTime`. -/
theorem mm1BufferOneGenTime_def (S I : ℕ → ℝ) (k : ℕ) :
    mm1BufferOneGenTime S I k =
      match k with | 0 => 0 | m + 1 => mm1BufferOneGenTime S I m + S m + I m := by
  cases k <;> rfl

/-- The `0`-th accepted packet in a bufferless $M/M/1/1$ queue is generated at time `0`. -/
@[simp]
theorem mm1BufferOneGenTime_zero (S I : ℕ → ℝ) : mm1BufferOneGenTime S I 0 = 0 := rfl

/-- Recursive step `mm1BufferOneGenTime S I (k + 1) = mm1BufferOneGenTime S I k + S k + I k`. -/
@[simp]
theorem mm1BufferOneGenTime_succ (S I : ℕ → ℝ) (k : ℕ) :
    mm1BufferOneGenTime S I (k + 1) = mm1BufferOneGenTime S I k + S k + I k := rfl

/-- Packet delivery epochs `d_k = t_k + S_k` of a bufferless $M/M/1/1$ queue with service times
`S : ℕ → ℝ` and post-departure idle times `I : ℕ → ℝ`. -/
@[expose] def mm1BufferOneDelivTime (S I : ℕ → ℝ) (k : ℕ) : ℝ :=
  mm1BufferOneGenTime S I k + S k

/-- Definitional formula for `ProbabilityTheory.mm1BufferOneDelivTime`. -/
theorem mm1BufferOneDelivTime_def (S I : ℕ → ℝ) (k : ℕ) :
    mm1BufferOneDelivTime S I k = mm1BufferOneGenTime S I k + S k := rfl

private lemma mm1BufferOneGenTime_eq_sum (S I : ℕ → ℝ) (k : ℕ) :
    mm1BufferOneGenTime S I k = ∑ j ∈ Finset.range k, (S j + I j) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ih, add_assoc]

/-- Closed-form partial-sum formula
`mm1BufferOneDelivTime S I k = S 0 + ∑ j ∈ Finset.range k, (I j + S (j + 1))`. -/
theorem mm1BufferOneDelivTime_eq_sum (S I : ℕ → ℝ) (k : ℕ) :
    mm1BufferOneDelivTime S I k = S 0 + ∑ j ∈ Finset.range k, (I j + S (j + 1)) := by
  induction k with
  | zero => simp [mm1BufferOneDelivTime_def]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, mm1BufferOneDelivTime_def,
      mm1BufferOneDelivTime_def, mm1BufferOneGenTime_succ]
    ring

private lemma monotone_mm1BufferOneGenTime {S I : ℕ → ℝ} (hS : ∀ k, 0 ≤ S k)
    (hI : ∀ k, 0 ≤ I k) : Monotone (mm1BufferOneGenTime S I) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [mm1BufferOneGenTime_succ]; linarith [hS k, hI k]

private lemma monotone_mm1BufferOneDelivTime {S I : ℕ → ℝ} (hS : ∀ k, 0 ≤ S k)
    (hI : ∀ k, 0 ≤ I k) : Monotone (mm1BufferOneDelivTime S I) :=
  monotone_nat_of_le_succ fun k ↦ by
    simp only [mm1BufferOneDelivTime_def, mm1BufferOneGenTime_succ]
    linarith [hI k, hS (k + 1)]

private lemma mm1BufferOneGenTime_le_delivTime {S I : ℕ → ℝ} (hS : ∀ k, 0 ≤ S k) (k : ℕ) :
    mm1BufferOneGenTime S I k ≤ mm1BufferOneDelivTime S I k := by
  rw [mm1BufferOneDelivTime_def]; linarith [hS k]

private lemma aoiTrapezoidArea_mm1BufferOne (S I : ℕ → ℝ) (m : ℕ) :
    aoiTrapezoidArea (mm1BufferOneGenTime S I) (mm1BufferOneDelivTime S I) (m + 1) =
      (1 / 2 : ℝ) * (S m) ^ 2 + (1 / 2 : ℝ) * (I m) ^ 2 +
        S m * I m + S m * S (m + 1) + I m * S (m + 1) := by
  rw [aoiTrapezoidArea_decomp _ _ (m + 1) (Nat.le_add_left 1 m)]
  simp only [mm1BufferOneDelivTime_def, mm1BufferOneGenTime_succ, Nat.add_sub_cancel]; ring

private lemma sq_le_two_div_sq_mul_exp {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    x ^ 2 ≤ (2 / c ^ 2) * Real.exp (c * x) := by
  have hy : 0 ≤ c * x := mul_nonneg hc.le hx
  have hsum := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hsq : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by linarith
  calc x ^ 2 = (2 / c ^ 2) * ((c * x) ^ 2 / 2) := by field_simp [hc.ne']
    _ ≤ (2 / c ^ 2) * Real.exp (c * x) := mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma hasLaw_expMeasure_integrable_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) (p : ℕ) :
    Integrable (fun ω ↦ (X ω) ^ p) P :=
  hX.integrable_fun_comp (integrable_pow_expMeasure hr p)

private lemma hasLaw_expMeasure_integral_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) (p : ℕ) :
    ∫ ω, (X ω) ^ p ∂P = (Nat.factorial p : ℝ) / r ^ p := by
  have h := hX.integral_comp (f := fun x : ℝ ↦ x ^ p)
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ p).aestronglyMeasurable
  simpa [Function.comp_def, integral_pow_expMeasure hr p] using h

private lemma hasLaw_expMeasure_integrable_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) : Integrable X P := by
  simpa [pow_one] using hasLaw_expMeasure_integrable_pow hr hX 1

private lemma hasLaw_expMeasure_integral_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) : ∫ ω, X ω ∂P = r⁻¹ := by
  rw [hX.integral_eq, integral_id_expMeasure hr]

private lemma hasLaw_expMeasure_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r t : ℝ} (hr : 0 < r) (ht : t < r) (hX : HasLaw X (expMeasure r) P) :
    mgf X P t = r / (r - t) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq, mgf_id_expMeasure hr ht]

private lemma hasLaw_expMeasure_integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {r t : ℝ} (hr : 0 < r) (ht : t < r)
    (hX : HasLaw X (expMeasure r) P) : Integrable (fun ω ↦ Real.exp (t * X ω)) P :=
  hX.integrable_fun_comp ((integrable_exp_mul_expMeasure_iff hr).mpr ht)

private lemma tendsto_nat_succ_div :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

private lemma tendsto_term_div_zero_of_cesaro {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, a i) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), a i) / ((n : ℝ) + 1))
      atTop (𝓝 L) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), a i) / (n : ℝ))
      atTop (𝓝 (L * 1)) := by
    refine (hshift.mul tendsto_nat_succ_div).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  rw [mul_one] at h1
  have hdiff := h1.sub h
  rw [sub_self] at hdiff
  refine hdiff.congr fun n ↦ ?_
  rw [Finset.sum_range_succ, add_div, add_sub_cancel_left]

namespace IsMM1BufferOneQueue

variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S I : ℕ → Ω → ℝ} {P : Measure Ω}

/-- On a probability space, a bufferless $M/M/1/1$ queue has strictly positive arrival rate
`0 < lam`. -/
theorem lam_pos [IsProbabilityMeasure P] (hQ : IsMM1BufferOneQueue lam mu S I P) : 0 < lam :=
  pos_of_hasLaw_expMeasure (hQ.hasLaw_idle 0)

/-- On a probability space, a bufferless $M/M/1/1$ queue has strictly positive service rate
`0 < mu`. -/
theorem mu_pos [IsProbabilityMeasure P] (hQ : IsMM1BufferOneQueue lam mu S I P) : 0 < mu :=
  pos_of_hasLaw_expMeasure (hQ.hasLaw_service 0)

private lemma indepFun_service_next (hQ : IsMM1BufferOneQueue lam mu S I P) (m : ℕ) :
    IndepFun (S m) (S (m + 1)) P :=
  (hQ.iIndepFun_pair.indepFun (Nat.ne_of_lt (Nat.lt_succ_self m))).comp
    measurable_fst measurable_fst

private lemma indepFun_idle_nextService (hQ : IsMM1BufferOneQueue lam mu S I P) (m : ℕ) :
    IndepFun (I m) (S (m + 1)) P :=
  (hQ.iIndepFun_pair.indepFun (Nat.ne_of_lt (Nat.lt_succ_self m))).comp
    measurable_snd measurable_fst

private lemma measurable_genTime (hQ : IsMM1BufferOneQueue lam mu S I P) (k : ℕ) :
    Measurable (fun ω ↦ mm1BufferOneGenTime (S · ω) (I · ω) k) := by
  induction k with
  | zero => simpa only [mm1BufferOneGenTime_zero] using measurable_const
  | succ k ih => exact (ih.add (hQ.measurable_service k)).add (hQ.measurable_idle k)

private lemma measurable_delivTime (hQ : IsMM1BufferOneQueue lam mu S I P) (k : ℕ) :
    Measurable (fun ω ↦ mm1BufferOneDelivTime (S · ω) (I · ω) k) :=
  (hQ.measurable_genTime k).add (hQ.measurable_service k)

private lemma indepFun_genTime_service (hQ : IsMM1BufferOneQueue lam mu S I P) (n : ℕ) :
    IndepFun (fun ω ↦ ∑ j ∈ Finset.range n, (S j ω + I j ω)) (S n) P := by
  let A : Finset ℕ := Finset.range n
  let B : Finset ℕ := {n}
  have hdisj : Disjoint A B := Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hfin := hQ.iIndepFun_pair.indepFun_finset A B hdisj
    (fun j ↦ (hQ.measurable_service j).prodMk (hQ.measurable_idle j))
  let φ : (A → ℝ × ℝ) → ℝ := fun f ↦ ∑ j : A, ((f j).1 + (f j).2)
  let bn : B := ⟨n, Finset.mem_singleton_self n⟩
  let ψ : (B → ℝ × ℝ) → ℝ := fun g ↦ (g bn).1
  have hφ : Measurable φ := Finset.measurable_sum _ fun j _ ↦
    (measurable_fst.comp (measurable_pi_apply j)).add (measurable_snd.comp (measurable_pi_apply j))
  have hψ : Measurable ψ := measurable_fst.comp (measurable_pi_apply bn)
  have hc := hfin.comp hφ hψ
  have hleft : φ ∘ (fun ω (i : A) ↦ (S i.val ω, I i.val ω)) =
      fun ω ↦ ∑ j ∈ Finset.range n, (S j ω + I j ω) := by
    ext ω; dsimp only [Function.comp_def, φ, A]
    exact Finset.sum_attach (Finset.range n) (fun j ↦ S j ω + I j ω)
  have hright : ψ ∘ (fun ω (i : B) ↦ (S i.val ω, I i.val ω)) = S n := rfl
  rwa [hleft, hright] at hc

private lemma integrable_aoiTrapezoidArea [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun ω ↦ aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
      (mm1BufferOneDelivTime (S · ω) (I · ω)) k) P := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    have hlam : 0 < lam := hQ.lam_pos; have hmu : 0 < mu := hQ.mu_pos
    have hSm := hasLaw_expMeasure_integrable_id hmu (hQ.hasLaw_service m)
    have hIm := hasLaw_expMeasure_integrable_id hlam (hQ.hasLaw_idle m)
    have hSm1 := hasLaw_expMeasure_integrable_id hmu (hQ.hasLaw_service (m + 1))
    have h1 := (hasLaw_expMeasure_integrable_pow hmu (hQ.hasLaw_service m) 2).const_mul (1 / 2 : ℝ)
    have h2 := (hasLaw_expMeasure_integrable_pow hlam (hQ.hasLaw_idle m) 2).const_mul (1 / 2 : ℝ)
    have h3 := (hQ.indepFun_step m).integrable_mul hSm hIm
    have h4 := (hQ.indepFun_service_next m).integrable_mul hSm hSm1
    have h5 := (hQ.indepFun_idle_nextService m).integrable_mul hIm hSm1
    have heq : (fun ω ↦ aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
        (mm1BufferOneDelivTime (S · ω) (I · ω)) (m + 1)) =
        fun ω ↦ (1 / 2 : ℝ) * (S m ω) ^ 2 + (1 / 2 : ℝ) * (I m ω) ^ 2 +
          S m ω * I m ω + S m ω * S (m + 1) ω + I m ω * S (m + 1) ω :=
      funext fun ω ↦ aoiTrapezoidArea_mm1BufferOne (S · ω) (I · ω) m
    rw [heq]; exact (((h1.add h2).add h3).add h4).add h5

/-- Exact stationary trapezoid expectation of the bufferless $M/M/1/1$ queue: for every `k ≥ 1`,
`𝔼[Q_k] = mm1BufferOneAverageAoI lam mu / ((lam * mu) / (lam + mu))`. -/
theorem integral_aoiTrapezoidArea [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
      (mm1BufferOneDelivTime (S · ω) (I · ω)) k ∂P =
      mm1BufferOneAverageAoI lam mu / ((lam * mu) / (lam + mu)) := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    have hlam : 0 < lam := hQ.lam_pos; have hmu : 0 < mu := hQ.mu_pos
    have hsum : 0 < lam + mu := add_pos hlam hmu
    have hSm := hasLaw_expMeasure_integrable_id hmu (hQ.hasLaw_service m)
    have hIm := hasLaw_expMeasure_integrable_id hlam (hQ.hasLaw_idle m)
    have hSm1 := hasLaw_expMeasure_integrable_id hmu (hQ.hasLaw_service (m + 1))
    let f1 : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (S m ω) ^ 2
    let f2 : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (I m ω) ^ 2
    let f3 : Ω → ℝ := fun ω ↦ S m ω * I m ω
    let f4 : Ω → ℝ := fun ω ↦ S m ω * S (m + 1) ω
    let f5 : Ω → ℝ := fun ω ↦ I m ω * S (m + 1) ω
    have h1 : Integrable f1 P :=
      (hasLaw_expMeasure_integrable_pow hmu (hQ.hasLaw_service m) 2).const_mul (1 / 2 : ℝ)
    have h2 : Integrable f2 P :=
      (hasLaw_expMeasure_integrable_pow hlam (hQ.hasLaw_idle m) 2).const_mul (1 / 2 : ℝ)
    have h3 : Integrable f3 P := (hQ.indepFun_step m).integrable_mul hSm hIm
    have h4 : Integrable f4 P := (hQ.indepFun_service_next m).integrable_mul hSm hSm1
    have h5 : Integrable f5 P := (hQ.indepFun_idle_nextService m).integrable_mul hIm hSm1
    have hint1 : ∫ ω, f1 ω ∂P = 1 / mu ^ 2 := by
      rw [integral_const_mul, hasLaw_expMeasure_integral_pow hmu (hQ.hasLaw_service m) 2]
      norm_num; field_simp [hmu.ne']
    have hint2 : ∫ ω, f2 ω ∂P = 1 / lam ^ 2 := by
      rw [integral_const_mul, hasLaw_expMeasure_integral_pow hlam (hQ.hasLaw_idle m) 2]
      norm_num; field_simp [hlam.ne']
    have hint3 : ∫ ω, f3 ω ∂P = 1 / (mu * lam) := by
      rw [(hQ.indepFun_step m).integral_fun_mul_eq_mul_integral
          (hQ.measurable_service m).aestronglyMeasurable
          (hQ.measurable_idle m).aestronglyMeasurable,
        hasLaw_expMeasure_integral_id hmu (hQ.hasLaw_service m),
        hasLaw_expMeasure_integral_id hlam (hQ.hasLaw_idle m)]
      field_simp [hmu.ne', hlam.ne']
    have hint4 : ∫ ω, f4 ω ∂P = 1 / mu ^ 2 := by
      rw [(hQ.indepFun_service_next m).integral_fun_mul_eq_mul_integral
          (hQ.measurable_service m).aestronglyMeasurable
          (hQ.measurable_service (m + 1)).aestronglyMeasurable,
        hasLaw_expMeasure_integral_id hmu (hQ.hasLaw_service m),
        hasLaw_expMeasure_integral_id hmu (hQ.hasLaw_service (m + 1))]
      field_simp [hmu.ne']
    have hint5 : ∫ ω, f5 ω ∂P = 1 / (lam * mu) := by
      rw [(hQ.indepFun_idle_nextService m).integral_fun_mul_eq_mul_integral
          (hQ.measurable_idle m).aestronglyMeasurable
          (hQ.measurable_service (m + 1)).aestronglyMeasurable,
        hasLaw_expMeasure_integral_id hlam (hQ.hasLaw_idle m),
        hasLaw_expMeasure_integral_id hmu (hQ.hasLaw_service (m + 1))]
      field_simp [hlam.ne', hmu.ne']
    have heq : (fun ω ↦ aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
        (mm1BufferOneDelivTime (S · ω) (I · ω)) (m + 1)) =
        fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω + f5 ω := by
      ext ω; exact aoiTrapezoidArea_mm1BufferOne (S · ω) (I · ω) m
    have h12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := h1.add h2
    have h123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) P := h12.add h3
    have h1234 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω) P := h123.add h4
    rw [heq,
      MeasureTheory.integral_add h1234 h5,
      MeasureTheory.integral_add h123 h4,
      MeasureTheory.integral_add h12 h3,
      MeasureTheory.integral_add h1 h2,
      hint1, hint2, hint3, hint4, hint5,
      mm1BufferOneAverageAoI_eq_div hlam.ne' hmu.ne' hsum.ne']
    field_simp [hlam.ne', hmu.ne', hsum.ne']; ring

private lemma ae_pos_all (hQ : IsMM1BufferOneQueue lam mu S I P) :
    ∀ᵐ ω ∂P, (∀ k, 0 < S k ω) ∧ (∀ k, 0 < I k ω) := by
  have hS := ae_all_iff.mpr fun k ↦ ae_pos_of_hasLaw_expMeasure (hQ.hasLaw_service k)
  have hI := ae_all_iff.mpr fun k ↦ ae_pos_of_hasLaw_expMeasure (hQ.hasLaw_idle k)
  filter_upwards [hS, hI] with ω hSω hIω using ⟨hSω, hIω⟩

private lemma iIndepFun_cycle (hQ : IsMM1BufferOneQueue lam mu S I P) :
    iIndepFun (fun k ω ↦ S k ω + I k ω) P :=
  hQ.iIndepFun_pair.comp (fun _ p ↦ p.1 + p.2) fun _ ↦ measurable_fst.add measurable_snd

private lemma identDistrib_cycle [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) (k : ℕ) :
    IdentDistrib (fun ω ↦ S k ω + I k ω) (fun ω ↦ S 0 ω + I 0 ω) P P := by
  have hpair (j : ℕ) : HasLaw (fun ω ↦ (S j ω, I j ω))
      ((expMeasure mu).prod (expMeasure lam)) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hQ.hasLaw_service j) (hQ.hasLaw_idle j)).mp
      (hQ.indepFun_step j)
  exact ((hpair k).identDistrib (hpair 0)).comp (measurable_fst.add measurable_snd)

private lemma ae_tendsto_delivTime_div [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ mm1BufferOneDelivTime (S · ω) (I · ω) n / (n : ℝ))
      atTop (𝓝 (mu⁻¹ + lam⁻¹)) := by
  have hlam : 0 < lam := hQ.lam_pos; have hmu : 0 < mu := hQ.mu_pos
  have hS0 := hasLaw_expMeasure_integrable_id hmu (hQ.hasLaw_service 0)
  have hI0 := hasLaw_expMeasure_integrable_id hlam (hQ.hasLaw_idle 0)
  have hSLLN_cyc := strong_law_ae_real (μ := P) (fun k ω ↦ S k ω + I k ω) (hS0.add hI0)
    (fun i j hij ↦ hQ.iIndepFun_cycle.indepFun hij) (fun k ↦ hQ.identDistrib_cycle k)
  have hint : ∫ ω, (S 0 ω + I 0 ω) ∂P = mu⁻¹ + lam⁻¹ := by
    rw [MeasureTheory.integral_add hS0 hI0,
      hasLaw_expMeasure_integral_id hmu (hQ.hasLaw_service 0),
      hasLaw_expMeasure_integral_id hlam (hQ.hasLaw_idle 0)]
  rw [hint] at hSLLN_cyc
  have hS_indep : iIndepFun S P := hQ.iIndepFun_pair.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hSLLN_S := strong_law_ae_real (μ := P) S hS0 (fun i j hij ↦ hS_indep.indepFun hij)
    (fun k ↦ (hQ.hasLaw_service k).identDistrib (hQ.hasLaw_service 0))
  filter_upwards [hSLLN_cyc, hSLLN_S] with ω hcyc hS
  have h := hcyc.add (tendsto_term_div_zero_of_cesaro hS)
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  rw [mm1BufferOneDelivTime_def, mm1BufferOneGenTime_eq_sum, add_div]

private lemma ae_tendsto_delivTime_atTop [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ mm1BufferOneDelivTime (S · ω) (I · ω) n) atTop atTop := by
  have hpos : 0 < mu⁻¹ + lam⁻¹ := add_pos (inv_pos.mpr hQ.mu_pos) (inv_pos.mpr hQ.lam_pos)
  filter_upwards [hQ.ae_tendsto_delivTime_div] with ω hω
  refine (Tendsto.pos_mul_atTop hpos hω tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

private lemma integrable_exp_mul_cycle [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) {t : ℝ} (ht_lam : t < lam) (ht_mu : t < mu) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (t * (S k ω + I k ω))) P :=
  (hQ.indepFun_step k).integrable_exp_mul_add
    (hasLaw_expMeasure_integrable_exp_mul hQ.mu_pos ht_mu (hQ.hasLaw_service k))
    (hasLaw_expMeasure_integrable_exp_mul hQ.lam_pos ht_lam (hQ.hasLaw_idle k))

private lemma mgf_cycle [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) {t : ℝ} (ht_lam : t < lam) (ht_mu : t < mu) (k : ℕ) :
    mgf (fun ω ↦ S k ω + I k ω) P t = (mu / (mu - t)) * (lam / (lam - t)) := by
  have hadd := (hQ.indepFun_step k).mgf_add' (t := t)
    (hQ.measurable_service k).aestronglyMeasurable (hQ.measurable_idle k).aestronglyMeasurable
  rw [hasLaw_expMeasure_mgf hQ.mu_pos ht_mu (hQ.hasLaw_service k),
    hasLaw_expMeasure_mgf hQ.lam_pos ht_lam (hQ.hasLaw_idle k)] at hadd
  exact hadd

private lemma integrable_exp_mul_delivTime [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) {t : ℝ} (ht_lam : t < lam) (ht_mu : t < mu) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (t * mm1BufferOneDelivTime (S · ω) (I · ω) n)) P := by
  have hsum_int : Integrable (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, (S j ω + I j ω))) P := by
    have h := hQ.iIndepFun_cycle.integrable_exp_mul_sum
      (fun j ↦ (hQ.measurable_service j).add (hQ.measurable_idle j))
      (s := Finset.range n) (t := t) (fun j _ ↦ hQ.integrable_exp_mul_cycle ht_lam ht_mu j)
    simpa only [Finset.sum_apply] using h
  have h := (hQ.indepFun_genTime_service n).integrable_exp_mul_add hsum_int
    (hasLaw_expMeasure_integrable_exp_mul hQ.mu_pos ht_mu (hQ.hasLaw_service n))
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, mm1BufferOneDelivTime_def, mm1BufferOneGenTime_eq_sum]

private lemma integrable_sq_delivTime [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) (n : ℕ) :
    Integrable (fun ω ↦ (mm1BufferOneDelivTime (S · ω) (I · ω) n) ^ 2) P := by
  have hlam : 0 < lam := hQ.lam_pos; have hmu : 0 < mu := hQ.mu_pos
  let t : ℝ := min lam mu / 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_lam : t < lam := by dsimp only [t]; linarith [min_le_left lam mu, half_lt_self hlam]
  have ht_mu : t < mu := by dsimp only [t]; linarith [min_le_right lam mu, half_lt_self hmu]
  refine ((hQ.integrable_exp_mul_delivTime ht_lam ht_mu n).const_mul (2 / t ^ 2)).mono'
    ((hQ.measurable_delivTime n).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hQ.ae_pos_all] with ω ⟨hSω, hIω⟩
  have hd_nn : 0 ≤ mm1BufferOneDelivTime (S · ω) (I · ω) n := by
    rw [mm1BufferOneDelivTime_def, mm1BufferOneGenTime_eq_sum]
    exact add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg (hSω j).le (hIω j).le) (hSω n).le
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_two_div_sq_mul_exp hd_nn ht_pos

private lemma mgf_delivTime [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) {t : ℝ} (ht_lam : t < lam) (ht_mu : t < mu) (n : ℕ) :
    mgf (fun ω ↦ mm1BufferOneDelivTime (S · ω) (I · ω) n) P t =
      ((mu / (mu - t)) * (lam / (lam - t))) ^ n * (mu / (mu - t)) := by
  have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.range n, (S j ω + I j ω)) :=
    Finset.measurable_sum _ fun j _ ↦ (hQ.measurable_service j).add (hQ.measurable_idle j)
  have hmgf_sum : mgf (fun ω ↦ ∑ j ∈ Finset.range n, (S j ω + I j ω)) P t =
      ((mu / (mu - t)) * (lam / (lam - t))) ^ n := by
    have h := hQ.iIndepFun_cycle.mgf_sum
      (fun j ↦ (hQ.measurable_service j).add (hQ.measurable_idle j)) (Finset.range n) (t := t)
    simp only [hQ.mgf_cycle ht_lam ht_mu, Finset.prod_const, Finset.card_range] at h
    have hfn : (∑ i ∈ Finset.range n, fun ω ↦ S i ω + I i ω) =
        fun ω ↦ ∑ j ∈ Finset.range n, (S j ω + I j ω) := by ext ω; simp
    rwa [hfn] at h
  have hadd := (hQ.indepFun_genTime_service n).mgf_add' (t := t) hsum_meas.aestronglyMeasurable
    (hQ.measurable_service n).aestronglyMeasurable
  have heq : (fun ω ↦ mm1BufferOneDelivTime (S · ω) (I · ω) n) =
      (fun ω ↦ ∑ j ∈ Finset.range n, (S j ω + I j ω)) + S n := by
    ext ω; simp [mm1BufferOneDelivTime_def, mm1BufferOneGenTime_eq_sum]
  rw [heq, hadd, hmgf_sum, hasLaw_expMeasure_mgf hQ.mu_pos ht_mu (hQ.hasLaw_service n)]

private lemma upper_tail_delivTime [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ c₁ > 0, ∃ T₀ ≥ 0, ∀ (T : ℝ) (m : ℕ),
      T₀ ≤ T → (1 + ε) * ((lam * mu) / (lam + mu)) * T ≤ m →
        P.real {ω | mm1BufferOneDelivTime (S · ω) (I · ω) m < T} ≤ Real.exp (-c₁ * T) := by
  have hlam : 0 < lam := hQ.lam_pos; have hmu : 0 < mu := hQ.mu_pos
  have hε0 : 0 < ε := hε.1
  let r : ℝ := (lam * mu) / (lam + mu); have hr : 0 < r := by dsimp only [r]; positivity
  let a : ℝ := min lam mu; have ha : 0 < a := lt_min hlam hmu
  let δ : ℝ := (ε / 4) * a; have hδ : 0 < δ := by dsimp only [δ]; positivity
  let c₁ : ℝ := δ * ((3 * ε / 4) / (1 + ε / 4))
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₁, hc₁, 0, le_rfl, fun T m hT hm ↦ ?_⟩
  have hmono : P.real {ω | mm1BufferOneDelivTime (S · ω) (I · ω) m < T} ≤
      P.real {ω | mm1BufferOneDelivTime (S · ω) (I · ω) m ≤ T} :=
    measureReal_mono fun _ hω ↦ show mm1BufferOneDelivTime _ _ m ≤ T from le_of_lt hω
  have hneg_lam : -δ < lam := by linarith
  have hneg_mu : -δ < mu := by linarith
  have hchernoff := measure_le_le_exp_mul_mgf (μ := P)
    (X := fun ω ↦ mm1BufferOneDelivTime (S · ω) (I · ω) m) (t := -δ) T
    (neg_nonpos.mpr hδ.le) (hQ.integrable_exp_mul_delivTime hneg_lam hneg_mu m)
  rw [hQ.mgf_delivTime hneg_lam hneg_mu m] at hchernoff
  have hfac_mu : mu / (mu - -δ) ≤ 1 := by
    rw [sub_neg_eq_add]; exact (div_le_one (by linarith)).mpr (by linarith)
  have hfac_lam : lam / (lam - -δ) ≤ 1 := by
    rw [sub_neg_eq_add]; exact (div_le_one (by linarith)).mpr (by linarith)
  have hbase_pos : 0 < (mu / (mu - -δ)) * (lam / (lam - -δ)) := by
    rw [sub_neg_eq_add, sub_neg_eq_add]; positivity
  have hbase_le : (mu / (mu - -δ)) * (lam / (lam - -δ)) ≤ 1 := by
    calc (mu / (mu - -δ)) * (lam / (lam - -δ))
        ≤ 1 * 1 := mul_le_mul hfac_mu hfac_lam (by rw [sub_neg_eq_add]; positivity) zero_le_one
      _ = 1 := one_mul 1
  have hpow : ((mu / (mu - -δ)) * (lam / (lam - -δ))) ^ m ≤
      ((mu / (mu - -δ)) * (lam / (lam - -δ))) ^ ((1 + ε) * r * T) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hm
  have hlog_bound (x : ℝ) (hx : 0 < x) (hax : a ≤ x) :
      Real.log (x / (x + δ)) ≤ -((δ / x) / (1 + ε / 4)) := by
    have h1 : 0 < 1 + δ / x := by positivity
    rw [show x / (x + δ) = (1 + δ / x)⁻¹ by field_simp [hx.ne'], Real.log_inv]
    have h3 := Real.one_sub_inv_le_log_of_pos h1
    have h4 : 1 - (1 + δ / x)⁻¹ = (δ / x) / (1 + δ / x) := by field_simp [h1.ne']; ring
    have h5 : δ / x ≤ ε / 4 := by rw [div_le_iff₀ hx]; dsimp only [δ]; nlinarith
    have h6 : (δ / x) / (1 + ε / 4) ≤ (δ / x) / (1 + δ / x) :=
      div_le_div_of_nonneg_left (by positivity) h1 (by linarith)
    linarith
  have hlog_prod : Real.log ((mu / (mu - -δ)) * (lam / (lam - -δ))) ≤
      -(δ / (r * (1 + ε / 4))) := by
    rw [sub_neg_eq_add, sub_neg_eq_add, Real.log_mul (by positivity) (by positivity)]
    have h1 := hlog_bound mu hmu (min_le_right lam mu)
    have h2 := hlog_bound lam hlam (min_le_left lam mu)
    have hsum_eq : -((δ / mu) / (1 + ε / 4)) + -((δ / lam) / (1 + ε / 4)) =
        -(δ / (r * (1 + ε / 4))) := by
      dsimp only [r]
      field_simp [hlam.ne', hmu.ne', (add_pos hlam hmu).ne', (by linarith : 1 + ε / 4 ≠ 0)]; ring
    linarith
  have hexp_le : -(-δ) * T + Real.log ((mu / (mu - -δ)) * (lam / (lam - -δ))) *
      ((1 + ε) * r * T) ≤ -c₁ * T := by
    have hmul := mul_le_mul_of_nonneg_right hlog_prod (by positivity : 0 ≤ (1 + ε) * r * T)
    have heq : δ * T + -(δ / (r * (1 + ε / 4))) * ((1 + ε) * r * T) = -c₁ * T := by
      dsimp only [c₁]; field_simp [hr.ne', (by linarith : 1 + ε / 4 ≠ 0)]; ring
    linarith
  calc P.real {ω | mm1BufferOneDelivTime (S · ω) (I · ω) m < T}
      ≤ P.real {ω | mm1BufferOneDelivTime (S · ω) (I · ω) m ≤ T} := hmono
    _ ≤ Real.exp (-(-δ) * T) * (((mu / (mu - -δ)) * (lam / (lam - -δ))) ^ m *
          (mu / (mu - -δ))) := hchernoff
    _ ≤ Real.exp (-(-δ) * T) *
          (((mu / (mu - -δ)) * (lam / (lam - -δ))) ^ ((1 + ε) * r * T) * 1) := by gcongr
    _ = Real.exp (-(-δ) * T + Real.log ((mu / (mu - -δ)) * (lam / (lam - -δ))) *
          ((1 + ε) * r * T)) := by
        rw [mul_one, Real.rpow_def_of_pos hbase_pos, ← Real.exp_add]
    _ ≤ Real.exp (-c₁ * T) := Real.exp_le_exp.mpr hexp_le

private lemma lower_tail_sq_delivTime [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ C₂ ≥ 0, ∃ c₂ > 0, ∃ T₀ ≥ 0, ∀ (T : ℝ) (n : ℕ),
      T₀ ≤ T → (n : ℝ) ≤ (1 - ε) * ((lam * mu) / (lam + mu)) * T →
        ∫ ω, (if T < mm1BufferOneDelivTime (S · ω) (I · ω) n then
          (mm1BufferOneDelivTime (S · ω) (I · ω) n) ^ 2 else 0) ∂P ≤
            C₂ * Real.exp (-c₂ * T) := by
  have hlam : 0 < lam := hQ.lam_pos; have hmu : 0 < mu := hQ.mu_pos
  have hε0 : 0 < ε := hε.1
  let r : ℝ := (lam * mu) / (lam + mu); have hr : 0 < r := by dsimp only [r]; positivity
  let a : ℝ := min lam mu; have ha : 0 < a := lt_min hlam hmu
  let θ : ℝ := (ε / 4) * a; let α : ℝ := (ε / 4) * θ; let β : ℝ := (1 - ε / 4) * θ
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hα : 0 < α := by dsimp only [α]; positivity
  have h1ε4 : 0 < 1 - ε / 4 := by linarith [hε.2]
  have hβ : 0 < β := mul_pos h1ε4 hθ
  have hαβ : α + β = θ := by dsimp only [α, β]; ring
  have hθ_lt_lam : θ < lam := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (min_le_left lam mu) (by linarith)) (by nlinarith [hε.2])
  have hθ_lt_mu : θ < mu := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (min_le_right lam mu) (by linarith)) (by nlinarith [hε.2])
  let C₂ : ℝ := (2 / α ^ 2) * (mu / (mu - θ))
  let c₂ : ℝ := θ * (ε / 2)
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; have : 0 < mu - θ := sub_pos.mpr hθ_lt_mu; positivity
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  refine ⟨C₂, hC₂, c₂, hc₂, 0, le_rfl, fun T n hT hn ↦ ?_⟩
  let D : Ω → ℝ := fun ω ↦ mm1BufferOneDelivTime (S · ω) (I · ω) n
  have hpt : ∀ᵐ ω ∂P,
      (if T < D ω then (D ω) ^ 2 else 0) ≤
        ((2 / α ^ 2) * Real.exp (-β * T)) * Real.exp (θ * D ω) := by
    filter_upwards [hQ.ae_pos_all] with ω ⟨hSω, hIω⟩
    have hD_nn : 0 ≤ D ω := by
      dsimp only [D]; rw [mm1BufferOneDelivTime_def, mm1BufferOneGenTime_eq_sum]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg (hSω j).le (hIω j).le) (hSω n).le
    split_ifs with hgt
    · have hsq := sq_le_two_div_sq_mul_exp hD_nn hα
      have hexp : Real.exp (α * D ω) ≤ Real.exp (-β * T) * Real.exp (θ * D ω) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hαβ, hβ])
      calc (D ω) ^ 2 ≤ (2 / α ^ 2) * Real.exp (α * D ω) := hsq
        _ ≤ (2 / α ^ 2) * (Real.exp (-β * T) * Real.exp (θ * D ω)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = ((2 / α ^ 2) * Real.exp (-β * T)) * Real.exp (θ * D ω) := by ring
    · positivity
  have hint_lhs : Integrable (fun ω ↦ if T < D ω then (D ω) ^ 2 else 0) P := by
    rw [show (fun ω ↦ if T < D ω then (D ω) ^ 2 else 0) =
        {ω | T < D ω}.indicator (fun ω ↦ (D ω) ^ 2) from
      funext fun ω ↦ by simp only [Set.indicator, mem_ofPred_eq]]
    exact (hQ.integrable_sq_delivTime n).indicator
      (measurableSet_lt measurable_const (hQ.measurable_delivTime n))
  have hint_le : ∫ ω, (if T < D ω then (D ω) ^ 2 else 0) ∂P ≤
      ((2 / α ^ 2) * Real.exp (-β * T)) * mgf D P θ := by
    calc ∫ ω, (if T < D ω then (D ω) ^ 2 else 0) ∂P
        ≤ ∫ ω, ((2 / α ^ 2) * Real.exp (-β * T)) * Real.exp (θ * D ω) ∂P :=
          integral_mono_ae hint_lhs
            ((hQ.integrable_exp_mul_delivTime hθ_lt_lam hθ_lt_mu n).const_mul _) hpt
      _ = ((2 / α ^ 2) * Real.exp (-β * T)) * mgf D P θ := by rw [integral_const_mul, mgf]
  have hbase_ge : 1 ≤ (mu / (mu - θ)) * (lam / (lam - θ)) :=
    one_le_mul_of_one_le_of_one_le
      ((one_le_div (sub_pos.mpr hθ_lt_mu)).mpr (by linarith))
      ((one_le_div (sub_pos.mpr hθ_lt_lam)).mpr (by linarith))
  have hbase_pos : 0 < (mu / (mu - θ)) * (lam / (lam - θ)) := lt_of_lt_of_le zero_lt_one hbase_ge
  have hpow : ((mu / (mu - θ)) * (lam / (lam - θ))) ^ n ≤
      Real.exp (Real.log ((mu / (mu - θ)) * (lam / (lam - θ))) * ((1 - ε) * r * T)) := by
    rw [← Real.rpow_natCast]
    calc ((mu / (mu - θ)) * (lam / (lam - θ))) ^ (n : ℝ)
        ≤ ((mu / (mu - θ)) * (lam / (lam - θ))) ^ ((1 - ε) * r * T) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge hn
      _ = _ := Real.rpow_def_of_pos hbase_pos _
  have hlog_bound (x : ℝ) (hx : 0 < x) (hax : a ≤ x) (hθx : θ < x) :
      Real.log (x / (x - θ)) ≤ (θ / x) / (1 - ε / 4) := by
    have h1 : 0 < 1 - θ / x := by rw [sub_pos, div_lt_one hx]; exact hθx
    rw [show x / (x - θ) =
      (1 - θ / x)⁻¹ by field_simp [hx.ne', (sub_pos.mpr hθx).ne'], Real.log_inv]
    have h3 := Real.one_sub_inv_le_log_of_pos h1
    have h4 : 1 - (1 - θ / x)⁻¹ = -((θ / x) / (1 - θ / x)) := by field_simp [h1.ne']; ring
    have h5 : θ / x ≤ ε / 4 := by rw [div_le_iff₀ hx]; dsimp only [θ]; nlinarith
    have h6 : (θ / x) / (1 - θ / x) ≤ (θ / x) / (1 - ε / 4) :=
      div_le_div_of_nonneg_left (by positivity) h1ε4 (by linarith)
    linarith
  have hlog_prod : Real.log ((mu / (mu - θ)) * (lam / (lam - θ))) ≤
      θ / (r * (1 - ε / 4)) := by
    rw [Real.log_mul (div_pos hmu (sub_pos.mpr hθ_lt_mu)).ne'
      (div_pos hlam (sub_pos.mpr hθ_lt_lam)).ne']
    have h1 := hlog_bound mu hmu (min_le_right lam mu) hθ_lt_mu
    have h2 := hlog_bound lam hlam (min_le_left lam mu) hθ_lt_lam
    have hsum_eq : (θ / mu) / (1 - ε / 4) + (θ / lam) / (1 - ε / 4) =
        θ / (r * (1 - ε / 4)) := by
      dsimp only [r]; field_simp [hlam.ne', hmu.ne', (add_pos hlam hmu).ne', h1ε4.ne']
    linarith
  have hexp_le : -β * T + Real.log ((mu / (mu - θ)) * (lam / (lam - θ))) * ((1 - ε) * r * T) ≤
      -c₂ * T := by
    have h1ε_nn : 0 ≤ (1 - ε) * r * T :=
      mul_nonneg (mul_nonneg (by linarith [hε.2]) hr.le) hT
    have hmul := mul_le_mul_of_nonneg_right hlog_prod h1ε_nn
    have hsimp : (θ / (r * (1 - ε / 4))) * ((1 - ε) * r * T) =
        θ * ((1 - ε) / (1 - ε / 4)) * T := by field_simp [hr.ne', h1ε4.ne']
    have hdiff : -β + θ * ((1 - ε) / (1 - ε / 4)) ≤ -c₂ := by
      dsimp only [β, c₂]
      rw [← sub_nonneg]
      have hid : -(θ * (ε / 2)) - (-((1 - ε / 4) * θ) + θ * ((1 - ε) / (1 - ε / 4))) =
          θ * (3 * ε ^ 2 / 16) / (1 - ε / 4) := by
        have h4ε : 4 - ε ≠ 0 := by linarith [hε.2]
        field_simp [h1ε4.ne', h4ε]; ring
      rw [hid]; positivity
    nlinarith [mul_le_mul_of_nonneg_right hdiff hT]
  rw [hQ.mgf_delivTime hθ_lt_lam hθ_lt_mu n] at hint_le
  refine hint_le.trans ?_
  calc ((2 / α ^ 2) * Real.exp (-β * T)) *
        (((mu / (mu - θ)) * (lam / (lam - θ))) ^ n * (mu / (mu - θ)))
      = C₂ * (Real.exp (-β * T) * ((mu / (mu - θ)) * (lam / (lam - θ))) ^ n) := by
        dsimp only [C₂]; ring
    _ ≤ C₂ * (Real.exp (-β * T) *
          Real.exp (Real.log ((mu / (mu - θ)) * (lam / (lam - θ))) * ((1 - ε) * r * T))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)) hC₂
    _ = C₂ * Real.exp (-β * T +
          Real.log ((mu / (mu - θ)) * (lam / (lam - θ))) * ((1 - ε) * r * T)) := by
        rw [← Real.exp_add]
    _ ≤ C₂ * Real.exp (-c₂ * T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC₂

/-- **Expected Time-Average AoI Convergence for Bufferless $M/M/1/1$**: for any bufferless
$M/M/1/1$ queue on a probability space `(Ω, P)`,
`T⁻¹ * 𝔼[∫_0^T Δ(τ) dτ] → mm1BufferOneAverageAoI lam mu` as `T → ∞`. -/
theorem tendsto_integral_timeAvg_ageOfInformation [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ ω, cumulativeAoI (mm1BufferOneGenTime (S · ω) (I · ω))
          (mm1BufferOneDelivTime (S · ω) (I · ω)) T ∂P)
      atTop (𝓝 (mm1BufferOneAverageAoI lam mu)) := by
  have hlam : 0 < lam := hQ.lam_pos; have hmu : 0 < mu := hQ.mu_pos
  refine tendsto_integral_div_cumulativeAoI (r := (lam * mu) / (lam + mu)) (by positivity)
    (mm1BufferOneAverageAoI_pos hlam hmu)
    (fun k ↦ hQ.measurable_genTime k) (fun k ↦ hQ.measurable_delivTime k)
    (fun ω ↦ mm1BufferOneGenTime_zero _ _) ?_ ?_ ?_ ?_ hQ.ae_tendsto_delivTime_atTop
    (fun k hk ↦ hQ.integral_aoiTrapezoidArea hk)
    (fun k hk ↦ hQ.integrable_aoiTrapezoidArea k hk)
    (C := 2 / mu ^ 2) ?_ ?_ (fun n ↦ hQ.integrable_sq_delivTime n)
    (fun _ hε ↦ hQ.upper_tail_delivTime hε) (fun _ hε ↦ hQ.lower_tail_sq_delivTime hε)
  · filter_upwards [hQ.ae_pos_all] with ω ⟨hSω, _⟩
    rw [mm1BufferOneDelivTime_def, mm1BufferOneGenTime_zero, zero_add]; exact (hSω 0).le
  · filter_upwards [hQ.ae_pos_all] with ω ⟨hSω, hIω⟩
    exact monotone_mm1BufferOneGenTime (fun k ↦ (hSω k).le) (fun k ↦ (hIω k).le)
  · filter_upwards [hQ.ae_pos_all] with ω ⟨hSω, hIω⟩
    exact monotone_mm1BufferOneDelivTime (fun k ↦ (hSω k).le) (fun k ↦ (hIω k).le)
  · filter_upwards [hQ.ae_pos_all] with ω ⟨hSω, _⟩
    exact fun k ↦ mm1BufferOneGenTime_le_delivTime (fun j ↦ (hSω j).le) k
  · intro n
    have heq : (fun ω ↦ (mm1BufferOneDelivTime (S · ω) (I · ω) n -
        mm1BufferOneGenTime (S · ω) (I · ω) n) ^ 2) = fun ω ↦ (S n ω) ^ 2 := by
      ext ω; simp [mm1BufferOneDelivTime_def]
    rw [heq, hasLaw_expMeasure_integral_pow hmu (hQ.hasLaw_service n) 2]; norm_num
  · intro n
    have heq : (fun ω ↦ (mm1BufferOneDelivTime (S · ω) (I · ω) n -
        mm1BufferOneGenTime (S · ω) (I · ω) n) ^ 2) = fun ω ↦ (S n ω) ^ 2 := by
      ext ω; simp [mm1BufferOneDelivTime_def]
    rw [heq]; exact hasLaw_expMeasure_integrable_pow hmu (hQ.hasLaw_service n) 2

private lemma ae_tendsto_sum_aoiTrapezoidArea_div [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n,
          aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
            (mm1BufferOneDelivTime (S · ω) (I · ω)) k) / (n : ℝ))
      atTop (𝓝 (mm1BufferOneAverageAoI lam mu / ((lam * mu) / (lam + mu)))) := by
  let Q : ℕ → Ω → ℝ := fun m ω ↦
    aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
      (mm1BufferOneDelivTime (S · ω) (I · ω)) (m + 1)
  let μQ : ℝ := mm1BufferOneAverageAoI lam mu / ((lam * mu) / (lam + mu))
  have hQ_int (m : ℕ) : Integrable (Q m) P := hQ.integrable_aoiTrapezoidArea (m + 1) (by omega)
  have hQ_exp (m : ℕ) : ∫ ω, Q m ω ∂P = μQ := hQ.integral_aoiTrapezoidArea (Nat.le_add_left 1 m)
  have hpair_meas (j : ℕ) : Measurable (fun ω ↦ (S j ω, I j ω)) :=
    (hQ.measurable_service j).prodMk (hQ.measurable_idle j)
  have hpair_law (j : ℕ) : HasLaw (fun ω ↦ (S j ω, I j ω))
      ((expMeasure mu).prod (expMeasure lam)) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hQ.hasLaw_service j) (hQ.hasLaw_idle j)).mp
      (hQ.indepFun_step j)
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (1 / 2 : ℝ) * p.1.1 ^ 2 + (1 / 2 : ℝ) * p.1.2 ^ 2 +
      p.1.1 * p.1.2 + p.1.1 * p.2.1 + p.1.2 * p.2.1
  have hΦ_meas : Measurable Φ := by fun_prop
  have hQ_eq (m : ℕ) : Q m = Φ ∘ fun ω ↦ ((S m ω, I m ω), (S (m + 1) ω, I (m + 1) ω)) := by
    ext ω; exact aoiTrapezoidArea_mm1BufferOne (S · ω) (I · ω) m
  have hQ_ident (m₁ m₂ : ℕ) : IdentDistrib (Q m₁) (Q m₂) P P := by
    have hlaw (m : ℕ) : HasLaw (fun ω ↦ ((S m ω, I m ω), (S (m + 1) ω, I (m + 1) ω)))
        (((expMeasure mu).prod (expMeasure lam)).prod ((expMeasure mu).prod (expMeasure lam))) P :=
      (indepFun_iff_hasLaw_prodMk_prod (hpair_law m) (hpair_law (m + 1))).mp
        (hQ.iIndepFun_pair.indepFun (Nat.ne_of_lt (Nat.lt_succ_self m)))
    rw [hQ_eq m₁, hQ_eq m₂]
    exact ((hlaw m₁).identDistrib (hlaw m₂)).comp hΦ_meas
  have hQ_indep_of_dist (a b : ℕ) (hdist : a + 1 < b ∨ b + 1 < a) : IndepFun (Q a) (Q b) P := by
    let A : Finset ℕ := {a, a + 1}; let B : Finset ℕ := {b, b + 1}
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_iff_ne]; intro x hx y hy; simp [A, B] at hx hy; omega
    have hfin := hQ.iIndepFun_pair.indepFun_finset A B hdisj hpair_meas
    let a0 : A := ⟨a, by simp [A]⟩; let a1 : A := ⟨a + 1, by simp [A]⟩
    let b0 : B := ⟨b, by simp [B]⟩; let b1 : B := ⟨b + 1, by simp [B]⟩
    let ψA : (A → ℝ × ℝ) → ℝ := fun f ↦ Φ (f a0, f a1)
    let ψB : (B → ℝ × ℝ) → ℝ := fun f ↦ Φ (f b0, f b1)
    have hψA : Measurable ψA :=
      hΦ_meas.comp ((measurable_pi_apply a0).prodMk (measurable_pi_apply a1))
    have hψB : Measurable ψB :=
      hΦ_meas.comp ((measurable_pi_apply b0).prodMk (measurable_pi_apply b1))
    have hc := hfin.comp hψA hψB
    have hL : ψA ∘ (fun ω (i : A) ↦ (S i.val ω, I i.val ω)) = Q a := by
      ext ω; exact (aoiTrapezoidArea_mm1BufferOne (S · ω) (I · ω) a).symm
    have hR : ψB ∘ (fun ω (i : B) ↦ (S i.val ω, I i.val ω)) = Q b := by
      ext ω; exact (aoiTrapezoidArea_mm1BufferOne (S · ω) (I · ω) b).symm
    rwa [hL, hR] at hc
  have h_even := strong_law_ae_real (μ := P) (fun j ↦ Q (2 * j)) (hQ_int 0)
    (fun i j hij ↦ hQ_indep_of_dist (2 * i) (2 * j) (by omega)) (fun j ↦ hQ_ident (2 * j) 0)
  have h_odd := strong_law_ae_real (μ := P) (fun j ↦ Q (2 * j + 1)) (hQ_int 1)
    (fun i j hij ↦ hQ_indep_of_dist (2 * i + 1) (2 * j + 1) (by omega))
    (fun j ↦ hQ_ident (2 * j + 1) 1)
  rw [hQ_exp 0] at h_even; rw [hQ_exp 1] at h_odd
  filter_upwards [h_even, h_odd] with ω heven hodd
  have hsum_split (n : ℕ) :
      ∑ k ∈ Finset.Icc 1 n,
        aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
          (mm1BufferOneDelivTime (S · ω) (I · ω)) k =
      (∑ j ∈ Finset.range ((n + 1) / 2), Q (2 * j) ω) +
        (∑ j ∈ Finset.range (n / 2), Q (2 * j + 1) ω) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
      by_cases hpar : Even n
      · obtain ⟨r, hr⟩ := hpar
        rw [show (n + 1 + 1) / 2 = r + 1 by omega, show (n + 1) / 2 = r by omega,
          show n / 2 = r by omega, Finset.sum_range_succ,
          show aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
            (mm1BufferOneDelivTime (S · ω) (I · ω)) (n + 1) = Q (2 * r) ω by
            dsimp only [Q]; congr 2; omega]; ring
      · rw [Nat.not_even_iff_odd] at hpar; obtain ⟨r, hr⟩ := hpar
        rw [show (n + 1 + 1) / 2 = r + 1 by omega, show (n + 1) / 2 = r + 1 by omega,
          show n / 2 = r by omega, Finset.sum_range_succ (fun j ↦ Q (2 * j + 1) ω),
          show aoiTrapezoidArea (mm1BufferOneGenTime (S · ω) (I · ω))
            (mm1BufferOneDelivTime (S · ω) (I · ω)) (n + 1) = Q (2 * r + 1) ω by
            dsimp only [Q]; rw [hr]]
        ring
  have hdiv2_top : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hratio_even : Tendsto (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
    have hhi : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)
    have h1 : 1 < (n : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : (1 / 2 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; linarith
      linarith
    · have : (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 2 + 1 / (2 * (n : ℝ)) := by
        rw [div_le_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
      have : 1 / (2 * (n : ℝ)) < ε := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hratio_odd : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hratio_even
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : (((n + 1) / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : (n + 1) / 2 + n / 2 = n)
    field_simp [hn0]; linarith
  have hcomb := ((heven.comp (hdiv2_top.comp (tendsto_add_atTop_nat 1))).mul hratio_even).add
    ((hodd.comp hdiv2_top).mul hratio_odd)
  rw [show μQ * (1 / 2 : ℝ) + μQ * (1 / 2 : ℝ) = μQ by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [hsum_split n, add_div]
  have hn1 : (((n + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
  rw [div_mul_div_cancel₀ hn1, div_mul_div_cancel₀ hn2]

private lemma ae_tendsto_sq_service_div [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (S n ω) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hS0 := hasLaw_expMeasure_integrable_pow hQ.mu_pos (hQ.hasLaw_service 0) 2
  have hS_indep : iIndepFun (fun k ω ↦ (S k ω) ^ 2) P :=
    hQ.iIndepFun_pair.comp (fun _ p ↦ p.1 ^ 2) fun _ ↦ measurable_fst.pow_const 2
  have hSLLN := strong_law_ae_real (μ := P) (fun k ω ↦ (S k ω) ^ 2) hS0
    (fun i j hij ↦ hS_indep.indepFun hij)
    (fun k ↦ ((hQ.hasLaw_service k).identDistrib (hQ.hasLaw_service 0)).sq)
  filter_upwards [hSLLN] with ω hω
  exact tendsto_term_div_zero_of_cesaro hω

/-- **Almost-Sure Time-Average AoI Convergence for Bufferless $M/M/1/1$**: for any bufferless
$M/M/1/1$ queue on a probability space `(Ω, P)`, almost surely
`T⁻¹ * ∫_0^T Δ(τ) dτ → mm1BufferOneAverageAoI lam mu` as `T → ∞`. -/
theorem ae_tendsto_timeAvg_ageOfInformation [IsProbabilityMeasure P]
    (hQ : IsMM1BufferOneQueue lam mu S I P) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦
        T⁻¹ * cumulativeAoI (mm1BufferOneGenTime (S · ω) (I · ω))
          (mm1BufferOneDelivTime (S · ω) (I · ω)) T)
      atTop (𝓝 (mm1BufferOneAverageAoI lam mu)) := by
  have hlam : 0 < lam := hQ.lam_pos; have hmu : 0 < mu := hQ.mu_pos
  let r : ℝ := (lam * mu) / (lam + mu); have hr : 0 < r := by dsimp only [r]; positivity
  have hinv_r : mu⁻¹ + lam⁻¹ = r⁻¹ := by
    dsimp only [r]; field_simp [hlam.ne', hmu.ne', (add_pos hlam hmu).ne']
  let Δ : ℝ := mm1BufferOneAverageAoI lam mu
  filter_upwards [hQ.ae_pos_all, hQ.ae_tendsto_delivTime_div, hQ.ae_tendsto_delivTime_atTop,
    hQ.ae_tendsto_sum_aoiTrapezoidArea_div, hQ.ae_tendsto_sq_service_div] with
    ω ⟨hSω, hIω⟩ hdeliv_div hdeliv_top htrap_div hsq_div
  let t : ℕ → ℝ := mm1BufferOneGenTime (S · ω) (I · ω)
  let d : ℕ → ℝ := mm1BufferOneDelivTime (S · ω) (I · ω)
  have ht0 : t 0 = 0 := mm1BufferOneGenTime_zero _ _
  have hd0_pos : 0 < d 0 := by
    dsimp only [d]; rw [mm1BufferOneDelivTime_def, mm1BufferOneGenTime_zero, zero_add]; exact hSω 0
  have ht_mono : Monotone t :=
    monotone_mm1BufferOneGenTime (fun k ↦ (hSω k).le) (fun k ↦ (hIω k).le)
  have hd_mono : Monotone d :=
    monotone_mm1BufferOneDelivTime (fun k ↦ (hSω k).le) (fun k ↦ (hIω k).le)
  have htd : ∀ k, t k ≤ d k := fun k ↦ mm1BufferOneGenTime_le_delivTime (fun j ↦ (hSω j).le) k
  have hcum_div : Tendsto (fun n : ℕ ↦ cumulativeAoI t d (d n) / (n : ℝ)) atTop (𝓝 (Δ / r)) := by
    have h := htrap_div.add (hsq_div.const_mul (1 / 2 : ℝ))
    rw [mul_zero, add_zero] at h
    refine h.congr fun n ↦ ?_
    rw [cumulativeAoI_deliv_eq ht0 hd0_pos.le ht_mono hd_mono hdeliv_top n]
    have hdiff : d n - t n = S n ω := by simp [d, t, mm1BufferOneDelivTime_def]
    rw [hdiff, add_div, mul_div_assoc]
  have hcum_div_d : Tendsto (fun n : ℕ ↦ cumulativeAoI t d (d n) / d n) atTop (𝓝 Δ) := by
    have h := hcum_div.div (hinv_r ▸ hdeliv_div) (inv_ne_zero hr.ne')
    rw [show (Δ / r) / r⁻¹ = Δ by field_simp [hr.ne']] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) _ _
  have hd_ratio : Tendsto (fun n : ℕ ↦ d (n + 1) / d n) atTop (𝓝 1) := by
    have hr_ne : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
    have hshift : Tendsto (fun n : ℕ ↦ d (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 r⁻¹) := by
      have h0 := (hinv_r ▸ hdeliv_div).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun n ↦ ?_; simp [d]
    have h1 := (hshift.mul tendsto_nat_succ_div).div (hinv_r ▸ hdeliv_div) hr_ne
    rw [mul_one, div_self hr_ne] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Pi.div_apply, Pi.mul_apply, d]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn0, hn1]
  have hup_seq : Tendsto (fun n : ℕ ↦ cumulativeAoI t d (d (n + 1)) / d n) atTop (𝓝 Δ) := by
    have h := (hcum_div_d.comp (tendsto_add_atTop_nat 1)).mul hd_ratio
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hdeliv_top.eventually_gt_atTop 0] with n hn
    have hdn1 : 0 < d (n + 1) := lt_of_lt_of_le hn (hd_mono (Nat.le_succ n))
    dsimp only [Function.comp_def, Pi.mul_apply]
    field_simp [hdn1.ne']
  have hlo_seq : Tendsto (fun n : ℕ ↦ cumulativeAoI t d (d n) / d (n + 1)) atTop (𝓝 Δ) := by
    have h := hcum_div_d.div hd_ratio one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hdeliv_top.eventually_gt_atTop 0] with n hn
    have hdn : 0 < d n := hn
    have hdn1 : 0 < d (n + 1) := lt_of_lt_of_le hdn (hd_mono (Nat.le_succ n))
    dsimp only [Pi.div_apply]
    field_simp [hdn.ne', hdn1.ne']
  have hN_top : Tendsto (fun T : ℝ ↦ latestDeliveredIndex d T) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M; refine ⟨d M, fun T hT ↦ ?_⟩
    rw [latestDeliveredIndex_def]
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hdeliv_top (T + 1)
    have hbdd : BddAbove {k : ℕ | d k ≤ T} := ⟨B, fun k hk ↦ by
      have hk' : d k ≤ T := hk; by_contra! hlt; linarith [hB k hlt.le, hk']⟩
    exact le_csSup hbdd hT
  have hbracket (T : ℝ) (hTd0 : d 0 ≤ T) :
      d (latestDeliveredIndex d T) ≤ T ∧ T < d (latestDeliveredIndex d T + 1) := by
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hdeliv_top (T + 1)
    have hbdd : BddAbove {k : ℕ | d k ≤ T} := ⟨B, fun k hk ↦ by
      have hk' : d k ≤ T := hk; by_contra! hlt; linarith [hB k hlt.le, hk']⟩
    refine ⟨Nat.sSup_mem ⟨0, hTd0⟩ hbdd, ?_⟩
    by_contra hle; push Not at hle
    have : latestDeliveredIndex d T + 1 ≤ latestDeliveredIndex d T := le_csSup hbdd hle
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo_seq.comp hN_top)
    (hup_seq.comp hN_top) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 (d 0))] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
    obtain ⟨hdn_le, hT_lt⟩ := hbracket T (le_trans (le_max_right _ _) hT)
    have hdn_nn : 0 ≤ d (latestDeliveredIndex d T) :=
      hd0_pos.le.trans (hd_mono (Nat.zero_le _))
    have hcum_le := monotoneOn_cumulativeAoI ht0 ht_mono hd_mono htd hdeliv_top
      hdn_nn hT_pos.le hdn_le
    have hcum_nn := cumulativeAoI_nonneg ht0 hd_mono htd hdn_nn
    dsimp only [Function.comp_def]; rw [inv_mul_eq_div]
    exact (div_le_div_of_nonneg_left hcum_nn hT_pos hT_lt.le).trans
      (div_le_div_of_nonneg_right hcum_le hT_pos.le)
  · filter_upwards [eventually_ge_atTop (max 1 (d 0))] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
    obtain ⟨hdn_le, hT_lt⟩ := hbracket T (le_trans (le_max_right _ _) hT)
    have hdn_pos : 0 < d (latestDeliveredIndex d T) :=
      lt_of_lt_of_le hd0_pos (hd_mono (Nat.zero_le _))
    have hcum_le := monotoneOn_cumulativeAoI ht0 ht_mono hd_mono htd hdeliv_top
      hT_pos.le (hT_pos.le.trans hT_lt.le) hT_lt.le
    have hcum_nn := cumulativeAoI_nonneg ht0 hd_mono htd (hT_pos.le.trans hT_lt.le)
    dsimp only [Function.comp_def]; rw [inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right hcum_le hT_pos.le).trans
      (div_le_div_of_nonneg_left hcum_nn hdn_pos hdn_le)

end IsMM1BufferOneQueue

/-- Canonical i.i.d. product path measure on `ℕ → ℝ × ℝ` with independent `expMeasure mu`
service times and `expMeasure lam` post-departure idle times in each cycle. -/
@[expose] def mm1BufferOnePathMeasure (lam mu : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam)

/-- Definitional formula for `ProbabilityTheory.mm1BufferOnePathMeasure`. -/
theorem mm1BufferOnePathMeasure_def (lam mu : ℝ) :
    mm1BufferOnePathMeasure lam mu =
      Measure.infinitePi fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam) := rfl

/-- For `0 < lam` and `0 < mu`, `mm1BufferOnePathMeasure lam mu` is a probability measure. -/
theorem isProbabilityMeasure_mm1BufferOnePathMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    IsProbabilityMeasure (mm1BufferOnePathMeasure lam mu) := by
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [mm1BufferOnePathMeasure_def]
  infer_instance

/-- Under `mm1BufferOnePathMeasure lam mu` (`0 < lam`, `0 < mu`), the coordinate processes
`S n ω = (ω n).1` and `I n ω = (ω n).2` form a canonical bufferless $M/M/1/1$ queue. -/
theorem isMM1BufferOneQueue_mm1BufferOnePathMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    IsMM1BufferOneQueue lam mu (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2)
      (mm1BufferOnePathMeasure lam mu) := by
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have _ := isProbabilityMeasure_mm1BufferOnePathMeasure hlam hmu
  have hpair_mp (n : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ × ℝ ↦ ω n)
      (mm1BufferOnePathMeasure lam mu) ((expMeasure mu).prod (expMeasure lam)) := by
    rw [mm1BufferOnePathMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam)) n
  refine ⟨fun n ↦ measurable_fst.comp (measurable_pi_apply n),
    fun n ↦ measurable_snd.comp (measurable_pi_apply n),
    fun n ↦ (measurePreserving_fst.comp (hpair_mp n)).hasLaw,
    fun n ↦ (measurePreserving_snd.comp (hpair_mp n)).hasLaw,
    fun n ↦ (indepFun_iff_hasLaw_prodMk_prod
      (measurePreserving_fst.comp (hpair_mp n)).hasLaw
      (measurePreserving_snd.comp (hpair_mp n)).hasLaw).mpr (hpair_mp n).hasLaw, ?_⟩
  simpa only [mm1BufferOnePathMeasure_def] using
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ (expMeasure mu).prod (expMeasure lam))
      (X := fun _ (p : ℝ × ℝ) ↦ p) fun _ ↦ measurable_id

/-- Expected time-average AoI convergence on the canonical bufferless $M/M/1/1$ path space
`(ℕ → ℝ × ℝ, mm1BufferOnePathMeasure lam mu)` for all `0 < lam`, `0 < mu`. -/
theorem tendsto_integral_timeAvg_mm1BufferOnePathMeasure {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ ω, cumulativeAoI (mm1BufferOneGenTime (fun n ↦ (ω n).1) (fun n ↦ (ω n).2))
          (mm1BufferOneDelivTime (fun n ↦ (ω n).1) (fun n ↦ (ω n).2)) T
          ∂mm1BufferOnePathMeasure lam mu)
      atTop (𝓝 (mm1BufferOneAverageAoI lam mu)) := by
  have _ := isProbabilityMeasure_mm1BufferOnePathMeasure hlam hmu
  exact (isMM1BufferOneQueue_mm1BufferOnePathMeasure hlam
    hmu).tendsto_integral_timeAvg_ageOfInformation

/-- Load-parameterized expected time-average AoI convergence on the canonical bufferless
$M/M/1/1$ path space for all `0 < lam`, `0 < mu`. -/
theorem tendsto_integral_timeAvg_mm1BufferOnePathMeasure_byLoad {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ ω, cumulativeAoI (mm1BufferOneGenTime (fun n ↦ (ω n).1) (fun n ↦ (ω n).2))
          (mm1BufferOneDelivTime (fun n ↦ (ω n).1) (fun n ↦ (ω n).2)) T
          ∂mm1BufferOnePathMeasure lam mu)
      atTop (𝓝 (mm1BufferOneAverageAoIByLoad mu (lam / mu))) := by
  rw [← mm1BufferOneAverageAoI_eq_mm1BufferOneAverageAoIByLoad]
  exact tendsto_integral_timeAvg_mm1BufferOnePathMeasure hlam hmu

/-- Benchmark evaluation of the bufferless $M/M/1/1$ stationary average AoI at
$(\lambda, \mu) = (1/2, 1)$: $\Delta_{M/M/1/1}(1/2, 1) = 10/3$. -/
theorem mm1BufferOneAverageAoI_half_one : mm1BufferOneAverageAoI (1 / 2) 1 = 10 / 3 := by
  rw [mm1BufferOneAverageAoI_def]; norm_num

end BufferlessProcess

end ProbabilityTheory

end
