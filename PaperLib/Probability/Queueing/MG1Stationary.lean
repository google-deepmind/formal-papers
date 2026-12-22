module

public import PaperLib.Probability.Queueing.StateDependentMG1

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.Determinacy

/-!
# Stationary Distribution of the $M_n/G/1/S$ Queue

This module builds on `PaperLib.Probability.Queueing.StateDependentMG1` to establish the mean
residual service-time recursion, exact finite-capacity stationary queue-length distribution,
rate-balance throughput conservation, and exponential birth-death reduction of the state-dependent
$M_n/G/1/S$ queue, under standard Lean axioms:

1. **Mean residual service-time recursion**: first-moment formula `mnG1MeanResidual` and the
   recursions `mnG1MeanResidual_one` and `mnG1MeanResidual_succ` (Economou and Manou 2016,
   Corollary 3.1).
2. **Finite-capacity $M_n/G/1/S$ stationary distribution**: product factors `mnG1LevelProd`,
   expected services per busy period `mnG1BusyServices`, stationary probabilities
   `mnG1StationaryProb`, equivalence with the $R(S - 1)$ form (Abouee-Mehrizi and Baron 2016,
   Corollary 4), nonnegativity, total-mass normalization, telescoped $G^*(\lambda_1)$ form,
   throughput balance, and exponential-service birth-death specialization.

## Main declarations

* `ProbabilityTheory.mnG1MeanResidual`, `ProbabilityTheory.mnG1MeanResidual_zero`,
  `ProbabilityTheory.mnG1MeanResidual_one`, `ProbabilityTheory.mnG1MeanResidual_succ`,
  `ProbabilityTheory.mnG1MeanResidual_nonneg`.
* `ProbabilityTheory.mnG1LevelProd`, `ProbabilityTheory.mnG1BusyServices`,
  `ProbabilityTheory.mnG1StationaryProb`.
* `ProbabilityTheory.mnG1StationaryProb_zero_eq_aboueeMehrizi`,
  `ProbabilityTheory.mnG1StationaryProb_nonneg`, `ProbabilityTheory.mnG1StationaryProb_zero_pos`,
  `ProbabilityTheory.sum_mnG1StationaryProb`,
  `ProbabilityTheory.mnG1StationaryProb_zero_eq_telescoped`,
  `ProbabilityTheory.sum_mul_mnG1StationaryProb_eq_throughput`.
* `ProbabilityTheory.mnG1ResidualMeasure_expMeasure`,
  `ProbabilityTheory.mnG1StationaryProb_expMeasure`,
  `ProbabilityTheory.mnG1_expMeasure_stationary_witness`.

## References

* Chaaben Kouki, Melvin Drent, Collin Drent, Mohamed Zied Babai, *Dedicated maintenance and
  repair shop control for spare parts networks*, arXiv:2308.12640 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Mean Residual Service Time Recursion -/

section MeanResidual

/-- Expected conditional residual service time $R(n) = \mathbb{E}[R_n]$ when $n$ customers are in
the $M_n/G/1$ queue (Economou and Manou 2016, Corollary 3.1). -/
def mnG1MeanResidual (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, x ∂(mnG1ResidualMeasure ν lam n)

lemma mnG1MeanResidual_def (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    mnG1MeanResidual ν lam n = ∫ x, x ∂(mnG1ResidualMeasure ν lam n) := by
  unfold mnG1MeanResidual; rfl

@[simp, grind =]
lemma mnG1MeanResidual_apply (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    mnG1MeanResidual ν lam n = ∫ x, x ∂(mnG1ResidualMeasure ν lam n) :=
  mnG1MeanResidual_def ν lam n

/-- At $n = 0$, the conditional mean residual service time equals the baseline service mean. -/
theorem mnG1MeanResidual_zero (ν : Measure ℝ) (lam : ℕ → ℝ) :
    mnG1MeanResidual ν lam 0 = ∫ x, x ∂ν := by
  rw [mnG1MeanResidual_apply, mnG1ResidualMeasure_zero]

/-- Nonnegativity of `mnG1MeanResidual ν lam n` for service measures supported on `(0, ∞)`. -/
theorem mnG1MeanResidual_nonneg (ν : Measure ℝ) (hsupp : ν (Set.Iic 0) = 0)
    (lam : ℕ → ℝ) (n : ℕ) :
    0 ≤ mnG1MeanResidual ν lam n := by
  rw [mnG1MeanResidual_apply]
  refine integral_nonneg_of_ae ?_
  have h0 : mnG1ResidualMeasure ν lam n (Set.Iic 0) = 0 :=
    mnG1ResidualMeasure_Iic_zero ν hsupp lam n
  rw [EventuallyLE, ae_iff]
  have hsub : {x : ℝ | ¬ (0 : ℝ) ≤ x} ⊆ Set.Iic 0 := fun x hx ↦ (not_le.mp hx).le
  exact measure_mono_null hsub h0

private lemma integrable_id_dom {μ : Measure ℝ} (hint : Integrable id μ) :
    ∃ g : ℝ → ℝ, Integrable g μ ∧ ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |id (y - u)| ≤ g y := by
  refine ⟨id, hint, fun _ _ u hu ↦ ?_⟩
  dsimp only [id_eq]
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2.le)]
  exact sub_le_self _ hu.1.le

private lemma integral_tiltedResidualOp_id_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) (hint : Integrable id μ) {l : ℝ} (hl : 0 < l) :
    ∫ y, tiltedResidualOp l id y ∂μ =
      (∫ y, y ∂μ) - (1 - serviceLaplace μ l) / l := by
  have hae : (fun y ↦ tiltedResidualOp l id y) =ᵐ[μ]
      fun y ↦ id y - (1 - Real.exp (-(l * y))) / l := by
    have h0 : ∀ᵐ y ∂μ, 0 ≤ y := by
      rw [ae_iff]
      exact measure_mono_null (fun x hx ↦ (not_le.mp hx).le) hsupp
    filter_upwards [h0] with y hy using tiltedResidualOp_id hl hy
  have hint_exp : Integrable (fun y ↦ (1 - Real.exp (-(l * y))) / l) μ := by
    refine Integrable.div_const ?_ l
    refine (integrable_const 1).sub (Integrable.of_bound (by fun_prop) 1 ?_)
    rw [ae_iff]
    have hneg : {x : ℝ | ¬ ‖Real.exp (-(l * x))‖ ≤ 1} ⊆ Set.Iic 0 := by
      intro x hx
      by_contra hpos
      have hx0 : 0 < x := not_le.mp hpos
      apply hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hl.le hx0.le)
    exact measure_mono_null hneg hsupp
  rw [integral_congr_ae hae, integral_sub hint hint_exp, integral_div,
    integral_sub (integrable_const 1) (Integrable.of_bound (by fun_prop) 1 ?_),
    integral_const, probReal_univ, one_smul, serviceLaplace_apply]
  · rfl
  · rw [ae_iff]
    have hneg : {x : ℝ | ¬ ‖Real.exp (-(l * x))‖ ≤ 1} ⊆ Set.Iic 0 := by
      intro x hx
      by_contra hpos
      have hx0 : 0 < x := not_le.mp hpos
      apply hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hl.le hx0.le)
    exact measure_mono_null hneg hsupp

/-- Recursive formula for the mean residual service time `mnG1MeanResidual ν lam (n + 1)`
(Economou and Manou 2016, Corollary 3.1). -/
theorem mnG1MeanResidual_succ {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) (hint : Integrable id ν) {lam : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 (n + 1), 0 < lam k) :
    mnG1MeanResidual ν lam (n + 1) =
      serviceLaplace ν (lam (n + 1)) * mnG1MeanResidual ν lam n /
          (1 - mnG1ResidualLaplace ν lam n (lam (n + 1))) -
        1 / lam (n + 1) + ∫ x, x ∂ν := by
  have hpos_n : ∀ k ∈ Finset.Icc 1 n, 0 < lam k :=
    fun k hk ↦ hpos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
  have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos_n
  have hn_int := integrable_id_mnG1ResidualMeasure hsupp hint n hpos_n
  have hl : 0 < lam (n + 1) := hpos (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
  have hsupp_n := mnG1ResidualMeasure_Iic_zero ν hsupp lam n
  rw [mnG1MeanResidual_apply, mnG1MeanResidual_apply,
    show (fun x : ℝ ↦ x) = id from rfl,
    integral_mnG1ResidualMeasure_succ hsupp hpos measurable_id (integrable_id_dom hint)
      (integrable_id_dom hn_int),
    integral_tiltedResidualOp_id_eq hsupp hint hl,
    integral_tiltedResidualOp_id_eq hsupp_n hn_int hl]
  have hG_ne : 1 - serviceLaplace ν (lam (n + 1)) ≠ 0 :=
    sub_ne_zero.mpr (serviceLaplace_lt_one_of_Iic_zero hsupp hl).ne'
  have hFn_ne : 1 - mnG1ResidualLaplace ν lam n (lam (n + 1)) ≠ 0 :=
    sub_ne_zero.mpr (mnG1ResidualLaplace_lt_one hsupp hpos_n hl).ne'
  rw [mnG1ResidualLaplace_apply] at hFn_ne ⊢
  simp only [show (id : ℝ → ℝ) = fun y : ℝ ↦ y from rfl]
  have h_l_ne : lam (n + 1) ≠ 0 := hl.ne'
  field_simp [hFn_ne, h_l_ne]
  ring

/-- Closed-form mean residual service time at arrival to a queue with one customer present
(Economou and Manou 2016, Corollary 3.1, $n = 1$). -/
theorem mnG1MeanResidual_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) (hint : Integrable id ν) {lam : ℕ → ℝ}
    (h1 : 0 < lam 1) :
    mnG1MeanResidual ν lam 1 =
      (∫ x, x ∂ν) / (1 - serviceLaplace ν (lam 1)) - 1 / lam 1 := by
  have hpos : ∀ k ∈ Finset.Icc 1 1, 0 < lam k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k = 1 := le_antisymm hk.2 hk.1
    subst hk1; exact h1
  rw [mnG1MeanResidual_succ hsupp hint hpos, mnG1MeanResidual_zero, mnG1ResidualLaplace_zero]
  have hG_ne : 1 - serviceLaplace ν (lam 1) ≠ 0 :=
    sub_ne_zero.mpr (serviceLaplace_lt_one_of_Iic_zero hsupp h1).ne'
  have hl_ne : lam 1 ≠ 0 := h1.ne'
  field_simp [hG_ne, hl_ne]
  ring

end MeanResidual

/-! ### 2. Finite-Capacity $M_n/G/1/S$ Stationary Distribution -/

section StationaryDistribution

private lemma sum_range_succ_eq_zero_add_Icc (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 m, f k := by
  have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma sum_Icc_eq_add_top (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, f j = f m + ∑ j ∈ Finset.Icc 1 (m - 1), f j := by
  have hset : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

/-- Product factor $\prod_{i=0}^{k-1} \frac{1 - F_i^*(\lambda_{i+1})}{G^*(\lambda_{i+1})}$
appearing in the finite-capacity $M_n/G/1/S$ stationary distribution. -/
def mnG1LevelProd (ν : Measure ℝ) (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k,
    (1 - mnG1ResidualLaplace ν lam i (lam (i + 1))) / serviceLaplace ν (lam (i + 1))

lemma mnG1LevelProd_def (ν : Measure ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    mnG1LevelProd ν lam k =
      ∏ i ∈ Finset.range k,
        (1 - mnG1ResidualLaplace ν lam i (lam (i + 1))) / serviceLaplace ν (lam (i + 1)) := by
  unfold mnG1LevelProd; rfl

@[simp, grind =]
lemma mnG1LevelProd_zero (ν : Measure ℝ) (lam : ℕ → ℝ) :
    mnG1LevelProd ν lam 0 = 1 := by
  unfold mnG1LevelProd; simp

@[simp, grind =]
lemma mnG1LevelProd_succ (ν : Measure ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    mnG1LevelProd ν lam (k + 1) =
      mnG1LevelProd ν lam k *
        ((1 - mnG1ResidualLaplace ν lam k (lam (k + 1))) / serviceLaplace ν (lam (k + 1))) := by
  rw [mnG1LevelProd_def, Finset.prod_range_succ, ← mnG1LevelProd_def]

/-- Expected number of services per busy period in the $M_n/G/1/S$ queue truncated at
$m$ additional levels: $W_m = 1 + \sum_{k=1}^m \prod_{i=0}^{k-1}
\frac{1 - F_i^*(\lambda_{i+1})}{G^*(\lambda_{i+1})}$. -/
def mnG1BusyServices (ν : Measure ℝ) (lam : ℕ → ℝ) (m : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.Icc 1 m, mnG1LevelProd ν lam k

lemma mnG1BusyServices_def (ν : Measure ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    mnG1BusyServices ν lam m = 1 + ∑ k ∈ Finset.Icc 1 m, mnG1LevelProd ν lam k := by
  unfold mnG1BusyServices; rfl

@[simp, grind =]
lemma mnG1BusyServices_zero (ν : Measure ℝ) (lam : ℕ → ℝ) :
    mnG1BusyServices ν lam 0 = 1 := by
  rw [mnG1BusyServices_def]
  simp

lemma mnG1BusyServices_eq_sum_range (ν : Measure ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    mnG1BusyServices ν lam m = ∑ k ∈ Finset.range (m + 1), mnG1LevelProd ν lam k := by
  rw [mnG1BusyServices_def, sum_range_succ_eq_zero_add_Icc, mnG1LevelProd_zero]

lemma mnG1BusyServices_succ (ν : Measure ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    mnG1BusyServices ν lam (m + 1) = mnG1BusyServices ν lam m + mnG1LevelProd ν lam (m + 1) := by
  rw [mnG1BusyServices_eq_sum_range, Finset.sum_range_succ, mnG1BusyServices_eq_sum_range]

/-- Stationary queue-length probability $P(n)$ for the finite-capacity state-dependent $M_n/G/1/S$
queue (Abouee-Mehrizi and Baron 2016, Corollary 4). -/
def mnG1StationaryProb (ν : Measure ℝ) (lam : ℕ → ℝ) (S n : ℕ) : ℝ :=
  if S = 0 then if n = 0 then 1 else 0
  else
    let p0 := (1 + lam 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam (S - 1))⁻¹
    if n = 0 then p0
    else if n < S then (lam 0 * p0 / lam n) * mnG1LevelProd ν lam n
    else if n = S then
      1 - p0 - ∑ j ∈ Finset.Icc 1 (S - 1), (lam 0 * p0 / lam j) * mnG1LevelProd ν lam j
    else 0

lemma mnG1StationaryProb_zero_cap (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    mnG1StationaryProb ν lam 0 n = if n = 0 then 1 else 0 := by
  unfold mnG1StationaryProb; simp

lemma mnG1StationaryProb_zero_of_pos (ν : Measure ℝ) (lam : ℕ → ℝ) {S : ℕ} (hS : 0 < S) :
    mnG1StationaryProb ν lam S 0 =
      (1 + lam 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam (S - 1))⁻¹ := by
  unfold mnG1StationaryProb
  simp [hS.ne']

lemma mnG1StationaryProb_of_pos_lt (ν : Measure ℝ) (lam : ℕ → ℝ) {S n : ℕ} (hn0 : 0 < n)
    (hnS : n < S) :
    mnG1StationaryProb ν lam S n =
      (lam 0 * mnG1StationaryProb ν lam S 0 / lam n) * mnG1LevelProd ν lam n := by
  have hS : 0 < S := hn0.trans hnS
  rw [mnG1StationaryProb_zero_of_pos ν lam hS]
  unfold mnG1StationaryProb
  simp [hS.ne', hn0.ne', hnS]

lemma mnG1StationaryProb_top_of_pos (ν : Measure ℝ) (lam : ℕ → ℝ) {S : ℕ} (hS : 0 < S) :
    mnG1StationaryProb ν lam S S =
      1 - mnG1StationaryProb ν lam S 0 -
        ∑ j ∈ Finset.Icc 1 (S - 1),
          (lam 0 * mnG1StationaryProb ν lam S 0 / lam j) * mnG1LevelProd ν lam j := by
  rw [mnG1StationaryProb_zero_of_pos ν lam hS]
  unfold mnG1StationaryProb
  simp [hS.ne']

lemma mnG1StationaryProb_of_gt (ν : Measure ℝ) (lam : ℕ → ℝ) {S n : ℕ} (hnS : S < n) :
    mnG1StationaryProb ν lam S n = 0 := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [mnG1StationaryProb_zero_cap]
    simp [hnS.ne']
  · unfold mnG1StationaryProb
    have h1 : n ≠ 0 := by omega
    have h2 : ¬ n < S := by omega
    have h3 : n ≠ S := by omega
    simp [hS, h1, h2, h3]

lemma mnG1LevelProd_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ν (Set.Iic 0) = 0)
    {lam : ℕ → ℝ} {k : ℕ} (hpos : ∀ j ∈ Finset.Icc 1 k, 0 < lam j) :
    0 < mnG1LevelProd ν lam k := by
  rw [mnG1LevelProd_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpos_i : ∀ m ∈ Finset.Icc 1 i, 0 < lam m :=
    fun m hm ↦ hpos m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
      (Finset.mem_Icc.mp hm).2.trans (Nat.le_of_lt_succ (by omega))⟩)
  have hi1 : 0 < lam (i + 1) := hpos (i + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, hi⟩)
  exact div_pos (sub_pos.mpr (mnG1ResidualLaplace_lt_one hsupp hpos_i hi1))
    (serviceLaplace_pos_of_Iic_zero hsupp hi1.le)

lemma mnG1BusyServices_ge_one {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ν (Set.Iic 0) = 0)
    {lam : ℕ → ℝ} {m : ℕ} (hpos : ∀ j ∈ Finset.Icc 1 m, 0 < lam j) :
    1 ≤ mnG1BusyServices ν lam m := by
  rw [mnG1BusyServices_def]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk
  exact (mnG1LevelProd_pos hsupp fun j hj ↦ hpos j (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hk.2⟩)).le

private lemma aboueeMehrizi_sum_identity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) (hint : Integrable id ν) {lam : ℕ → ℝ} :
    ∀ m : ℕ, 1 ≤ m → (∀ j ∈ Finset.range (m + 1), 0 < lam j) →
      1 + (1 + lam m * mnG1MeanResidual ν lam m) * (lam 0 / lam m) * mnG1LevelProd ν lam m +
          ∑ j ∈ Finset.Icc 1 (m - 1), (lam 0 / lam j) * mnG1LevelProd ν lam j =
        1 + lam 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam m := by
  intro m hm hpos
  induction m, hm using Nat.le_induction with
  | base =>
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
        add_zero]
      have hl1 : 0 < lam 1 := hpos 1 (Finset.mem_range.mpr (by omega))
      rw [mnG1MeanResidual_one hsupp hint hl1, mnG1LevelProd_succ, mnG1LevelProd_zero,
        mnG1ResidualLaplace_zero, one_mul, mnG1BusyServices_succ, mnG1BusyServices_zero,
        mnG1LevelProd_succ, mnG1LevelProd_zero, mnG1ResidualLaplace_zero, one_mul]
      have hG_pos : serviceLaplace ν (lam 1) ≠ 0 :=
        (serviceLaplace_pos_of_Iic_zero hsupp hl1.le).ne'
      have h1G_ne : 1 - serviceLaplace ν (lam 1) ≠ 0 :=
        sub_ne_zero.mpr (serviceLaplace_lt_one_of_Iic_zero hsupp hl1).ne'
      have hl1_ne : lam 1 ≠ 0 := hl1.ne'
      field_simp [hG_pos, h1G_ne, hl1_ne]
      ring
  | succ m hm ih =>
      have hpos_m : ∀ j ∈ Finset.range (m + 1), 0 < lam j :=
        fun j hj ↦ hpos j (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      have ih' := ih hpos_m
      have hpos_icc : ∀ j ∈ Finset.Icc 1 (m + 1), 0 < lam j :=
        fun j hj ↦ hpos j (Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      have hm1_pos : 0 < lam (m + 1) := hpos (m + 1) (Finset.mem_range.mpr (by omega))
      have hm_pos : 0 < lam m := hpos m (Finset.mem_range.mpr (by omega))
      have hFn_ne : 1 - mnG1ResidualLaplace ν lam m (lam (m + 1)) ≠ 0 :=
        sub_ne_zero.mpr (mnG1ResidualLaplace_lt_one hsupp (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact hpos j (Finset.mem_range.mpr (by omega))) hm1_pos).ne'
      have hG_ne : serviceLaplace ν (lam (m + 1)) ≠ 0 :=
        (serviceLaplace_pos_of_Iic_zero hsupp hm1_pos.le).ne'
      have h_split : ∑ j ∈ Finset.Icc 1 m, (lam 0 / lam j) * mnG1LevelProd ν lam j =
          (lam 0 / lam m) * mnG1LevelProd ν lam m +
            ∑ j ∈ Finset.Icc 1 (m - 1), (lam 0 / lam j) * mnG1LevelProd ν lam j :=
        sum_Icc_eq_add_top (fun j ↦ (lam 0 / lam j) * mnG1LevelProd ν lam j) hm
      simp only [Nat.add_sub_cancel]
      rw [h_split]
      have hstep : (1 + lam (m + 1) * mnG1MeanResidual ν lam (m + 1)) * (lam 0 / lam (m + 1)) *
            mnG1LevelProd ν lam (m + 1) + (lam 0 / lam m) * mnG1LevelProd ν lam m =
          (1 + lam m * mnG1MeanResidual ν lam m) * (lam 0 / lam m) * mnG1LevelProd ν lam m +
            lam 0 * (∫ x, x ∂ν) * mnG1LevelProd ν lam (m + 1) := by
        rw [mnG1MeanResidual_succ hsupp hint hpos_icc, mnG1LevelProd_succ]
        have hm1_ne : lam (m + 1) ≠ 0 := hm1_pos.ne'
        have hm_ne : lam m ≠ 0 := hm_pos.ne'
        field_simp [hFn_ne, hG_ne, hm1_ne, hm_ne]
        ring
      calc
        1 + (1 + lam (m + 1) * mnG1MeanResidual ν lam (m + 1)) * (lam 0 / lam (m + 1)) *
              mnG1LevelProd ν lam (m + 1) +
            (lam 0 / lam m * mnG1LevelProd ν lam m +
              ∑ j ∈ Finset.Icc 1 (m - 1), (lam 0 / lam j) * mnG1LevelProd ν lam j)
            = 1 + ((1 + lam (m + 1) * mnG1MeanResidual ν lam (m + 1)) * (lam 0 / lam (m + 1)) *
                  mnG1LevelProd ν lam (m + 1) + (lam 0 / lam m) * mnG1LevelProd ν lam m) +
                ∑ j ∈ Finset.Icc 1 (m - 1), (lam 0 / lam j) * mnG1LevelProd ν lam j := by ring
        _ = (1 + (1 + lam m * mnG1MeanResidual ν lam m) * (lam 0 / lam m) *
                  mnG1LevelProd ν lam m +
                ∑ j ∈ Finset.Icc 1 (m - 1), (lam 0 / lam j) * mnG1LevelProd ν lam j) +
              lam 0 * (∫ x, x ∂ν) * mnG1LevelProd ν lam (m + 1) := by
            rw [hstep]; ring
        _ = (1 + lam 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam m) +
              lam 0 * (∫ x, x ∂ν) * mnG1LevelProd ν lam (m + 1) := by rw [ih']
        _ = 1 + lam 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam (m + 1) := by
            rw [mnG1BusyServices_succ]; ring

/-- Equivalence between `mnG1StationaryProb ν lam S 0` and the Abouee-Mehrizi & Baron
Corollary 4 formula using the mean residual time $R(S - 1)$ for $2 \le S$. -/
theorem mnG1StationaryProb_zero_eq_aboueeMehrizi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) (hint : Integrable id ν) {lam : ℕ → ℝ} {S : ℕ}
    (hS : 2 ≤ S) (hpos : ∀ j ∈ Finset.range S, 0 < lam j) :
    mnG1StationaryProb ν lam S 0 =
      (1 + (1 + lam (S - 1) * mnG1MeanResidual ν lam (S - 1)) * (lam 0 / lam (S - 1)) *
          mnG1LevelProd ν lam (S - 1) +
        ∑ j ∈ Finset.Icc 1 (S - 2), (lam 0 / lam j) * mnG1LevelProd ν lam j)⁻¹ := by
  have hS0 : 0 < S := by omega
  have hS1 : 1 ≤ S - 1 := by omega
  have hpos' : ∀ j ∈ Finset.range ((S - 1) + 1), 0 < lam j := by
    intro j hj
    exact hpos j (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
  have hid := aboueeMehrizi_sum_identity hsupp hint (S - 1) hS1 hpos'
  have hS2 : S - 1 - 1 = S - 2 := by omega
  rw [hS2] at hid
  rw [mnG1StationaryProb_zero_of_pos ν lam hS0, hid]

/-- Positivity of the empty-queue stationary probability $P(0)$ in the finite-capacity
$M_n/G/1/S$ queue. -/
theorem mnG1StationaryProb_zero_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {S : ℕ}
    (hpos : ∀ j ∈ Finset.range S, 0 < lam j) :
    0 < mnG1StationaryProb ν lam S 0 := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [mnG1StationaryProb_zero_cap]; simp
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
  rw [mnG1StationaryProb_zero_of_pos ν lam hS_pos]
  refine inv_pos.mpr ?_
  have hl0 : 0 ≤ lam 0 := (hpos 0 (Finset.mem_range.mpr hS_pos)).le
  have hEX : 0 ≤ ∫ x, x ∂ν := by
    refine integral_nonneg_of_ae ?_
    rw [EventuallyLE, ae_iff]
    exact measure_mono_null (fun x hx ↦ (not_le.mp hx).le) hsupp
  have hW : 0 ≤ mnG1BusyServices ν lam (S - 1) := by
    refine (zero_le_one.trans ?_)
    exact mnG1BusyServices_ge_one hsupp fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact hpos j (Finset.mem_range.mpr (by omega))
  linarith [mul_nonneg (mul_nonneg hl0 hEX) hW]

/-- Every stationary probability `mnG1StationaryProb ν lam S n` is nonnegative. -/
theorem mnG1StationaryProb_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) (hint : Integrable id ν) {lam : ℕ → ℝ} {S : ℕ}
    (hpos : ∀ j ∈ Finset.range S, 0 < lam j) (n : ℕ) :
    0 ≤ mnG1StationaryProb ν lam S n := by
  rcases lt_trichotomy n S with hnS | hnS | hnS
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact (mnG1StationaryProb_zero_pos hsupp hpos).le
    · have hS0 : 0 < S := by omega
      rw [mnG1StationaryProb_of_pos_lt ν lam (Nat.pos_of_ne_zero hn0) hnS]
      have hp0 := (mnG1StationaryProb_zero_pos hsupp hpos).le
      have hl0 := (hpos 0 (Finset.mem_range.mpr hS0)).le
      have hln := (hpos n (Finset.mem_range.mpr hnS)).le
      have hprod : 0 ≤ mnG1LevelProd ν lam n := by
        refine (mnG1LevelProd_pos hsupp fun j hj ↦ ?_).le
        rw [Finset.mem_Icc] at hj
        exact hpos j (Finset.mem_range.mpr (hj.2.trans_lt hnS))
      exact mul_nonneg (div_nonneg (mul_nonneg hl0 hp0) hln) hprod
  · subst hnS
    rcases lt_trichotomy n 1 with hS0 | hS1 | hS2
    · have hSz : n = 0 := by omega
      subst hSz
      rw [mnG1StationaryProb_zero_cap]
      simp
    · subst hS1
      rw [mnG1StationaryProb_top_of_pos ν lam zero_lt_one]
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
        sub_zero]
      rw [mnG1StationaryProb_zero_of_pos ν lam zero_lt_one, Nat.sub_self, mnG1BusyServices_zero,
        mul_one]
      have hl0 : 0 ≤ lam 0 := (hpos 0 (Finset.mem_range.mpr zero_lt_one)).le
      have hEX : 0 ≤ ∫ x, x ∂ν := by
        refine integral_nonneg_of_ae ?_
        rw [EventuallyLE, ae_iff]
        exact measure_mono_null (fun x hx ↦ (not_le.mp hx).le) hsupp
      have hden : 1 ≤ 1 + lam 0 * (∫ x, x ∂ν) := le_add_of_nonneg_right (mul_nonneg hl0 hEX)
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hden)
    · have hp0_pos := mnG1StationaryProb_zero_pos hsupp hpos
      have htop : mnG1StationaryProb ν lam n n =
          mnG1StationaryProb ν lam n 0 *
            (lam 0 * mnG1MeanResidual ν lam (n - 1) * mnG1LevelProd ν lam (n - 1)) := by
        rw [mnG1StationaryProb_top_of_pos ν lam (by omega)]
        have hab := mnG1StationaryProb_zero_eq_aboueeMehrizi hsupp hint hS2 hpos
        have hp0_inv : (mnG1StationaryProb ν lam n 0)⁻¹ =
            1 + (1 + lam (n - 1) * mnG1MeanResidual ν lam (n - 1)) * (lam 0 / lam (n - 1)) *
                mnG1LevelProd ν lam (n - 1) +
              ∑ j ∈ Finset.Icc 1 (n - 2), (lam 0 / lam j) * mnG1LevelProd ν lam j := by
          rw [hab, inv_inv]
        have hsum_eq : ∑ j ∈ Finset.Icc 1 (n - 1),
              (lam 0 * mnG1StationaryProb ν lam n 0 / lam j) * mnG1LevelProd ν lam j =
            mnG1StationaryProb ν lam n 0 *
              ∑ j ∈ Finset.Icc 1 (n - 1), (lam 0 / lam j) * mnG1LevelProd ν lam j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hsplit : ∑ j ∈ Finset.Icc 1 (n - 1), (lam 0 / lam j) * mnG1LevelProd ν lam j =
            (lam 0 / lam (n - 1)) * mnG1LevelProd ν lam (n - 1) +
              ∑ j ∈ Finset.Icc 1 (n - 2), (lam 0 / lam j) * mnG1LevelProd ν lam j := by
          have hle : 1 ≤ n - 1 := by omega
          simpa only [show n - 1 - 1 = n - 2 by omega] using
            sum_Icc_eq_add_top (fun j ↦ (lam 0 / lam j) * mnG1LevelProd ν lam j) hle
        have hlS1 : lam (n - 1) ≠ 0 := (hpos (n - 1) (Finset.mem_range.mpr (by omega))).ne'
        have hp0_mul : mnG1StationaryProb ν lam n 0 * (mnG1StationaryProb ν lam n 0)⁻¹ = 1 :=
          mul_inv_cancel₀ hp0_pos.ne'
        rw [hsum_eq, hsplit]
        calc
          1 - mnG1StationaryProb ν lam n 0 -
              mnG1StationaryProb ν lam n 0 *
                (lam 0 / lam (n - 1) * mnG1LevelProd ν lam (n - 1) +
                  ∑ j ∈ Finset.Icc 1 (n - 2), (lam 0 / lam j) * mnG1LevelProd ν lam j)
              = mnG1StationaryProb ν lam n 0 * ((mnG1StationaryProb ν lam n 0)⁻¹ - 1 -
                  (∑ j ∈ Finset.Icc 1 (n - 2), (lam 0 / lam j) * mnG1LevelProd ν lam j) -
                  lam 0 / lam (n - 1) * mnG1LevelProd ν lam (n - 1)) := by
                nth_rw 1 [← hp0_mul]; ring
          _ = mnG1StationaryProb ν lam n 0 *
                (lam 0 * mnG1MeanResidual ν lam (n - 1) * mnG1LevelProd ν lam (n - 1)) := by
                rw [hp0_inv]
                congr 1
                field_simp [hlS1]
                ring
      rw [htop]
      have hl0 := (hpos 0 (Finset.mem_range.mpr (by omega))).le
      have hR := mnG1MeanResidual_nonneg ν hsupp lam (n - 1)
      have hprod : 0 ≤ mnG1LevelProd ν lam (n - 1) := (mnG1LevelProd_pos hsupp fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact hpos j (Finset.mem_range.mpr (by omega))).le
      exact mul_nonneg hp0_pos.le (mul_nonneg (mul_nonneg hl0 hR) hprod)
  · rw [mnG1StationaryProb_of_gt ν lam hnS]

/-- Total mass of the finite-capacity $M_n/G/1/S$ stationary distribution equals $1$. -/
theorem sum_mnG1StationaryProb (ν : Measure ℝ) (lam : ℕ → ℝ) (S : ℕ) :
    ∑ n ∈ Finset.range (S + 1), mnG1StationaryProb ν lam S n = 1 := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [mnG1StationaryProb_zero_cap]
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
  rw [Finset.sum_range_succ]
  have hsplit : ∑ n ∈ Finset.range S, mnG1StationaryProb ν lam S n =
      mnG1StationaryProb ν lam S 0 +
        ∑ n ∈ Finset.Icc 1 (S - 1), mnG1StationaryProb ν lam S n := by
    have hS_eq : S = (S - 1) + 1 := (Nat.succ_pred_eq_of_pos hS_pos).symm
    conv_lhs => rw [hS_eq]
    rw [sum_range_succ_eq_zero_add_Icc, ← hS_eq]
  have hmid : ∑ n ∈ Finset.Icc 1 (S - 1), mnG1StationaryProb ν lam S n =
      ∑ n ∈ Finset.Icc 1 (S - 1),
        (lam 0 * mnG1StationaryProb ν lam S 0 / lam n) * mnG1LevelProd ν lam n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    exact mnG1StationaryProb_of_pos_lt ν lam hn.1 (by omega)
  rw [hsplit, hmid, mnG1StationaryProb_top_of_pos ν lam hS_pos]
  ring

/-- Telescoped $G^*(\lambda_1)$ form of `mnG1StationaryProb ν lam S 0` for $2 \le S$. -/
theorem mnG1StationaryProb_zero_eq_telescoped {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {S : ℕ} (hS : 2 ≤ S)
    (h1 : 0 < lam 1) :
    mnG1StationaryProb ν lam S 0 =
      (1 + lam 0 * (∫ x, x ∂ν) / serviceLaplace ν (lam 1) +
        lam 0 * (∫ x, x ∂ν) * ∑ k ∈ Finset.Icc 2 (S - 1), mnG1LevelProd ν lam k)⁻¹ := by
  rw [mnG1StationaryProb_zero_of_pos ν lam (by omega)]
  have hsplit : mnG1BusyServices ν lam (S - 1) =
      1 + mnG1LevelProd ν lam 1 + ∑ k ∈ Finset.Icc 2 (S - 1), mnG1LevelProd ν lam k := by
    rw [mnG1BusyServices_def]
    have h1le : 1 ≤ S - 1 := by omega
    have hIcc : ∑ k ∈ Finset.Icc 1 (S - 1), mnG1LevelProd ν lam k =
        mnG1LevelProd ν lam 1 + ∑ k ∈ Finset.Icc 2 (S - 1), mnG1LevelProd ν lam k := by
      have hmem : (1 : ℕ) ∈ Finset.Icc 1 (S - 1) := Finset.mem_Icc.mpr ⟨le_rfl, h1le⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr (by ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    rw [hIcc]
    ring
  rw [hsplit, mnG1LevelProd_succ, mnG1LevelProd_zero, mnG1ResidualLaplace_zero, one_mul]
  congr 1
  have hG1 : serviceLaplace ν (lam 1) ≠ 0 := (serviceLaplace_pos_of_Iic_zero hsupp h1.le).ne'
  field_simp [hG1]
  ring

/-- Rate-balance / throughput conservation law for the finite-capacity $M_n/G/1/S$ queue:
$\mathbb{E}[X] \sum_{j=0}^{S-1} \lambda_j P(j) = 1 - P(0)$. -/
theorem sum_mul_mnG1StationaryProb_eq_throughput {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {S : ℕ}
    (hpos : ∀ j ∈ Finset.range S, 0 < lam j) :
    (∫ x, x ∂ν) * ∑ j ∈ Finset.range S, lam j * mnG1StationaryProb ν lam S j =
      1 - mnG1StationaryProb ν lam S 0 := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [mnG1StationaryProb_zero_cap]
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
  have hp0 := mnG1StationaryProb_zero_pos hsupp hpos
  have hsplit : ∑ j ∈ Finset.range S, lam j * mnG1StationaryProb ν lam S j =
      lam 0 * mnG1StationaryProb ν lam S 0 +
        ∑ j ∈ Finset.Icc 1 (S - 1), lam j * mnG1StationaryProb ν lam S j := by
    have hS_eq : S = (S - 1) + 1 := (Nat.succ_pred_eq_of_pos hS_pos).symm
    conv_lhs => rw [hS_eq]
    rw [sum_range_succ_eq_zero_add_Icc, ← hS_eq]
  have hsum_lam : ∑ j ∈ Finset.Icc 1 (S - 1), lam j * mnG1StationaryProb ν lam S j =
      ∑ j ∈ Finset.Icc 1 (S - 1), lam 0 * mnG1StationaryProb ν lam S 0 * mnG1LevelProd ν lam j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [mnG1StationaryProb_of_pos_lt ν lam hj.1 (by omega)]
    have hlj : lam j ≠ 0 := (hpos j (Finset.mem_range.mpr (by omega))).ne'
    field_simp [hlj]
  rw [hsplit, hsum_lam, ← Finset.mul_sum]
  have hfact : lam 0 * mnG1StationaryProb ν lam S 0 +
      lam 0 * mnG1StationaryProb ν lam S 0 * ∑ j ∈ Finset.Icc 1 (S - 1), mnG1LevelProd ν lam j =
      lam 0 * mnG1StationaryProb ν lam S 0 * mnG1BusyServices ν lam (S - 1) := by
    rw [mnG1BusyServices_def]
    ring
  rw [hfact]
  have hp0_eq : mnG1StationaryProb ν lam S 0 *
      (1 + lam 0 * (∫ x, x ∂ν) * mnG1BusyServices ν lam (S - 1)) = 1 := by
    rw [mnG1StationaryProb_zero_of_pos ν lam hS_pos, inv_mul_cancel₀]
    exact (inv_pos.mp (by rw [← mnG1StationaryProb_zero_of_pos ν lam hS_pos]; exact hp0)).ne'
  linarith [hp0_eq]

end StationaryDistribution

/-! ### 3. Exponential Service Specialization and Concrete Witness -/

section ExponentialService

private lemma expMeasure_Iic_zero {mu : ℝ} (hmu : 0 < mu) :
    (expMeasure mu) (Set.Iic 0) = 0 := by
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have h0 := ae_pos_expMeasure mu
  rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) < x} = Set.Iic 0 by ext x; simp] at h0
  exact h0

private lemma mgf_id_tiltedExcessMeasure_expMeasure {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) :
    ∀ t ∈ Set.Ioo (-(min mu lam / 2)) (min mu lam / 2),
      mgf id (tiltedExcessMeasure lam (expMeasure mu)) t = mgf id (expMeasure mu) t := by
  intro t ht
  have ht_lo : -(min mu lam / 2) < t := ht.1
  have ht_hi : t < min mu lam / 2 := ht.2
  have ht_mu : t < mu := lt_of_lt_of_le ht_hi (by linarith [min_le_left mu lam])
  have ht_lam : t + lam ≠ 0 := by linarith [min_le_right mu lam, lt_min hmu hlam]
  have hne : -t ≠ lam := fun h ↦ ht_lam (by linarith)
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have hsupp : (expMeasure mu) (Set.Iic 0) = 0 := expMeasure_Iic_zero hmu
  have _ : IsProbabilityMeasure (tiltedExcessMeasure lam (expMeasure mu)) :=
    isProbabilityMeasure_tiltedExcessMeasure hsupp hlam
  have hG_lam : serviceLaplace (expMeasure mu) lam = mu / (mu + lam) :=
    serviceLaplace_expMeasure hmu hlam.le
  have h1G : 1 - serviceLaplace (expMeasure mu) lam = lam / (mu + lam) := by
    rw [hG_lam]; field_simp [(by linarith : mu + lam ≠ 0)]; ring
  have hdom : ∃ g : ℝ → ℝ, Integrable g (expMeasure mu) ∧
      ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |Real.exp (t * (y - u))| ≤ g y := by
    refine ⟨fun y ↦ Real.exp (max t 0 * y), ?_, fun y hy u hu ↦ ?_⟩
    · have hmt : max t 0 < mu := max_lt ht_mu hmu
      simpa only [id_eq] using (integrable_exp_mul_expMeasure_iff hmu).mpr hmt
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hsub_nn : 0 ≤ y - u := sub_nonneg.mpr hu.2.le
      have hsub_le : y - u ≤ y := sub_le_self y hu.1.le
      calc
        t * (y - u) ≤ max t 0 * (y - u) := mul_le_mul_of_nonneg_right (le_max_left t 0) hsub_nn
        _ ≤ max t 0 * y := mul_le_mul_of_nonneg_left hsub_le (le_max_right t 0)
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (t * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  rw [mgf, mgf_id_expMeasure hmu ht_mu, show (fun ω : ℝ ↦ Real.exp (t * id ω)) =
      fun x : ℝ ↦ Real.exp (t * x) from rfl,
    integral_tiltedExcessMeasure hsupp hlam hmeas hdom]
  have hae : (fun y ↦ tiltedResidualOp lam (fun x ↦ Real.exp (t * x)) y) =ᵐ[expMeasure mu]
      fun y ↦ (lam / (-t - lam)) * (Real.exp (-(lam * y)) - Real.exp (t * y)) := by
    filter_upwards [ae_pos_expMeasure mu] with y hy
    have he := tiltedResidualOp_exp_of_ne hne hy.le
    simpa only [neg_mul, neg_neg] using he
  have hint1 : Integrable (fun y : ℝ ↦ Real.exp (-(lam * y))) (expMeasure mu) := by
    have : (fun y : ℝ ↦ Real.exp (-(lam * y))) = fun y ↦ Real.exp ((-lam) * y) := by
      ext y; ring_nf
    rw [this]
    exact (integrable_exp_mul_expMeasure_iff hmu).mpr (by linarith)
  have hint2 : Integrable (fun y : ℝ ↦ Real.exp (t * y)) (expMeasure mu) :=
    (integrable_exp_mul_expMeasure_iff hmu).mpr ht_mu
  rw [integral_congr_ae hae, integral_const_mul, integral_sub hint1 hint2]
  have hi1 : ∫ y, Real.exp (-(lam * y)) ∂(expMeasure mu) = mu / (mu + lam) := by
    rw [← serviceLaplace_apply]; exact serviceLaplace_expMeasure hmu hlam.le
  have hi2 : ∫ y, Real.exp (t * y) ∂(expMeasure mu) = mu / (mu - t) := by
    simpa only [mgf, id_eq] using mgf_id_expMeasure hmu ht_mu
  rw [hi1, hi2, h1G]
  have hml : mu + lam ≠ 0 := by linarith
  have hmt : mu - t ≠ 0 := by linarith
  have htl : -t - lam ≠ 0 := fun h ↦ ht_lam (by linarith)
  field_simp [hlam.ne', hml, hmt, htl]
  ring

private lemma tiltedExcessMeasure_expMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    tiltedExcessMeasure lam (expMeasure mu) = expMeasure mu := by
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have hsupp : (expMeasure mu) (Set.Iic 0) = 0 := expMeasure_Iic_zero hmu
  have _ : IsProbabilityMeasure (tiltedExcessMeasure lam (expMeasure mu)) :=
    isProbabilityMeasure_tiltedExcessMeasure hsupp hlam
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id (expMeasure mu)) := by
    rw [integrableExpSet_id_expMeasure hmu, (isOpen_Iio (α := ℝ)).interior_eq]
    exact hmu
  have hex : expMeasure mu = tiltedExcessMeasure lam (expMeasure mu) := by
    refine TauCeti.Measure.ext_of_mgf
      (μ := expMeasure mu) (ν := tiltedExcessMeasure lam (expMeasure mu)) h0_mem ?_
    have hopen : IsOpen (Set.Ioo (-(min mu lam / 2)) (min mu lam / 2)) := isOpen_Ioo
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-(min mu lam / 2)) (min mu lam / 2) := by
      rw [Set.mem_Ioo]
      have hml : 0 < min mu lam / 2 := by positivity [lt_min hmu hlam]
      exact ⟨by linarith, hml⟩
    filter_upwards [hopen.mem_nhds h0_in] with t ht
    exact (mgf_id_tiltedExcessMeasure_expMeasure hlam hmu t ht).symm
  exact hex.symm

/-- Memoryless property of the conditional residual service-time measure for exponential service:
`mnG1ResidualMeasure (expMeasure mu) lam n = expMeasure mu` whenever all arrival rates
$\lambda_1, \dots, \lambda_n$ are positive. -/
theorem mnG1ResidualMeasure_expMeasure {mu : ℝ} (hmu : 0 < mu) (lam : ℕ → ℝ) :
    ∀ n : ℕ, (∀ k ∈ Finset.Icc 1 n, 0 < lam k) →
      mnG1ResidualMeasure (expMeasure mu) lam n = expMeasure mu
  | 0, _ => mnG1ResidualMeasure_zero (expMeasure mu) lam
  | n + 1, hpos => by
      have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
      have hsupp : (expMeasure mu) (Set.Iic 0) = 0 := expMeasure_Iic_zero hmu
      have hpos_n : ∀ k ∈ Finset.Icc 1 n, 0 < lam k :=
        fun k hk ↦ hpos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
      have hn : mnG1ResidualMeasure (expMeasure mu) lam n = expMeasure mu :=
        mnG1ResidualMeasure_expMeasure hmu lam n hpos_n
      have hl : 0 < lam (n + 1) := hpos (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
      have hG0 : 0 ≤ serviceLaplace (expMeasure mu) (lam (n + 1)) :=
        (serviceLaplace_pos_of_Iic_zero hsupp hl.le).le
      have hG1 : 0 ≤ 1 - serviceLaplace (expMeasure mu) (lam (n + 1)) :=
        sub_nonneg.mpr (serviceLaplace_lt_one_of_Iic_zero hsupp hl).le
      rw [mnG1ResidualMeasure_succ, hn, tiltedExcessMeasure_expMeasure hl hmu,
        ← add_smul, ← ENNReal.ofReal_add hG1 hG0, sub_add_cancel, ENNReal.ofReal_one, one_smul]

/-- Birth-death specialization: for exponential service `expMeasure mu`, `mnG1StationaryProb`
equals the classical finite-capacity birth-death stationary distribution. -/
theorem mnG1StationaryProb_expMeasure {mu : ℝ} (hmu : 0 < mu) {lam : ℕ → ℝ} {S n : ℕ}
    (hpos : ∀ j ∈ Finset.range S, 0 < lam j) (hn : n ≤ S) :
    mnG1StationaryProb (expMeasure mu) lam S n =
      (∏ k ∈ Finset.range n, lam k / mu) /
        ∑ m ∈ Finset.range (S + 1), ∏ k ∈ Finset.range m, lam k / mu := by
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have hEX : ∫ x, x ∂(expMeasure mu) = mu⁻¹ := integral_id_expMeasure hmu
  have hprod_eq : ∀ m ≤ S, (∀ j ∈ Finset.Icc 1 m, 0 < lam j) →
      mnG1LevelProd (expMeasure mu) lam m = (∏ k ∈ Finset.range m, lam k / mu) *
        (if m = 0 then 1 else lam m / lam 0) := by
    intro m hm hpos_m
    induction m with
    | zero => simp
    | succ m ih =>
        have ih' := ih (Nat.le_of_succ_le hm) fun j hj ↦ hpos_m j (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ m)⟩)
        have hpos_m0 : ∀ j ∈ Finset.Icc 1 m, 0 < lam j := fun j hj ↦ hpos_m j
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans
            (Nat.le_succ m)⟩)
        have hm1 : 0 < lam (m + 1) :=
          hpos_m (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, le_rfl⟩)
        rw [mnG1LevelProd_succ, ih', mnG1ResidualLaplace_apply,
          mnG1ResidualMeasure_expMeasure hmu lam m hpos_m0,
          serviceLaplace_expMeasure hmu hm1.le, Finset.prod_range_succ]
        have hmum : mu + lam (m + 1) ≠ 0 := by positivity
        have hmu_ne : mu ≠ 0 := hmu.ne'
        have hl0_ne : lam 0 ≠ 0 := by
          rcases eq_or_ne S 0 with rfl | hS0
          · omega
          · exact (hpos 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS0))).ne'
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [↓reduceIte, mul_one, Finset.prod_range_zero, one_mul, Nat.add_eq_zero_iff,
            one_ne_zero, and_false]
          field_simp [hmum, hmu_ne, hl0_ne]
          ring
        · have hne_succ : m + 1 ≠ 0 := Nat.succ_ne_zero m
          simp only [hm0, ↓reduceIte, hne_succ]
          have hlm_ne : lam m ≠ 0 := (hpos_m m (Finset.mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero hm0, Nat.le_succ m⟩)).ne'
          field_simp [hmum, hmu_ne, hl0_ne, hlm_ne]
          ring
  rcases eq_or_ne S 0 with rfl | hS
  · have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    simp [mnG1StationaryProb_zero_cap]
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS
  have hprod_S : ∀ k < S, mnG1LevelProd (expMeasure mu) lam k =
      (∏ i ∈ Finset.range k, lam i / mu) * (if k = 0 then 1 else lam k / lam 0) := by
    intro k hk
    exact hprod_eq k hk.le fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact hpos j (Finset.mem_range.mpr (by omega))
  have hterm_eq : ∀ j ∈ Finset.Icc 1 (S - 1),
      (lam 0 / lam j) * mnG1LevelProd (expMeasure mu) lam j =
        ∏ k ∈ Finset.range j, lam k / mu := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj0 : j ≠ 0 := by omega
    rw [hprod_S j (by omega)]
    simp only [hj0, ↓reduceIte]
    have hl0 : lam 0 ≠ 0 := (hpos 0 (Finset.mem_range.mpr hS_pos)).ne'
    have hlj : lam j ≠ 0 := (hpos j (Finset.mem_range.mpr (by omega))).ne'
    field_simp [hl0, hlj]
  have hbusy : 1 + lam 0 * (∫ x, x ∂(expMeasure mu)) *
      mnG1BusyServices (expMeasure mu) lam (S - 1) =
      ∑ m ∈ Finset.range (S + 1), ∏ k ∈ Finset.range m, lam k / mu := by
    rw [mnG1BusyServices_eq_sum_range, Finset.sum_range_succ' (fun m ↦ ∏ k ∈ Finset.range m,
      lam k / mu) S, Finset.prod_range_zero, hEX]
    have hsum_range : ∑ m ∈ Finset.range S, (∏ k ∈ Finset.range (m + 1), lam k / mu) =
        lam 0 * mu⁻¹ * ∑ m ∈ Finset.range S, mnG1LevelProd (expMeasure mu) lam m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [hprod_S m hm]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [↓reduceIte, mul_one, Finset.prod_range_zero, Finset.prod_range_succ]
        ring
      · simp only [hm0, ↓reduceIte, Finset.prod_range_succ]
        have hl0 : lam 0 ≠ 0 := (hpos 0 (Finset.mem_range.mpr hS_pos)).ne'
        have hlm : lam m ≠ 0 := (hpos m (Finset.mem_range.mpr hm)).ne'
        field_simp [hl0, hlm, hmu.ne']
    have hS1_eq : S - 1 + 1 = S := Nat.sub_add_cancel hS_pos
    rw [hS1_eq, ← hsum_range]
    ring
  have hp0_eq : mnG1StationaryProb (expMeasure mu) lam S 0 =
      (∑ m ∈ Finset.range (S + 1), ∏ k ∈ Finset.range m, lam k / mu)⁻¹ := by
    rw [mnG1StationaryProb_zero_of_pos _ _ hS_pos, hbusy]
  rcases lt_or_eq_of_le hn with hnS | hn_eq
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [Finset.prod_range_zero, one_div, hp0_eq]
    · rw [mnG1StationaryProb_of_pos_lt _ _ (Nat.pos_of_ne_zero hn0) hnS, hp0_eq,
        hprod_S n hnS]
      simp only [hn0, ↓reduceIte]
      have hl0 : lam 0 ≠ 0 := (hpos 0 (Finset.mem_range.mpr hS_pos)).ne'
      have hln : lam n ≠ 0 := (hpos n (Finset.mem_range.mpr hnS)).ne'
      field_simp [hl0, hln]
  · rw [hn_eq, mnG1StationaryProb_top_of_pos _ _ hS_pos, hp0_eq]
    have hsum_j : ∑ j ∈ Finset.Icc 1 (S - 1),
          (lam 0 * (∑ m ∈ Finset.range (S + 1), ∏ k ∈ Finset.range m, lam k / mu)⁻¹ / lam j) *
            mnG1LevelProd (expMeasure mu) lam j =
        (∑ m ∈ Finset.range (S + 1), ∏ k ∈ Finset.range m, lam k / mu)⁻¹ *
          ∑ j ∈ Finset.Icc 1 (S - 1), ∏ k ∈ Finset.range j, lam k / mu := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← hterm_eq j hj]
      ring
    have hsum_split : ∑ m ∈ Finset.range (S + 1), ∏ k ∈ Finset.range m, lam k / mu =
        1 + (∑ j ∈ Finset.Icc 1 (S - 1), ∏ k ∈ Finset.range j, lam k / mu) +
          ∏ k ∈ Finset.range S, lam k / mu := by
      rw [Finset.sum_range_succ]
      have hS_eq : S = (S - 1) + 1 := (Nat.succ_pred_eq_of_pos hS_pos).symm
      have h0 : ∑ m ∈ Finset.range S, ∏ k ∈ Finset.range m, lam k / mu =
          1 + ∑ j ∈ Finset.Icc 1 (S - 1), ∏ k ∈ Finset.range j, lam k / mu := by
        conv_lhs => rw [hS_eq]
        rw [sum_range_succ_eq_zero_add_Icc, Finset.prod_range_zero]
      rw [h0]
    have hden_pos : 0 < ∑ m ∈ Finset.range (S + 1), ∏ k ∈ Finset.range m, lam k / mu := by
      refine Finset.sum_pos (fun m hm ↦ Finset.prod_pos fun k hk ↦ ?_)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos S)⟩
      rw [Finset.mem_range] at hm hk
      exact div_pos (hpos k (Finset.mem_range.mpr (by omega))) hmu
    rw [hsum_j]
    have hden_ne : (∑ m ∈ Finset.range (S + 1), ∏ k ∈ Finset.range m, lam k / mu) ≠ 0 :=
      hden_pos.ne'
    field_simp [hden_ne]
    rw [hsum_split]
    ring

/-- Non-degenerate concrete domain witness for `mnG1StationaryProb` on `expMeasure 2` with
capacity $S = 2$ and uniform unit arrival rates. -/
theorem mnG1_expMeasure_stationary_witness :
    mnG1StationaryProb (expMeasure 2) (fun _ ↦ 1) 2 0 = 4 / 7 ∧
    mnG1StationaryProb (expMeasure 2) (fun _ ↦ 1) 2 1 = 2 / 7 ∧
    mnG1StationaryProb (expMeasure 2) (fun _ ↦ 1) 2 2 = 1 / 7 := by
  have hpos : ∀ j ∈ Finset.range 2, (0 : ℝ) < (fun _ ↦ 1) j := fun _ _ ↦ zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · rw [mnG1StationaryProb_expMeasure (by positivity) hpos (by omega)]
    simp [Finset.sum_range_succ]
    norm_num
  · rw [mnG1StationaryProb_expMeasure (by positivity) hpos (by omega)]
    simp [Finset.sum_range_succ]
    norm_num
  · rw [mnG1StationaryProb_expMeasure (by positivity) hpos (by omega)]
    simp [Finset.sum_range_succ]
    norm_num

end ExponentialService

end ProbabilityTheory

end
