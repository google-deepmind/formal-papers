/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AugmentedLagrangian.ConsensusStep
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive Convergence of Time-Varying Diagonal-Metric Consensus ADMM

Uniform distance bounds, summability and asymptotic vanishing of successive primal--dual
increments, and $\mathcal{O}(1/i)$ ergodic variational-inequality convergence rates for consensus
ADMM with time-varying positive diagonal weight matrices satisfying summable multiplicative growth
bounds over finite worker and coordinate index types `(J D : Type*)`, together with a
constant-metric specialization and an optimality-existence sharpness counterexample.

## Main declarations

- **Metric growth and adaptive convergence constant**:
  `Optimization.ConsensusADMM.metricSeminormSq_le_one_add_mul`,
  `Optimization.ConsensusADMM.prod_range_le_tprod_one_add`,
  `Optimization.ConsensusADMM.convergenceConst`,
  `Optimization.ConsensusADMM.convergenceConst_nonneg`,
  `Optimization.ConsensusADMM.convergenceConst_zero`.
- **Boundedness, vanishing increments, and $\mathcal{O}(1/i)$ ergodic rate**:
  `Optimization.ConsensusADMM.metricSeminormSq_sub_le_prod`,
  `Optimization.ConsensusADMM.summable_metricSeminormSq_step_diff`,
  `Optimization.ConsensusADMM.tendsto_metricSeminormSq_step_diff_zero`,
  `Optimization.ConsensusADMM.ergodic_vi_rate`,
  `Optimization.ConsensusADMM.ergodic_vi_rate_const`.
- **Sharpness counterexample**:
  `Optimization.ConsensusADMM.not_tendsto_metricSeminormSq_step_diff_without_optimal`.

## References

* Jianping Ye, Caleb Wan, Samy Wu Fung, *Adaptive Uncertainty-Weighted ADMM for Distributed
  Optimization*, arXiv:2109.01089 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Topology

namespace Optimization.ConsensusADMM

/-! ### Scalar Product Bounds and Adaptive Convergence Constant -/

section ScalarGrowth

/-- Every finite partial product `∏_{k < m} (1 + c(k + 1))` is bounded above by the infinite
product `∏'_{k} (1 + c(k + 1))` when `c(k + 1) ≥ 0` is summable. -/
theorem prod_range_le_tprod_one_add {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, 0 ≤ c (k + 1)) (hsum : Summable fun k : ℕ ↦ c (k + 1)) (m : ℕ) :
    ∏ k ∈ Finset.range m, (1 + c (k + 1)) ≤ ∏' k : ℕ, (1 + c (k + 1)) := by
  have hmult : Multipliable fun k : ℕ ↦ 1 + c (k + 1) :=
    Real.multipliable_one_add_of_summable hsum
  have htend : Tendsto (fun r ↦ ∏ k ∈ Finset.range r, (1 + c (k + 1))) atTop
      (𝓝 (∏' k : ℕ, (1 + c (k + 1)))) :=
    hmult.hasProd.tendsto_prod_nat
  have hmono : Monotone fun r ↦ ∏ k ∈ Finset.range r, (1 + c (k + 1)) := by
    refine monotone_nat_of_le_succ fun r ↦ ?_
    rw [Finset.prod_range_succ]
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range r, (1 + c (k + 1)) :=
      Finset.prod_nonneg fun k _ ↦ by linarith [hc k]
    nlinarith [hc r]
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨m, fun r hr ↦ hmono hr⟩)

/-- Adaptive convergence constant `C = (∑'_{k=1}^∞ c^{(k)}) (∏'_{k=1}^∞ (1 + c^{(k)}))` governing
the metric-drift contribution in the ergodic convergence bound. -/
def convergenceConst (c : ℕ → ℝ) : ℝ :=
  (∑' k : ℕ, c (k + 1)) * (∏' k : ℕ, (1 + c (k + 1)))

theorem convergenceConst_def (c : ℕ → ℝ) :
    convergenceConst c = (∑' k : ℕ, c (k + 1)) * (∏' k : ℕ, (1 + c (k + 1))) := by rfl

/-- Nonnegativity of `convergenceConst` when `c(k + 1) ≥ 0` is summable. -/
theorem convergenceConst_nonneg {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, 0 ≤ c (k + 1)) (hsum : Summable fun k : ℕ ↦ c (k + 1)) :
    0 ≤ convergenceConst c := by
  have h1 : 0 ≤ ∑' k : ℕ, c (k + 1) := tsum_nonneg hc
  have h2 : 1 ≤ ∏' k : ℕ, (1 + c (k + 1)) := by
    have h0 := prod_range_le_tprod_one_add hc hsum 0
    simpa using h0
  rw [convergenceConst_def]
  exact mul_nonneg h1 (by linarith)

/-- Vanishing of `convergenceConst` for the identically zero growth sequence `c ≡ 0`. -/
@[simp, grind =]
theorem convergenceConst_zero : convergenceConst (fun _ ↦ 0) = 0 := by
  simp [convergenceConst]

end ScalarGrowth

/-! ### Adaptive Metric Growth, Vanishing Increments, and Ergodic Convergence Rate -/

section AdaptiveConvergence

variable {J D : Type*} [Fintype J] [Fintype D]

/-- Metric-seminorm growth bound: if diagonal weights satisfy `wCur ≤ (1 + c) wPrev` and
`wCur⁻¹ ≤ (1 + c) wPrev⁻¹`, then `‖y‖_{TCur}² ≤ (1 + c) ‖y‖_{TPrev}²`. -/
theorem metricSeminormSq_le_one_add_mul {wPrev wCur : J → D → ℝ} {c : ℝ}
    (hw : ∀ j d, wCur j d ≤ (1 + c) * wPrev j d)
    (hwinv : ∀ j d, (wCur j d)⁻¹ ≤ (1 + c) * (wPrev j d)⁻¹) (y : State J D) :
    metricSeminormSq wCur y ≤ (1 + c) * metricSeminormSq wPrev y := by
  simp only [metricSeminormSq_def, consensusWeightNormSq_def, invDiagWeightNormSq_def, mul_add,
    Finset.mul_sum]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
    calc wCur j d * (y.v d) ^ 2 ≤ ((1 + c) * wPrev j d) * (y.v d) ^ 2 :=
          mul_le_mul_of_nonneg_right (hw j d) (sq_nonneg _)
      _ = (1 + c) * (wPrev j d * (y.v d) ^ 2) := by ring
  · refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
    simp only [div_eq_mul_inv]
    calc (y.lam j d) ^ 2 * (wCur j d)⁻¹ ≤ (y.lam j d) ^ 2 * ((1 + c) * (wPrev j d)⁻¹) :=
          mul_le_mul_of_nonneg_left (hwinv j d) (sq_nonneg _)
      _ = (1 + c) * ((y.lam j d) ^ 2 * (wPrev j d)⁻¹) := by ring

/-- Uniform multiplicative bound on the weighted distance to a saddle-optimal state along an
adaptive consensus ADMM trajectory: for every `k : ℕ`,
`‖y* - y^(k+1)‖_{T^(k)}² ≤ (∏_{m < k} (1 + c(m+1))) ‖y* - y^(1)‖_{T^(0)}²`. -/
theorem metricSeminormSq_sub_le_prod {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {w : ℕ → J → D → ℝ} {c : ℕ → ℝ} {y : ℕ → State J D} {yStar : State J D}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (hw : ∀ k j d, 0 < w k j d)
    (hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar)
    (hc : ∀ k, 0 ≤ c (k + 1))
    (hw_grow : ∀ k ≥ 1, ∀ j d, w k j d ≤ (1 + c k) * w (k - 1) j d)
    (hwinv_grow : ∀ k ≥ 1, ∀ j d, (w k j d)⁻¹ ≤ (1 + c k) * (w (k - 1) j d)⁻¹) :
    ∀ k : ℕ, metricSeminormSq (w k) (yStar - y (k + 1)) ≤
      (∏ m ∈ Finset.range k, (1 + c (m + 1))) * metricSeminormSq (w 0) (yStar - y 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hfejer : metricSeminormSq (w (k + 1)) (yStar - y (k + 2)) ≤
        metricSeminormSq (w (k + 1)) (yStar - y (k + 1)) := by
      have hvi := (hstep (k + 1)).one_step_vi_le hf hg (hw (k + 1)) yStar
      have hnn := hopt.vi_nonneg (tildeState (w (k + 1)) (y (k + 1)) (y (k + 2)))
      simp only [tildeState_u, tildeState_v] at hnn
      linarith
    have hgrow : metricSeminormSq (w (k + 1)) (yStar - y (k + 1)) ≤
        (1 + c (k + 1)) * metricSeminormSq (w k) (yStar - y (k + 1)) :=
      metricSeminormSq_le_one_add_mul (hw_grow (k + 1) (Nat.succ_pos k))
        (hwinv_grow (k + 1) (Nat.succ_pos k)) (yStar - y (k + 1))
    calc metricSeminormSq (w (k + 1)) (yStar - y (k + 2))
        ≤ (1 + c (k + 1)) * metricSeminormSq (w k) (yStar - y (k + 1)) := hfejer.trans hgrow
      _ ≤ (1 + c (k + 1)) *
            ((∏ m ∈ Finset.range k, (1 + c (m + 1))) * metricSeminormSq (w 0) (yStar - y 1)) :=
          mul_le_mul_of_nonneg_left ih (by linarith [hc k])
      _ = (∏ m ∈ Finset.range (k + 1), (1 + c (m + 1))) *
            metricSeminormSq (w 0) (yStar - y 1) := by
          rw [Finset.prod_range_succ]; ring

/-- Telescoping identity for weighted squared distances over `k ∈ range (m + 1)`. -/
private lemma telescope_metric_sub (a b : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (a k - b k) =
      a 0 - b m + ∑ k ∈ Finset.range m, (a (k + 1) - b k) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm, Finset.sum_range_succ]
    ring

/-- Summability of the weighted squared step increments `‖y^(k+2) - y^(k+1)‖_{T^(k+1)}²` along an
adaptive consensus ADMM trajectory. -/
theorem summable_metricSeminormSq_step_diff {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {w : ℕ → J → D → ℝ} {c : ℕ → ℝ} {y : ℕ → State J D} {yStar : State J D}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (hw : ∀ k j d, 0 < w k j d)
    (hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar)
    (hc : ∀ k, 0 ≤ c (k + 1)) (hsum : Summable fun k : ℕ ↦ c (k + 1))
    (hw_grow : ∀ k ≥ 1, ∀ j d, w k j d ≤ (1 + c k) * w (k - 1) j d)
    (hwinv_grow : ∀ k ≥ 1, ∀ j d, (w k j d)⁻¹ ≤ (1 + c k) * (w (k - 1) j d)⁻¹) :
    Summable fun k : ℕ ↦ metricSeminormSq (w (k + 1)) (y (k + 2) - y (k + 1)) := by
  have hbdd_dist := metricSeminormSq_sub_le_prod hf hg hw hstep hopt hc hw_grow hwinv_grow
  set P : ℝ := ∏' m : ℕ, (1 + c (m + 1))
  set D1 : ℝ := metricSeminormSq (w 0) (yStar - y 1)
  have hD1 : 0 ≤ D1 := metricSeminormSq_nonneg (hw 0) _
  have hP : 0 ≤ P := by
    have := prod_range_le_tprod_one_add hc hsum 0
    simp only [Finset.range_zero, Finset.prod_empty] at this
    linarith
  have hdist_le : ∀ k : ℕ, metricSeminormSq (w k) (yStar - y (k + 1)) ≤ P * D1 := fun k ↦
    (hbdd_dist k).trans (mul_le_mul_of_nonneg_right (prod_range_le_tprod_one_add hc hsum k) hD1)
  refine summable_of_sum_range_le
    (c := (1 + c 1 + convergenceConst c) * D1)
    (fun k ↦ metricSeminormSq_nonneg (hw (k + 1)) _) fun M ↦ ?_
  have hstep_le : ∀ k : ℕ,
      metricSeminormSq (w (k + 1)) (y (k + 2) - y (k + 1)) ≤
        metricSeminormSq (w (k + 1)) (yStar - y (k + 1)) -
        metricSeminormSq (w (k + 1)) (yStar - y (k + 2)) := fun k ↦
    (hstep k).step_diff_le_metric_sub (hstep (k + 1)) hf hg (hw k) (hw (k + 1)) hopt
  rcases M with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty]
    have hC := convergenceConst_nonneg hc hsum
    have hc1 := hc 0
    exact mul_nonneg (by linarith) hD1
  · have htele := telescope_metric_sub
      (fun k ↦ metricSeminormSq (w (k + 1)) (yStar - y (k + 1)))
      (fun k ↦ metricSeminormSq (w (k + 1)) (yStar - y (k + 2))) m
    have h1 : metricSeminormSq (w 1) (yStar - y 1) ≤ (1 + c 1) * D1 :=
      metricSeminormSq_le_one_add_mul (hw_grow 1 le_rfl) (hwinv_grow 1 le_rfl) (yStar - y 1)
    have h2 : 0 ≤ metricSeminormSq (w (m + 1)) (yStar - y (m + 2)) :=
      metricSeminormSq_nonneg (hw (m + 1)) _
    have h3 : ∑ k ∈ Finset.range m,
          (metricSeminormSq (w (k + 2)) (yStar - y (k + 2)) -
            metricSeminormSq (w (k + 1)) (yStar - y (k + 2))) ≤
        ∑ k ∈ Finset.range m, c (k + 2) * (P * D1) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hg_k : metricSeminormSq (w (k + 2)) (yStar - y (k + 2)) ≤
          (1 + c (k + 2)) * metricSeminormSq (w (k + 1)) (yStar - y (k + 2)) := by
        simpa using metricSeminormSq_le_one_add_mul
          (hw_grow (k + 2) (Nat.succ_pos _)) (hwinv_grow (k + 2) (Nat.succ_pos _))
          (yStar - y (k + 2))
      have hd_k : metricSeminormSq (w (k + 1)) (yStar - y (k + 2)) ≤ P * D1 := hdist_le (k + 1)
      have hmul : c (k + 2) * metricSeminormSq (w (k + 1)) (yStar - y (k + 2)) ≤
          c (k + 2) * (P * D1) := mul_le_mul_of_nonneg_left hd_k (hc (k + 1))
      linarith
    have h4 : ∑ k ∈ Finset.range m, c (k + 2) * (P * D1) ≤
        ∑ k ∈ Finset.range (m + 1), c (k + 1) * (P * D1) := by
      rw [Finset.sum_range_succ']
      have h0 : 0 ≤ c 1 * (P * D1) := mul_nonneg (hc 0) (mul_nonneg hP hD1)
      linarith
    have hpart : ∑ k ∈ Finset.range (m + 1), c (k + 1) ≤ ∑' k : ℕ, c (k + 1) :=
      hsum.sum_le_tsum (Finset.range (m + 1)) (fun k _ ↦ hc k)
    have h5 : ∑ k ∈ Finset.range (m + 1), c (k + 1) * (P * D1) ≤ convergenceConst c * D1 := by
      rw [← Finset.sum_mul]
      calc (∑ k ∈ Finset.range (m + 1), c (k + 1)) * (P * D1)
          ≤ (∑' k : ℕ, c (k + 1)) * (P * D1) :=
            mul_le_mul_of_nonneg_right hpart (mul_nonneg hP hD1)
        _ = convergenceConst c * D1 := by simp only [convergenceConst_def, P]; ring
    have hsum_le :
        ∑ k ∈ Finset.range (m + 1), metricSeminormSq (w (k + 1)) (y (k + 2) - y (k + 1)) ≤
        ∑ k ∈ Finset.range (m + 1),
          (metricSeminormSq (w (k + 1)) (yStar - y (k + 1)) -
            metricSeminormSq (w (k + 1)) (yStar - y (k + 2))) :=
      Finset.sum_le_sum fun k _ ↦ hstep_le k
    rw [htele] at hsum_le
    linarith

/-- Vanishing of successive primal--dual increments along an adaptive consensus ADMM trajectory:
`lim_{k → ∞} ‖y^(k+1) - y^(k)‖_{T^(k)}² = 0`. -/
theorem tendsto_metricSeminormSq_step_diff_zero {f : J → (D → ℝ) → ℝ}
    {g : (D → ℝ) → ℝ} {w : ℕ → J → D → ℝ} {c : ℕ → ℝ}
    {y : ℕ → State J D} {yStar : State J D}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (hw : ∀ k j d, 0 < w k j d)
    (hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar)
    (hc : ∀ k, 0 ≤ c (k + 1)) (hsum : Summable fun k : ℕ ↦ c (k + 1))
    (hw_grow : ∀ k ≥ 1, ∀ j d, w k j d ≤ (1 + c k) * w (k - 1) j d)
    (hwinv_grow : ∀ k ≥ 1, ∀ j d, (w k j d)⁻¹ ≤ (1 + c k) * (w (k - 1) j d)⁻¹) :
    Tendsto (fun k : ℕ ↦ metricSeminormSq (w k) (y (k + 1) - y k)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ metricSeminormSq (w (k + 1)) (y (k + 2) - y (k + 1)))
      atTop (𝓝 0) :=
    (summable_metricSeminormSq_step_diff hf hg hw hstep hopt hc hsum hw_grow
      hwinv_grow).tendsto_atTop_zero
  exact (tendsto_add_atTop_iff_nat 1).mp h0

omit [Fintype J] [Fintype D] in
/-- Jensen's inequality for a uniform finite average of a convex function on `D → ℝ`. -/
private lemma convexOn_avg_le {h : (D → ℝ) → ℝ} (hh : ConvexOn ℝ Set.univ h)
    (x : ℕ → D → ℝ) {i : ℕ} (hi : 0 < i) :
    h (fun d ↦ (∑ k ∈ Finset.range i, x k d) / (i : ℝ)) ≤
      (∑ k ∈ Finset.range i, h (x k)) / (i : ℝ) := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have havg : (fun d ↦ (∑ k ∈ Finset.range i, x k d) / (i : ℝ)) =
      ∑ k ∈ Finset.range i, ((i : ℝ)⁻¹) • x k := by
    ext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  rw [havg, div_eq_inv_mul, Finset.mul_sum]
  exact hh.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hiR.le)
    (by simp [hiR.ne']) (fun _ _ ↦ Set.mem_univ _)

/-- Interchange of a triple sum over `J`, `D`, and `Finset.range i`. -/
private lemma sum_fin_fin_range_comm (i : ℕ) (a : ℕ → J → D → ℝ) :
    ∑ j : J, ∑ d : D, ∑ k ∈ Finset.range i, a k j d =
      ∑ k ∈ Finset.range i, ∑ j : J, ∑ d : D, a k j d := by
  calc ∑ j : J, ∑ d : D, ∑ k ∈ Finset.range i, a k j d
      = ∑ j : J, ∑ k ∈ Finset.range i, ∑ d : D, a k j d :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ k ∈ Finset.range i, ∑ j : J, ∑ d : D, a k j d := Finset.sum_comm

/-- Ergodic $\mathcal{O}(1/i)$ convergence rate for adaptive diagonal-metric consensus ADMM:
for every `i > 0`, the Cesàro average `ȳ^i = (1/i) ∑_{k=0}^{i-1} ỹ^(k+1)` satisfies
`φ(ū^i, v̄^i) - φ(u*, v*) + ⟨ȳ^i - y*, F(ȳ^i)⟩ ≤`
`(‖y* - y^(0)‖_{T^(0)}² + C ‖y* - y^(1)‖_{T^(0)}²) / (2 i)`. -/
theorem ergodic_vi_rate {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {w : ℕ → J → D → ℝ} {c : ℕ → ℝ} {y : ℕ → State J D} {yStar : State J D}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (hw : ∀ k j d, 0 < w k j d)
    (hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar)
    (hc : ∀ k, 0 ≤ c (k + 1)) (hsum : Summable fun k : ℕ ↦ c (k + 1))
    (hw_grow : ∀ k ≥ 1, ∀ j d, w k j d ≤ (1 + c k) * w (k - 1) j d)
    (hwinv_grow : ∀ k ≥ 1, ∀ j d, (w k j d)⁻¹ ≤ (1 + c k) * (w (k - 1) j d)⁻¹)
    {i : ℕ} (hi : 0 < i) :
    let yBar := avgState (fun k ↦ tildeState (w k) (y k) (y (k + 1))) i
    totalObj f g yBar.u yBar.v - totalObj f g yStar.u yStar.v +
        stateInner (yBar - yStar) (viOperator yBar) ≤
      (metricSeminormSq (w 0) (yStar - y 0) +
        convergenceConst c * metricSeminormSq (w 0) (yStar - y 1)) / (2 * (i : ℝ)) := by
  intro yBar
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hbdd_dist := metricSeminormSq_sub_le_prod hf hg hw hstep hopt hc hw_grow hwinv_grow
  set P : ℝ := ∏' m : ℕ, (1 + c (m + 1))
  set D1 : ℝ := metricSeminormSq (w 0) (yStar - y 1)
  have hD1 : 0 ≤ D1 := metricSeminormSq_nonneg (hw 0) _
  have hP : 0 ≤ P := by
    have := prod_range_le_tprod_one_add hc hsum 0
    simp only [Finset.range_zero, Finset.prod_empty] at this
    linarith
  have hdist_le : ∀ k : ℕ, metricSeminormSq (w k) (yStar - y (k + 1)) ≤ P * D1 := fun k ↦
    (hbdd_dist k).trans (mul_le_mul_of_nonneg_right (prod_range_le_tprod_one_add hc hsum k) hD1)
  have hjensen : totalObj f g yBar.u yBar.v ≤
      (∑ k ∈ Finset.range i, totalObj f g (y (k + 1)).u (y (k + 1)).v) / (i : ℝ) := by
    simp only [totalObj_def, yBar]
    rw [Finset.sum_add_distrib, add_div]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hu : (avgState (fun k ↦ tildeState (w k) (y k) (y (k + 1))) i).u j =
          fun d ↦ (∑ k ∈ Finset.range i, (y (k + 1)).u j d) / (i : ℝ) := by
        ext d; simp
      rw [hu]
      exact convexOn_avg_le (hf j) (fun k ↦ (y (k + 1)).u j) hi
    · have hv : (avgState (fun k ↦ tildeState (w k) (y k) (y (k + 1))) i).v =
          fun d ↦ (∑ k ∈ Finset.range i, (y (k + 1)).v d) / (i : ℝ) := by
        ext d; simp
      rw [hv]
      exact convexOn_avg_le hg (fun k ↦ (y (k + 1)).v) hi
  have hlin : stateInner (yBar - yStar) (viOperator yBar) =
      (∑ k ∈ Finset.range i,
        stateInner (tildeState (w k) (y k) (y (k + 1)) - yStar)
          (viOperator (tildeState (w k) (y k) (y (k + 1))))) / (i : ℝ) := by
    rw [stateInner_sub_viOperator_eq]
    have hcongr : ∑ k ∈ Finset.range i,
          stateInner (tildeState (w k) (y k) (y (k + 1)) - yStar)
            (viOperator (tildeState (w k) (y k) (y (k + 1)))) =
        ∑ k ∈ Finset.range i,
          stateInner (tildeState (w k) (y k) (y (k + 1)) - yStar) (viOperator yStar) :=
      Finset.sum_congr rfl fun k _ ↦ stateInner_sub_viOperator_eq _ _
    rw [hcongr]
    simp only [stateInner_def, yBar, avgState_u, avgState_v, avgState_lam, sub_u, sub_v, sub_lam]
    have havg_sub : ∀ (a : ℕ → ℝ) (b c_val : ℝ),
        ((∑ k ∈ Finset.range i, a k) / (i : ℝ) - b) * c_val =
        (∑ k ∈ Finset.range i, (a k - b) * c_val) / (i : ℝ) := by
      intro a b c_val
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp [hiR.ne']
    simp_rw [havg_sub, ← Finset.sum_div, ← add_div]
    congr 1
    simp only [Finset.sum_add_distrib]
    rw [sum_fin_fin_range_comm i (fun k j d ↦
          ((tildeState (w k) (y k) (y (k + 1))).u j d - yStar.u j d) * (viOperator yStar).u j d),
      Finset.sum_comm (s := Finset.univ) (t := Finset.range i),
      sum_fin_fin_range_comm i (fun k j d ↦
          ((tildeState (w k) (y k) (y (k + 1))).lam j d - yStar.lam j d) *
            (viOperator yStar).lam j d)]
  have hsum_vi :
      ∑ k ∈ Finset.range i,
        (totalObj f g (y (k + 1)).u (y (k + 1)).v - totalObj f g yStar.u yStar.v +
          stateInner (tildeState (w k) (y k) (y (k + 1)) - yStar)
            (viOperator (tildeState (w k) (y k) (y (k + 1))))) ≤
      (1 / 2 : ℝ) * (metricSeminormSq (w 0) (yStar - y 0) + convergenceConst c * D1) := by
    have hone : ∀ k,
        totalObj f g (y (k + 1)).u (y (k + 1)).v - totalObj f g yStar.u yStar.v +
          stateInner (tildeState (w k) (y k) (y (k + 1)) - yStar)
            (viOperator (tildeState (w k) (y k) (y (k + 1)))) ≤
        (1 / 2 : ℝ) * (metricSeminormSq (w k) (yStar - y k) -
          metricSeminormSq (w k) (yStar - y (k + 1))) := fun k ↦
      (hstep k).one_step_vi_le hf hg (hw k) yStar
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hsum_le := Finset.sum_le_sum (s := Finset.range (m + 1)) fun k _ ↦ hone k
    rw [← Finset.mul_sum, telescope_metric_sub
      (fun k ↦ metricSeminormSq (w k) (yStar - y k))
      (fun k ↦ metricSeminormSq (w k) (yStar - y (k + 1))) m] at hsum_le
    have hlast_nn : 0 ≤ metricSeminormSq (w m) (yStar - y (m + 1)) :=
      metricSeminormSq_nonneg (hw m) _
    have hgrow_sum :
        ∑ k ∈ Finset.range m,
          (metricSeminormSq (w (k + 1)) (yStar - y (k + 1)) -
            metricSeminormSq (w k) (yStar - y (k + 1))) ≤
        convergenceConst c * D1 := by
      have hterm : ∑ k ∈ Finset.range m,
            (metricSeminormSq (w (k + 1)) (yStar - y (k + 1)) -
              metricSeminormSq (w k) (yStar - y (k + 1))) ≤
          ∑ k ∈ Finset.range m, c (k + 1) * (P * D1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hg_k : metricSeminormSq (w (k + 1)) (yStar - y (k + 1)) ≤
            (1 + c (k + 1)) * metricSeminormSq (w k) (yStar - y (k + 1)) := by
          simpa using metricSeminormSq_le_one_add_mul
            (hw_grow (k + 1) (Nat.succ_pos k)) (hwinv_grow (k + 1) (Nat.succ_pos k))
            (yStar - y (k + 1))
        have hd_k := hdist_le k
        have hmul : c (k + 1) * metricSeminormSq (w k) (yStar - y (k + 1)) ≤
            c (k + 1) * (P * D1) := mul_le_mul_of_nonneg_left hd_k (hc k)
        linarith
      have hpart : ∑ k ∈ Finset.range m, c (k + 1) ≤ ∑' k : ℕ, c (k + 1) :=
        hsum.sum_le_tsum (Finset.range m) (fun k _ ↦ hc k)
      calc ∑ k ∈ Finset.range m,
            (metricSeminormSq (w (k + 1)) (yStar - y (k + 1)) -
              metricSeminormSq (w k) (yStar - y (k + 1)))
          ≤ ∑ k ∈ Finset.range m, c (k + 1) * (P * D1) := hterm
        _ = (∑ k ∈ Finset.range m, c (k + 1)) * (P * D1) := by rw [Finset.sum_mul]
        _ ≤ (∑' k : ℕ, c (k + 1)) * (P * D1) :=
            mul_le_mul_of_nonneg_right hpart (mul_nonneg hP hD1)
        _ = convergenceConst c * D1 := by simp only [convergenceConst_def, P]; ring
    linarith
  have hcombine :
      totalObj f g yBar.u yBar.v - totalObj f g yStar.u yStar.v +
        stateInner (yBar - yStar) (viOperator yBar) ≤
      (∑ k ∈ Finset.range i,
        (totalObj f g (y (k + 1)).u (y (k + 1)).v - totalObj f g yStar.u yStar.v +
          stateInner (tildeState (w k) (y k) (y (k + 1)) - yStar)
            (viOperator (tildeState (w k) (y k) (y (k + 1)))))) / (i : ℝ) := by
    rw [hlin]
    have hconst : (∑ k ∈ Finset.range i, totalObj f g yStar.u yStar.v) / (i : ℝ) =
        totalObj f g yStar.u yStar.v := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hiR.ne']
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div, hconst]
    linarith
  calc totalObj f g yBar.u yBar.v - totalObj f g yStar.u yStar.v +
        stateInner (yBar - yStar) (viOperator yBar)
      ≤ (∑ k ∈ Finset.range i,
          (totalObj f g (y (k + 1)).u (y (k + 1)).v - totalObj f g yStar.u yStar.v +
            stateInner (tildeState (w k) (y k) (y (k + 1)) - yStar)
              (viOperator (tildeState (w k) (y k) (y (k + 1)))))) / (i : ℝ) := hcombine
    _ ≤ ((1 / 2 : ℝ) * (metricSeminormSq (w 0) (yStar - y 0) + convergenceConst c * D1)) /
          (i : ℝ) := div_le_div_of_nonneg_right hsum_vi hiR.le
    _ = (metricSeminormSq (w 0) (yStar - y 0) + convergenceConst c * D1) / (2 * (i : ℝ)) := by
        ring

/-- Constant-metric specialization of `ergodic_vi_rate`: when the diagonal weight matrix `w` is
fixed across all iterations (`c ≡ 0`), the ergodic variational-inequality bound reduces to
`‖y* - y^(0)‖_T² / (2 i)`. -/
theorem ergodic_vi_rate_const {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {w : J → D → ℝ} {y : ℕ → State J D} {yStar : State J D}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (hw : ∀ j d, 0 < w j d)
    (hstep : ∀ k, IsConsensusADMMStep f g w (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar) {i : ℕ} (hi : 0 < i) :
    let yBar := avgState (fun k ↦ tildeState w (y k) (y (k + 1))) i
    totalObj f g yBar.u yBar.v - totalObj f g yStar.u yStar.v +
        stateInner (yBar - yStar) (viOperator yBar) ≤
      metricSeminormSq w (yStar - y 0) / (2 * (i : ℝ)) := by
  have h := ergodic_vi_rate (w := fun _ ↦ w) (c := fun _ ↦ 0)
    hf hg (fun _ ↦ hw) hstep hopt (fun _ ↦ le_rfl) summable_zero
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) hi
  simpa [convergenceConst_zero] using h

end AdaptiveConvergence

/-! ### Non-Vacuity and Optimality-Existence Sharpness Witnesses -/

section Witnesses

/-- Convexity of a separable quadratic `x ↦ (1/2) ∑_d (x d - t d)²` on `Fin n → ℝ`. -/
private lemma convexOn_half_sq_sub {n : ℕ} (t : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ d : Fin n, (x d - t d) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hle : ∀ d : Fin n,
      (a * x d + b * y d - t d) ^ 2 ≤ a * (x d - t d) ^ 2 + b * (y d - t d) ^ 2 := by
    intro d
    have hdiff : a * (x d - t d) ^ 2 + b * (y d - t d) ^ 2 - (a * x d + b * y d - t d) ^ 2 =
        a * b * (x d - y d) ^ 2 := by
      have ht : a * x d + b * y d - t d = a * (x d - t d) + b * (y d - t d) := by
        calc a * x d + b * y d - t d = a * x d + b * y d - (a + b) * t d := by rw [hab, one_mul]
          _ = a * (x d - t d) + b * (y d - t d) := by ring
      rw [ht]
      have h1 : 1 - a = b := by linarith
      have h2 : 1 - b = a := by linarith
      calc a * (x d - t d) ^ 2 + b * (y d - t d) ^ 2 -
            (a * (x d - t d) + b * (y d - t d)) ^ 2
          = a * (1 - a) * (x d - t d) ^ 2 + b * (1 - b) * (y d - t d) ^ 2 -
            2 * a * b * (x d - t d) * (y d - t d) := by ring
        _ = a * b * (x d - y d) ^ 2 := by rw [h1, h2]; ring
    have hnn : 0 ≤ a * b * (x d - y d) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  calc (1 / 2 : ℝ) * ∑ d : Fin n, (a * x d + b * y d - t d) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ d : Fin n, (a * (x d - t d) ^ 2 + b * (y d - t d) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ hle d) (by norm_num)
    _ = a * ((1 / 2 : ℝ) * ∑ d : Fin n, (x d - t d) ^ 2) +
        b * ((1 / 2 : ℝ) * ∑ d : Fin n, (y d - t d) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Non-vacuity witness on a genuine 2-worker, 2-dimensional strongly convex quadratic consensus
problem with strictly time-varying diagonal weights `w k` (`w 1 ≠ w 2`), nontrivial optimal dual
`yStar.lam ≠ 0`, and nontrivial initial error `y 0 ≠ yStar`. -/
theorem exists_nontrivial_consensusADMM_witness :
    ∃ (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (g : (Fin 2 → ℝ) → ℝ)
      (w : ℕ → Fin 2 → Fin 2 → ℝ) (c : ℕ → ℝ) (y : ℕ → State (Fin 2) (Fin 2))
      (yStar : State (Fin 2) (Fin 2)),
      (∀ j, ConvexOn ℝ Set.univ (f j)) ∧
      ConvexOn ℝ Set.univ g ∧
      (∀ k j d, 0 < w k j d) ∧
      (w 1 0 0 ≠ w 2 0 0) ∧
      (∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1))) ∧
      IsSaddleOptimal f g yStar ∧
      (yStar.lam 0 0 ≠ 0) ∧
      (y 0 ≠ yStar) ∧
      (∀ k, 0 ≤ c (k + 1)) ∧
      (Summable fun k : ℕ ↦ c (k + 1)) ∧
      (∀ k ≥ 1, ∀ j d, w k j d ≤ (1 + c k) * w (k - 1) j d) ∧
      (∀ k ≥ 1, ∀ j d, (w k j d)⁻¹ ≤ (1 + c k) * (w (k - 1) j d)⁻¹) := by
  let t : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![-1, 2]]
  let f : Fin 2 → (Fin 2 → ℝ) → ℝ :=
    fun j u ↦ (1 / 2 : ℝ) * ∑ d : Fin 2, (u d - t j d) ^ 2
  let g : (Fin 2 → ℝ) → ℝ := fun v ↦ (1 / 2 : ℝ) * ∑ d : Fin 2, (v d - 0) ^ 2
  let w : ℕ → Fin 2 → Fin 2 → ℝ := fun k j d ↦
    match k with
    | 0 => 1 + (1 / 2 : ℝ) * ((j : ℕ) + (d : ℕ) + 1 : ℝ)
    | k' + 1 => 1 + (1 / 2 : ℝ) ^ (k' + 1) * ((j : ℕ) + (d : ℕ) + 1 : ℝ)
  let c : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 0
    | 1 => 0
    | k' + 2 => 3 * (1 / 2 : ℝ) ^ (k' + 1)
  let yStar : State (Fin 2) (Fin 2) :=
    ⟨fun _ ↦ ![0, 2 / 3], ![0, 2 / 3], ![![-1, 2 / 3], ![1, -4 / 3]]⟩
  let stepFn : ℕ → State (Fin 2) (Fin 2) → State (Fin 2) (Fin 2) := fun k st ↦
    let uNext : Fin 2 → Fin 2 → ℝ := fun j d ↦
      (t j d + w k j d * st.v d + st.lam j d) / (1 + w k j d)
    let vNext : Fin 2 → ℝ := fun d ↦
      (∑ j : Fin 2, (w k j d * uNext j d - st.lam j d)) / (1 + ∑ j : Fin 2, w k j d)
    let lamNext : Fin 2 → Fin 2 → ℝ := fun j d ↦
      st.lam j d + w k j d * (vNext d - uNext j d)
    ⟨uNext, vNext, lamNext⟩
  let y : ℕ → State (Fin 2) (Fin 2) :=
    fun k ↦ Nat.rec (0 : State (Fin 2) (Fin 2)) (fun m st ↦ stepFn m st) k
  have hw_pos : ∀ k j d, 0 < w k j d := by
    intro k j d; cases k <;> (dsimp only [w]; positivity)
  have hw_ge_one : ∀ k j d, 1 ≤ w k j d := by
    intro k j d
    cases k with
    | zero =>
      dsimp only [w]
      have : 0 ≤ (1 / 2 : ℝ) * ((j : ℕ) + (d : ℕ) + 1 : ℝ) := by positivity
      linarith
    | succ k' =>
      dsimp only [w]
      have : 0 ≤ (1 / 2 : ℝ) ^ (k' + 1) * ((j : ℕ) + (d : ℕ) + 1 : ℝ) := by positivity
      linarith
  have hw_step : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · intro j u _
      change uSubproblemObj (f j) (w k j) (y k).v ((y k).lam j) ((stepFn k (y k)).u j) ≤
        uSubproblemObj (f j) (w k j) (y k).v ((y k).lam j) u
      simp only [uSubproblemObj_def, f, stepFn]
      have hdiff : ∀ d : Fin 2,
          (1 / 2 : ℝ) * (u d - t j d) ^ 2 +
            (1 / 2 : ℝ) * (w k j d * ((y k).v d - u d + (y k).lam j d / w k j d) ^ 2) -
          ((1 / 2 : ℝ) * (((t j d + w k j d * (y k).v d + (y k).lam j d) /
              (1 + w k j d)) - t j d) ^ 2 +
            (1 / 2 : ℝ) * (w k j d * ((y k).v d -
              (t j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d) +
              (y k).lam j d / w k j d) ^ 2)) =
          (1 / 2 : ℝ) * (1 + w k j d) *
            (u d - (t j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d)) ^ 2 := by
        intro d
        have hwd : w k j d ≠ 0 := (hw_pos k j d).ne'
        have h1w : 1 + w k j d ≠ 0 := by linarith [hw_pos k j d]
        field_simp [hwd, h1w]; ring
      have hnn : 0 ≤ ∑ d : Fin 2, (1 / 2 : ℝ) * (1 + w k j d) *
          (u d - (t j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d)) ^ 2 :=
        Finset.sum_nonneg fun d _ ↦ mul_nonneg (by linarith [hw_pos k j d]) (sq_nonneg _)
      have hsum_eq :
          ((1 / 2 : ℝ) * ∑ d : Fin 2, (u d - t j d) ^ 2 +
            (1 / 2 : ℝ) * ∑ d : Fin 2,
              w k j d * ((y k).v d - u d + (y k).lam j d / w k j d) ^ 2) -
          ((1 / 2 : ℝ) * ∑ d : Fin 2,
              (((t j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d)) - t j d) ^ 2 +
            (1 / 2 : ℝ) * ∑ d : Fin 2, w k j d * ((y k).v d -
              (t j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d) +
              (y k).lam j d / w k j d) ^ 2) =
          ∑ d : Fin 2, (1 / 2 : ℝ) * (1 + w k j d) *
            (u d - (t j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d)) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ hdiff d
      linarith
    · intro v _
      change vSubproblemObj g (w k) (stepFn k (y k)).u (y k).lam (stepFn k (y k)).v ≤
        vSubproblemObj g (w k) (stepFn k (y k)).u (y k).lam v
      set uN := (stepFn k (y k)).u
      set vN := (stepFn k (y k)).v
      simp only [vSubproblemObj_def, g]
      have hcoord : ∀ d : Fin 2,
          (1 / 2 : ℝ) * (v d - 0) ^ 2 +
            ∑ j : Fin 2, (1 / 2 : ℝ) * (w k j d * (v d - uN j d + (y k).lam j d / w k j d) ^ 2) -
          ((1 / 2 : ℝ) * (vN d - 0) ^ 2 +
            ∑ j : Fin 2,
              (1 / 2 : ℝ) * (w k j d * (vN d - uN j d + (y k).lam j d / w k j d) ^ 2)) =
          (1 / 2 : ℝ) * (1 + ∑ j : Fin 2, w k j d) * (v d - vN d) ^ 2 := by
        intro d
        have hw0 : w k 0 d ≠ 0 := (hw_pos k 0 d).ne'
        have hw1 : w k 1 d ≠ 0 := (hw_pos k 1 d).ne'
        have hdenom : 1 + (w k 0 d + w k 1 d) ≠ 0 := by
          linarith [hw_pos k 0 d, hw_pos k 1 d]
        have hvN : vN d =
            ((w k 0 d * uN 0 d - (y k).lam 0 d) + (w k 1 d * uN 1 d - (y k).lam 1 d)) /
              (1 + (w k 0 d + w k 1 d)) := by
          simp only [vN, uN, stepFn, Fin.sum_univ_two]
        simp only [Fin.sum_univ_two, hvN]
        field_simp [hw0, hw1, hdenom]; ring
      have hnn : 0 ≤ ∑ d : Fin 2, (1 / 2 : ℝ) * (1 + ∑ j : Fin 2, w k j d) * (v d - vN d) ^ 2 :=
        Finset.sum_nonneg fun d _ ↦ mul_nonneg (by
          have : 0 ≤ ∑ j : Fin 2, w k j d := Finset.sum_nonneg fun j _ ↦ (hw_pos k j d).le
          linarith) (sq_nonneg _)
      have hsum_eq :
          ((1 / 2 : ℝ) * ∑ d : Fin 2, (v d - 0) ^ 2 +
            (1 / 2 : ℝ) * ∑ j : Fin 2, ∑ d : Fin 2,
              w k j d * (v d - uN j d + (y k).lam j d / w k j d) ^ 2) -
          ((1 / 2 : ℝ) * ∑ d : Fin 2, (vN d - 0) ^ 2 +
            (1 / 2 : ℝ) * ∑ j : Fin 2, ∑ d : Fin 2,
              w k j d * (vN d - uN j d + (y k).lam j d / w k j d) ^ 2) =
          ∑ d : Fin 2, (1 / 2 : ℝ) * (1 + ∑ j : Fin 2, w k j d) * (v d - vN d) ^ 2 := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j d ↦ w k j d * (v d - uN j d + (y k).lam j d / w k j d) ^ 2),
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j d ↦ w k j d * (vN d - uN j d + (y k).lam j d / w k j d) ^ 2)]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ hcoord d
      linarith
    · intro j d; rfl
  have hopt : IsSaddleOptimal f g yStar := by
    refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
    · intro j u
      fin_cases j
      · change (1 / 2 : ℝ) * ∑ d : Fin 2, (yStar.u 0 d - t 0 d) ^ 2 +
            ∑ d : Fin 2, yStar.lam 0 d * (u d - yStar.u 0 d) ≤
          (1 / 2 : ℝ) * ∑ d : Fin 2, (u d - t 0 d) ^ 2
        simp only [yStar, t, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 2 / 3)]
      · change (1 / 2 : ℝ) * ∑ d : Fin 2, (yStar.u 1 d - t 1 d) ^ 2 +
            ∑ d : Fin 2, yStar.lam 1 d * (u d - yStar.u 1 d) ≤
          (1 / 2 : ℝ) * ∑ d : Fin 2, (u d - t 1 d) ^ 2
        simp only [yStar, t, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 2 / 3)]
    · intro v
      simp only [g, yStar, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - 2 / 3)]
  have hc_nn : ∀ k, 0 ≤ c (k + 1) := by
    intro k; cases k <;> (dsimp only [c]; positivity)
  have hc_sum : Summable fun k : ℕ ↦ c (k + 1) := by
    have hgeom : Summable fun k : ℕ ↦ 3 * (1 / 2 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
    rw [← summable_nat_add_iff 1]
    exact (summable_nat_add_iff 1).mpr hgeom
  have hjd_le : ∀ j d : Fin 2, ((j : ℕ) + (d : ℕ) + 1 : ℝ) ≤ 3 := by
    intro j d; fin_cases j <;> fin_cases d <;> norm_num
  have hgrow : ∀ k ≥ 1, ∀ j d, w k j d ≤ (1 + c k) * w (k - 1) j d := by
    intro k hk j d
    rcases k with _ | k'
    · omega
    · rcases k' with _ | k''
      · simp [w, c]
      · change 1 + (1 / 2 : ℝ) ^ (k'' + 2) * ((j : ℕ) + (d : ℕ) + 1 : ℝ) ≤
          (1 + 3 * (1 / 2 : ℝ) ^ (k'' + 1)) *
            (1 + (1 / 2 : ℝ) ^ (k'' + 1) * ((j : ℕ) + (d : ℕ) + 1 : ℝ))
        have hdec : (1 / 2 : ℝ) ^ (k'' + 2) ≤ (1 / 2 : ℝ) ^ (k'' + 1) := by
          rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k'' + 1)]
        have hjd_nn : (0 : ℝ) ≤ (j : ℕ) + (d : ℕ) + 1 := by positivity
        have h1 : 1 + (1 / 2 : ℝ) ^ (k'' + 2) * ((j : ℕ) + (d : ℕ) + 1 : ℝ) ≤
            1 + (1 / 2 : ℝ) ^ (k'' + 1) * ((j : ℕ) + (d : ℕ) + 1 : ℝ) := by nlinarith
        have h2 : 0 ≤ 3 * (1 / 2 : ℝ) ^ (k'' + 1) *
            (1 + (1 / 2 : ℝ) ^ (k'' + 1) * ((j : ℕ) + (d : ℕ) + 1 : ℝ)) := by positivity
        linarith
  have hwinv_grow : ∀ k ≥ 1, ∀ j d, (w k j d)⁻¹ ≤ (1 + c k) * (w (k - 1) j d)⁻¹ := by
    intro k hk j d
    rcases k with _ | k'
    · omega
    · rcases k' with _ | k''
      · simp [w, c]
      · have hw_cur : 0 < w (k'' + 2) j d := hw_pos (k'' + 2) j d
        have hw_prev : 0 < w (k'' + 1) j d := hw_pos (k'' + 1) j d
        have hc_pos : 0 < 1 + c (k'' + 2) := by dsimp only [c]; positivity
        have hprod_pos : 0 < (1 + c (k'' + 2)) * (w (k'' + 1) j d)⁻¹ :=
          mul_pos hc_pos (inv_pos.mpr hw_prev)
        have hgoal : w (k'' + 1) j d ≤ (1 + c (k'' + 2)) * w (k'' + 2) j d := by
          have hw2 : 1 ≤ w (k'' + 2) j d := hw_ge_one (k'' + 2) j d
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (k'' + 1) := by positivity
          have hjd := hjd_le j d
          have h1 : w (k'' + 1) j d ≤ 1 + 3 * (1 / 2 : ℝ) ^ (k'' + 1) := by
            dsimp only [w]; nlinarith
          have h2 : 1 + 3 * (1 / 2 : ℝ) ^ (k'' + 1) ≤ (1 + c (k'' + 2)) * w (k'' + 2) j d := by
            dsimp only [c]; nlinarith
          exact h1.trans h2
        change (w (k'' + 2) j d)⁻¹ ≤ (1 + c (k'' + 2)) * (w (k'' + 1) j d)⁻¹
        rw [inv_le_comm₀ hw_cur hprod_pos, mul_inv_rev, inv_inv, mul_comm]
        calc (1 + c (k'' + 2))⁻¹ * w (k'' + 1) j d
            ≤ (1 + c (k'' + 2))⁻¹ * ((1 + c (k'' + 2)) * w (k'' + 2) j d) :=
              mul_le_mul_of_nonneg_left hgoal (inv_nonneg.mpr hc_pos.le)
          _ = w (k'' + 2) j d := by field_simp [hc_pos.ne']
  refine ⟨f, g, w, c, y, yStar, fun j ↦ convexOn_half_sq_sub (t j), convexOn_half_sq_sub 0,
    hw_pos, ?_, hw_step, hopt, ?_, ?_, hc_nn, hc_sum, hgrow, hwinv_grow⟩
  · norm_num [w]
  · norm_num [yStar]
  · intro heq
    have hlam : (y 0).lam 0 0 = yStar.lam 0 0 := by rw [heq]
    norm_num [y, yStar] at hlam

/-- Optimality-existence sharpness counterexample: for `f_0(u) = u_0`, `g(v) = 0`, and unit weights
`w ≡ 1` (which admits no saddle-optimal point), every ADMM step satisfies
`‖y^(k+1) - y^(k)‖_{T^(k)}² = 1`, so the increment does not converge to `0`. -/
theorem not_tendsto_metricSeminormSq_step_diff_without_optimal :
    ∃ (f : Fin 1 → (Fin 1 → ℝ) → ℝ) (g : (Fin 1 → ℝ) → ℝ)
      (w : ℕ → Fin 1 → Fin 1 → ℝ) (y : ℕ → State (Fin 1) (Fin 1)),
      (∀ j, ConvexOn ℝ Set.univ (f j)) ∧
      ConvexOn ℝ Set.univ g ∧
      (∀ k j d, 0 < w k j d) ∧
      (∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1))) ∧
      ¬ Tendsto (fun k : ℕ ↦ metricSeminormSq (w k) (y (k + 1) - y k)) atTop (𝓝 0) := by
  let f : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ u ↦ u 0
  let g : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
  let w : ℕ → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let y : ℕ → State (Fin 1) (Fin 1) := fun k ↦
    ⟨fun _ _ ↦ -(k : ℝ), fun _ ↦ -(k : ℝ), fun _ _ ↦ 0⟩
  have hf : ∀ j, ConvexOn ℝ Set.univ (f j) := fun _ ↦
    ⟨convex_univ, fun x _ y' _ a b _ _ _ ↦ by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_refl]⟩
  have hg : ConvexOn ℝ Set.univ g := convexOn_const 0 convex_univ
  have hw : ∀ k j d, 0 < w k j d := fun _ _ _ ↦ zero_lt_one
  have hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · intro j u _
      change uSubproblemObj (f j) (w k j) (y k).v ((y k).lam j) ((y (k + 1)).u j) ≤
        uSubproblemObj (f j) (w k j) (y k).v ((y k).lam j) u
      simp only [uSubproblemObj_def, f, w, y, Fin.sum_univ_one, Fin.isValue, div_one, add_zero,
        one_mul, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg (u 0 + (k : ℝ) + 1)]
    · intro v _
      change vSubproblemObj g (w k) (y (k + 1)).u (y k).lam (y (k + 1)).v ≤
        vSubproblemObj g (w k) (y (k + 1)).u (y k).lam v
      simp only [vSubproblemObj_def, g, w, y, Fin.sum_univ_one, Fin.isValue, div_one, add_zero,
        one_mul, zero_add]
      nlinarith [sq_nonneg (v 0 + ((k + 1 : ℕ) : ℝ))]
    · intro j d
      simp [w, y]
  have hconst : (fun k : ℕ ↦ metricSeminormSq (w k) (y (k + 1) - y k)) = fun _ ↦ (1 : ℝ) := by
    ext k
    simp [metricSeminormSq_def, consensusWeightNormSq_def, invDiagWeightNormSq_def, w, y]
  refine ⟨f, g, w, y, hf, hg, hw, hstep, ?_⟩
  rw [hconst]
  intro ht
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at h10

end Witnesses

end Optimization.ConsensusADMM
