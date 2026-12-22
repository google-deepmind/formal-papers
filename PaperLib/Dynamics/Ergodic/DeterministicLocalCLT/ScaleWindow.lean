module

public import PaperLib.Dynamics.Ergodic.DeterministicLocalCLT.CoboundaryNorms

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Scale Cutoffs, Window Sum Asymptotics, and Tail `L²` Bounds

This module introduces the logarithmic scale cutoffs for the Kosloff–Volný coboundary series,
evaluates the double-logarithmic window sum `∑ (k * log (k + 1))⁻¹ → log 2`, establishes
multi-scale block independence, `L²` orthogonality, and characteristic-function factorization,
and proves rescaled `L²` negligibility of the low-scale and high-scale Birkhoff sum remainders:

1. **Logarithmic scale cutoffs**: `kvLogBaseTwo`, `kvWindowLow`, `kvWindowMid`, `kvWindowHigh`,
   and `kvWindowTop`, together with dyadic threshold inequalities and window sum limits
   `tendsto_sum_kvWindowLow_inv_mul_log` and `tendsto_sum_kvWindowUpper_inv_mul_log`.
2. **Multi-scale independence and factorization**: cross-scale orthogonality in `L²(μ)`
   (`integral_sq_sum_Ico_birkhoffSum`), characteristic-function factorization
   (`charFun_sum_Ico_birkhoffSum_eq_mul_prod`), and partial-sum characteristic-function convergence
   (`tendsto_charFun_birkhoffSum_partialSum`).
3. **Low-scale, high-window, and ultra-tail `L²` remainders**: rescaled `L²` convergence to `0`
   below `kvWindowLow n`, across `Ico (kvWindowHigh n + 1) (kvWindowTop n)`, above `kvWindowTop n`,
   and across the combined upper tail above `kvWindowHigh n`.

## Main definitions

* `PaperLib.Dynamics.kvLogBaseTwo`, `PaperLib.Dynamics.kvWindowLow`,
  `PaperLib.Dynamics.kvWindowMid`, `PaperLib.Dynamics.kvWindowHigh`,
  `PaperLib.Dynamics.kvWindowTop`: logarithmic scale cutoffs for horizon `n`.

## Main results

* `PaperLib.Dynamics.tendsto_sum_kvWindowLow_inv_mul_log`,
  `PaperLib.Dynamics.tendsto_sum_kvWindowUpper_inv_mul_log`: asymptotic limits of
  `∑ (k * log (k + 1))⁻¹` on the main and upper scale windows.
* `PaperLib.Dynamics.charFun_sum_Ico_birkhoffSum_eq_mul_prod`,
  `PaperLib.Dynamics.integral_sq_sum_Ico_birkhoffSum`,
  `PaperLib.Dynamics.tendsto_charFun_birkhoffSum_partialSum`: independent-scale factorization, `L²`
  orthogonality, and partial-sum characteristic-function convergence.
* `PaperLib.Dynamics.tendsto_lowWindow_birkhoffSum_eLpNorm_div_sqrt`,
  `PaperLib.Dynamics.tendsto_highWindow_birkhoffSum_eLpNorm_div_sqrt`,
  `PaperLib.Dynamics.tendsto_topTail_birkhoffSum_eLpNorm_div_sqrt`,
  `PaperLib.Dynamics.tendsto_aboveHighWindow_birkhoffSum_eLpNorm_div_sqrt`: rescaled `L²`
  negligibility of outer scale windows.

## References

* Z. Kosloff and D. Volný, *Local limit theorem in deterministic systems*, Ann. Inst. H. Poincaré
  Probab. Statist. **58** (2022), 548–566, doi:10.1214/21-AIHP1169.
* J. Aaronson, *An Introduction to Infinite Ergodic Theory*, AMS, 1997, doi:10.1090/surv/050.
* Wen Huang, Song Shao, Xiangdong Ye, *A counterexample on polynomial multiple convergence
  without commutativity*, arXiv:2301.12409 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.Dynamics

/-! ### Logarithmic Scale Cutoffs and Double-Logarithmic Sum Asymptotics -/

private lemma sum_Ico_sub {G : Type*} [AddCommGroup G] (g : ℕ → G) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub,
    sub_sub_sub_cancel_right]

private lemma hasDerivAt_log_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y ↦ Real.log (Real.log y)) (1 / (x * Real.log x)) x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  convert (Real.hasDerivAt_log hx0.ne').log hlog.ne' using 1
  field_simp

private lemma log_log_diff_bounds {x : ℝ} (hx : 2 ≤ x) :
    Real.log (Real.log (x + 1)) - Real.log (Real.log x) ≤ 1 / (x * Real.log x) ∧
    1 / ((x + 1) * Real.log (x + 1)) ≤ Real.log (Real.log (x + 1)) - Real.log (Real.log x) := by
  have hcont : ContinuousOn (fun y ↦ Real.log (Real.log y)) (Set.Icc x (x + 1)) := fun y hy ↦
    (hasDerivAt_log_log (by linarith [hy.1])).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope (fun y ↦ Real.log (Real.log y))
      (fun y ↦ 1 / (y * Real.log y)) (by linarith) hcont
      (fun y hy ↦ hasDerivAt_log_log (by linarith [hy.1])) with
    ⟨c, ⟨hc1, hc2⟩, hslope⟩
  rw [add_sub_cancel_left, div_one] at hslope
  have hx1 : 1 < x := by linarith
  have hc_gt1 : 1 < c := lt_trans hx1 hc1
  have hlog_x : 0 < Real.log x := Real.log_pos hx1
  have hlog_c : 0 < Real.log c := Real.log_pos hc_gt1
  refine ⟨?_, ?_⟩
  · rw [← hslope]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hlog_x)
      (mul_le_mul hc1.le (Real.log_le_log (by linarith) hc1.le) hlog_x.le (by linarith))
  · rw [← hslope]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hlog_c)
      (mul_le_mul hc2.le (Real.log_le_log (by linarith) hc2.le) hlog_c.le (by linarith))

private lemma sum_Icc_inv_mul_log_bounds {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log ((b : ℝ) + 2)) - Real.log (Real.log ((a : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Icc a b, 1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) ∧
    ∑ k ∈ Finset.Icc a b, 1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a - 1 : ℕ) : ℝ)) := by
  have hlow : ∀ k ∈ Finset.Icc a b,
      Real.log (Real.log (((k + 1 : ℕ) : ℝ) + 1)) - Real.log (Real.log ((k : ℝ) + 1)) ≤
        1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) := fun k hk ↦ by
    have hk' : a ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 := (log_log_diff_bounds (x := (k : ℝ) + 1) (by exact_mod_cast (by omega : 2 ≤ k + 1))).1
    have hk2 : ((k : ℝ) + 1) + 1 = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hk2] at h1
    have h2 : 1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) ≤
        1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) := by
      have hlog : 0 < Real.log ((k : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast (by omega : 0 < k)) hlog)
        (mul_le_mul_of_nonneg_right (by linarith) hlog.le)
    exact h1.trans h2
  have hupp : ∀ k ∈ Finset.Icc a b,
      1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) ≤
        Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := fun k hk ↦ by
    have hk' : a ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 := (log_log_diff_bounds (x := ((k - 1 : ℕ) : ℝ))
      (by exact_mod_cast (by omega : 2 ≤ k - 1))).2
    have hksub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
    rw [hksub] at h1
    have h2 : 1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) * Real.log (k : ℝ)) := by
      have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast (by omega : 0 < k)) hlog)
        (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by linarith))
          (by positivity))
    exact h2.trans h1
  have hIco : Finset.Icc a b = Finset.Ico a (b + 1) := rfl
  refine ⟨?_, ?_⟩
  · calc Real.log (Real.log ((b : ℝ) + 2)) - Real.log (Real.log ((a : ℝ) + 1))
        = Real.log (Real.log (((b + 1 : ℕ) : ℝ) + 1)) - Real.log (Real.log ((a : ℝ) + 1)) := by
            congr 3; push_cast; ring
      _ = ∑ k ∈ Finset.Ico a (b + 1),
            (Real.log (Real.log (((k + 1 : ℕ) : ℝ) + 1)) -
              Real.log (Real.log ((k : ℝ) + 1))) :=
            (sum_Ico_sub (fun k ↦ Real.log (Real.log ((k : ℝ) + 1))) (by omega)).symm
      _ ≤ ∑ k ∈ Finset.Icc a b, 1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) :=
            hIco ▸ Finset.sum_le_sum hlow
  · calc ∑ k ∈ Finset.Icc a b, 1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))
        ≤ ∑ k ∈ Finset.Ico a (b + 1),
            (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) :=
          hIco ▸ Finset.sum_le_sum hupp
      _ = Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a - 1 : ℕ) : ℝ)) := by
          have hcongr : ∑ k ∈ Finset.Ico a (b + 1),
              (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) =
              ∑ k ∈ Finset.Ico a (b + 1),
                (Real.log (Real.log ((k + 1 - 1 : ℕ) : ℝ)) -
                  Real.log (Real.log ((k - 1 : ℕ) : ℝ))) :=
            Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [hcongr, sum_Ico_sub (fun k ↦ Real.log (Real.log ((k - 1 : ℕ) : ℝ))) (by omega),
            Nat.add_sub_cancel]

/-- Base-`2` logarithm `log n / log 2` of the Birkhoff horizon `n` (`0` at `n = 0, 1`). -/
noncomputable def kvLogBaseTwo (n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.log 2

theorem kvLogBaseTwo_def (n : ℕ) : kvLogBaseTwo n = Real.log (n : ℝ) / Real.log 2 := by
  rfl

@[simp, grind =]
theorem kvLogBaseTwo_zero : kvLogBaseTwo 0 = 0 := by
  simp [kvLogBaseTwo]

@[simp, grind =]
theorem kvLogBaseTwo_one : kvLogBaseTwo 1 = 0 := by
  simp [kvLogBaseTwo]

/-- Lower scale cutoff `⌈√(log₂ n)⌉ + 2`, above which `4 * n ≤ kvScaleDelay k`. -/
noncomputable def kvWindowLow (n : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (kvLogBaseTwo n)) + 2

theorem kvWindowLow_def (n : ℕ) :
    kvWindowLow n = Nat.ceil (Real.sqrt (kvLogBaseTwo n)) + 2 := by
  rfl

/-- Every lower scale cutoff satisfies `2 ≤ kvWindowLow n`. -/
theorem two_le_kvWindowLow (n : ℕ) : 2 ≤ kvWindowLow n := by
  rw [kvWindowLow_def]
  omega

/-- Intermediate high-frequency scale cutoff `⌊(log₂ n) / 6⌋`. -/
noncomputable def kvWindowMid (n : ℕ) : ℕ :=
  Nat.floor (kvLogBaseTwo n / 6)

theorem kvWindowMid_def (n : ℕ) : kvWindowMid n = Nat.floor (kvLogBaseTwo n / 6) := by
  rfl

/-- Upper main-window scale cutoff `⌊(log₂ n) / 3⌋`. -/
noncomputable def kvWindowHigh (n : ℕ) : ℕ :=
  Nat.floor (kvLogBaseTwo n / 3)

theorem kvWindowHigh_def (n : ℕ) : kvWindowHigh n = Nat.floor (kvLogBaseTwo n / 3) := by
  rfl

/-- Extended upper scale cutoff `⌊(log₂ n) * √(log (log₂ n))⌋` separating independent scales from
the ultra-high tail. -/
noncomputable def kvWindowTop (n : ℕ) : ℕ :=
  Nat.floor (kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)))

theorem kvWindowTop_def (n : ℕ) :
    kvWindowTop n = Nat.floor (kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n))) := by
  rfl

/-- The base-`2` logarithm `kvLogBaseTwo n` tends to `+∞` as `n → ∞`. -/
theorem tendsto_kvLogBaseTwo_atTop : Tendsto kvLogBaseTwo atTop atTop := by
  rw [funext kvLogBaseTwo_def]
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.log_pos (by norm_num))

/-- If `1 ≤ n` and `(m : ℝ) ≤ kvLogBaseTwo n`, then `2 ^ m ≤ n`. -/
theorem two_pow_le_of_le_kvLogBaseTwo {m n : ℕ} (hn : 1 ≤ n) (hm : (m : ℝ) ≤ kvLogBaseTwo n) :
    2 ^ m ≤ n := by
  rw [kvLogBaseTwo_def] at hm
  have hm' : (m : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mp hm
  have hexp := Real.exp_le_exp.mpr hm'
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num), Real.exp_log (by exact_mod_cast hn)] at hexp
  exact_mod_cast hexp

/-- If `1 ≤ n` and `kvLogBaseTwo n ≤ (m : ℝ)`, then `n ≤ 2 ^ m`. -/
theorem le_two_pow_of_kvLogBaseTwo_le {m n : ℕ} (hn : 1 ≤ n) (hm : kvLogBaseTwo n ≤ (m : ℝ)) :
    n ≤ 2 ^ m := by
  rw [kvLogBaseTwo_def] at hm
  have hm' : Real.log (n : ℝ) ≤ (m : ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mp hm
  have hexp := Real.exp_le_exp.mpr hm'
  rw [Real.exp_log (Nat.cast_pos.mpr hn), Real.exp_natCast_mul,
    Real.exp_log (by norm_num)] at hexp
  exact_mod_cast hexp

/-- For `1 ≤ n` and `kvWindowLow n ≤ k`, the delay satisfies `4 * n ≤ kvScaleDelay k`. -/
theorem four_mul_le_kvScaleDelay_of_kvWindowLow {n k : ℕ} (hn : 1 ≤ n)
    (hk : kvWindowLow n ≤ k) : 4 * n ≤ kvScaleDelay k := by
  rw [kvWindowLow_def] at hk
  have hsqrt : Real.sqrt (kvLogBaseTwo n) ≤ ((k - 2 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ k - 2))
  have hL_nn : 0 ≤ kvLogBaseTwo n := by
    rw [kvLogBaseTwo_def]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_pos (by norm_num)).le
  have hsq : kvLogBaseTwo n ≤ (((k - 2) ^ 2 : ℕ) : ℝ) := by
    calc kvLogBaseTwo n = Real.sqrt (kvLogBaseTwo n) ^ 2 := (Real.sq_sqrt hL_nn).symm
      _ ≤ ((k - 2 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      _ = (((k - 2) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
  have hk2 : 2 ≤ k := by omega
  have hexp_le : (k - 2) ^ 2 + 2 ≤ k ^ 2 := by
    have : k - 2 + 2 = k := Nat.sub_add_cancel hk2
    nlinarith
  rw [kvScaleDelay_def]
  exact (Nat.mul_le_mul_left 4 (le_two_pow_of_kvLogBaseTwo_le hn hsq)).trans
    ((by ring : 4 * 2 ^ ((k - 2) ^ 2) = 2 ^ ((k - 2) ^ 2 + 2)).trans_le
      (Nat.pow_le_pow_right (by norm_num) hexp_le))

private lemma tendsto_sqrt_div_self_atTop :
    Tendsto (fun L : ℝ ↦ Real.sqrt L / L) atTop (𝓝 0) := by
  have hEq : (fun L : ℝ ↦ (Real.sqrt L)⁻¹) =ᶠ[atTop] fun L : ℝ ↦ Real.sqrt L / L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    field_simp [hs.ne']
    linarith [Real.sq_sqrt hL.le]
  exact Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr' hEq

private lemma tendsto_log_log_div_sub_sqrt (c d1 d2 : ℝ) (hc : 0 < c) :
    Tendsto (fun L : ℝ ↦ Real.log (Real.log (L / c + d1)) -
      Real.log (Real.log (Real.sqrt L + d2))) atTop (𝓝 (Real.log 2)) := by
  have h1 : Tendsto (fun L : ℝ ↦ Real.log (L / c + d1) / Real.log L) atTop (𝓝 1) := by
    have hEq : (fun L : ℝ ↦ Real.log (L / c + d1) / Real.log L) =ᶠ[atTop]
        fun L : ℝ ↦ 1 + Real.log (1 / c + d1 / L) / Real.log L := by
      filter_upwards [eventually_gt_atTop (max 1 (|d1| * c + 1))] with L hL
      have hL1 : 1 < L := lt_of_le_of_lt (le_max_left _ _) hL
      have hL0 : 0 < L := lt_trans zero_lt_one hL1
      have hcd : |d1| * c < L := by linarith [lt_of_le_of_lt (le_max_right _ _) hL]
      have hpos : 0 < 1 / c + d1 / L := by
        have hlt : -d1 < L / c := (lt_div_iff₀ hc).mpr
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_abs d1) hc.le) hcd)
        have : 0 < (L / c + d1) / L := div_pos (by linarith) hL0
        rwa [show (L / c + d1) / L = 1 / c + d1 / L by field_simp [hL0.ne', hc.ne']] at this
      have hmul : L * (1 / c + d1 / L) = L / c + d1 := by field_simp [hL0.ne']
      rw [← hmul, Real.log_mul hL0.ne' hpos.ne', add_div, div_self (Real.log_pos hL1).ne']
    refine Tendsto.congr' hEq.symm ?_
    simpa using tendsto_const_nhds.add (((Real.continuousAt_log (by positivity)).tendsto.comp
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))).div_atTop
        Real.tendsto_log_atTop)
  have h2 : Tendsto (fun L : ℝ ↦ Real.log (Real.sqrt L + d2) / Real.log L) atTop (𝓝 (1 / 2)) := by
    have hEq : (fun L : ℝ ↦ Real.log (Real.sqrt L + d2) / Real.log L) =ᶠ[atTop]
        fun L : ℝ ↦ 1 / 2 + Real.log (1 + d2 / Real.sqrt L) / Real.log L := by
      filter_upwards [eventually_gt_atTop (max 1 ((|d2| + 1) ^ 2))] with L hL
      have hL1 : 1 < L := lt_of_le_of_lt (le_max_left _ _) hL
      have hL0 : 0 < L := lt_trans zero_lt_one hL1
      have hsL : |d2| + 1 < Real.sqrt L :=
        Real.lt_sqrt_of_sq_lt (lt_of_le_of_lt (le_max_right _ _) hL)
      have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
      have hpos : 0 < 1 + d2 / Real.sqrt L := by
        have : 0 < (Real.sqrt L + d2) / Real.sqrt L := div_pos (by linarith [neg_le_abs d2]) hs0
        rwa [show (Real.sqrt L + d2) / Real.sqrt L = 1 + d2 / Real.sqrt L by
          field_simp [hs0.ne']] at this
      have hmul : Real.sqrt L * (1 + d2 / Real.sqrt L) = Real.sqrt L + d2 := by
        field_simp [hs0.ne']
      rw [← hmul, Real.log_mul hs0.ne' hpos.ne', Real.log_sqrt hL0.le, add_div,
        div_div_cancel_left₀ (Real.log_pos hL1).ne', one_div]
    refine Tendsto.congr' hEq.symm ?_
    simpa using tendsto_const_nhds.add (((Real.continuousAt_log (by norm_num)).tendsto.comp
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop))).div_atTop
        Real.tendsto_log_atTop)
  have hquot : Tendsto (fun L : ℝ ↦ Real.log (L / c + d1) / Real.log (Real.sqrt L + d2))
      atTop (𝓝 2) := by
    refine (show (1 : ℝ) / (1 / 2) = 2 by norm_num) ▸ (h1.div h2 (by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    exact div_div_div_cancel_right₀ (Real.log_pos hL).ne' _ _
  refine ((Real.continuousAt_log (by norm_num)).tendsto.comp hquot).congr' ?_
  filter_upwards [eventually_gt_atTop (max ((|d1| + 2) * c) ((|d2| + 2) ^ 2))] with L hL
  have h1_gt : 1 < L / c + d1 := by
    have : (|d1| + 2) * c < L := lt_of_le_of_lt (le_max_left _ _) hL
    linarith [(lt_div_iff₀ hc).mpr this, neg_le_abs d1]
  have h2_gt : 1 < Real.sqrt L + d2 := by
    linarith [Real.lt_sqrt_of_sq_lt (lt_of_le_of_lt (le_max_right _ _) hL), neg_le_abs d2]
  exact Real.log_div (Real.log_pos h1_gt).ne' (Real.log_pos h2_gt).ne'

/-- For any `c > 0`, the window sum
`∑ k ∈ Finset.Icc (kvWindowLow n) ⌊kvLogBaseTwo n / c⌋, 1 / (k * log (k + 1))` converges to
`Real.log 2` as `n → ∞`. -/
theorem tendsto_sum_kvWindowLow_inv_mul_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (kvWindowLow n) (Nat.floor (kvLogBaseTwo n / c)),
      1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) atTop (𝓝 (Real.log 2)) := by
  have hL_large : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (kvLogBaseTwo n) + 5) * c < kvLogBaseTwo n ∧ 4 < kvLogBaseTwo n := by
    refine tendsto_kvLogBaseTwo_atTop.eventually
      (p := fun L ↦ (Real.sqrt L + 5) * c < L ∧ 4 < L) ?_
    filter_upwards [
      tendsto_sqrt_div_self_atTop.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * c))),
      eventually_gt_atTop (max 4 (10 * c + 1))] with L h1L h2L
    have hL4 : 4 < L := lt_of_le_of_lt (le_max_left _ _) h2L
    have hL10 : 10 * c + 1 < L := lt_of_le_of_lt (le_max_right _ _) h2L
    have := (div_lt_div_iff₀ (by linarith : 0 < L) (by positivity : 0 < 2 * c)).mp h1L
    exact ⟨by nlinarith, hL4⟩
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (Real.log (Real.log (kvLogBaseTwo n / c + 1)) -
          Real.log (Real.log (Real.sqrt (kvLogBaseTwo n) + 4)) ≤
        ∑ k ∈ Finset.Icc (kvWindowLow n) (Nat.floor (kvLogBaseTwo n / c)),
          1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) ∧
      (∑ k ∈ Finset.Icc (kvWindowLow n) (Nat.floor (kvLogBaseTwo n / c)),
          1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) ≤
        Real.log (Real.log (kvLogBaseTwo n / c + 0)) -
          Real.log (Real.log (Real.sqrt (kvLogBaseTwo n) + 1))) := by
    filter_upwards [hL_large] with n ⟨hcL, hL4⟩
    let a := kvWindowLow n
    let b := Nat.floor (kvLogBaseTwo n / c)
    have hcL' : Real.sqrt (kvLogBaseTwo n) + 5 < kvLogBaseTwo n / c := (lt_div_iff₀ hc).mpr hcL
    have ha_le : (a : ℝ) ≤ Real.sqrt (kvLogBaseTwo n) + 3 := by
      have : (a : ℝ) = (Nat.ceil (Real.sqrt (kvLogBaseTwo n)) : ℝ) + 2 := by
        dsimp [a]; rw [kvWindowLow_def]; push_cast; rfl
      linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (kvLogBaseTwo n))]
    have hb_ge : kvLogBaseTwo n / c - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
    have hb_le : (b : ℝ) ≤ kvLogBaseTwo n / c :=
      Nat.floor_le (by linarith [Real.sqrt_nonneg (kvLogBaseTwo n)])
    have hab : a ≤ b := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ)).le
    have ha3 : 3 ≤ a := by
      have : 1 ≤ Nat.ceil (Real.sqrt (kvLogBaseTwo n)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by linarith))).ne'
      dsimp [a]; rw [kvWindowLow_def]; omega
    rcases sum_Icc_inv_mul_log_bounds ha3 hab with ⟨htel1, htel2⟩
    have hmon1 : Real.log (Real.log (kvLogBaseTwo n / c + 1)) ≤
        Real.log (Real.log ((b : ℝ) + 2)) :=
      Real.log_le_log (Real.log_pos (by linarith [Real.sqrt_nonneg (kvLogBaseTwo n)]))
        (Real.log_le_log (by linarith [Real.sqrt_nonneg (kvLogBaseTwo n)]) (by linarith))
    have hmon2 : Real.log (Real.log ((a : ℝ) + 1)) ≤
        Real.log (Real.log (Real.sqrt (kvLogBaseTwo n) + 4)) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < a + 1)) (by linarith))
    have hmon3 : Real.log (Real.log (b : ℝ)) ≤ Real.log (Real.log (kvLogBaseTwo n / c + 0)) := by
      rw [add_zero]
      exact Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_le)
    have hmon4 : Real.log (Real.log (Real.sqrt (kvLogBaseTwo n) + 1)) ≤
        Real.log (Real.log ((a - 1 : ℕ) : ℝ)) := by
      have ha_ge : Real.sqrt (kvLogBaseTwo n) + 1 ≤ ((a - 1 : ℕ) : ℝ) := by
        have : a - 1 = Nat.ceil (Real.sqrt (kvLogBaseTwo n)) + 1 := by
          dsimp [a]; rw [kvWindowLow_def]; omega
        rw [this]; push_cast; linarith [Nat.le_ceil (Real.sqrt (kvLogBaseTwo n))]
      have hgt1 : 1 < Real.sqrt (kvLogBaseTwo n) + 1 := by
        linarith [Real.sqrt_pos.mpr (by linarith : 0 < kvLogBaseTwo n)]
      exact Real.log_le_log (Real.log_pos hgt1) (Real.log_le_log (by linarith) ha_ge)
    exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_log_log_div_sub_sqrt c 1 4 hc).comp tendsto_kvLogBaseTwo_atTop)
    ((tendsto_log_log_div_sub_sqrt c 0 1 hc).comp tendsto_kvLogBaseTwo_atTop)
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- The upper-window sum
`∑ k ∈ Finset.Icc (kvWindowHigh n + 1) (kvWindowTop n), 1 / (k * log (k + 1))` converges to `0`
as `n → ∞`. -/
theorem tendsto_sum_kvWindowUpper_inv_mul_log :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (kvWindowHigh n + 1) (kvWindowTop n),
      1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) atTop (𝓝 0) := by
  have hL_ev : ∀ᶠ n : ℕ in atTop,
      100 ≤ kvLogBaseTwo n ∧ 4 ≤ Real.sqrt (Real.log (kvLogBaseTwo n)) := by
    refine tendsto_kvLogBaseTwo_atTop.eventually
      (p := fun L ↦ 100 ≤ L ∧ 4 ≤ Real.sqrt (Real.log L)) ?_
    have hsq_log : Tendsto (fun L : ℝ ↦ Real.sqrt (Real.log L)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop (100 : ℝ),
      hsq_log.eventually (eventually_ge_atTop (4 : ℝ))] with L h1 h2
    exact ⟨h1, h2⟩
  have hupper_tend : Tendsto (fun L : ℝ ↦
      Real.log (Real.log (L * Real.sqrt (Real.log L))) - Real.log (Real.log (L / 4)))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun L : ℝ ↦
        Real.log (L * Real.sqrt (Real.log L)) / Real.log L) atTop (𝓝 1) := by
      have hEq : (fun L : ℝ ↦ Real.log (L * Real.sqrt (Real.log L)) / Real.log L) =ᶠ[atTop]
          fun L : ℝ ↦ 1 + (1 / 2) * (Real.log (Real.log L) / Real.log L) := by
        filter_upwards [eventually_gt_atTop (3 : ℝ)] with L hL
        have hL1 : 1 < L := by linarith
        have hL0 : 0 < L := by linarith
        have hlogL : 0 < Real.log L := Real.log_pos hL1
        have hsq : 0 < Real.sqrt (Real.log L) := Real.sqrt_pos.mpr hlogL
        rw [Real.log_mul hL0.ne' hsq.ne', Real.log_sqrt hlogL.le, add_div, div_self hlogL.ne']
        ring
      refine Tendsto.congr' hEq.symm ?_
      have hll : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((hll.comp Real.tendsto_log_atTop).const_mul ((1 : ℝ) / 2))
    have hden : Tendsto (fun L : ℝ ↦ Real.log (L / 4) / Real.log L) atTop (𝓝 1) := by
      have hEq : (fun L : ℝ ↦ Real.log (L / 4) / Real.log L) =ᶠ[atTop]
          fun L : ℝ ↦ 1 - Real.log 4 / Real.log L := by
        filter_upwards [eventually_gt_atTop (5 : ℝ)] with L hL
        have hL1 : 1 < L := by linarith
        have hL0 : 0 < L := by linarith
        rw [Real.log_div hL0.ne' (by norm_num), sub_div, div_self (Real.log_pos hL1).ne']
      refine Tendsto.congr' hEq.symm ?_
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hquot : Tendsto (fun L : ℝ ↦
        Real.log (L * Real.sqrt (Real.log L)) / Real.log (L / 4)) atTop (𝓝 1) := by
      refine (show (1 : ℝ) / 1 = 1 by norm_num) ▸ (hnum.div hden one_ne_zero).congr' ?_
      filter_upwards [eventually_gt_atTop (5 : ℝ)] with L hL
      exact div_div_div_cancel_right₀ (Real.log_pos (by linarith)).ne' _ _
    refine (Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto.comp hquot).congr' ?_
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with L hL
    have h1_gt : 1 < L / 4 := by linarith
    have hsq_gt : 1 ≤ Real.sqrt (Real.log L) := by
      have hlog1 : 1 ≤ Real.log L := by
        have hexp1 : Real.exp 1 ≤ 16 := by
          have h := Real.exp_bound (x := 1) (n := 4) (by norm_num) (by decide)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at h
          norm_num at h; linarith [(abs_le.mp h).2]
        exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp1.trans hL.le)
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h2_gt : 1 < L * Real.sqrt (Real.log L) := by nlinarith
    exact Real.log_div (Real.log_pos h2_gt).ne' (Real.log_pos h1_gt).ne'
  have hdom : ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Finset.Icc (kvWindowHigh n + 1) (kvWindowTop n),
        1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) ≤
      Real.log (Real.log (kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)))) -
        Real.log (Real.log (kvLogBaseTwo n / 4)) := by
    filter_upwards [hL_ev] with n ⟨hL100, hsq4⟩
    let a := kvWindowHigh n + 1
    let b := kvWindowTop n
    have ha_ge : kvLogBaseTwo n / 3 < (a : ℝ) := by
      dsimp [a]; rw [kvWindowHigh_def]; push_cast
      exact Nat.lt_floor_add_one _
    have hb_ge : kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)) - 1 < (b : ℝ) := by
      dsimp [b]; rw [kvWindowTop_def]
      exact Nat.sub_one_lt_floor _
    have hb_le : (b : ℝ) ≤ kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)) := by
      dsimp [b]; rw [kvWindowTop_def]
      exact Nat.floor_le (by positivity)
    have ha3 : 3 ≤ a := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (a : ℝ))
    have hab : a ≤ b := by
      have ha_le : (a : ℝ) ≤ kvLogBaseTwo n / 3 + 1 := by
        dsimp [a]; rw [kvWindowHigh_def]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ kvLogBaseTwo n / 3)]
      exact_mod_cast (by nlinarith : (a : ℝ) ≤ (b : ℝ))
    have htel := (sum_Icc_inv_mul_log_bounds ha3 hab).2
    have hmon_b : Real.log (Real.log (b : ℝ)) ≤
        Real.log (Real.log (kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)))) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_le)
    have hmon_a : Real.log (Real.log (kvLogBaseTwo n / 4)) ≤
        Real.log (Real.log ((a - 1 : ℕ) : ℝ)) := by
      have ha1_ge : kvLogBaseTwo n / 4 ≤ ((a - 1 : ℕ) : ℝ) := by
        have : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by dsimp [a]; push_cast; ring
        linarith
      exact Real.log_le_log (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) ha1_ge)
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hupper_tend.comp tendsto_kvLogBaseTwo_atTop)
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun k _ ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hlog : 0 ≤ Real.log ((k : ℝ) + 1) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))
        positivity)
    hdom

/-! ### Multi-Scale Independence, Factorization, and Tail `L²` Bounds -/

section MultiScale

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ}

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq' {f : X → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, (f x) ^ 2 ∂μ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all μ fun x ↦ sq_nonneg (f x))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (f x)) (by norm_num)]
  norm_num

private lemma past_iterate_lt_window {n l k : ℕ} (hl1 : 1 ≤ l) (hlk : l < k)
    (hnd : n ≤ kvScaleDelay k) {m j : ℕ} (hm : m < n) (hj : j < kvScaleStep l) :
    m + (j + kvScaleDelay l) < 2 * kvScaleDelay k + kvScaleStep k + 1 := by
  have hd_le : 2 * kvScaleDelay l ≤ kvScaleDelay k := by
    rw [kvScaleDelay_def, kvScaleDelay_def]
    have hexp : l ^ 2 + 1 ≤ k ^ 2 := by nlinarith
    calc 2 * 2 ^ (l ^ 2) = 2 ^ (l ^ 2 + 1) := (pow_succ' 2 (l ^ 2)).symm
      _ ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hp_le := kvScaleStep_le_kvScaleDelay hl1
  omega

private lemma indepFun_birkhoffSum_kvCoboundaryTerm_past
    (hfBar : IsKVBlockSeq μ T fBar) {n k : ℕ} (hk : 2 ≤ k)
    (hnd : n ≤ kvScaleDelay k) (s : Finset ℕ) (hs : ∀ l ∈ s, l < k) :
    IndepFun (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))
      (fun x ↦ ∑ l ∈ s, ((birkhoffSum T (kvCoboundaryTerm T fBar l) n x : ℤ) : ℝ)) μ := by
  let N := 2 * kvScaleDelay k + kvScaleStep k + 1
  let sPos := s.filter (fun l ↦ 1 ≤ l)
  let φ : (Fin N → ℤ) → ℝ := fun g ↦ ∑ m ∈ (Finset.range n).attach,
    ∑ j ∈ (Finset.range (kvScaleStep k)).attach,
      ((g ⟨m.val + j.val, by
          have := Finset.mem_range.mp m.property
          have := Finset.mem_range.mp j.property
          omega⟩ : ℝ) -
        (g ⟨m.val + (j.val + kvScaleDelay k), by
          have := Finset.mem_range.mp m.property
          have := Finset.mem_range.mp j.property
          omega⟩ : ℝ))
  let ψ : (({l : ℕ // 1 ≤ l ∧ l < k} × Fin N) → ℤ) → ℝ := fun h ↦
    ∑ l ∈ sPos.attach, ∑ m ∈ (Finset.range n).attach,
      ∑ j ∈ (Finset.range (kvScaleStep l.val)).attach,
        ((h (⟨l.val, (Finset.mem_filter.mp l.property).2,
              hs l.val (Finset.mem_filter.mp l.property).1⟩,
            ⟨m.val + j.val, lt_of_le_of_lt (by omega)
              (past_iterate_lt_window (Finset.mem_filter.mp l.property).2
                (hs l.val (Finset.mem_filter.mp l.property).1) hnd
                (Finset.mem_range.mp m.property) (Finset.mem_range.mp j.property))⟩) : ℝ) -
          (h (⟨l.val, (Finset.mem_filter.mp l.property).2,
              hs l.val (Finset.mem_filter.mp l.property).1⟩,
            ⟨m.val + (j.val + kvScaleDelay l.val),
              past_iterate_lt_window (Finset.mem_filter.mp l.property).2
                (hs l.val (Finset.mem_filter.mp l.property).1) hnd
                (Finset.mem_range.mp m.property) (Finset.mem_range.mp j.property)⟩) : ℝ))
  have hφ : Measurable φ := Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    (Measurable.of_discrete.comp (measurable_pi_apply _)).sub
      (Measurable.of_discrete.comp (measurable_pi_apply _))
  have hψ : Measurable ψ := Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    Finset.measurable_sum _ fun _ _ ↦
      (Measurable.of_discrete.comp (measurable_pi_apply _)).sub
        (Measurable.of_discrete.comp (measurable_pi_apply _))
  refine ((hfBar.indepFun_past k hk).comp hφ hψ).congr
    (ae_of_all μ fun x ↦ ?_) (ae_of_all μ fun x ↦ ?_)
  · simp only [Function.comp_apply, φ, birkhoffSum,
      kvCoboundaryTerm_of_one_le T fBar (by omega : 1 ≤ k), Int.cast_sum, Int.cast_sub]
    rw [← Finset.sum_attach (Finset.range n)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_attach (Finset.range (kvScaleStep k))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j.val m.val,
        add_comm (j.val + kvScaleDelay k) m.val]
  · simp only [Function.comp_apply, ψ]
    have hfilt : ∑ l ∈ sPos, ((birkhoffSum T (kvCoboundaryTerm T fBar l) n x : ℤ) : ℝ) =
        ∑ l ∈ s, ((birkhoffSum T (kvCoboundaryTerm T fBar l) n x : ℤ) : ℝ) := by
      refine Finset.sum_subset (Finset.filter_subset _ s) fun l hls hnp ↦ ?_
      have hl0 : l = 0 := by
        by_cases h1 : 1 ≤ l
        · exact False.elim (hnp (Finset.mem_filter.mpr ⟨hls, h1⟩))
        · omega
      subst hl0; simp [birkhoffSum]
    rw [← hfilt, ← Finset.sum_attach sPos]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl1 : 1 ≤ l.val := (Finset.mem_filter.mp l.property).2
    simp only [birkhoffSum, kvCoboundaryTerm_of_one_le T fBar hl1, Int.cast_sum, Int.cast_sub]
    rw [← Finset.sum_attach (Finset.range n)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_attach (Finset.range (kvScaleStep l.val))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j.val m.val,
        add_comm (j.val + kvScaleDelay l.val) m.val]

/-- Characteristic-function factorization for `∑ k ∈ Finset.range M, S_n(f_k)` across scales
`k0 ≤ k < M` satisfying `2 ≤ k0` and `n ≤ kvScaleDelay k`. -/
theorem charFun_sum_Ico_birkhoffSum_eq_mul_prod [IsProbabilityMeasure μ]
    (hTm : Measurable T) (hfBar : IsKVBlockSeq μ T fBar) {n k0 M : ℕ}
    (hk0 : 2 ≤ k0) (hnd0 : ∀ k, k0 ≤ k → n ≤ kvScaleDelay k)
    (hM : k0 ≤ M) (u : ℝ) :
    charFun (μ.map (fun x ↦ ∑ k ∈ Finset.range M,
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u =
      charFun (μ.map (fun x ↦ ∑ k ∈ Finset.range k0,
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u *
        ∏ k ∈ Finset.Ico k0 M, charFun (μ.map (fun x ↦
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : (fun x ↦ ∑ k ∈ Finset.range (m + 1),
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) =
        (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar m) n x : ℤ) : ℝ)) +
        (fun x ↦ ∑ k ∈ Finset.range m,
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) := by
      funext x; simp [Finset.sum_range_succ, add_comm]
    have hind := indepFun_birkhoffSum_kvCoboundaryTerm_past hfBar (hk0.trans hm)
      (hnd0 m hm) (Finset.range m) (fun _ hl ↦ Finset.mem_range.mp hl)
    have hm1 : AEMeasurable (fun x ↦
        ((birkhoffSum T (kvCoboundaryTerm T fBar m) n x : ℤ) : ℝ)) μ :=
      (measurable_birkhoffSum_kvCoboundaryTerm hTm hfBar n m).aemeasurable
    have hm2 : AEMeasurable (fun x ↦ ∑ k ∈ Finset.range m,
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) μ :=
      (Finset.measurable_sum (Finset.range m) fun k _ ↦
        measurable_birkhoffSum_kvCoboundaryTerm hTm hfBar n k).aemeasurable
    rw [hsplit, congr_fun (hind.charFun_map_add_eq_mul hm1 hm2) u, Pi.mul_apply, ih,
      Finset.prod_Ico_succ_top hm]
    ring

/-- Cross-scale `L²` orthogonality for `∑ k ∈ Finset.Ico a b, S_n(f_k)` when `2 ≤ a ≤ b` and
`n ≤ kvScaleDelay k` for all `a ≤ k`. -/
theorem integral_sq_sum_Ico_birkhoffSum [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) {n a b : ℕ}
    (ha : 2 ≤ a) (hnd : ∀ k, a ≤ k → n ≤ kvScaleDelay k) (hab : a ≤ b) :
    ∫ x, (∑ k ∈ Finset.Ico a b,
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) ^ 2 ∂μ =
      ∑ k ∈ Finset.Ico a b,
        ∫ x, (((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) ^ 2 ∂μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    let Y : X → ℝ := fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar m) n x : ℤ) : ℝ)
    let Z : X → ℝ := fun x ↦ ∑ k ∈ Finset.Ico a m,
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
    have hY_mem : MemLp Y 2 μ := by
      simp only [Y, birkhoffSum, Int.cast_sum]
      exact memLp_finsetSum _ fun j _ ↦
        (memLp_kvCoboundaryTerm hT.measurable hfBar m).comp_measurePreserving (hT.iterate j)
    have hZ_mem : MemLp Z 2 μ := memLp_finsetSum _ fun k _ ↦ by
      simp only [birkhoffSum, Int.cast_sum]
      exact memLp_finsetSum _ fun j _ ↦
        (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate j)
    have hind := indepFun_birkhoffSum_kvCoboundaryTerm_past hfBar (ha.trans hm)
      (hnd m hm) (Finset.Ico a m) (fun _ hk ↦ (Finset.mem_Ico.mp hk).2)
    have hcross : ∫ x, Y x * Z x ∂μ = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral hY_mem.aestronglyMeasurable
        hZ_mem.aestronglyMeasurable,
        integral_birkhoffSum_kvCoboundaryTerm_eq_zero hT hfBar n m, zero_mul]
    have hEq : (fun x ↦ (∑ k ∈ Finset.Ico a (m + 1),
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) ^ 2) =
        fun x ↦ ((Z x) ^ 2 + (Y x) ^ 2) + 2 * (Y x * Z x) := by
      funext x; simp only [Z, Y, Finset.sum_Ico_succ_top hm]; ring
    have hsum_int : Integrable (fun x ↦ (Z x) ^ 2 + (Y x) ^ 2) μ :=
      hZ_mem.integrable_sq.add hY_mem.integrable_sq
    have hYZ_int : Integrable (fun x ↦ 2 * (Y x * Z x)) μ :=
      (hY_mem.integrable_mul hZ_mem).const_mul 2
    rw [hEq, integral_add hsum_int hYZ_int,
      integral_add hZ_mem.integrable_sq hY_mem.integrable_sq, integral_const_mul, hcross,
      mul_zero, add_zero, ih, Finset.sum_Ico_succ_top hm]

/-- Pointwise convergence of the characteristic functions of truncated Birkhoff sums
`∑ k ∈ Finset.range M, S_n(f_k)` to the characteristic function of `S_n(f)` as `M → ∞`. -/
theorem tendsto_charFun_birkhoffSum_partialSum [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) (n : ℕ) (u : ℝ) :
    Tendsto (fun M : ℕ ↦ charFun (μ.map (fun x ↦ ∑ k ∈ Finset.range M,
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u)
      atTop (𝓝 (charFun (μ.map (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ))) u)) := by
  have hm_lim : Measurable (fun x ↦
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)) := by
    simp only [birkhoffSum, Int.cast_sum]
    exact Finset.measurable_sum _ fun m _ ↦ Measurable.of_discrete.comp
      ((measurable_kvObservable hT.measurable hfBar.measurable_fBar).comp
        (hT.measurable.iterate m))
  have hm_M : ∀ M : ℕ, Measurable (fun x ↦ ∑ k ∈ Finset.range M,
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) := fun M ↦
    Finset.measurable_sum _ fun k _ ↦
      measurable_birkhoffSum_kvCoboundaryTerm hT.measurable hfBar n k
  have hchar_eq : ∀ g : X → ℝ, Measurable g →
      charFun (μ.map g) u = ∫ x, Complex.exp ((u : ℂ) * (g x : ℂ) * Complex.I) ∂μ := fun g hg ↦ by
    rw [charFun_apply_real, integral_map hg.aemeasurable (by fun_prop)]
  simp_rw [hchar_eq _ (hm_M _), hchar_eq _ hm_lim]
  have hae_iter : ∀ m : ℕ, ∀ᵐ x ∂μ,
      {k : ℕ | kvCoboundaryTerm T fBar k (T^[m] x) ≠ 0}.Finite := fun m ↦
    (hT.iterate m).quasiMeasurePreserving.ae (ae_finite_support_kvCoboundaryTerm hT hfBar)
  have hae_all : ∀ᵐ x ∂μ, ∀ m ∈ Finset.range n,
      {k : ℕ | kvCoboundaryTerm T fBar k (T^[m] x) ≠ 0}.Finite :=
    (eventually_all_finset (Finset.range n)).mpr fun m _ ↦ hae_iter m
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun M ↦ (by fun_prop : Measurable _).aestronglyMeasurable) (integrable_const 1)
    (fun M ↦ ae_of_all μ fun x ↦ by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    ?_
  filter_upwards [hae_all] with x hx
  have hfin : (⋃ m ∈ Finset.range n,
      {k : ℕ | kvCoboundaryTerm T fBar k (T^[m] x) ≠ 0}).Finite :=
    Finset.finite_toSet (Finset.range n) |>.biUnion fun m hm ↦ hx m hm
  rcases hfin.bddAbove with ⟨K, hK⟩
  refine tendsto_atTop_of_eventually_const (i₀ := K + 1) fun M hM ↦ ?_
  have hsum_eq : ∑ k ∈ Finset.range M,
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ) =
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) := by
    simp only [birkhoffSum, Int.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [kvObservable_def, tsum_eq_sum (s := Finset.range M) fun k hk ↦ by_contra fun hne ↦
      hk (Finset.mem_range.mpr (by
        have : k ≤ K := hK (Set.mem_biUnion hm hne); omega)), Int.cast_sum]
  rw [hsum_eq]

private lemma four_mul_kvScaleAlphaSq_mul_step_sq_le_inv {k : ℕ} (hk : 1 ≤ k) :
    4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
  have hEq : 4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 =
      Real.log 2 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) := by
    calc 4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2
        = 4 * (kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2) := by ring
      _ = 4 * (Real.log 2 / (4 * (k : ℝ) * Real.log ((k : ℝ) + 1))) := by
          rw [kvScaleAlphaSq_mul_step_sq hk]
      _ = Real.log 2 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) := by ring
  rw [hEq]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlogk : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 1))
  have hlogk_pos : 0 < Real.log ((k : ℝ) + 1) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogk
  rw [div_le_div_iff₀ (mul_pos hk0 hlogk_pos) hk0]
  nlinarith

/-- Rescaled `L²` negligibility of the low-scale Birkhoff sum
`∑ k ∈ Finset.range (kvWindowLow n), S_n(f_k) / √n → 0`. -/
theorem tendsto_lowWindow_birkhoffSum_eLpNorm_div_sqrt [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    Tendsto (fun n : ℕ ↦
      (eLpNorm (fun x ↦ ∑ k ∈ Finset.range (kvWindowLow n),
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
          Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  let kvFloor : ℕ → ℕ := fun n ↦ Nat.floor (Real.sqrt (kvLogBaseTwo n))
  have hfloor_atTop : Tendsto kvFloor atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_kvLogBaseTwo_atTop)
  have hdom : ∀ᶠ n : ℕ in atTop,
      (eLpNorm (fun x ↦ ∑ k ∈ Finset.range (kvWindowLow n),
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
          Real.sqrt (n : ℝ) ≤
        (kvFloor n : ℝ) * (1 / Real.sqrt 2) ^ (kvFloor n) +
          4 * Real.sqrt (1 / (kvFloor n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 4, hfloor_atTop.eventually (eventually_ge_atTop 4),
      tendsto_kvLogBaseTwo_atTop.eventually (eventually_ge_atTop (16 : ℝ))] with n hn4 hm4 hL16
    let m := kvFloor n
    let k0 := kvWindowLow n
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hm_le_k0 : m ≤ k0 := by
      have hfl : (m : ℝ) ≤ Real.sqrt (kvLogBaseTwo n) := Nat.floor_le (Real.sqrt_nonneg _)
      have hcl : Real.sqrt (kvLogBaseTwo n) ≤ (Nat.ceil (Real.sqrt (kvLogBaseTwo n)) : ℝ) :=
        Nat.le_ceil _
      have : m ≤ Nat.ceil (Real.sqrt (kvLogBaseTwo n)) := by exact_mod_cast hfl.trans hcl
      dsimp [k0]; rw [kvWindowLow_def]; omega
    have hk0_le_m4 : k0 ≤ m + 4 := by
      have hcl : (Nat.ceil (Real.sqrt (kvLogBaseTwo n)) : ℝ) < Real.sqrt (kvLogBaseTwo n) + 1 :=
        Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      have hfl : Real.sqrt (kvLogBaseTwo n) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt_real : (Nat.ceil (Real.sqrt (kvLogBaseTwo n)) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      have : Nat.ceil (Real.sqrt (kvLogBaseTwo n)) < m + 2 := Nat.cast_lt.mp hlt_real
      dsimp [k0]; rw [kvWindowLow_def]; omega
    let g : ℕ → X → ℝ := fun k x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
    have hg0 : g 0 = 0 := by funext x; simp [g, birkhoffSum]
    have hpart1 : eLpNorm (∑ k ∈ Finset.Ico 1 m, g k) 2 μ ≤
        ENNReal.ofReal (Real.sqrt (n : ℝ) * ((m : ℝ) * (1 / Real.sqrt 2) ^ m)) := by
      have hm_sq : ((m ^ 2 : ℕ) : ℝ) ≤ kvLogBaseTwo n := by
        calc ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; rfl
          _ ≤ Real.sqrt (kvLogBaseTwo n) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.sqrt_nonneg _)) 2
          _ = kvLogBaseTwo n := Real.sq_sqrt (by linarith)
      have hdm : kvScaleDelay (m - 1) * 2 ^ m ≤ n := by
        rw [kvScaleDelay_def, ← pow_add]
        have hexp : (m - 1) ^ 2 + m ≤ m ^ 2 := by
          have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
          nlinarith
        exact (Nat.pow_le_pow_right (by norm_num) hexp).trans
          (two_pow_le_of_le_kvLogBaseTwo (by omega) hm_sq)
      have hterm1 : ∀ k ∈ Finset.Ico 1 m, eLpNorm (g k) 2 μ ≤
          ENNReal.ofReal (Real.sqrt (n : ℝ) * (1 / Real.sqrt 2) ^ m) := fun k hk ↦ by
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩
        refine (eLpNorm_birkhoffSum_kvCoboundaryTerm_le hT hfBar n k).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hdk_le : kvScaleDelay k ≤ kvScaleDelay (m - 1) := by
          rw [kvScaleDelay_def, kvScaleDelay_def]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
        have hdk_real : (kvScaleDelay k : ℝ) ≤ (n : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast (Nat.mul_le_mul_right (2 ^ m) hdk_le).trans hdm
        have hmin : (min n (kvScaleDelay k) : ℝ) ≤ (n : ℝ) / ((2 ^ m : ℕ) : ℝ) :=
          (min_le_right (n : ℝ) (kvScaleDelay k : ℝ)).trans hdk_real
        have hinv_le : 4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 ≤ 1 :=
          (four_mul_kvScaleAlphaSq_mul_step_sq_le_inv hk1).trans
            ((div_le_one (Nat.cast_pos.mpr hk1)).mpr (by exact_mod_cast hk1))
        have hprod_le : 4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 *
            (min n (kvScaleDelay k) : ℝ) ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ m) := by
          calc 4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 * (min n (kvScaleDelay k) : ℝ)
              ≤ 1 * ((n : ℝ) / ((2 ^ m : ℕ) : ℝ)) :=
                mul_le_mul hinv_le hmin (by positivity) zero_le_one
            _ = (n : ℝ) * ((1 / 2 : ℝ) ^ m) := by push_cast; rw [one_div_pow]; ring
        refine (Real.sqrt_le_sqrt hprod_le).trans_eq ?_
        have hsq_pow : Real.sqrt ((1 / 2 : ℝ) ^ m) = (1 / Real.sqrt 2) ^ m := by
          have hhalf : (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          rw [hhalf, ← pow_mul, mul_comm 2 m, pow_mul, Real.sqrt_sq (by positivity)]
        rw [Real.sqrt_mul hn_pos.le, hsq_pow]
      refine ((eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum hterm1)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast (Finset.Ico 1 m).card,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : ((Finset.Ico 1 m).card : ℝ) ≤ (m : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le m 1
      calc ((Finset.Ico 1 m).card : ℝ) * (Real.sqrt (n : ℝ) * (1 / Real.sqrt 2) ^ m)
          ≤ (m : ℝ) * (Real.sqrt (n : ℝ) * (1 / Real.sqrt 2) ^ m) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = Real.sqrt (n : ℝ) * ((m : ℝ) * (1 / Real.sqrt 2) ^ m) := by ring
    have hpart2 : eLpNorm (∑ k ∈ Finset.Ico m k0, g k) 2 μ ≤
        ENNReal.ofReal (Real.sqrt (n : ℝ) * (4 * Real.sqrt (1 / (m : ℝ)))) := by
      have hterm2 : ∀ k ∈ Finset.Ico m k0, eLpNorm (g k) 2 μ ≤
          ENNReal.ofReal (Real.sqrt (n : ℝ) * Real.sqrt (1 / (m : ℝ))) := fun k hk ↦ by
        rcases Finset.mem_Ico.mp hk with ⟨hkm, _⟩
        have hk1 : 1 ≤ k := by omega
        refine (eLpNorm_birkhoffSum_kvCoboundaryTerm_le hT hfBar n k).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hinv : 4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 ≤ 1 / (m : ℝ) :=
          (four_mul_kvScaleAlphaSq_mul_step_sq_le_inv hk1).trans
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hkm))
        have hmin : (min n (kvScaleDelay k) : ℝ) ≤ (n : ℝ) := min_le_left _ _
        have hprod_le : 4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 *
            (min n (kvScaleDelay k) : ℝ) ≤ (n : ℝ) * (1 / (m : ℝ)) :=
          (mul_le_mul hinv hmin (by positivity) (by positivity)).trans_eq (mul_comm _ _)
        exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_mul hn_pos.le _)
      refine ((eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum hterm2)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast (Finset.Ico m k0).card,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : ((Finset.Ico m k0).card : ℝ) ≤ 4 := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : k0 - m ≤ 4)
      calc ((Finset.Ico m k0).card : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (1 / (m : ℝ)))
          ≤ 4 * (Real.sqrt (n : ℝ) * Real.sqrt (1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = Real.sqrt (n : ℝ) * (4 * Real.sqrt (1 / (m : ℝ))) := by ring
    have hsplit_fn : (fun x ↦ ∑ k ∈ Finset.range k0, g k x) =
        (∑ k ∈ Finset.Ico 1 m, g k) + (∑ k ∈ Finset.Ico m k0, g k) := by
      funext x
      simp only [Pi.add_apply, Finset.sum_apply]
      rw [← Finset.sum_range_add_sum_Ico _ hm_le_k0,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ m),
        Finset.range_one, Finset.sum_singleton, hg0, Pi.zero_apply, zero_add]
    have htot_eLp : eLpNorm (fun x ↦ ∑ k ∈ Finset.range k0, g k x) 2 μ ≤
        ENNReal.ofReal (Real.sqrt (n : ℝ) * ((m : ℝ) * (1 / Real.sqrt 2) ^ m) +
          Real.sqrt (n : ℝ) * (4 * Real.sqrt (1 / (m : ℝ)))) := by
      rw [hsplit_fn]
      exact ((eLpNorm_add_le one_le_two).trans (add_le_add hpart1 hpart2)).trans_eq
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    have htoReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_eLp).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    calc (eLpNorm (fun x ↦ ∑ k ∈ Finset.range k0, g k x) 2 μ).toReal / Real.sqrt (n : ℝ)
        ≤ (Real.sqrt (n : ℝ) * ((m : ℝ) * (1 / Real.sqrt 2) ^ m) +
            Real.sqrt (n : ℝ) * (4 * Real.sqrt (1 / (m : ℝ)))) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right htoReal hsqn_pos.le
      _ = (m : ℝ) * (1 / Real.sqrt 2) ^ m + 4 * Real.sqrt (1 / (m : ℝ)) := by
          field_simp [hsqn_pos.ne']
  have ht1 : Tendsto (fun n : ℕ ↦ (kvFloor n : ℝ) * (1 / Real.sqrt 2) ^ (kvFloor n))
      atTop (𝓝 0) := by
    have hlt1 : 1 / Real.sqrt 2 < 1 :=
      (div_lt_one (by positivity)).mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
    exact (tendsto_self_mul_const_pow_of_lt_one (by positivity) hlt1).comp hfloor_atTop
  have ht2 : Tendsto (fun n : ℕ ↦ 4 * Real.sqrt (1 / (kvFloor n : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / (kvFloor n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hfloor_atTop)
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hdiv).const_mul 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ht1.add ht2)
    (Eventually.of_forall fun _ ↦ div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hdom

/-- Rescaled `L²` negligibility of the upper intermediate window
`∑ k ∈ Finset.Ico (kvWindowHigh n + 1) (kvWindowTop n), S_n(f_k) / √n → 0`. -/
theorem tendsto_highWindow_birkhoffSum_eLpNorm_div_sqrt [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    Tendsto (fun n : ℕ ↦
      (eLpNorm (fun x ↦ ∑ k ∈ Finset.Ico (kvWindowHigh n + 1) (kvWindowTop n),
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
          Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hdom : ∀ᶠ n : ℕ in atTop,
      (eLpNorm (fun x ↦ ∑ k ∈ Finset.Ico (kvWindowHigh n + 1) (kvWindowTop n),
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
          Real.sqrt (n : ℝ) ≤
        Real.sqrt ((Real.log 2 / 2) *
          ∑ k ∈ Finset.Icc (kvWindowHigh n + 1) (kvWindowTop n),
            1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by
    have hsq_log : Tendsto (fun L : ℝ ↦ Real.sqrt (Real.log L)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop 4,
      tendsto_kvLogBaseTwo_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
      (hsq_log.comp tendsto_kvLogBaseTwo_atTop).eventually (eventually_ge_atTop (4 : ℝ)),
      (tendsto_sqrt_div_self_atTop.comp tendsto_kvLogBaseTwo_atTop).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))] with n hn4 hL100 hsq4 hdiv
    have hsq4' : 4 ≤ Real.sqrt (Real.log (kvLogBaseTwo n)) := hsq4
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlo_hi : kvWindowLow n ≤ kvWindowHigh n := by
      have hdiv' := (div_lt_div_iff₀ (by linarith : 0 < kvLogBaseTwo n)
        (by norm_num : (0 : ℝ) < 12)).mp hdiv
      have hceil : (kvWindowLow n : ℝ) ≤ Real.sqrt (kvLogBaseTwo n) + 3 := by
        rw [kvWindowLow_def]; push_cast
        linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (kvLogBaseTwo n))]
      rw [kvWindowHigh_def]
      exact Nat.le_floor (by linarith : (kvWindowLow n : ℝ) ≤ kvLogBaseTwo n / 3)
    have hhi_top : kvWindowHigh n + 1 ≤ kvWindowTop n := by
      have h1 : (kvWindowHigh n : ℝ) + 1 ≤ kvLogBaseTwo n / 3 + 1 := by
        rw [kvWindowHigh_def]
        linarith [Nat.floor_le (by linarith : 0 ≤ kvLogBaseTwo n / 3)]
      have : ((kvWindowHigh n + 1 : ℕ) : ℝ) ≤
          kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)) := by
        push_cast; nlinarith
      rw [kvWindowTop_def]
      exact Nat.le_floor this
    let a := kvWindowHigh n + 1
    let b := kvWindowTop n
    have ha2 : 2 ≤ a := by have := two_le_kvWindowLow n; omega
    have hnd_a : ∀ k, a ≤ k → n ≤ kvScaleDelay k := fun k hk ↦ by
      have := four_mul_le_kvScaleDelay_of_kvWindowLow hn1 (by omega : kvWindowLow n ≤ k)
      omega
    let S : X → ℝ := fun x ↦ ∑ k ∈ Finset.Ico a b,
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
    have hS_mem : MemLp S 2 μ := memLp_finsetSum _ fun k _ ↦ by
      simp only [birkhoffSum, Int.cast_sum]
      exact memLp_finsetSum _ fun m _ ↦
        (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m)
    have hsq_le : ∫ x, (S x) ^ 2 ∂μ ≤ (n : ℝ) * ((Real.log 2 / 2) *
        ∑ k ∈ Finset.Icc a b, 1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by
      rw [integral_sq_sum_Ico_birkhoffSum hT hfBar ha2 hnd_a hhi_top]
      have hterm : ∀ k ∈ Finset.Ico a b,
          ∫ x, (((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) ^ 2 ∂μ ≤
            (n : ℝ) * ((Real.log 2 / 2) * (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))) :=
        fun k hk ↦ by
        rcases Finset.mem_Ico.mp hk with ⟨hka, _⟩
        have hk2 : 2 ≤ k := ha2.trans hka
        have hk1 : 1 ≤ k := by omega
        have hnd_k : n + kvScaleStep k - 1 ≤ kvScaleDelay k := by
          have h4 := four_mul_le_kvScaleDelay_of_kvWindowLow hn1 (by omega : kvWindowLow n ≤ k)
          have hp_le : kvScaleStep k ≤ 2 ^ k := kvScaleStep_le_two_pow hk1
          have hd_eq : kvScaleDelay k = 2 ^ (k ^ 2) := kvScaleDelay_def k
          have h2pow : 2 * 2 ^ k ≤ 2 ^ (k ^ 2) :=
            (pow_succ' 2 k).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
          omega
        rw [integral_birkhoffSum_kvCoboundaryTerm_sq hT hfBar hn1 hk1 hnd_k]
        have hsum_w : ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
            (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 ≤
            (n : ℝ) * (kvScaleStep k : ℝ) ^ 2 := by
          have hnat := (sum_kvConvWeight_sq_le hn1 (kvScaleStep_pos k)).trans
            (Nat.mul_le_mul_right _ (min_le_right n (kvScaleStep k)))
          have hcast : ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
              (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 ≤
              (kvScaleStep k : ℝ) * ((n : ℝ) * (kvScaleStep k : ℝ)) := by exact_mod_cast hnat
          linarith
        calc 2 * kvScaleAlphaSq k * ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
                (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2
            ≤ 2 * kvScaleAlphaSq k * ((n : ℝ) * (kvScaleStep k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_w (by have := kvScaleAlphaSq_nonneg k; positivity)
          _ = (n : ℝ) * (2 * (kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2)) := by ring
          _ = (n : ℝ) * ((Real.log 2 / 2) * (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))) := by
              rw [kvScaleAlphaSq_mul_step_sq hk1]; ring
      have hsub_sum : ∑ k ∈ Finset.Ico a b,
          (n : ℝ) * ((Real.log 2 / 2) * (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))) ≤
          ∑ k ∈ Finset.Icc a b,
            (n : ℝ) * ((Real.log 2 / 2) * (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun k hk _ ↦ by
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          have hlog : 0 ≤ Real.log ((k : ℝ) + 1) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))
          positivity
      exact ((Finset.sum_le_sum hterm).trans hsub_sum).trans_eq
        (by rw [← Finset.mul_sum, ← Finset.mul_sum])
    have heLp : (eLpNorm S 2 μ).toReal = Real.sqrt (∫ x, (S x) ^ 2 ∂μ) := by
      rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq' hS_mem,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [heLp]
    calc Real.sqrt (∫ x, (S x) ^ 2 ∂μ) / Real.sqrt (n : ℝ)
        ≤ Real.sqrt ((n : ℝ) * ((Real.log 2 / 2) *
            ∑ k ∈ Finset.Icc a b, 1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsq_le) hsqn_pos.le
      _ = Real.sqrt ((Real.log 2 / 2) *
            ∑ k ∈ Finset.Icc a b, 1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by
          rw [Real.sqrt_mul hn_pos.le, mul_div_cancel_left₀ _ hsqn_pos.ne']
  have hrhs : Tendsto (fun n : ℕ ↦ Real.sqrt ((Real.log 2 / 2) *
      ∑ k ∈ Finset.Icc (kvWindowHigh n + 1) (kvWindowTop n),
        1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    have hmul0 := tendsto_sum_kvWindowUpper_inv_mul_log.const_mul (Real.log 2 / 2)
    rw [mul_zero] at hmul0
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hdom

/-- Rescaled `L²` negligibility of the ultra-high tail
`(S_n(f) - ∑ k ∈ Finset.range (kvWindowTop n), S_n(f_k)) / √n → 0`. -/
theorem tendsto_topTail_birkhoffSum_eLpNorm_div_sqrt [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    Tendsto (fun n : ℕ ↦
      (eLpNorm (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
          ∑ k ∈ Finset.range (kvWindowTop n),
            ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
          Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have htop_lt_n : ∀ᶠ n : ℕ in atTop,
      kvWindowLow n ≤ kvWindowTop n ∧ kvWindowTop n ≤ n ∧
        kvLogBaseTwo n + 2 ≤ (kvWindowTop n : ℝ) := by
    have h1 : Tendsto (fun n : ℕ ↦ (kvWindowTop n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hdom1 : ∀ᶠ n : ℕ in atTop,
          (kvWindowTop n : ℝ) / (n : ℝ) ≤ (kvLogBaseTwo n) ^ 2 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1,
          tendsto_kvLogBaseTwo_atTop.eventually (eventually_ge_atTop (4 : ℝ))] with n hn1 hL
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have htop_le : (kvWindowTop n : ℝ) ≤ (kvLogBaseTwo n) ^ 2 := by
          rw [kvWindowTop_def]
          refine (Nat.floor_le (by positivity)).trans ?_
          have hlogL : Real.log (kvLogBaseTwo n) ≤ kvLogBaseTwo n :=
            (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          have hsqL : Real.sqrt (Real.log (kvLogBaseTwo n)) ≤ kvLogBaseTwo n :=
            (Real.sqrt_le_sqrt hlogL).trans
              (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
          nlinarith
        exact div_le_div_of_nonneg_right htop_le hn_pos.le
      have hlim1 : Tendsto (fun n : ℕ ↦ (kvLogBaseTwo n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
        have hEq : (fun n : ℕ ↦ (kvLogBaseTwo n) ^ 2 / (n : ℝ)) =
            fun n : ℕ ↦ (1 / (Real.log 2) ^ 2) * (Real.log (n : ℝ) ^ 2 / (1 * (n : ℝ) + 0)) := by
          funext n; rw [kvLogBaseTwo_def]; ring
        rw [hEq]
        have hpow := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
          tendsto_natCast_atTop_atTop).const_mul (1 / (Real.log 2) ^ 2)
        simpa only [Function.comp_def, one_mul, add_zero, mul_zero] using hpow
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
        (Eventually.of_forall fun _ ↦ by positivity) hdom1
    have hsq_log : Tendsto (fun L : ℝ ↦ Real.sqrt (Real.log L)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop 10,
      tendsto_kvLogBaseTwo_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
      (hsq_log.comp tendsto_kvLogBaseTwo_atTop).eventually (eventually_ge_atTop (4 : ℝ)),
      h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn10 hL100 hsq4 hdiv
    have hsq4' : 4 ≤ Real.sqrt (Real.log (kvLogBaseTwo n)) := hsq4
    have hlo_le : kvWindowLow n ≤ kvWindowTop n := by
      have hceil : (kvWindowLow n : ℝ) ≤ Real.sqrt (kvLogBaseTwo n) + 3 := by
        rw [kvWindowLow_def]; push_cast
        linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (kvLogBaseTwo n))]
      have hsq : Real.sqrt (kvLogBaseTwo n) ≤ kvLogBaseTwo n / 2 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      rw [kvWindowTop_def]
      exact Nat.le_floor (by nlinarith : (kvWindowLow n : ℝ) ≤
        kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)))
    have htop_le : kvWindowTop n ≤ n := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have := (div_lt_iff₀ hn_pos).mp hdiv
      exact_mod_cast (by linarith : (kvWindowTop n : ℝ) ≤ (n : ℝ))
    have h2L : kvLogBaseTwo n + 2 ≤ (kvWindowTop n : ℝ) := by
      have hb_ge : kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)) - 1 <
          (kvWindowTop n : ℝ) := by
        rw [kvWindowTop_def]
        exact Nat.sub_one_lt_floor _
      nlinarith
    exact ⟨hlo_le, htop_le, h2L⟩
  have hdom : ∀ᶠ n : ℕ in atTop,
      (eLpNorm (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
          ∑ k ∈ Finset.range (kvWindowTop n),
            ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
          Real.sqrt (n : ℝ) ≤
        Real.sqrt (1 / (kvWindowTop n : ℝ)) +
          Real.sqrt (n : ℝ) / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n := by
    filter_upwards [eventually_ge_atTop 4, htop_lt_n] with n hn4 ⟨hlo_top, htop_n, h2L⟩
    let a := kvWindowTop n
    let midTail : X → ℝ := fun x ↦ ∑ k ∈ Finset.Ico a n,
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
    let farTail : X → ℝ := fun x ↦
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
        ∑ k ∈ Finset.range n, ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
    have hdecomp : (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
          ∑ k ∈ Finset.range a, ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) =
        midTail + farTail := by
      funext x; simp only [Pi.add_apply, midTail, farTail]
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun k ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) htop_n
      linarith
    have ha2 : 2 ≤ a := (two_le_kvWindowLow n).trans hlo_top
    have hnd_a : ∀ k, a ≤ k → n ≤ kvScaleDelay k := fun k hk ↦ by
      have := four_mul_le_kvScaleDelay_of_kvWindowLow (by omega : 1 ≤ n) (hlo_top.trans hk)
      omega
    have hmid_bound : eLpNorm midTail 2 μ ≤
        ENNReal.ofReal (Real.sqrt ((n : ℝ) / (a : ℝ))) := by
      have hmem_mid : MemLp midTail 2 μ := memLp_finsetSum _ fun k _ ↦ by
        simp only [birkhoffSum, Int.cast_sum]
        exact memLp_finsetSum _ fun m _ ↦
          (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m)
      rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq' hmem_mid,
        integral_sq_sum_Ico_birkhoffSum hT hfBar ha2 hnd_a htop_n]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      have hterm_sq : ∀ k ∈ Finset.Ico a n,
          ∫ x, (((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) ^ 2 ∂μ ≤
            ((n : ℝ) / (2 * (a : ℝ))) * (1 / 2 : ℝ) ^ (k - a) := by
        intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk_a, _⟩
        have hk1 : 1 ≤ k := by omega
        have hnd_k : n + kvScaleStep k - 1 ≤ kvScaleDelay k := by
          have h4 := four_mul_le_kvScaleDelay_of_kvWindowLow (by omega : 1 ≤ n)
            (hlo_top.trans hk_a)
          have hp_le : kvScaleStep k ≤ 2 ^ k := kvScaleStep_le_two_pow hk1
          have hd_eq : kvScaleDelay k = 2 ^ (k ^ 2) := kvScaleDelay_def k
          have h2pow : 2 * 2 ^ k ≤ 2 ^ (k ^ 2) :=
            (pow_succ' 2 k).symm.trans_le
              (Nat.pow_le_pow_right (by norm_num) (by have : 2 ≤ k := ha2.trans hk_a; nlinarith))
          omega
        rw [integral_birkhoffSum_kvCoboundaryTerm_sq hT hfBar (by omega) hk1 hnd_k,
          kvScaleAlphaSq_of_one_le hk1]
        have hsum_w : ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
            (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 ≤
            (n : ℝ) ^ 2 * (kvScaleStep k : ℝ) := by
          have hnat := (sum_kvConvWeight_sq_le (by omega : 1 ≤ n) (kvScaleStep_pos k)).trans
            (Nat.mul_le_mul_right _ (min_le_left n (kvScaleStep k)))
          have hcast : ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
              (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 ≤
              (n : ℝ) * ((n : ℝ) * (kvScaleStep k : ℝ)) := by exact_mod_cast hnat
          linarith
        have hp_pos : (0 : ℝ) < kvScaleStep k := Nat.cast_pos.mpr (kvScaleStep_pos k)
        have hL1 : 1 ≤ Real.log ((k : ℝ) + 1) / Real.log 2 := by
          rw [one_le_div (Real.log_pos (by norm_num))]
          exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 1))
        have hk_ge_a : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_a
        have hp_ge : (n : ℝ) * (2 : ℝ) ^ (k - a) ≤ (kvScaleStep k : ℝ) := by
          have hn_le_2a : n ≤ 2 ^ (a - 1) := by
            refine le_two_pow_of_kvLogBaseTwo_le (by omega) ?_
            have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
              exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
            linarith [h2L]
          have hpow_eq : 2 ^ (a - 1) * 2 ^ (k - a) = 2 ^ (k - 1) := by
            rw [← pow_add, show a - 1 + (k - a) = k - 1 by omega]
          exact_mod_cast (Nat.mul_le_mul_right _ hn_le_2a).trans
            (hpow_eq.trans_le (two_pow_pred_le_kvScaleStep k))
        have hstep1 : 2 * ((4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
            (kvScaleStep k : ℝ) ^ 2)⁻¹ *
            ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
              (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 ≤
            (n : ℝ) ^ 2 / (2 * (kvScaleStep k : ℝ) * (k : ℝ)) := by
          have hden1 : (4 : ℝ) * (k : ℝ) * (kvScaleStep k : ℝ) ^ 2 ≤
              (4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
                (kvScaleStep k : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL1) (sq_nonneg _)
          calc 2 * ((4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
                  (kvScaleStep k : ℝ) ^ 2)⁻¹ *
                  ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
                    (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2
              ≤ 2 * ((4 : ℝ) * (k : ℝ) * (kvScaleStep k : ℝ) ^ 2)⁻¹ *
                  ((n : ℝ) ^ 2 * (kvScaleStep k : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (inv_anti₀ (by positivity) hden1) (by norm_num))
                  hsum_w (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            _ = (n : ℝ) ^ 2 / (2 * (kvScaleStep k : ℝ) * (k : ℝ)) := by
                field_simp [hp_pos.ne']; ring
        have hden2 : 2 * ((n : ℝ) * (2 : ℝ) ^ (k - a)) * (a : ℝ) ≤
            2 * (kvScaleStep k : ℝ) * (k : ℝ) := by
          have := mul_le_mul hp_ge hk_ge_a (by positivity) hp_pos.le
          linarith
        have hn_pos : (0 : ℝ) < n := by positivity
        have ha_pos : (0 : ℝ) < a := by positivity
        refine hstep1.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
          hden2).trans_eq ?_)
        rw [one_div_pow]; field_simp [hn_pos.ne', ha_pos.ne']
      have hgeom_sum : ∑ k ∈ Finset.Ico a n, (1 / 2 : ℝ) ^ (k - a) ≤ 2 := by
        have hbij : ∑ k ∈ Finset.Ico a n, (1 / 2 : ℝ) ^ (k - a) =
            ∑ j ∈ Finset.range (n - a), (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_bij (fun k _ ↦ k - a)
            (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
            (fun k1 hk1 k2 hk2 hEq ↦ by
              have := Finset.mem_Ico.mp hk1; have := Finset.mem_Ico.mp hk2; omega)
            (fun j hj ↦ ⟨j + a, Finset.mem_Ico.mpr
              ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            fun _ _ ↦ rfl
        rw [hbij]
        exact (Summable.sum_le_tsum (Finset.range (n - a)) (fun _ _ ↦ by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq tsum_geometric_two
      calc ∑ k ∈ Finset.Ico a n,
              ∫ x, (((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) ^ 2 ∂μ
          ≤ ∑ k ∈ Finset.Ico a n, ((n : ℝ) / (2 * (a : ℝ))) * (1 / 2 : ℝ) ^ (k - a) :=
            Finset.sum_le_sum hterm_sq
        _ = ((n : ℝ) / (2 * (a : ℝ))) * ∑ k ∈ Finset.Ico a n, (1 / 2 : ℝ) ^ (k - a) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((n : ℝ) / (2 * (a : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
        _ = (n : ℝ) / (a : ℝ) := by ring
    have hfar_bound : eLpNorm farTail 2 μ ≤
        ENNReal.ofReal ((n : ℝ) * (1 / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n)) := by
      let delta : X → ℝ := fun x ↦ (kvObservable T fBar x : ℝ) -
        ∑ k ∈ Finset.range n, (kvCoboundaryTerm T fBar k x : ℝ)
      have hdelta_meas : Measurable delta :=
        (Measurable.of_discrete.comp
          (measurable_kvObservable hT.measurable hfBar.measurable_fBar)).sub
          (Finset.measurable_sum _ fun k _ ↦ Measurable.of_discrete.comp
            (measurable_kvCoboundaryTerm hT.measurable hfBar.measurable_fBar k))
      have hfar_eq : farTail = ∑ m ∈ Finset.range n, (fun x ↦ delta (T^[m] x)) := by
        funext x; simp only [farTail, delta, birkhoffSum, Int.cast_sum, Finset.sum_apply]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      have hdelta_le : eLpNorm delta 2 μ ≤
          ENNReal.ofReal (1 / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n) := by
        have hlt : 1 / Real.sqrt 2 < 1 :=
          (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
        have hgeom : Summable (fun j : ℕ ↦ (1 / Real.sqrt 2) ^ (j + n)) := by
          have hEq : (fun j : ℕ ↦ (1 / Real.sqrt 2) ^ (j + n)) =
              fun j : ℕ ↦ (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) ^ j := by
            funext j; rw [pow_add]; ring
          rw [hEq]
          exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left _
        have htsum_val : (∑' j : ℕ, (1 / Real.sqrt 2) ^ (j + n)) =
            1 / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n := by
          have hEq : (fun j : ℕ ↦ (1 / Real.sqrt 2) ^ (j + n)) =
              fun j : ℕ ↦ (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) ^ j := by
            funext j; rw [pow_add]; ring
          rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]; ring
        refine (eLpNorm_kvObservable_sub_partialSum_le hT hfBar n).trans ?_
        refine (tsum_le_tsum fun j ↦ eLpNorm_kvCoboundaryTerm_le hT hfBar (j + n)).trans_eq ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom, htsum_val]
      rw [hfar_eq]
      refine (eLpNorm_sum_le one_le_two).trans ?_
      have hshift_eq : ∀ m ∈ Finset.range n,
          eLpNorm (fun x ↦ delta (T^[m] x)) 2 μ = eLpNorm delta 2 μ := fun m _ ↦
        eLpNorm_comp_measurePreserving hdelta_meas.aestronglyMeasurable (hT.iterate m)
      rw [Finset.sum_congr rfl hshift_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left hdelta_le (zero_le (a := (n : ℝ≥0∞)))).trans_eq ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    have hlt : 0 < 1 - 1 / Real.sqrt 2 :=
      sub_pos.mpr ((div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
        (Real.lt_sqrt_of_sq_lt (by norm_num)))
    have htot : eLpNorm (midTail + farTail) 2 μ ≤
        ENNReal.ofReal (Real.sqrt ((n : ℝ) / (a : ℝ)) +
          (n : ℝ) * (1 / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n)) := by
      refine (eLpNorm_add_le one_le_two).trans ((add_le_add hmid_bound hfar_bound).trans_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [hdecomp]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have ha_pos : (0 : ℝ) < a := by positivity
    have htoReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    refine (div_le_div_of_nonneg_right htoReal hsqn_pos.le).trans ?_
    rw [add_div]
    refine add_le_add ?_ ?_
    · rw [← Real.sqrt_sq hsqn_pos.le, ← Real.sqrt_div (by positivity), Real.sq_sqrt hn_pos.le]
      exact Real.sqrt_le_sqrt (le_of_eq (by dsimp [a]; field_simp [hn_pos.ne', ha_pos.ne']))
    · have hsq_eq : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
        rw [div_eq_iff hsqn_pos.ne', Real.mul_self_sqrt hn_pos.le]
      exact le_of_eq (by
        calc ((n : ℝ) * (1 / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n)) / Real.sqrt (n : ℝ)
            = ((n : ℝ) / Real.sqrt (n : ℝ)) *
                (1 / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n) := by ring
          _ = Real.sqrt (n : ℝ) / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n := by
              rw [hsq_eq]; ring)
  have ht_top : Tendsto (fun n : ℕ ↦ (kvWindowTop n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (htop_lt_n.mono fun _ h ↦ by linarith [h.2.2])
      tendsto_kvLogBaseTwo_atTop
  have ht1 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / (kvWindowTop n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht_top)
  have ht2 : Tendsto
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n)
      atTop (𝓝 0) := by
    have hlt1 : 1 / Real.sqrt 2 < 1 :=
      (div_lt_one (by positivity)).mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
    have hlt_sub : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr hlt1
    have hlin : Tendsto (fun n : ℕ ↦
        (1 / (1 - 1 / Real.sqrt 2)) * ((n : ℝ) * (1 / Real.sqrt 2) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one (by positivity) hlt1).const_mul
        (1 / (1 - 1 / Real.sqrt 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith⟩
    calc Real.sqrt (n : ℝ) / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n
        ≤ (n : ℝ) / (1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq_le hlt_sub.le) (by positivity)
      _ = (1 / (1 - 1 / Real.sqrt 2)) * ((n : ℝ) * (1 / Real.sqrt 2) ^ n) := by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ht1.add ht2)
    (Eventually.of_forall fun _ ↦ div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hdom

/-- Rescaled `L²` negligibility of the combined upper tail above `kvWindowHigh n`:
`(S_n(f) - ∑ k ∈ Finset.range (kvWindowHigh n + 1), S_n(f_k)) / √n → 0`. -/
theorem tendsto_aboveHighWindow_birkhoffSum_eLpNorm_div_sqrt [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    Tendsto (fun n : ℕ ↦
      (eLpNorm (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
          ∑ k ∈ Finset.range (kvWindowHigh n + 1),
            ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
          Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hhi_top : ∀ᶠ n : ℕ in atTop, kvWindowHigh n + 1 ≤ kvWindowTop n := by
    have hsq_log : Tendsto (fun L : ℝ ↦ Real.sqrt (Real.log L)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    filter_upwards [
      tendsto_kvLogBaseTwo_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
      (hsq_log.comp tendsto_kvLogBaseTwo_atTop).eventually (eventually_ge_atTop (4 : ℝ))] with
      n hL100 hsq4
    have hsq4' : 4 ≤ Real.sqrt (Real.log (kvLogBaseTwo n)) := hsq4
    have h1 : (kvWindowHigh n : ℝ) + 1 ≤ kvLogBaseTwo n / 3 + 1 := by
      rw [kvWindowHigh_def]
      linarith [Nat.floor_le (by linarith : 0 ≤ kvLogBaseTwo n / 3)]
    have : ((kvWindowHigh n + 1 : ℕ) : ℝ) ≤
        kvLogBaseTwo n * Real.sqrt (Real.log (kvLogBaseTwo n)) := by
      push_cast; nlinarith
    rw [kvWindowTop_def]
    exact Nat.le_floor this
  have hdom : ∀ᶠ n : ℕ in atTop,
      (eLpNorm (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
          ∑ k ∈ Finset.range (kvWindowHigh n + 1),
            ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
          Real.sqrt (n : ℝ) ≤
        (eLpNorm (fun x ↦ ∑ k ∈ Finset.Ico (kvWindowHigh n + 1) (kvWindowTop n),
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
            Real.sqrt (n : ℝ) +
        (eLpNorm (fun x ↦
          ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
            ∑ k ∈ Finset.range (kvWindowTop n),
              ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
            Real.sqrt (n : ℝ) := by
    filter_upwards [hhi_top] with n hle
    let W : X → ℝ := fun x ↦ ∑ k ∈ Finset.Ico (kvWindowHigh n + 1) (kvWindowTop n),
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
    let U : X → ℝ := fun x ↦
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
        ∑ k ∈ Finset.range (kvWindowTop n),
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
    have hsplit : (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
          ∑ k ∈ Finset.range (kvWindowHigh n + 1),
            ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) = W + U := by
      funext x; simp only [Pi.add_apply, W, U]
      have hsum := Finset.sum_range_add_sum_Ico
        (fun k ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) hle
      linarith
    have hW_mem : MemLp W 2 μ := memLp_finsetSum _ fun k _ ↦ by
      simp only [birkhoffSum, Int.cast_sum]
      exact memLp_finsetSum _ fun m _ ↦
        (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m)
    have hU_mem : MemLp U 2 μ := by
      have hobs_mem : MemLp (fun x ↦
          ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)) 2 μ := by
        simp only [birkhoffSum, Int.cast_sum]
        exact memLp_finsetSum _ fun m _ ↦
          (memLp_kvObservable hT hfBar).comp_measurePreserving (hT.iterate m)
      have htop_mem : MemLp (fun x ↦ ∑ k ∈ Finset.range (kvWindowTop n),
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ :=
        memLp_finsetSum _ fun k _ ↦ by
          simp only [birkhoffSum, Int.cast_sum]
          exact memLp_finsetSum _ fun m _ ↦
            (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m)
      exact hobs_mem.sub htop_mem
    have htri : (eLpNorm (W + U) 2 μ).toReal ≤ (eLpNorm W 2 μ).toReal + (eLpNorm U 2 μ).toReal :=
      (ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hW_mem.eLpNorm_lt_top.ne, hU_mem.eLpNorm_lt_top.ne⟩)
          (eLpNorm_add_le one_le_two)).trans_eq
        (ENNReal.toReal_add hW_mem.eLpNorm_lt_top.ne hU_mem.eLpNorm_lt_top.ne)
    rw [hsplit, ← add_div]
    exact div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using
      ((tendsto_highWindow_birkhoffSum_eLpNorm_div_sqrt hT hfBar).add
        (tendsto_topTail_birkhoffSum_eLpNorm_div_sqrt hT hfBar)))
    (Eventually.of_forall fun _ ↦ div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hdom

end MultiScale

end PaperLib.Dynamics
