module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Discrete Grid and Wick Moment Helpers for Trotter Splitting

This module provides the discrete space-time grid, elementary Volterra sum bounds, Gaussian
Wick moment identities, unbounded $L^2$ Walsh multiplication, and jointly measurable
nonnegative initial-data construction used by the exponential Trotter splitting scheme.

## Main declarations

* `trotterDt`, `trotterH`, `trotterTime`, `trotterCellLeft`, `trotterCell`, `trotterKernel`,
  `trotterSigmaSq`: discrete space-time grid parameters and indicator kernels.
* `trotter_riemann_sum_inv_sqrt_le`, `trotter_riemann_sum_exp_inv_sqrt_le`: elementary telescoping
  bounds for weighted discrete Volterra sums.
* `isLinePredictableWalshIntegrand_of_L2_mul_L2`, `IsLineWalshIntegralFor.mul_L2_ae_eq`:
  unbounded $L^2(\mu)$ predictable multiplication formula $J(\psi \cdot Y) =^{\mathrm{a.e.}}
  Y \cdot W(\psi)$.
* `exists_jointlyMeasurable_nonneg_init`: strictly jointly measurable nonnegative modification
  of any continuous adapted nonnegative initial profile.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Elementary Bounds, Discrete Volterra Sums, and Cauchy–Schwarz Helpers -/

section ElementaryHelpers

public lemma exp_sub_one_le_two_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp v - 1 ≤ 2 * v := by
  have h := Real.abs_exp_sub_one_le (x := v) (by rwa [abs_of_nonneg hv0])
  rw [abs_of_nonneg hv0] at h
  exact (le_abs_self _).trans h

public lemma exp_sub_one_sub_le_sq {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp v - 1 - v ≤ v ^ 2 := by
  have h := Real.exp_bound' hv0 hv1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  nlinarith [sq_nonneg v]

private lemma riemann_step_sqrt_le {Δt : ℝ} (hΔ : 0 < Δt) {r : ℕ} (hr : 1 ≤ r) :
    Δt / √((r : ℝ) * Δt) ≤ 2 * (√((r : ℝ) * Δt) - √(((r - 1 : ℕ) : ℝ) * Δt)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hr1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub hr
  have hsq1 : √((r : ℝ) * Δt) ^ 2 = (r : ℝ) * Δt := Real.sq_sqrt (by positivity)
  have hsq2 : √(((r - 1 : ℕ) : ℝ) * Δt) ^ 2 = ((r - 1 : ℕ) : ℝ) * Δt :=
    Real.sq_sqrt (by positivity)
  have hdiff_sq : (√((r : ℝ) * Δt) - √(((r - 1 : ℕ) : ℝ) * Δt)) *
      (√((r : ℝ) * Δt) + √(((r - 1 : ℕ) : ℝ) * Δt)) = Δt := by
    nlinarith [hsq1, hsq2, hcast]
  have hle : √(((r - 1 : ℕ) : ℝ) * Δt) ≤ √((r : ℝ) * Δt) :=
    Real.sqrt_le_sqrt (by nlinarith [hcast])
  have hsum_le : √((r : ℝ) * Δt) + √(((r - 1 : ℕ) : ℝ) * Δt) ≤ 2 * √((r : ℝ) * Δt) := by
    linarith
  have hdiff_nn : 0 ≤ √((r : ℝ) * Δt) - √(((r - 1 : ℕ) : ℝ) * Δt) := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hdiff_sq, hsum_le, hdiff_nn]

private lemma riemann_step_inv_sqrt_le {Δt : ℝ} (hΔ : 0 < Δt) {r : ℕ} (hr : 2 ≤ r) :
    Δt / (((r : ℝ) * Δt) * √((r : ℝ) * Δt)) ≤
      2 * (1 / √(((r - 1 : ℕ) : ℝ) * Δt) - 1 / √((r : ℝ) * Δt)) := by
  have hr1_ge1 : 1 ≤ r - 1 := by omega
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    simpa using Nat.cast_sub (by omega : 1 ≤ r)
  have hs1 : 0 < √(((r - 1 : ℕ) : ℝ) * Δt) := by positivity
  have hs2 : 0 < √((r : ℝ) * Δt) := by positivity
  have hle : √(((r - 1 : ℕ) : ℝ) * Δt) ≤ √((r : ℝ) * Δt) :=
    Real.sqrt_le_sqrt (by nlinarith [hcast])
  have hstep := riemann_step_sqrt_le hΔ (by omega : 1 ≤ r)
  have hsub_eq : 1 / √(((r - 1 : ℕ) : ℝ) * Δt) - 1 / √((r : ℝ) * Δt) =
      (√((r : ℝ) * Δt) - √(((r - 1 : ℕ) : ℝ) * Δt)) /
        (√(((r - 1 : ℕ) : ℝ) * Δt) * √((r : ℝ) * Δt)) := by
    field_simp [hs1.ne', hs2.ne']
  rw [hsub_eq, mul_div_assoc']
  have hprod_le : √(((r - 1 : ℕ) : ℝ) * Δt) * √((r : ℝ) * Δt) ≤ (r : ℝ) * Δt := by
    calc √(((r - 1 : ℕ) : ℝ) * Δt) * √((r : ℝ) * Δt)
        ≤ √((r : ℝ) * Δt) * √((r : ℝ) * Δt) := mul_le_mul_of_nonneg_right hle hs2.le
      _ = (r : ℝ) * Δt := Real.mul_self_sqrt (by positivity)
  have h1 : Δt / (((r : ℝ) * Δt) * √((r : ℝ) * Δt)) =
      (Δt / √((r : ℝ) * Δt)) / ((r : ℝ) * Δt) := by
    rw [div_div, mul_comm]
  rw [h1]
  calc (Δt / √((r : ℝ) * Δt)) / ((r : ℝ) * Δt)
      ≤ (2 * (√((r : ℝ) * Δt) - √(((r - 1 : ℕ) : ℝ) * Δt))) / ((r : ℝ) * Δt) :=
        div_le_div_of_nonneg_right hstep (by positivity)
    _ ≤ (2 * (√((r : ℝ) * Δt) - √(((r - 1 : ℕ) : ℝ) * Δt))) /
          (√(((r - 1 : ℕ) : ℝ) * Δt) * √((r : ℝ) * Δt)) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hprod_le

/-- Discrete Riemann sum bound $\sum_{r=1}^m \frac{\Delta t}{\sqrt{r \Delta t}} \le
2 \sqrt{m \Delta t}$. -/
public theorem trotter_riemann_sum_inv_sqrt_le {Δt : ℝ} (hΔ : 0 < Δt) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, Δt / √((r : ℝ) * Δt) ≤ 2 * √((m : ℝ) * Δt) := by
  induction m with
  | zero => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep := riemann_step_sqrt_le hΔ (Nat.succ_le_succ (Nat.zero_le k))
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hstep
    linarith

private lemma riemann_sum_tail_inv_sqrt_le {Δt : ℝ} (hΔ : 0 < Δt) {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    ∑ r ∈ Finset.Icc (a + 1) m, Δt / (((r : ℝ) * Δt) * √((r : ℝ) * Δt)) ≤
      2 / √((a : ℝ) * Δt) := by
  have htele : ∀ n : ℕ, ∑ r ∈ Finset.Icc (a + 1) (a + n),
      Δt / (((r : ℝ) * Δt) * √((r : ℝ) * Δt)) ≤
        2 * (1 / √((a : ℝ) * Δt) - 1 / √(((a + n : ℕ) : ℝ) * Δt)) := by
    intro n
    induction n with
    | zero => simp
    | succ d ih =>
      have hsplit : Finset.Icc (a + 1) (a + (d + 1)) =
          insert (a + (d + 1)) (Finset.Icc (a + 1) (a + d)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep := riemann_step_inv_sqrt_le hΔ (r := a + (d + 1)) (by omega)
      have hsub : a + (d + 1) - 1 = a + d := by omega
      rw [hsub] at hstep
      linarith
  by_cases hle : m ≤ a
  · have hemp : Finset.Icc (a + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · have hlt : a < m := not_le.mp hle
    have hm_eq : m = a + (m - a) := by omega
    rw [hm_eq]
    have h1 := htele (m - a)
    have hnn : 0 ≤ 1 / √(((a + (m - a) : ℕ) : ℝ) * Δt) := by positivity
    have h2 : 2 * (1 / √((a : ℝ) * Δt) - 1 / √(((a + (m - a) : ℕ) : ℝ) * Δt)) ≤
        2 / √((a : ℝ) * Δt) := by rw [mul_sub, mul_one_div]; linarith
    exact h1.trans h2

/-- Exponentially weighted discrete Volterra sum bound
$\sum_{r=1}^m \Delta t \frac{e^{-\beta r \Delta t}}{\sqrt{r \Delta t}} \le \frac{5}{\sqrt{\beta}}$
valid for all $m \in \mathbb{N}$, $\Delta t > 0$, and $\beta > 0$. -/
public theorem trotter_riemann_sum_exp_inv_sqrt_le {Δt β : ℝ} (hΔ : 0 < Δt) (hβ : 0 < β) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, Δt * (Real.exp (-β * ((r : ℝ) * Δt)) / √((r : ℝ) * Δt)) ≤
      5 / √β := by
  let k₀ : ℕ := ⌊1 / (β * Δt)⌋₊
  have hk₀_le : (k₀ : ℝ) * Δt ≤ 1 / β := by
    have h1 : (k₀ : ℝ) ≤ 1 / (β * Δt) := Nat.floor_le (by positivity)
    calc (k₀ : ℝ) * Δt ≤ (1 / (β * Δt)) * Δt := mul_le_mul_of_nonneg_right h1 hΔ.le
      _ = 1 / β := by field_simp [hβ.ne', hΔ.ne']
  have hk₀_gt : 1 / β < ((k₀ + 1 : ℕ) : ℝ) * Δt := by
    have h1 : 1 / (β * Δt) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((k₀ + 1 : ℕ) : ℝ) = (k₀ : ℝ) + 1 := by push_cast; rfl
    rw [h2]
    calc 1 / β = (1 / (β * Δt)) * Δt := by field_simp [hβ.ne', hΔ.ne']
      _ < ((k₀ : ℝ) + 1) * Δt := mul_lt_mul_of_pos_right h1 hΔ
  have h1 : ∑ r ∈ Finset.Icc 1 (min m k₀),
      Δt * (Real.exp (-β * ((r : ℝ) * Δt)) / √((r : ℝ) * Δt)) ≤ 2 / √β := by
    calc ∑ r ∈ Finset.Icc 1 (min m k₀),
          Δt * (Real.exp (-β * ((r : ℝ) * Δt)) / √((r : ℝ) * Δt))
        ≤ ∑ r ∈ Finset.Icc 1 (min m k₀), Δt / √((r : ℝ) * Δt) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hexp : Real.exp (-β * ((r : ℝ) * Δt)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have h0 : 0 ≤ β * ((r : ℝ) * Δt) := by positivity
              linarith)
          nlinarith
      _ ≤ 2 * √(((min m k₀ : ℕ) : ℝ) * Δt) := trotter_riemann_sum_inv_sqrt_le hΔ (min m k₀)
      _ ≤ 2 * √(1 / β) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          have hmin : ((min m k₀ : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast Nat.min_le_right m k₀
          nlinarith
      _ = 2 / √β := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  have hexp_inv : ∀ u : ℝ, 0 < u → Real.exp (-u) ≤ 1 / u := fun u hu ↦ by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u])
  have hterm_mid : Δt * (Real.exp (-β * (((k₀ + 1 : ℕ) : ℝ) * Δt)) /
      √(((k₀ + 1 : ℕ) : ℝ) * Δt)) ≤ 1 / √β := by
    have hpos : 0 < ((k₀ + 1 : ℕ) : ℝ) * Δt := by positivity
    have hge1 : (1 : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k₀
    have he := hexp_inv (β * (((k₀ + 1 : ℕ) : ℝ) * Δt)) (by positivity)
    rw [show -β * (((k₀ + 1 : ℕ) : ℝ) * Δt) = -(β * (((k₀ + 1 : ℕ) : ℝ) * Δt)) by ring]
    have hinv_sqrt : 1 / √(((k₀ + 1 : ℕ) : ℝ) * Δt) ≤ √β := by
      have hsq : 1 / √β ≤ √(((k₀ + 1 : ℕ) : ℝ) * Δt) := by
        rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
        exact Real.sqrt_le_sqrt hk₀_gt.le
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg β)
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    calc Δt * (Real.exp (-(β * (((k₀ + 1 : ℕ) : ℝ) * Δt))) / √(((k₀ + 1 : ℕ) : ℝ) * Δt))
        ≤ Δt * ((1 / (β * (((k₀ + 1 : ℕ) : ℝ) * Δt))) / √(((k₀ + 1 : ℕ) : ℝ) * Δt)) := by
          gcongr
      _ ≤ (((k₀ + 1 : ℕ) : ℝ) * Δt) *
            ((1 / (β * (((k₀ + 1 : ℕ) : ℝ) * Δt))) / √(((k₀ + 1 : ℕ) : ℝ) * Δt)) := by
          gcongr; nlinarith
      _ = (1 / β) * (1 / √(((k₀ + 1 : ℕ) : ℝ) * Δt)) := by
          field_simp [hβ.ne', hpos.ne']
      _ ≤ (1 / β) * √β := mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)
      _ = 1 / √β := by
          have hsq : √β * √β = β := Real.mul_self_sqrt hβ.le
          field_simp [(by positivity : √β ≠ 0)]; linarith
  have htail : ∑ r ∈ Finset.Icc (k₀ + 2) m,
      Δt * (Real.exp (-β * ((r : ℝ) * Δt)) / √((r : ℝ) * Δt)) ≤ 2 / √β := by
    have hle_sum : ∑ r ∈ Finset.Icc (k₀ + 2) m,
        Δt * (Real.exp (-β * ((r : ℝ) * Δt)) / √((r : ℝ) * Δt)) ≤
        (1 / β) * ∑ r ∈ Finset.Icc (k₀ + 2) m, Δt / (((r : ℝ) * Δt) * √((r : ℝ) * Δt)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
      have he := hexp_inv (β * ((r : ℝ) * Δt)) (by positivity)
      rw [show -β * ((r : ℝ) * Δt) = -(β * ((r : ℝ) * Δt)) by ring]
      calc Δt * (Real.exp (-(β * ((r : ℝ) * Δt))) / √((r : ℝ) * Δt))
          ≤ Δt * ((1 / (β * ((r : ℝ) * Δt))) / √((r : ℝ) * Δt)) := by gcongr
        _ = (1 / β) * (Δt / (((r : ℝ) * Δt) * √((r : ℝ) * Δt))) := by ring
    have hinv_sqrt : 1 / √(((k₀ + 1 : ℕ) : ℝ) * Δt) ≤ √β := by
      have hsq : 1 / √β ≤ √(((k₀ + 1 : ℕ) : ℝ) * Δt) := by
        rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
        exact Real.sqrt_le_sqrt hk₀_gt.le
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg β)
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    calc _ ≤ (1 / β) * (2 / √(((k₀ + 1 : ℕ) : ℝ) * Δt)) :=
          hle_sum.trans (mul_le_mul_of_nonneg_left
            (riemann_sum_tail_inv_sqrt_le hΔ (Nat.succ_pos k₀) m) (by positivity))
      _ = (2 / β) * (1 / √(((k₀ + 1 : ℕ) : ℝ) * Δt)) := by ring
      _ ≤ (2 / β) * √β := mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)
      _ = 2 / √β := by
          have hsq : √β * √β = β := Real.mul_self_sqrt hβ.le
          field_simp [(by positivity : √β ≠ 0)]; linarith
  by_cases hm : m ≤ k₀
  · have hmin : min m k₀ = m := min_eq_left hm
    rw [hmin] at h1
    have hnn : 0 ≤ 3 / √β := by positivity
    have hsum : 2 / √β + 3 / √β = 5 / √β := by ring
    linarith
  · have hlt : k₀ < m := not_le.mp hm
    have hmin : min m k₀ = k₀ := min_eq_right hlt.le
    rw [hmin] at h1
    have hunion : Finset.Icc 1 m =
        Finset.Icc 1 k₀ ∪ ({k₀ + 1} ∪ Finset.Icc (k₀ + 2) m) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 k₀) ({k₀ + 1} ∪ Finset.Icc (k₀ + 2) m) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hr1 hr2
      omega
    have hdisj2 : Disjoint ({k₀ + 1} : Finset ℕ) (Finset.Icc (k₀ + 2) m) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_singleton, Finset.mem_Icc] at hr1 hr2
      omega
    rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hsum : 2 / √β + 1 / √β + 2 / √β = 5 / √β := by ring
    linarith

public lemma integrable_lineHeatKernel_sub_left {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y)) :=
  (integrable_lineHeatKernel hα hr).comp_sub_left x

public lemma integral_lineHeatKernel_sub_left {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (x : ℝ) :
    ∫ y : ℝ, lineHeatKernel α r (x - y) = 1 := by
  rw [integral_sub_left_eq_self (lineHeatKernel α r) volume x, integral_lineHeatKernel hα hr]

/-- Cauchy–Schwarz on the probability density $G_\alpha(r, x - y)\,dy$. -/
public theorem sq_integral_lineHeatKernel_mul_le {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (x : ℝ)
    {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hsq : Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) * f y ^ 2)) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) * f y) ∧
    (∫ y : ℝ, lineHeatKernel α r (x - y) * f y) ^ 2 ≤
      ∫ y : ℝ, lineHeatKernel α r (x - y) * f y ^ 2 := by
  have hK_int := integrable_lineHeatKernel_sub_left hα hr x
  have hK_one := integral_lineHeatKernel_sub_left hα hr x
  have hf_int : Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) * f y) := by
    refine (hK_int.add hsq).mono' (hK_int.aestronglyMeasurable.mul hfm) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
    dsimp only [Pi.add_apply]
    have h1 : |f y| ≤ 1 + f y ^ 2 := by nlinarith [sq_nonneg (|f y| - 1), sq_abs (f y)]
    nlinarith [lineHeatKernel_nonneg α r (x - y)]
  refine ⟨hf_int, ?_⟩
  set I : ℝ := ∫ y : ℝ, lineHeatKernel α r (x - y) * f y
  have hquad : 0 ≤ ∫ y : ℝ, (lineHeatKernel α r (x - y) * f y ^ 2 -
      (2 * I) * (lineHeatKernel α r (x - y) * f y) + I ^ 2 * lineHeatKernel α r (x - y)) := by
    refine integral_nonneg fun y ↦ ?_
    have : lineHeatKernel α r (x - y) * f y ^ 2 -
        (2 * I) * (lineHeatKernel α r (x - y) * f y) + I ^ 2 * lineHeatKernel α r (x - y) =
        lineHeatKernel α r (x - y) * (f y - I) ^ 2 := by ring
    rw [this]; exact mul_nonneg (lineHeatKernel_nonneg _ _ _) (sq_nonneg _)
  have hsub : Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) * f y ^ 2 -
      (2 * I) * (lineHeatKernel α r (x - y) * f y)) := hsq.sub (hf_int.const_mul (2 * I))
  rw [integral_add hsub (hK_int.const_mul (I ^ 2)), integral_sub hsq (hf_int.const_mul (2 * I)),
    integral_const_mul, integral_const_mul, hK_one] at hquad
  linarith

/-- Cauchy–Schwarz on a bounded half-open interval $(a, b]$ of length $b - a > 0$. -/
public theorem sq_setIntegral_Ioc_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hsq : IntegrableOn (fun y : ℝ ↦ f y ^ 2) (Ioc a b) volume) :
    IntegrableOn f (Ioc a b) volume ∧
    (∫ y in Ioc a b, f y) ^ 2 ≤ (b - a) * ∫ y in Ioc a b, f y ^ 2 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hf_int : IntegrableOn f (Ioc a b) volume := by
    refine (hconst.add hsq).mono' hfm (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f y| - 1), sq_abs (f y)]
  refine ⟨hf_int, ?_⟩
  set I : ℝ := ∫ y in Ioc a b, f y
  set c : ℝ := I / (b - a)
  have hquad : 0 ≤ ∫ y in Ioc a b, (f y ^ 2 - (2 * c) * f y + c ^ 2) := by
    refine setIntegral_nonneg measurableSet_Ioc fun y _ ↦ ?_
    have : f y ^ 2 - (2 * c) * f y + c ^ 2 = (f y - c) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hsub : IntegrableOn (fun y : ℝ ↦ f y ^ 2 - (2 * c) * f y) (Ioc a b) volume :=
    hsq.sub (hf_int.const_mul (2 * c))
  rw [integral_add hsub hc_int, integral_sub hsq (hf_int.const_mul (2 * c)), integral_const_mul,
    setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal hlen.le,
    smul_eq_mul] at hquad
  have hmul : (b - a) * (2 * c * I) = 2 * I ^ 2 := by
    dsimp only [c]; field_simp [hlen.ne']
  have hmul2 : (b - a) * ((b - a) * c ^ 2) = I ^ 2 := by
    dsimp only [c]; field_simp [hlen.ne']
  nlinarith

public lemma measurable_integral_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable fun a ↦ ∫ b, f (a, b) ∂ν :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_from_prod_countable_helper {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {f : α × β → ℝ}
    (hf : ∀ b, Measurable fun a ↦ f (a, b)) : Measurable f :=
  measurable_from_prod_countable_left hf

private lemma measurable_liminf_helper {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun a ↦ Filter.liminf (fun n ↦ f n a) atTop :=
  Measurable.liminf hf

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have heq : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ k ∈ s, Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_Ico]
    constructor
    · intro hx; exact ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
    · rintro ⟨k, hk, h1, h2⟩
      have : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨h1, h2⟩
      rwa [this]
  rw [heq]
  exact MeasurableSet.biUnion s.to_countable fun _ _ ↦ measurableSet_Ico

end ElementaryHelpers

/-! ### 2. Gaussian Wick Moments and Future-Pair Independence -/

section GaussianWickAndIndependence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

public lemma gaussian_wick_moments {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v) (hG : HasLaw G (gaussianReal 0 v.toNNReal) μ) :
    MemLp (fun om ↦ Real.exp (G om - v / 2)) 2 μ ∧
    (∫ om, Real.exp (G om - v / 2) ∂μ = 1) ∧
    (∫ om, Real.exp (G om - v / 2) ^ 2 ∂μ = Real.exp v) ∧
    (∫ om, (Real.exp (G om - v / 2) - 1) ∂μ = 0) ∧
    (∫ om, (Real.exp (G om - v / 2) - 1) ^ 2 ∂μ = Real.exp v - 1) ∧
    (∫ om, (Real.exp (G om - v / 2) - 1 - G om) ∂μ = 0) ∧
    (∫ om, (Real.exp (G om - v / 2) - 1 - G om) ^ 2 ∂μ = Real.exp v - 1 - v) := by
  have hGm : AEMeasurable G μ := hG.aemeasurable
  have hint_exp : ∀ t : ℝ, Integrable (fun om ↦ Real.exp (t * G om)) μ := fun t ↦
    hG.integrable_fun_comp (integrable_exp_mul_gaussianReal t)
  have hmgf : ∀ t : ℝ, ∫ om, Real.exp (t * G om) ∂μ = Real.exp (v * t ^ 2 / 2) := fun t ↦ by
    have h := mgf_gaussianReal hG t
    simpa [mgf, Real.coe_toNNReal v hv] using h
  have hE1_int : Integrable (fun om ↦ Real.exp (G om - v / 2)) μ := by
    have heq : (fun om ↦ Real.exp (G om - v / 2)) =
        fun om ↦ Real.exp (-(v / 2)) * Real.exp (1 * G om) := by
      ext om; rw [one_mul, ← Real.exp_add]; ring_nf
    rw [heq]; exact (hint_exp 1).const_mul _
  have hE2_int : Integrable (fun om ↦ Real.exp (G om - v / 2) ^ 2) μ := by
    have heq : (fun om ↦ Real.exp (G om - v / 2) ^ 2) =
        fun om ↦ Real.exp (-v) * Real.exp (2 * G om) := by
      ext om; rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
    rw [heq]; exact (hint_exp 2).const_mul _
  have hE_lp : MemLp (fun om ↦ Real.exp (G om - v / 2)) 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_exp.measurable.comp_aemeasurable
        (hGm.sub_const _)).aestronglyMeasurable).mpr hE2_int
  have hE1 : ∫ om, Real.exp (G om - v / 2) ∂μ = 1 := by
    have heq : (fun om ↦ Real.exp (G om - v / 2)) =
        fun om ↦ Real.exp (-(v / 2)) * Real.exp (1 * G om) := by
      ext om; rw [one_mul, ← Real.exp_add]; ring_nf
    rw [heq, integral_const_mul, hmgf 1, ← Real.exp_add]
    ring_nf; exact Real.exp_zero
  have hE2 : ∫ om, Real.exp (G om - v / 2) ^ 2 ∂μ = Real.exp v := by
    have heq : (fun om ↦ Real.exp (G om - v / 2) ^ 2) =
        fun om ↦ Real.exp (-v) * Real.exp (2 * G om) := by
      ext om; rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
    rw [heq, integral_const_mul, hmgf 2, ← Real.exp_add]; congr 1; ring
  have hG_lp : MemLp G 2 μ := hG.hasGaussianLaw.memLp_two
  have hG1 : ∫ om, G om ∂μ = 0 := by
    have h := hG.integral_eq
    simpa [integral_id_gaussianReal] using h
  have hG2 : ∫ om, G om ^ 2 ∂μ = v := by
    have hvar : Var[G; μ] = v := by
      rw [hG.variance_eq, show (id : ℝ → ℝ) = fun x ↦ x from rfl,
        variance_fun_id_gaussianReal, Real.coe_toNNReal v hv]
    rw [variance_eq_integral hGm] at hvar
    simpa [hG1] using hvar
  have hGE_int : Integrable (fun om ↦ G om * Real.exp (G om - v / 2)) μ :=
    hG_lp.integrable_mul hE_lp
  have hGE : ∫ om, G om * Real.exp (G om - v / 2) ∂μ = v := by
    have hset : integrableExpSet G μ = Set.univ := by
      ext t; simpa [integrableExpSet] using hint_exp t
    have h1_mem : (1 : ℝ) ∈ interior (integrableExpSet G μ) := by rw [hset, interior_univ]; trivial
    have hderiv := deriv_mgf h1_mem
    have hmgf_fn : mgf G μ = fun t ↦ Real.exp (v * t ^ 2 / 2) := by
      ext t; exact hmgf t
    have hderiv_val : deriv (mgf G μ) 1 = v * Real.exp (v / 2) := by
      rw [hmgf_fn]
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (v * t ^ 2 / 2))
          (Real.exp (v * (1 : ℝ) ^ 2 / 2) * (v * (2 * (1 : ℝ)) / 2)) 1 := by
        have hpoly : HasDerivAt (fun t : ℝ ↦ v * t ^ 2 / 2) (v * (2 * (1 : ℝ)) / 2) 1 := by
          simpa using ((hasDerivAt_pow 2 (1 : ℝ)).const_mul v).div_const 2
        exact hpoly.exp
      rw [hd.deriv]; norm_num; ring
    have hGeG : ∫ om, G om * Real.exp (1 * G om) ∂μ = v * Real.exp (v / 2) := by
      rw [← hderiv, hderiv_val]
    have heq : (fun om ↦ G om * Real.exp (G om - v / 2)) =
        fun om ↦ Real.exp (-(v / 2)) * (G om * Real.exp (1 * G om)) := by
      ext om; rw [one_mul]; rw [show Real.exp (G om - v / 2) =
        Real.exp (-(v / 2)) * Real.exp (G om) by rw [← Real.exp_add]; ring_nf]; ring
    rw [heq, integral_const_mul, hGeG, ← mul_assoc, mul_comm (Real.exp (-(v / 2))) v,
      mul_assoc, ← Real.exp_add]
    simp
  have hEsub1 : ∫ om, (Real.exp (G om - v / 2) - 1) ∂μ = 0 := by
    rw [integral_sub hE1_int (integrable_const 1), hE1, integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have hEsub1_sq : ∫ om, (Real.exp (G om - v / 2) - 1) ^ 2 ∂μ = Real.exp v - 1 := by
    have heq : (fun om ↦ (Real.exp (G om - v / 2) - 1) ^ 2) =
        fun om ↦ Real.exp (G om - v / 2) ^ 2 - 2 * Real.exp (G om - v / 2) + 1 := by
      ext om; ring
    have h12 : Integrable (fun om ↦ Real.exp (G om - v / 2) ^ 2 -
        2 * Real.exp (G om - v / 2)) μ := hE2_int.sub (hE1_int.const_mul 2)
    rw [heq, integral_add h12 (integrable_const 1), integral_sub hE2_int (hE1_int.const_mul 2),
      integral_const_mul, hE2, hE1, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    ring
  have hR1 : ∫ om, (Real.exp (G om - v / 2) - 1 - G om) ∂μ = 0 := by
    have hEsub1_int : Integrable (fun om ↦ Real.exp (G om - v / 2) - 1) μ :=
      hE1_int.sub (integrable_const 1)
    rw [integral_sub hEsub1_int (hG_lp.integrable one_le_two), hEsub1, hG1, sub_zero]
  have hR2 : ∫ om, (Real.exp (G om - v / 2) - 1 - G om) ^ 2 ∂μ = Real.exp v - 1 - v := by
    have hEsub1_sq_int : Integrable (fun om ↦ (Real.exp (G om - v / 2) - 1) ^ 2) μ :=
      (hE_lp.sub (memLp_const 1)).integrable_sq
    have hcross_int : Integrable (fun om ↦ 2 * (G om * Real.exp (G om - v / 2) - G om)) μ :=
      (hGE_int.sub (hG_lp.integrable one_le_two)).const_mul 2
    have h12 : Integrable (fun om ↦ (Real.exp (G om - v / 2) - 1) ^ 2 -
        2 * (G om * Real.exp (G om - v / 2) - G om)) μ := hEsub1_sq_int.sub hcross_int
    have heq : (fun om ↦ (Real.exp (G om - v / 2) - 1 - G om) ^ 2) =
        fun om ↦ (Real.exp (G om - v / 2) - 1) ^ 2 -
          2 * (G om * Real.exp (G om - v / 2) - G om) + G om ^ 2 := by
      ext om; ring
    rw [heq, integral_add h12 hG_lp.integrable_sq, integral_sub hEsub1_sq_int hcross_int,
      integral_const_mul, integral_sub hGE_int (hG_lp.integrable one_le_two),
      hEsub1_sq, hGE, hG1, hG2]
    ring
  exact ⟨hE_lp, hE1, hE2, hEsub1, hEsub1_sq, hR1, hR2⟩

public lemma whiteNoise_hasLaw_gaussianReal {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) {v : ℝ}
    (hv_eq : ∫ z, ψ z * ψ z ∂posHalfLineSpaceTimeMeasure = v) :
    HasLaw (W ψ) (gaussianReal 0 v.toNNReal) μ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hgl : HasGaussianLaw (W ψ) μ := hW.isGaussianProcess.hasGaussianLaw_eval ψ
  have hvar : Var[W ψ; μ] = v := by
    rw [← covariance_self hgl.aemeasurable, hW.covariance_eq hψ hψ, hv_eq]
  refine ⟨hgl.aemeasurable, ?_⟩
  rw [hgl.map_eq_gaussianReal, hW.integral_eq_zero ψ hψ, hvar]

public lemma indepFun_ortho_whiteNoise {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure) (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure)
    (hortho : ∫ z, ψ₁ z * ψ₂ z ∂posHalfLineSpaceTimeMeasure = 0) :
    IndepFun (W ψ₁) (W ψ₂) μ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  exact (hW.isGaussianProcess.hasGaussianLaw_prodMk (s := ψ₁)
    (t := ψ₂)).indepFun_of_covariance_eq_zero (by rw [hW.covariance_eq h₁ h₂, hortho])

public lemma indepFun_future_pair_past {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {a : ℝ} (ha : 0 ≤ a)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure) (h₂ : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure)
    (hs₁ : ∀ z : ℝ × ℝ, z.1 ≤ a → ψ₁ z = 0) (hs₂ : ∀ z : ℝ × ℝ, z.1 ≤ a → ψ₂ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) :
    IndepFun (fun om ↦ (W ψ₁ om, W ψ₂ om)) Y μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hW1m : AEMeasurable (W ψ₁) μ :=
    (hJ.whiteNoise.memLp_two ψ₁).aestronglyMeasurable.aemeasurable
  have hW2m : AEMeasurable (W ψ₂) μ :=
    (hJ.whiteNoise.memLp_two ψ₂).aestronglyMeasurable.aemeasurable
  have hYm_am : AEMeasurable Y μ := (hYm.mono (ℱ.le a) le_rfl).aemeasurable
  rw [indepFun_iff_charFunDual_prod (hW1m.prodMk hW2m) hYm_am]
  intro L
  let c₁ : ℝ := L ((1, 0), 0)
  let c₂ : ℝ := L ((0, 1), 0)
  let c₃ : ℝ := L ((0, 0), 1)
  have hL_eq : ∀ (u₁ u₂ y : ℝ), L ((u₁, u₂), y) = c₁ * u₁ + c₂ * u₂ + c₃ * y := fun u₁ u₂ y ↦ by
    have hdecomp : ((u₁, u₂), y) =
        u₁ • ((1, 0), (0 : ℝ)) + u₂ • ((0, 1), (0 : ℝ)) + y • ((0, 0), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, c₁, c₂, c₃]; ring
  let ψ : ℝ × ℝ → ℝ := c₁ • ψ₁ + c₂ • ψ₂
  have hψ_lp : MemLp ψ 2 posHalfLineSpaceTimeMeasure := (h₁.const_smul c₁).add (h₂.const_smul c₂)
  have hψ_supp : ∀ z : ℝ × ℝ, z.1 ≤ a → ψ z = 0 := fun z hz ↦ by
    simp [ψ, Pi.add_apply, Pi.smul_apply, hs₁ z hz, hs₂ z hz]
  have hWψ_ae : W ψ =ᵐ[μ] fun om ↦ c₁ * W ψ₁ om + c₂ * W ψ₂ om := by
    filter_upwards [hJ.whiteNoise.map_add (c₁ • ψ₁) (c₂ • ψ₂) (h₁.const_smul c₁) (h₂.const_smul c₂),
      hJ.whiteNoise.map_smul c₁ ψ₁ h₁, hJ.whiteNoise.map_smul c₂ ψ₂ h₂] with om ha1 hs1 hs2
    have h1' : W ψ om = W (c₁ • ψ₁) om + W (c₂ • ψ₂) om := ha1
    have h2' : W (c₁ • ψ₁) om = c₁ * W ψ₁ om := hs1
    have h3' : W (c₂ • ψ₂) om = c₂ * W ψ₂ om := hs2
    rw [h1', h2', h3']
  have hind : IndepFun (W ψ) Y μ :=
    indepFun_of_indepFun_indicator hYm (hJ.indep_future a ha ψ hψ_lp hψ_supp)
  have hexp_ind : IndepFun (fun om ↦ Complex.exp ((W ψ om : ℂ) * Complex.I))
      (fun om ↦ Complex.exp (((c₃ * Y om : ℝ) : ℂ) * Complex.I)) μ := by
    have hm1 : Measurable (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I)) := by fun_prop
    have hm2 : Measurable (fun y : ℝ ↦ Complex.exp (((c₃ * y : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact hind.comp hm1 hm2
  have hm_cexp : ∀ {f : Ω → ℝ}, AEMeasurable f μ →
      AEStronglyMeasurable (fun om ↦ Complex.exp ((f om : ℂ) * Complex.I)) μ := fun hf ↦
    ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp ((u : ℂ) * Complex.I)).measurable.comp_aemeasurable hf).aestronglyMeasurable
  have hchar_prod : charFunDual (μ.map (fun om ↦ ((W ψ₁ om, W ψ₂ om), Y om))) L =
      ∫ om, Complex.exp ((W ψ om : ℂ) * Complex.I) *
        Complex.exp (((c₃ * Y om : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFunDual_apply, integral_map ((hW1m.prodMk hW2m).prodMk hYm_am) (by fun_prop)]
    refine integral_congr_ae (hWψ_ae.mono fun om hom ↦ ?_)
    have h1' : W ψ om = c₁ * W ψ₁ om + c₂ * W ψ₂ om := hom
    dsimp only
    rw [hL_eq, ← h1', ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have hchar_inl : charFunDual (μ.map (fun om ↦ (W ψ₁ om, W ψ₂ om)))
      (L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) =
      ∫ om, Complex.exp ((W ψ om : ℂ) * Complex.I) ∂μ := by
    rw [charFunDual_apply, integral_map (hW1m.prodMk hW2m) (by fun_prop)]
    refine integral_congr_ae (hWψ_ae.mono fun om hom ↦ ?_)
    have h1' : W ψ om = c₁ * W ψ₁ om + c₂ * W ψ₂ om := hom
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [hL_eq, mul_zero, add_zero, ← h1']
  have hchar_inr : charFunDual (μ.map Y)
      (L.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ)) =
      ∫ om, Complex.exp (((c₃ * Y om : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFunDual_apply, integral_map hYm_am (by fun_prop)]
    refine integral_congr_ae (.of_forall fun om ↦ ?_)
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    change Complex.exp ((L ((0, 0), Y om) : ℂ) * Complex.I) =
      Complex.exp (((c₃ * Y om : ℝ) : ℂ) * Complex.I)
    rw [hL_eq, mul_zero, mul_zero, zero_add, zero_add]
  rw [hchar_prod, hchar_inl, hchar_inr]
  exact hexp_ind.integral_fun_mul_eq_mul_integral
    (hm_cexp (hJ.whiteNoise.memLp_two ψ).aestronglyMeasurable.aemeasurable)
    (hm_cexp (hYm_am.const_mul c₃))

end GaussianWickAndIndependence

/-! ### 3. Unbounded $L^2$ Walsh Multiplication and Jointly Measurable Nonnegative Initial Data -/

section WalshL2MulAndInit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Unbounded $L^2(\mu)$ predictable multiplication: for $0 \le a \le b \le T$, $\psi \in L^2(\nu)$
supported on $(a, b] \times \mathbb{R}$, and $\mathcal{F}_a$-measurable $Y \in L^2(\mu)$,
$(z, \omega) \mapsto \psi(z) Y(\omega)$ is a predictable Walsh integrand. -/
public theorem isLinePredictableWalshIntegrand_of_L2_mul_L2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a b → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hY2 : MemLp Y 2 μ) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ ψ z * Y om) := by
  let Yn : ℕ → Ω → ℝ := fun n om ↦ max (-(n : ℝ)) (min (n : ℝ) (Y om))
  have hYn_m : ∀ n, Measurable[ℱ a] (Yn n) := fun n ↦
    measurable_const.max (measurable_const.min hYm)
  have hYn_inf : ∀ n, MemLp (Yn n) ⊤ μ := fun n ↦
    memLp_top_of_bound ((hYn_m n).mono (ℱ.le a) le_rfl).aestronglyMeasurable (n : ℝ)
      (.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_le]; dsimp only [Yn]
        exact ⟨le_max_left _ _,
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩)
  have hpred_n : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ ψ z * Yn n om) := fun n ↦
    isLinePredictableWalshIntegrand_of_L2_mul_bounded ha hab hbT hψ hsupp (hYn_m n) (hYn_inf n)
  have hY_tend : Tendsto (fun n ↦ ∫ om, (Yn n om - Y om) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ∫ om, (Yn n om - Y om) ^ 2 ∂μ) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun om ↦ Y om ^ 2)
        (fun n ↦ (((hYn_inf n).mono_exponent le_top).sub hY2).integrable_sq.aestronglyMeasurable)
        hY2.integrable_sq (fun n ↦ .of_forall fun om ↦ ?_) (.of_forall fun om ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |Yn n om - Y om| ≤ |Y om| := by
          dsimp only [Yn]
          rcases le_total (Y om) (n : ℝ) with h1 | h1
          · rw [min_eq_right h1]
            rcases le_total (-(n : ℝ)) (Y om) with h2 | h2
            · rw [max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
            · rw [max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonpos (by
                linarith [Nat.cast_nonneg (α := ℝ) n])]; linarith [Nat.cast_nonneg (α := ℝ) n]
          · rw [min_eq_left h1, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n]),
              abs_of_nonpos (by linarith), abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])]
            linarith [Nat.cast_nonneg (α := ℝ) n]
        calc (Yn n om - Y om) ^ 2 = |Yn n om - Y om| ^ 2 := (sq_abs _).symm
          _ ≤ |Y om| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = Y om ^ 2 := sq_abs _
      · obtain ⟨N, hN⟩ := exists_nat_gt |Y om|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle : |Y om| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
        have ⟨h1, h2⟩ := abs_le.mp hle
        dsimp only [Yn]
        rw [min_eq_right h2, max_eq_right h1, sub_self, zero_pow two_ne_zero]
    rwa [integral_zero] at h
  refine isLinePredictableWalshIntegrand_of_tendsto_L2 hpred_n (memLp_two_prod_mul hψ hY2) ?_
  have heq : ∀ n, ∫ p, (ψ p.1 * Yn n p.2 - ψ p.1 * Y p.2) ^ 2
      ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure) * ∫ om, (Yn n om - Y om) ^ 2 ∂μ := fun n ↦ by
    have hfact : (fun p : (ℝ × ℝ) × Ω ↦ (ψ p.1 * Yn n p.2 - ψ p.1 * Y p.2) ^ 2) =
        fun p ↦ ψ p.1 ^ 2 * (Yn n p.2 - Y p.2) ^ 2 := by ext p; ring
    rw [hfact, integral_prod_mul (f := fun z ↦ ψ z ^ 2) (g := fun om ↦ (Yn n om - Y om) ^ 2)]
  simp_rw [heq]
  simpa using hY_tend.const_mul (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure)

/-- Exact product formula for unbounded $L^2(\mu)$ $\mathcal{F}_a$-measurable factors:
$J(\psi \cdot Y) =^{\mathrm{a.e.}} Y \cdot W(\psi)$. -/
public theorem IsLineWalshIntegralFor.mul_L2_ae_eq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a b → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hY2 : MemLp Y 2 μ) :
    J (fun z om ↦ ψ z * Y om) =ᵐ[μ] fun om ↦ Y om * W ψ om := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hpred := isLinePredictableWalshIntegrand_of_L2_mul_L2 ha hab hbT hψ hsupp hYm hY2
  let Yn : ℕ → Ω → ℝ := fun n om ↦ max (-(n : ℝ)) (min (n : ℝ) (Y om))
  have hYn_m : ∀ n, Measurable[ℱ a] (Yn n) := fun n ↦
    measurable_const.max (measurable_const.min hYm)
  have hYn_inf : ∀ n, MemLp (Yn n) ⊤ μ := fun n ↦
    memLp_top_of_bound ((hYn_m n).mono (ℱ.le a) le_rfl).aestronglyMeasurable (n : ℝ)
      (.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_le]; dsimp only [Yn]
        exact ⟨le_max_left _ _,
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩)
  have hpred_n : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ ψ z * Yn n om) := fun n ↦
    isLinePredictableWalshIntegrand_of_L2_mul_bounded ha hab hbT hψ hsupp (hYn_m n) (hYn_inf n)
  have hae_n : ∀ n, J (fun z om ↦ ψ z * Yn n om) =ᵐ[μ] fun om ↦ Yn n om * W ψ om := fun n ↦
    hJ.mul_bounded_ae_eq ha hab hbT hψ hsupp (hYn_m n) (hYn_inf n)
  have hYW_lp : MemLp (fun om ↦ Y om * W ψ om) 2 μ := by
    have hind : IndepFun (W ψ) Y μ :=
      indepFun_of_indepFun_indicator hYm
        (hJ.indep_future a ha ψ hψ fun z hz ↦ hsupp z fun hm ↦ not_lt.mpr hz hm.1)
    have hsq_ind : IndepFun (fun om ↦ Y om ^ 2) (fun om ↦ W ψ om ^ 2) μ :=
      (hind.symm).comp (continuous_pow 2).measurable (continuous_pow 2).measurable
    refine (memLp_two_iff_integrable_sq (f := fun om ↦ Y om * W ψ om)
      (hY2.aestronglyMeasurable.mul (hJ.whiteNoise.memLp_two ψ).aestronglyMeasurable)).mpr ?_
    have heq : (fun om ↦ (Y om * W ψ om) ^ 2) = fun om ↦ Y om ^ 2 * W ψ om ^ 2 := by ext om; ring
    rw [heq]
    exact hsq_ind.integrable_mul hY2.integrable_sq (hJ.whiteNoise.memLp_two ψ).integrable_sq
  have hY_tend : Tendsto (fun n ↦ ∫ om, (Yn n om - Y om) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ∫ om, (Yn n om - Y om) ^ 2 ∂μ) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun om ↦ Y om ^ 2)
        (fun n ↦ (((hYn_inf n).mono_exponent le_top).sub hY2).integrable_sq.aestronglyMeasurable)
        hY2.integrable_sq (fun n ↦ .of_forall fun om ↦ ?_) (.of_forall fun om ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |Yn n om - Y om| ≤ |Y om| := by
          dsimp only [Yn]
          rcases le_total (Y om) (n : ℝ) with h1 | h1
          · rw [min_eq_right h1]
            rcases le_total (-(n : ℝ)) (Y om) with h2 | h2
            · rw [max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
            · rw [max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonpos (by
                linarith [Nat.cast_nonneg (α := ℝ) n])]; linarith [Nat.cast_nonneg (α := ℝ) n]
          · rw [min_eq_left h1, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n]),
              abs_of_nonpos (by linarith), abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])]
            linarith [Nat.cast_nonneg (α := ℝ) n]
        calc (Yn n om - Y om) ^ 2 = |Yn n om - Y om| ^ 2 := (sq_abs _).symm
          _ ≤ |Y om| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = Y om ^ 2 := sq_abs _
      · obtain ⟨N, hN⟩ := exists_nat_gt |Y om|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle : |Y om| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
        have ⟨h1, h2⟩ := abs_le.mp hle
        dsimp only [Yn]
        rw [min_eq_right h2, max_eq_right h1, sub_self, zero_pow two_ne_zero]
    rwa [integral_zero] at h
  have hsq_zero : ∫ om, (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2 ∂μ = 0 := by
    have hle_n : ∀ n, ∫ om, (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2 ∂μ ≤
        4 * (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure) * ∫ om, (Yn n om - Y om) ^ 2 ∂μ := by
      intro n
      have hJdiff : ∫ om, (J (fun z om ↦ ψ z * Y om) om - J (fun z om ↦ ψ z * Yn n om) om) ^ 2 ∂μ =
          (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure) * ∫ om, (Yn n om - Y om) ^ 2 ∂μ := by
        have hsub := hJ.map_sub hpred (hpred_n n)
        rw [integral_congr_ae (hsub.symm.mono fun om hom ↦ by
          have : J (fun z om ↦ ψ z * Y om) om - J (fun z om ↦ ψ z * Yn n om) om =
              J ((fun z om ↦ ψ z * Y om) - (fun z om ↦ ψ z * Yn n om)) om := hom
          rw [this])]
        rw [(hJ.isometry _ (hpred.sub (hpred_n n))).2.2]
        have hfact : (fun p : (ℝ × ℝ) × Ω ↦
            ((fun z om ↦ ψ z * Y om) - (fun z om ↦ ψ z * Yn n om)) p.1 p.2 ^ 2) =
            fun p ↦ ψ p.1 ^ 2 * (Yn n p.2 - Y p.2) ^ 2 := by
          ext p; simp only [Pi.sub_apply]; ring
        rw [hfact, integral_prod_mul (f := fun z ↦ ψ z ^ 2) (g := fun om ↦ (Yn n om - Y om) ^ 2)]
      have hWdiff : ∫ om, (Yn n om * W ψ om - Y om * W ψ om) ^ 2 ∂μ =
          (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure) * ∫ om, (Yn n om - Y om) ^ 2 ∂μ := by
        have hind : IndepFun (W ψ) (fun om ↦ Yn n om - Y om) μ :=
          indepFun_of_indepFun_indicator ((hYn_m n).sub hYm)
            (hJ.indep_future a ha ψ hψ fun z hz ↦ hsupp z fun hm ↦ not_lt.mpr hz hm.1)
        have hsq_ind : IndepFun (fun om ↦ (Yn n om - Y om) ^ 2) (fun om ↦ W ψ om ^ 2) μ :=
          (hind.symm).comp (continuous_pow 2).measurable (continuous_pow 2).measurable
        have heq : (fun om ↦ (Yn n om * W ψ om - Y om * W ψ om) ^ 2) =
            fun om ↦ (Yn n om - Y om) ^ 2 * W ψ om ^ 2 := by ext om; ring
        rw [heq, hsq_ind.integral_fun_mul_eq_mul_integral
          ((((hYn_inf n).mono_exponent le_top).sub hY2).integrable_sq.aestronglyMeasurable)
          ((hJ.whiteNoise.memLp_two ψ).integrable_sq.aestronglyMeasurable)]
        have hW2 : ∫ om, W ψ om ^ 2 ∂μ = ∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure := by
          simpa [sq] using hJ.whiteNoise.integral_mul_eq ψ ψ hψ hψ
        rw [hW2, mul_comm]
      have h1_int : Integrable (fun om ↦
          2 * (J (fun z om ↦ ψ z * Y om) om - J (fun z om ↦ ψ z * Yn n om) om) ^ 2) μ :=
        (((hJ.isometry _ hpred).1.sub (hJ.isometry _ (hpred_n n)).1).integrable_sq).const_mul 2
      have h2_int : Integrable (fun om ↦
          2 * (Yn n om * W ψ om - Y om * W ψ om) ^ 2) μ :=
        ((((hYn_inf n).mul (hJ.whiteNoise.memLp_two ψ)).sub hYW_lp).integrable_sq).const_mul 2
      have hae_le : ∀ᵐ om ∂μ, (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2 ≤
          2 * (J (fun z om ↦ ψ z * Y om) om - J (fun z om ↦ ψ z * Yn n om) om) ^ 2 +
          2 * (Yn n om * W ψ om - Y om * W ψ om) ^ 2 := by
        filter_upwards [hae_n n] with om hom
        have h1' : J (fun z om ↦ ψ z * Yn n om) om = Yn n om * W ψ om := hom
        rw [h1']
        nlinarith [sq_nonneg ((J (fun z om ↦ ψ z * Y om) om - Yn n om * W ψ om) -
          (Yn n om * W ψ om - Y om * W ψ om))]
      calc ∫ om, (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2 ∂μ
          ≤ ∫ om, (2 * (J (fun z om ↦ ψ z * Y om) om - J (fun z om ↦ ψ z * Yn n om) om) ^ 2 +
              2 * (Yn n om * W ψ om - Y om * W ψ om) ^ 2) ∂μ :=
            integral_mono_ae (((hJ.isometry _ hpred).1.sub hYW_lp).integrable_sq)
              (h1_int.add h2_int) hae_le
        _ = 2 * (∫ om, (J (fun z om ↦ ψ z * Y om) om -
                J (fun z om ↦ ψ z * Yn n om) om) ^ 2 ∂μ) +
              2 * ∫ om, (Yn n om * W ψ om - Y om * W ψ om) ^ 2 ∂μ := by
            rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
        _ = 4 * (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure) *
              ∫ om, (Yn n om - Y om) ^ 2 ∂μ := by rw [hJdiff, hWdiff]; ring
    have hnn : 0 ≤ ∫ om, (J (fun z om ↦ ψ z * Y om) om - Y om * W ψ om) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have htend : Tendsto (fun n ↦ 4 * (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure) *
        ∫ om, (Yn n om - Y om) ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using hY_tend.const_mul (4 * ∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure)
    exact le_antisymm (ge_of_tendsto htend (.of_forall hle_n)) hnn
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (((hJ.isometry _ hpred).1.sub hYW_lp).integrable_sq)).mp hsq_zero
  exact hae.mono fun om hom ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hom)

/-- Strictly $(\mathcal{F}_0 \otimes \mathcal{B}(\mathbb{R}))$-measurable nonnegative modification
of a continuous $\mathcal{F}_0$-adapted nonnegative initial profile. -/
public theorem exists_jointlyMeasurable_nonneg_init {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z₀ : Ω → C(ℝ, ℝ)}
    (hZ₀_ad : ∀ x : ℝ, ∃ Y, Measurable[ℱ 0] Y ∧ (fun om ↦ Z₀ om x) =ᵐ[μ] Y)
    {C₀ c : ℝ}
    (hZ₀_bd : ∀ y : ℝ, MemLp (fun om ↦ Z₀ om y) 2 μ ∧
      ∫ om, Z₀ om y ^ 2 ∂μ ≤ C₀ * Real.exp (c * |y|))
    (hZ₀_nn : ∀ y : ℝ, ∀ᵐ om ∂μ, 0 ≤ Z₀ om y) :
    ∃ U₀ : Ω × ℝ → ℝ,
      @Measurable (Ω × ℝ) ℝ ((ℱ 0).prod inferInstance) inferInstance U₀ ∧
      (∀ p : Ω × ℝ, 0 ≤ U₀ p) ∧
      (∀ᵐ om ∂μ, ∀ x : ℝ, U₀ (om, x) = Z₀ om x) ∧
      (∀ y : ℝ, MemLp (fun om ↦ U₀ (om, y)) 2 μ ∧
        ∫ om, U₀ (om, y) ^ 2 ∂μ ≤ C₀ * Real.exp (c * |y|)) := by
  let q : ℕ × ℤ → ℝ := fun p ↦ (p.2 : ℝ) / (2 : ℝ) ^ p.1
  choose Y hYm hYae using fun p : ℕ × ℤ ↦ hZ₀_ad (q p)
  let U₀n : ℕ → Ω × ℝ → ℝ := fun n p ↦ max 0 (Y (n, ⌊(2 : ℝ) ^ n * p.2⌋) p.1)
  have hU₀n_m : ∀ n, @Measurable (Ω × ℝ) ℝ ((ℱ 0).prod inferInstance) inferInstance (U₀n n) := by
    intro n
    let g : Ω × ℤ → ℝ := fun r ↦ max 0 (Y (n, r.2) r.1)
    have hg : @Measurable (Ω × ℤ) ℝ ((ℱ 0).prod inferInstance) inferInstance g :=
      @measurable_from_prod_countable_helper Ω ℤ (ℱ 0) _ _ _ g fun k ↦
        ((continuous_const.max continuous_id).measurable.comp (hYm (n, k)))
    have hidx : @Measurable (Ω × ℝ) (Ω × ℤ) ((ℱ 0).prod inferInstance) ((ℱ 0).prod inferInstance)
        (fun p ↦ (p.1, ⌊(2 : ℝ) ^ n * p.2⌋)) := by
      have h1 := @measurable_fst Ω ℝ (ℱ 0) inferInstance
      have hc := @measurable_const ℝ (Ω × ℝ) inferInstance ((ℱ 0).prod inferInstance)
        ((2 : ℝ) ^ n)
      have h2 := measurable_int_floor.comp
        (hc.mul (@measurable_snd Ω ℝ (ℱ 0) inferInstance))
      exact h1.prodMk h2
    exact hg.comp hidx
  let U₀ : Ω × ℝ → ℝ := fun p ↦ (Filter.liminf (fun n ↦ ENNReal.ofReal (U₀n n p)) atTop).toReal
  have hU₀_m : @Measurable (Ω × ℝ) ℝ ((ℱ 0).prod inferInstance) inferInstance U₀ :=
    ENNReal.measurable_toReal.comp (@measurable_liminf_helper (Ω × ℝ) ((ℱ 0).prod inferInstance)
      (fun n p ↦ ENNReal.ofReal (U₀n n p)) fun n ↦ ENNReal.measurable_ofReal.comp (hU₀n_m n))
  have hU₀_nn : ∀ p, 0 ≤ U₀ p := fun _ ↦ ENNReal.toReal_nonneg
  have hae_all : ∀ᵐ om ∂μ, ∀ p : ℕ × ℤ, Z₀ om (q p) = Y p om ∧ 0 ≤ Z₀ om (q p) :=
    ae_all_iff.mpr fun p ↦ (hYae p).and (hZ₀_nn (q p))
  have hae_eq : ∀ᵐ om ∂μ, ∀ x : ℝ, U₀ (om, x) = Z₀ om x := by
    filter_upwards [hae_all] with om hom x
    have hq_tend : Tendsto (fun n : ℕ ↦ ((⌊(2 : ℝ) ^ n * x⌋ : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 x) := by
      have h2_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) h2_tend)
      rw [Real.norm_eq_abs]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : (⌊(2 : ℝ) ^ n * x⌋ : ℝ) ≤ (2 : ℝ) ^ n * x := Int.floor_le _
      have h2 : (2 : ℝ) ^ n * x - 1 < (⌊(2 : ℝ) ^ n * x⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * x)]
      have hle1 : (⌊(2 : ℝ) ^ n * x⌋ : ℝ) / (2 : ℝ) ^ n - x ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hpos]; linarith
      rw [abs_of_nonpos hle1, neg_sub, sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
      linarith
    have hval_tend : Tendsto (fun n : ℕ ↦ U₀n n (om, x)) atTop (𝓝 (Z₀ om x)) := by
      have hc : Tendsto (fun n : ℕ ↦ Z₀ om ((⌊(2 : ℝ) ^ n * x⌋ : ℝ) / (2 : ℝ) ^ n)) atTop
          (𝓝 (Z₀ om x)) := ((Z₀ om).continuous.tendsto x).comp hq_tend
      refine hc.congr fun n ↦ ?_
      have hp := hom (n, ⌊(2 : ℝ) ^ n * x⌋)
      dsimp only [U₀n, q] at hp ⊢
      rw [← hp.1, max_eq_right hp.2]
    have hZ_nn : 0 ≤ Z₀ om x :=
      ge_of_tendsto' hval_tend fun n ↦ le_max_left _ _
    have hof_tend : Tendsto (fun n ↦ ENNReal.ofReal (U₀n n (om, x))) atTop
        (𝓝 (ENNReal.ofReal (Z₀ om x))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hval_tend
    dsimp only [U₀]
    rw [hof_tend.liminf_eq, ENNReal.toReal_ofReal hZ_nn]
  refine ⟨U₀, hU₀_m, hU₀_nn, hae_eq, fun y ↦ ?_⟩
  have hae_y : (fun om ↦ U₀ (om, y)) =ᵐ[μ] fun om ↦ Z₀ om y := hae_eq.mono fun om hom ↦ hom y
  refine ⟨(hZ₀_bd y).1.ae_eq hae_y.symm, ?_⟩
  rw [integral_congr_ae (hae_y.mono fun om hom ↦ by dsimp only at hom; rw [hom])]
  exact (hZ₀_bd y).2

end WalshL2MulAndInit

/-! ### 4. Discrete Trotter Grid Definitions and Properties -/

section TrotterGrid

/-- Time step $\Delta t = T / (N + 1)$ of the level-$N$ Trotter splitting scheme. -/
@[expose] public noncomputable def trotterDt (T : ℝ) (N : ℕ) : ℝ := T / ((N : ℝ) + 1)

/-- Defining equation for `trotterDt`. -/
@[simp] public lemma trotterDt_def (T : ℝ) (N : ℕ) : trotterDt T N = T / ((N : ℝ) + 1) := rfl

/-- Spatial mesh width $h = \sqrt{\Delta t}$ of the level-$N$ Trotter splitting scheme. -/
@[expose] public noncomputable def trotterH (T : ℝ) (N : ℕ) : ℝ := √(trotterDt T N)

/-- Defining equation for `trotterH`. -/
@[simp] public lemma trotterH_def (T : ℝ) (N : ℕ) : trotterH T N = √(trotterDt T N) := rfl

/-- Discrete time grid point $t_k = k \Delta t$. -/
@[expose] public noncomputable def trotterTime (T : ℝ) (N : ℕ) (k : ℕ) : ℝ :=
  (k : ℝ) * trotterDt T N

/-- Defining equation for `trotterTime`. -/
@[simp] public lemma trotterTime_def (T : ℝ) (N : ℕ) (k : ℕ) :
    trotterTime T N k = (k : ℝ) * trotterDt T N := rfl

/-- Left endpoint $a_j = (j - (N + 1)) h$ of the $j$-th spatial cell. -/
@[expose] public noncomputable def trotterCellLeft (T : ℝ) (N : ℕ) (j : Fin (2 * (N + 1))) : ℝ :=
  ((j.val : ℝ) - ((N : ℝ) + 1)) * trotterH T N

/-- Defining equation for `trotterCellLeft`. -/
@[simp] public lemma trotterCellLeft_def (T : ℝ) (N : ℕ) (j : Fin (2 * (N + 1))) :
    trotterCellLeft T N j = ((j.val : ℝ) - ((N : ℝ) + 1)) * trotterH T N := rfl

/-- The $j$-th spatial cell $I_j = (a_j, a_j + h]$. -/
@[expose] public noncomputable def trotterCell (T : ℝ) (N : ℕ) (j : Fin (2 * (N + 1))) : Set ℝ :=
  Ioc (trotterCellLeft T N j) (trotterCellLeft T N j + trotterH T N)

/-- Defining equation for `trotterCell`. -/
@[simp] public lemma trotterCell_def (T : ℝ) (N : ℕ) (j : Fin (2 * (N + 1))) :
    trotterCell T N j = Ioc (trotterCellLeft T N j) (trotterCellLeft T N j + trotterH T N) := rfl

/-- Space-time indicator kernel $\mathbf{1}_{(t_k, t_{k+1}] \times I_j}$ of the $(k, j)$ cell. -/
@[expose] public noncomputable def trotterKernel (T : ℝ) (N : ℕ) (k : ℕ) (j : Fin (2 * (N + 1)))
    (z : ℝ × ℝ) : ℝ :=
  (Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j).indicator
    (fun _ ↦ (1 : ℝ)) z

/-- Defining equation for `trotterKernel`. -/
@[simp] public lemma trotterKernel_def (T : ℝ) (N : ℕ) (k : ℕ) (j : Fin (2 * (N + 1)))
    (z : ℝ × ℝ) :
    trotterKernel T N k j z =
      (Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j).indicator
        (fun _ ↦ (1 : ℝ)) z := rfl

/-- Cell noise variance parameter $\sigma^2 = \lambda^2 h = \lambda^2 \Delta t / h$. -/
@[expose] public noncomputable def trotterSigmaSq (lam T : ℝ) (N : ℕ) : ℝ :=
  lam ^ 2 * trotterH T N

/-- Defining equation for `trotterSigmaSq`. -/
@[simp] public lemma trotterSigmaSq_def (lam T : ℝ) (N : ℕ) :
    trotterSigmaSq lam T N = lam ^ 2 * trotterH T N := rfl

public lemma trotterDt_pos {T : ℝ} (hT : 0 < T) (N : ℕ) : 0 < trotterDt T N := by
  rw [trotterDt_def]; positivity

public lemma trotterH_pos {T : ℝ} (hT : 0 < T) (N : ℕ) : 0 < trotterH T N :=
  Real.sqrt_pos.mpr (trotterDt_pos hT N)

public lemma trotterH_sq {T : ℝ} (hT : 0 < T) (N : ℕ) : trotterH T N ^ 2 = trotterDt T N :=
  Real.sq_sqrt (trotterDt_pos hT N).le

public lemma trotterTime_zero (T : ℝ) (N : ℕ) : trotterTime T N 0 = 0 := by
  simp [trotterTime_def]

public lemma trotterTime_succ (T : ℝ) (N k : ℕ) :
    trotterTime T N (k + 1) = trotterTime T N k + trotterDt T N := by
  rw [trotterTime_def, trotterTime_def]; push_cast; ring

public lemma trotterTime_nonneg {T : ℝ} (hT : 0 < T) (N k : ℕ) : 0 ≤ trotterTime T N k := by
  rw [trotterTime_def]; exact mul_nonneg (Nat.cast_nonneg _) (trotterDt_pos hT N).le

public lemma trotterTime_le_T {T : ℝ} (hT : 0 < T) {N k : ℕ} (hk : k ≤ N + 1) :
    trotterTime T N k ≤ T := by
  rw [trotterTime_def, trotterDt_def]
  have hcast : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
  calc (k : ℝ) * (T / ((N : ℝ) + 1))
      ≤ ((N : ℝ) + 1) * (T / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = T := by field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]

public lemma trotterTime_sub {T : ℝ} (N m k : ℕ) (hkm : k ≤ m) :
    trotterTime T N m - trotterTime T N k = ((m - k : ℕ) : ℝ) * trotterDt T N := by
  rw [trotterTime_def, trotterTime_def, Nat.cast_sub hkm]; ring

public lemma trotterCell_pairwiseDisjoint {T : ℝ} (hT : 0 < T) (N : ℕ) :
    Pairwise fun j₁ j₂ : Fin (2 * (N + 1)) ↦
      Disjoint (trotterCell T N j₁) (trotterCell T N j₂) := by
  intro j₁ j₂ hne
  have hh := trotterH_pos hT N
  rw [Set.disjoint_left]
  intro y h1 h2
  rw [trotterCell_def, mem_Ioc] at h1 h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hle : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
    have hcmp : trotterCellLeft T N j₁ + trotterH T N ≤ trotterCellLeft T N j₂ := by
      rw [trotterCellLeft_def, trotterCellLeft_def]; nlinarith
    linarith
  · have hle : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hlt
    have hcmp : trotterCellLeft T N j₂ + trotterH T N ≤ trotterCellLeft T N j₁ := by
      rw [trotterCellLeft_def, trotterCellLeft_def]; nlinarith
    linarith

public lemma mem_iUnion_trotterCell_iff {T : ℝ} (hT : 0 < T) (N : ℕ) (y : ℝ) :
    (∃ j : Fin (2 * (N + 1)), y ∈ trotterCell T N j) ↔
      y ∈ Ioc (-(((N : ℝ) + 1) * trotterH T N)) (((N : ℝ) + 1) * trotterH T N) := by
  have hh := trotterH_pos hT N
  constructor
  · rintro ⟨j, hj⟩
    rw [trotterCell_def, mem_Ioc] at hj
    have hj1 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hj2 : (j.val : ℝ) + 1 ≤ 2 * ((N : ℝ) + 1) := by exact_mod_cast j.isLt
    rw [trotterCellLeft_def] at hj
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hy
    rw [mem_Ioc] at hy
    let u : ℝ := y / trotterH T N + ((N : ℝ) + 1)
    have hu_pos : 0 < u := by
      dsimp only [u]
      have hdiv : -((N : ℝ) + 1) < y / trotterH T N :=
        (lt_div_iff₀ hh).mpr (by linarith [hy.1])
      linarith
    have hu_le : u ≤ 2 * ((N : ℝ) + 1) := by
      dsimp only [u]
      have hdiv : y / trotterH T N ≤ (N : ℝ) + 1 := (div_le_iff₀ hh).mpr hy.2
      linarith
    let c : ℕ := ⌈u⌉₊
    have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have : u ≤ 0 := by simpa [c, h0] using Nat.le_ceil u
      linarith)
    have hc_le : c ≤ 2 * (N + 1) := Nat.ceil_le.mpr (by exact_mod_cast hu_le)
    refine ⟨⟨c - 1, by omega⟩, ?_⟩
    rw [trotterCell_def, trotterCellLeft_def, mem_Ioc]
    have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by simpa using Nat.cast_sub hc_pos
    have hlt1 : (c : ℝ) - 1 < u := by
      have h := Nat.ceil_lt_add_one (a := u) hu_pos.le
      have hnat : c - 1 < c := by omega
      by_contra hge
      have hle' : u ≤ ((c - 1 : ℕ) : ℝ) := by linarith
      have : c ≤ c - 1 := Nat.ceil_le.mpr hle'
      omega
    have hle2 : u ≤ (c : ℝ) := Nat.le_ceil u
    have h1 : (((c - 1 : ℕ) : ℝ) - ((N : ℝ) + 1)) * trotterH T N < y := by
      rw [hcast]
      have : (c : ℝ) - 1 - ((N : ℝ) + 1) < y / trotterH T N := by dsimp only [u] at hlt1; linarith
      exact (lt_div_iff₀ hh).mp this
    have h2 : y ≤ (((c - 1 : ℕ) : ℝ) - ((N : ℝ) + 1)) * trotterH T N + trotterH T N := by
      rw [hcast]
      have : y / trotterH T N ≤ (c : ℝ) - ((N : ℝ) + 1) := by dsimp only [u] at hle2; linarith
      have hmul := (div_le_iff₀ hh).mp this
      linarith
    exact ⟨h1, h2⟩

public lemma trotterKernel_eq_zero_of_notMem_Ioc {T : ℝ} (N k : ℕ) (j : Fin (2 * (N + 1)))
    {z : ℝ × ℝ} (hz : z.1 ∉ Ioc (trotterTime T N k) (trotterTime T N (k + 1))) :
    trotterKernel T N k j z = 0 := by
  have hn : z ∉ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j :=
    fun hm ↦ hz hm.1
  exact indicator_of_notMem hn _

public lemma trotterKernel_memLp (T : ℝ) (N k : ℕ) (j : Fin (2 * (N + 1))) :
    MemLp (trotterKernel T N k j) 2 posHalfLineSpaceTimeMeasure := by
  have hcell : MemLp ((trotterCell T N j).indicator fun _ : ℝ ↦ (1 : ℝ)) 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne)
  refine (memLp_two_rect_spaceTime (a := trotterTime T N k)
    (b := trotterTime T N (k + 1)) hcell).ae_eq (.of_forall fun z ↦ ?_)
  dsimp only [trotterKernel]
  by_cases h1 : z.1 ∈ Ioc (trotterTime T N k) (trotterTime T N (k + 1))
  · have h1' : trotterTime T N k < z.1 ∧ z.1 ≤ trotterTime T N (k + 1) := h1
    by_cases h2 : z.2 ∈ trotterCell T N j
    · simp only [h1', and_self, ↓reduceIte]
      rw [indicator_of_mem h2, indicator_of_mem (Set.mk_mem_prod h1 h2)]
    · have hn : z ∉ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j :=
        fun hm ↦ h2 hm.2
      simp only [h1', and_self, ↓reduceIte]
      rw [indicator_of_notMem h2, indicator_of_notMem hn]
  · have h1' : ¬(trotterTime T N k < z.1 ∧ z.1 ≤ trotterTime T N (k + 1)) := h1
    have hn : z ∉ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j :=
      fun hm ↦ h1 hm.1
    simp only [h1', ↓reduceIte]
    rw [indicator_of_notMem hn]

public lemma trotterKernel_integral_sq {T : ℝ} (hT : 0 < T) (N k : ℕ) (j : Fin (2 * (N + 1))) :
    ∫ z, trotterKernel T N k j z * trotterKernel T N k j z ∂posHalfLineSpaceTimeMeasure =
      trotterDt T N * trotterH T N := by
  have hdt := trotterDt_pos hT N
  have hh := trotterH_pos hT N
  have hfact : (fun z : ℝ × ℝ ↦ trotterKernel T N k j z * trotterKernel T N k j z) =
      fun z ↦ (Ioc (trotterTime T N k) (trotterTime T N (k + 1))).indicator (fun _ ↦ (1 : ℝ)) z.1 *
        (trotterCell T N j).indicator (fun _ ↦ (1 : ℝ)) z.2 := by
    ext z; dsimp only [trotterKernel]
    by_cases h1 : z.1 ∈ Ioc (trotterTime T N k) (trotterTime T N (k + 1))
    · by_cases h2 : z.2 ∈ trotterCell T N j
      · rw [indicator_of_mem (Set.mk_mem_prod h1 h2), indicator_of_mem h1, indicator_of_mem h2]
      · have hn : z ∉ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j :=
          fun hm ↦ h2 hm.2
        rw [indicator_of_notMem hn, indicator_of_notMem h2, mul_zero, mul_zero]
    · have hn : z ∉ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j :=
        fun hm ↦ h1 hm.1
      rw [indicator_of_notMem hn, indicator_of_notMem h1, zero_mul, zero_mul]
  rw [hfact, posHalfLineSpaceTimeMeasure_def, integral_prod_mul, trotterCell_def]
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
  have hsub : Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ⊆ Ioi (0 : ℝ) := fun s hs ↦
    lt_of_le_of_lt (trotterTime_nonneg hT N k) hs.1
  rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub, Real.volume_Ioc, trotterTime_succ, add_sub_cancel_left,
    ENNReal.toReal_ofReal hdt.le]
  rw [Measure.real_def, Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hh.le]

public lemma trotterKernel_mul_eq_zero_of_ne {T : ℝ} (hT : 0 < T) (N k : ℕ)
    {j₁ j₂ : Fin (2 * (N + 1))} (hne : j₁ ≠ j₂) (z : ℝ × ℝ) :
    trotterKernel T N k j₁ z * trotterKernel T N k j₂ z = 0 := by
  dsimp only [trotterKernel]
  by_cases h1 : z.2 ∈ trotterCell T N j₁
  · have h2 : z.2 ∉ trotterCell T N j₂ :=
      Set.disjoint_left.mp (trotterCell_pairwiseDisjoint hT N hne) h1
    have hn : z ∉ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j₂ :=
      fun hm ↦ h2 hm.2
    rw [indicator_of_notMem hn, mul_zero]
  · have hn : z ∉ Ioc (trotterTime T N k) (trotterTime T N (k + 1)) ×ˢ trotterCell T N j₁ :=
      fun hm ↦ h1 hm.2
    rw [indicator_of_notMem hn, zero_mul]

end TrotterGrid

end ProbabilityTheory
