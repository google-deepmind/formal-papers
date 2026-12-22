module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Order Holomorphicity, Order Derivatives, and Large-Order Asymptotics of Bessel Functions

This module develops the order-variable analytic theory and large-order asymptotics of the Bessel
functions of the first kind `Complex.besselJ` and `Real.besselJ`:

1. **Order holomorphicity and termwise `ν`-derivatives**: for any fixed `z ≠ 0`, `ν ↦ besselJ ν z`
   is entire (`Complex.differentiable_besselJ_order`, `Complex.analyticOnNhd_besselJ_order`), and
   for `x > 0`, `κ ↦ Real.besselJ κ x` is `ℝ`-analytic and differentiable, with termwise
   differentiated series `Complex.hasSum_deriv_order_besselJ` and
   `Real.hasSum_deriv_order_besselJ`.
2. **Explicit integer-order derivatives**: evaluations of `(Gamma ·)⁻¹` derivatives at `m + 1` and
   `-m` (`Complex.hasDerivAt_inv_Gamma_nat_add_one`, `Real.hasDerivAt_inv_Gamma_nat_add_one`,
   `Real.hasDerivAt_inv_Gamma_neg_nat`) yield explicit series for `∂_ν J_ν(z)|_{ν = ±k}` at
   natural orders `k : ℕ`.
3. **Integer factorial bound**: `Real.abs_besselJ_int_le_pow_div_factorial`, giving
   `|J_k(2 L)| ≤ L^{|k|} / |k|!` for all `k : ℤ` and `L ≥ 0`.
4. **Large-order asymptotics at fixed argument `2 * L` (`L > 0`)**: as `k : ℕ → ∞`, sharp
   `1 + O(1 / k)` and `1 + O(1 / log k)` relative asymptotics in both exact factorial ratio form
   and Stirling `(e L / k)^k` form for `J_k(2 L)`, `∂_κ J_κ(2 L)|_{κ = k}`, `J_{-k}(2 L)`, and
   `∂_κ J_κ(2 L)|_{κ = -k}`.

## Main declarations

* `Complex.differentiable_besselJ_order`, `Complex.analyticOnNhd_besselJ_order`,
  `Real.differentiable_besselJ_order`, `Real.analyticOnNhd_besselJ_order`.
* `Complex.hasSum_deriv_order_besselJ`, `Complex.hasSum_deriv_order_besselJ_natCast`,
  `Complex.hasSum_deriv_order_besselJ_neg_natCast`, `Real.hasSum_deriv_order_besselJ`,
  `Real.hasSum_deriv_order_besselJ_natCast`, `Real.hasSum_deriv_order_besselJ_neg_natCast`.
* `Real.abs_besselJ_int_le_pow_div_factorial`.
* `Real.isBigO_besselJ_natCast_div_pow_div_factorial_sub_one`,
  `Real.isBigO_besselJ_natCast_div_stirling_sub_one`,
  `Real.isBigO_deriv_order_besselJ_natCast_div_add_log`,
  `Real.isBigO_deriv_order_besselJ_natCast_sub_one`,
  `Real.isBigO_deriv_order_besselJ_natCast_stirling_sub_one`,
  `Real.isBigO_besselJ_neg_natCast_div_pow_div_factorial_sub_one`,
  `Real.isBigO_besselJ_neg_natCast_div_stirling_sub_one`,
  `Real.isBigO_deriv_order_besselJ_neg_natCast_sub_one`,
  `Real.isBigO_deriv_order_besselJ_neg_natCast_stirling_sub_one`.

## References

* Mattia Cafasso, Giulio Ruzza, *Integrable equations associated with the finite-temperature
  deformation of the discrete Bessel point process*, arXiv:2207.01421 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Asymptotics
open scoped Nat Topology Real

namespace Complex

private noncomputable def besselJOrderTerm (z : ℂ) (j : ℕ) (ν : ℂ) : ℂ :=
  (-1 : ℂ) ^ j * (z / 2) ^ (2 * (j : ℂ) + ν) / (j.factorial * Gamma (j + ν + 1))

private lemma besselJOrderTerm_eq (z : ℂ) (j : ℕ) (ν : ℂ) :
    besselJOrderTerm z j ν =
      ((-1 : ℂ) ^ j / (j.factorial : ℂ)) * (z / 2) ^ (2 * (j : ℂ) + ν) *
        (Gamma ((j : ℂ) + ν + 1))⁻¹ := by
  simp only [besselJOrderTerm]; ring

private lemma differentiable_besselJOrderTerm {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    Differentiable ℂ (besselJOrderTerm z j) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have heq : besselJOrderTerm z j = fun ν : ℂ ↦
      ((-1 : ℂ) ^ j / (j.factorial : ℂ)) * (z / 2) ^ (2 * (j : ℂ) + ν) *
        (Gamma ((j : ℂ) + ν + 1))⁻¹ :=
    funext (besselJOrderTerm_eq z j)
  rw [heq]
  refine ((differentiable_const _).mul ?_).mul ?_
  · exact (differentiable_const _ |>.add differentiable_id).const_cpow (Or.inl hz2)
  · exact differentiable_one_div_Gamma.comp ((differentiable_const _ |>.add differentiable_id).add
      (differentiable_const _))

private lemma hasDerivAt_besselJOrderTerm {z : ℂ} (hz : z ≠ 0) (j : ℕ) (ν : ℂ) :
    HasDerivAt (besselJOrderTerm z j)
      ((-1 : ℂ) ^ j * (z / 2) ^ (2 * (j : ℂ) + ν) / (j.factorial : ℂ) *
        (log (z / 2) * (Gamma ((j : ℂ) + ν + 1))⁻¹ +
          deriv (fun s : ℂ ↦ (Gamma s)⁻¹) ((j : ℂ) + ν + 1))) ν := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hp : HasDerivAt (fun w : ℂ ↦ (z / 2) ^ (2 * (j : ℂ) + w))
      ((z / 2) ^ (2 * (j : ℂ) + ν) * log (z / 2)) ν := by
    have h := ((hasDerivAt_id' ν).const_add (2 * (j : ℂ))).const_cpow (Or.inl hz2)
    simpa [mul_comm] using h
  have hg : HasDerivAt (fun w : ℂ ↦ (Gamma ((j : ℂ) + w + 1))⁻¹)
      (deriv (fun s : ℂ ↦ (Gamma s)⁻¹) ((j : ℂ) + ν + 1)) ν := by
    have h1 := ((differentiable_one_div_Gamma ((j : ℂ) + ν + 1)).hasDerivAt).comp ν
      (((hasDerivAt_id' ν).const_add (j : ℂ)).add_const 1)
    simpa [Function.comp_def] using h1
  have heq : besselJOrderTerm z j = fun w : ℂ ↦
      ((-1 : ℂ) ^ j / (j.factorial : ℂ)) * ((z / 2) ^ (2 * (j : ℂ) + w) *
        (Gamma ((j : ℂ) + w + 1))⁻¹) := by
    ext w; rw [besselJOrderTerm_eq]; ring
  rw [heq]
  refine ((hp.mul hg).const_mul _).congr_deriv ?_
  ring

private lemma exists_summable_bound_besselJOrderTerm {z : ℂ} (hz : z ≠ 0) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (j : ℕ) (ν : ℂ), ν ∈ Metric.ball 0 R →
      ‖besselJOrderTerm z j ν‖ ≤ u j := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set N : ℕ := ⌈max R 0⌉₊ + 1
  have hN_max : max R 0 ≤ (N : ℝ) :=
    (Nat.le_ceil (max R 0)).trans (by exact_mod_cast Nat.le_succ ⌈max R 0⌉₊)
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (max R 0)) := isCompact_closedBall 0 (max R 0)
  have hne : (Metric.closedBall (0 : ℂ) (max R 0)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  obtain ⟨ν₀, -, hC₀⟩ := hcomp.exists_isMaxOn hne
    (show Continuous (fun ν : ℂ ↦ ‖(Gamma ((N : ℂ) + ν + 1))⁻¹‖) from
      (differentiable_one_div_Gamma.continuous.comp
        ((continuous_const.add continuous_id).add continuous_const)).norm).continuousOn
  set C₀ : ℝ := ‖(Gamma ((N : ℂ) + ν₀ + 1))⁻¹‖
  have hM : ∀ j : ℕ, ∃ M : ℝ, ∀ ν ∈ Metric.closedBall (0 : ℂ) (max R 0),
      ‖besselJOrderTerm z j ν‖ ≤ M := by
    intro j
    obtain ⟨w, -, hw⟩ := hcomp.exists_isMaxOn hne
      ((differentiable_besselJOrderTerm hz j).continuous.norm.continuousOn)
    exact ⟨‖besselJOrderTerm z j w‖, fun ν hν ↦ hw hν⟩
  choose M hM_spec using hM
  set E : ℝ := Real.exp (max R 0 * ‖log (z / 2)‖)
  set K : ℝ := C₀ * E
  refine ⟨fun j ↦ (if j < N then max (M j) 0 else 0) + K * (‖z / 2‖ ^ 2) ^ j / j.factorial,
    ?_, fun j ν hν ↦ ?_⟩
  · refine Summable.add ?_ ?_
    · refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      simp [not_lt.mpr hj]
    · simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (‖z / 2‖ ^ 2)).mul_left K
  · have hν_mem : ν ∈ Metric.closedBall (0 : ℂ) (max R 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hν
      exact hν.le.trans (le_max_left R 0)
    by_cases hj : j < N
    · have hK : 0 ≤ K * (‖z / 2‖ ^ 2) ^ j / j.factorial := by positivity
      calc ‖besselJOrderTerm z j ν‖
          ≤ M j := hM_spec j ν hν_mem
        _ ≤ max (M j) 0 := le_max_left _ _
        _ ≤ (if j < N then max (M j) 0 else 0) + K * (‖z / 2‖ ^ 2) ^ j / j.factorial := by
          simp only [hj, ↓reduceIte]; linarith
    · push Not at hj
      have hν_norm : ‖ν‖ ≤ max R 0 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hν_mem
      have hre : 1 ≤ ((N : ℂ) + ν + 1).re := by
        simp only [add_re, natCast_re, one_re]
        linarith [neg_le_of_abs_le ((abs_re_le_norm ν).trans hν_norm), hN_max]
      have hgam_le : ‖(Gamma ((j : ℂ) + ν + 1))⁻¹‖ ≤ C₀ := by
        have hshift : (j : ℂ) + ν + 1 = ((N : ℂ) + ν + 1) + ((j - N : ℕ) : ℂ) := by
          push_cast [hj]; ring
        rw [hshift]
        refine (norm_inv_Gamma_add_natCast_le hre (j - N)).trans ?_
        have hfac1 : (1 : ℝ) ≤ ((j - N).factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
        exact (div_le_self (norm_nonneg _) hfac1).trans (hC₀ hν_mem)
      have hpow_eq : (z / 2) ^ (2 * (j : ℂ) + ν) = (z / 2) ^ (2 * j) * (z / 2) ^ ν := by
        rw [cpow_add _ _ hz2, show 2 * (j : ℂ) = ((2 * j : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
      have hcpow_le : ‖(z / 2) ^ ν‖ ≤ E := by
        rw [cpow_def_of_ne_zero hz2, norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (log (z / 2) * ν).re
            ≤ ‖log (z / 2) * ν‖ := re_le_norm _
          _ = ‖ν‖ * ‖log (z / 2)‖ := by rw [norm_mul, mul_comm]
          _ ≤ max R 0 * ‖log (z / 2)‖ := by gcongr
      rw [besselJOrderTerm_eq, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        one_div, norm_inv, Complex.norm_natCast, hpow_eq, norm_mul, norm_pow, pow_mul]
      have hmain : (j.factorial : ℝ)⁻¹ * ((‖z / 2‖ ^ 2) ^ j * ‖(z / 2) ^ ν‖) *
          ‖(Gamma ((j : ℂ) + ν + 1))⁻¹‖ ≤ K * (‖z / 2‖ ^ 2) ^ j / j.factorial := by
        calc (j.factorial : ℝ)⁻¹ * ((‖z / 2‖ ^ 2) ^ j * ‖(z / 2) ^ ν‖) *
              ‖(Gamma ((j : ℂ) + ν + 1))⁻¹‖
            ≤ (j.factorial : ℝ)⁻¹ * ((‖z / 2‖ ^ 2) ^ j * E) * C₀ := by gcongr
          _ = K * (‖z / 2‖ ^ 2) ^ j / j.factorial := by simp only [K]; ring
      dsimp only
      simp only [not_lt.mpr hj, ↓reduceIte, zero_add]
      simpa [norm_inv] using hmain

/-- For every fixed `z ≠ 0`, `ν ↦ Complex.besselJ ν z` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_besselJ_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν : ℂ ↦ besselJ ν z) := by
  intro ν₀
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound_besselJOrderTerm hz (‖ν₀‖ + 1)
  have hev : (fun ν : ℂ ↦ besselJ ν z) = fun ν ↦ ∑' j : ℕ, besselJOrderTerm z j ν :=
    funext fun ν ↦ (hasSum_besselJ ν z).tsum_eq.symm
  rw [hev]
  have hd := differentiableOn_tsum_of_summable_norm hu
    (fun j ↦ (differentiable_besselJOrderTerm hz j).differentiableOn) Metric.isOpen_ball hbound
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- For every fixed `z ≠ 0`, `ν ↦ Complex.besselJ ν z` is complex analytic on `Set.univ`. -/
@[fun_prop]
theorem analyticOnNhd_besselJ_order {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ besselJ ν z) univ :=
  analyticOnNhd_univ_iff_differentiable.mpr (differentiable_besselJ_order hz)

/-- Derivative of `s ↦ (Complex.Gamma s)⁻¹` at `m + 1` (`m : ℕ`). -/
theorem hasDerivAt_inv_Gamma_nat_add_one (m : ℕ) :
    HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹)
      (((Real.eulerMascheroniConstant - harmonic m : ℝ) / m.factorial : ℝ) : ℂ)
      ((m : ℂ) + 1) := by
  have hG := hasDerivAt_Gamma_nat m
  have hGne : Gamma ((m : ℂ) + 1) ≠ 0 := by
    rw [show (m : ℂ) + 1 = ((m : ℕ) : ℂ) + 1 by rfl, Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
  refine (hG.inv hGne).congr_deriv ?_
  rw [show (m : ℂ) + 1 = ((m : ℕ) : ℂ) + 1 by rfl, Gamma_nat_eq_factorial]
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  push_cast; field_simp [hm]; ring

/-- Termwise `ν`-derivative series of `Complex.besselJ ν z` for `z ≠ 0`. -/
theorem hasSum_deriv_order_besselJ {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    HasSum (fun j : ℕ ↦
        (-1 : ℂ) ^ j * (z / 2) ^ (2 * (j : ℂ) + ν) / (j.factorial : ℂ) *
          (log (z / 2) * (Gamma ((j : ℂ) + ν + 1))⁻¹ +
            deriv (fun s : ℂ ↦ (Gamma s)⁻¹) ((j : ℂ) + ν + 1)))
      (deriv (fun κ : ℂ ↦ besselJ κ z) ν) := by
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound_besselJOrderTerm hz (‖ν‖ + 1)
  have hev : (fun κ : ℂ ↦ besselJ κ z) = fun κ ↦ ∑' j : ℕ, besselJOrderTerm z j κ :=
    funext fun κ ↦ (hasSum_besselJ κ z).tsum_eq.symm
  rw [hev]
  have hs := hasSum_deriv_of_summable_norm hu
    (fun j ↦ (differentiable_besselJOrderTerm hz j).differentiableOn) Metric.isOpen_ball hbound
    (by simp : ν ∈ Metric.ball 0 (‖ν‖ + 1))
  exact hs.congr_fun fun j ↦ (hasDerivAt_besselJOrderTerm hz j ν).deriv.symm

/-- Termwise `ν`-derivative series of `Complex.besselJ ν z` at integer order `k : ℕ` (`z ≠ 0`). -/
theorem hasSum_deriv_order_besselJ_natCast {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    HasSum (fun j : ℕ ↦
        (-1 : ℂ) ^ j * (z / 2) ^ (2 * j + k) / ((j.factorial : ℂ) * (j + k).factorial) *
          (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + k)))
      (deriv (fun κ : ℂ ↦ besselJ κ z) k) := by
  refine (hasSum_deriv_order_besselJ hz k).congr_fun fun j ↦ ?_
  have hpow : (z / 2) ^ (2 * (j : ℂ) + k) = (z / 2) ^ (2 * j + k) := by
    rw [show 2 * (j : ℂ) + k = ((2 * j + k : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
  have hgam : Gamma ((j : ℂ) + k + 1) = ((j + k).factorial : ℂ) := by
    rw [show (j : ℂ) + k + 1 = ((j + k : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  have hderiv : deriv (fun s : ℂ ↦ (Gamma s)⁻¹) ((j : ℂ) + k + 1) =
      (((Real.eulerMascheroniConstant - harmonic (j + k) : ℝ) / (j + k).factorial : ℝ) : ℂ) := by
    rw [show (j : ℂ) + k + 1 = ((j + k : ℕ) : ℂ) + 1 by push_cast; ring]
    exact (hasDerivAt_inv_Gamma_nat_add_one (j + k)).deriv
  rw [hpow, hgam, hderiv]
  push_cast; ring

/-- Termwise `ν`-derivative series of `Complex.besselJ ν z` at negative integer order `-(k : ℕ)`
(`z ≠ 0`), separating the singular `j < k` polynomial part from the `j ≥ k` series. -/
theorem hasSum_deriv_order_besselJ_neg_natCast {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    HasSum (fun m : ℕ ↦
        (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + k) / ((m.factorial : ℂ) * (m + k).factorial) *
          (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic m))
      ((-1 : ℂ) ^ k * deriv (fun κ : ℂ ↦ besselJ κ z) (-(k : ℂ)) +
        ∑ j ∈ Finset.range k,
          ((k - 1 - j).factorial : ℂ) / (j.factorial : ℂ) * (z / 2) ^ (2 * (j : ℤ) - k)) := by
  have h0 := (hasSum_deriv_order_besselJ hz (-(k : ℂ))).mul_left ((-1 : ℂ) ^ k)
  rw [← hasSum_nat_add_iff' k] at h0
  have hfin : ∑ j ∈ Finset.range k,
      (-1 : ℂ) ^ k * ((-1 : ℂ) ^ j * (z / 2) ^ (2 * (j : ℂ) + -(k : ℂ)) / (j.factorial : ℂ) *
        (log (z / 2) * (Gamma ((j : ℂ) + -(k : ℂ) + 1))⁻¹ +
          deriv (fun s : ℂ ↦ (Gamma s)⁻¹) ((j : ℂ) + -(k : ℂ) + 1))) =
      -∑ j ∈ Finset.range k,
        ((k - 1 - j).factorial : ℂ) / (j.factorial : ℂ) * (z / 2) ^ (2 * (j : ℤ) - k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have h1 : (j : ℂ) + -(k : ℂ) + 1 = -((k - 1 - j : ℕ) : ℂ) := by
      have hjk : j + 1 ≤ k := hj
      have hnat : k = (k - 1 - j) + j + 1 := by omega
      conv_lhs => rw [hnat]
      push_cast; ring
    have hpow : (z / 2) ^ (2 * (j : ℂ) + -(k : ℂ)) = (z / 2) ^ (2 * (j : ℤ) - k) := by
      rw [show 2 * (j : ℂ) + -(k : ℂ) = ((2 * (j : ℤ) - k : ℤ) : ℂ) by push_cast; ring,
        cpow_intCast]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k - 1 - j) = -1 := by
      rw [← pow_add, ← pow_add, show k + j + (k - 1 - j) = 2 * k - 1 by omega]
      have hk1 : 1 ≤ k := by omega
      have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
      exact hodd.neg_one_pow
    rw [h1, Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_add,
      (hasDerivAt_inv_Gamma_neg_nat (k - 1 - j)).deriv, hpow]
    linear_combination (-((k - 1 - j).factorial : ℂ) / (j.factorial : ℂ) *
      (z / 2) ^ (2 * (j : ℤ) - k)) * hsign.symm
  rw [hfin, sub_neg_eq_add] at h0
  refine h0.congr_fun fun m ↦ ?_
  have h1 : ((m + k : ℕ) : ℂ) + -(k : ℂ) + 1 = ((m : ℕ) : ℂ) + 1 := by push_cast; ring
  have hpow : (z / 2) ^ (2 * ((m + k : ℕ) : ℂ) + -(k : ℂ)) = (z / 2) ^ (2 * m + k) := by
    rw [show 2 * ((m + k : ℕ) : ℂ) + -(k : ℂ) = ((2 * m + k : ℕ) : ℂ) by push_cast; ring,
      cpow_natCast]
  have hgam : Gamma (((m : ℕ) : ℂ) + 1) = (m.factorial : ℂ) := by
    simpa using Gamma_nat_eq_factorial m
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (m + k) = (-1 : ℂ) ^ m := by
    rw [← pow_add, show k + (m + k) = m + 2 * k by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  rw [h1, hgam, (hasDerivAt_inv_Gamma_nat_add_one m).deriv, hpow]
  push_cast
  have hleft : (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (m + k) * (z / 2) ^ (2 * m + k) /
      ((m + k).factorial : ℂ) *
      (log (z / 2) * (m.factorial : ℂ)⁻¹ +
        ((Real.eulerMascheroniConstant : ℂ) - harmonic m) / (m.factorial : ℂ))) =
      ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (m + k)) * (z / 2) ^ (2 * m + k) /
        ((m.factorial : ℂ) * (m + k).factorial) *
        (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic m) := by ring
  rw [hleft, hsign]

end Complex

namespace Real

/-! ### Real-order holomorphicity, derivatives, and factorial bound for `Real.besselJ` -/

/-- For every fixed `x > 0`, `κ ↦ Real.besselJ κ x` is `ℝ`-analytic on `Set.univ`. -/
@[fun_prop]
theorem analyticOnNhd_besselJ_order {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℝ (fun κ : ℝ ↦ besselJ κ x) univ := by
  have heq : (fun κ : ℝ ↦ besselJ κ x) =
      fun κ : ℝ ↦ Complex.reCLM (Complex.besselJ (κ : ℂ) (x : ℂ)) :=
    funext fun κ ↦ besselJ_eq_re κ x
  rw [heq]
  have hC := Complex.analyticOnNhd_besselJ_order (Complex.ofReal_ne_zero.mpr hx.ne')
  intro κ _
  exact (Complex.reCLM.analyticAt _).comp
    (((hC (κ : ℂ) (mem_univ _)).restrictScalars).comp (Complex.ofRealCLM.analyticAt κ))

/-- For every fixed `x > 0`, `κ ↦ Real.besselJ κ x` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_besselJ_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℝ (fun κ : ℝ ↦ besselJ κ x) :=
  differentiableOn_univ.mp (analyticOnNhd_besselJ_order hx).differentiableOn

/-- Compatibility of real and complex order derivatives of `besselJ` for `x > 0`. -/
theorem deriv_besselJ_order_ofReal {x : ℝ} (hx : 0 < x) (κ : ℝ) :
    ((deriv (fun t : ℝ ↦ besselJ t x) κ : ℝ) : ℂ) =
      deriv (fun ν : ℂ ↦ Complex.besselJ ν (x : ℂ)) κ := by
  have hc := ((Complex.differentiable_besselJ_order (Complex.ofReal_ne_zero.mpr hx.ne')
    (κ : ℂ)).hasDerivAt.comp_ofReal)
  have hr := ((differentiable_besselJ_order hx κ).hasDerivAt.ofReal_comp)
  have heq : (fun t : ℝ ↦ Complex.besselJ (t : ℂ) (x : ℂ)) = fun t : ℝ ↦ (besselJ t x : ℂ) :=
    funext fun t ↦ (ofReal_besselJ_of_pos t hx).symm
  rw [heq] at hc
  exact (hc.unique hr).symm

/-- Derivative of `s ↦ (Real.Gamma s)⁻¹` at `m + 1` (`m : ℕ`). -/
theorem hasDerivAt_inv_Gamma_nat_add_one (m : ℕ) :
    HasDerivAt (fun s : ℝ ↦ (Gamma s)⁻¹) ((eulerMascheroniConstant - harmonic m) / m.factorial)
      ((m : ℝ) + 1) := by
  have hG := hasDerivAt_Gamma_nat m
  have hGne : Gamma ((m : ℝ) + 1) ≠ 0 := by
    rw [show (m : ℝ) + 1 = ((m : ℕ) : ℝ) + 1 by rfl, Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
  refine (hG.inv hGne).congr_deriv ?_
  rw [show (m : ℝ) + 1 = ((m : ℕ) : ℝ) + 1 by rfl, Gamma_nat_eq_factorial]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hm]; ring

/-- Derivative of `s ↦ (Real.Gamma s)⁻¹` at `-m` (`m : ℕ`). -/
theorem hasDerivAt_inv_Gamma_neg_nat (m : ℕ) :
    HasDerivAt (fun s : ℝ ↦ (Gamma s)⁻¹) ((-1 : ℝ) ^ m * m.factorial) (-(m : ℝ)) := by
  have hC := Complex.hasDerivAt_inv_Gamma_neg_nat m
  rw [show -(m : ℂ) = ((-(m : ℝ) : ℝ) : ℂ) by push_cast; rfl] at hC
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (-(m : ℝ)) hC.comp_ofReal
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp [Complex.reCLM_apply]
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
  · simp only [Complex.reCLM_apply]
    norm_cast

/-- Termwise `κ`-derivative series of `Real.besselJ κ x` for `x > 0`. -/
theorem hasSum_deriv_order_besselJ {x : ℝ} (hx : 0 < x) (κ : ℝ) :
    HasSum (fun j : ℕ ↦
        (-1 : ℝ) ^ j * (x / 2) ^ (2 * (j : ℝ) + κ) / (j.factorial : ℝ) *
          (log (x / 2) * (Gamma ((j : ℝ) + κ + 1))⁻¹ +
            deriv (fun s : ℝ ↦ (Gamma s)⁻¹) ((j : ℝ) + κ + 1)))
      (deriv (fun t : ℝ ↦ besselJ t x) κ) := by
  have hc := Complex.hasSum_re (Complex.hasSum_deriv_order_besselJ
    (Complex.ofReal_ne_zero.mpr hx.ne') (κ : ℂ))
  rw [← deriv_besselJ_order_ofReal hx κ, Complex.ofReal_re] at hc
  refine hc.congr_fun fun j ↦ ?_
  have hlog : Complex.log ((x : ℂ) / 2) = (log (x / 2) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_log (half_pos hx).le]
  have hpow : ((x : ℂ) / 2) ^ (2 * (j : ℂ) + (κ : ℂ)) =
      (((x / 2) ^ (2 * (j : ℝ) + κ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_cpow (half_pos hx).le]
  have hgam : (Complex.Gamma ((j : ℂ) + (κ : ℂ) + 1))⁻¹ =
      (((Gamma ((j : ℝ) + κ + 1))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add,
      Complex.Gamma_ofReal, Complex.ofReal_inv]
  have hderiv : deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) ((j : ℂ) + (κ : ℂ) + 1) =
      ((deriv (fun s : ℝ ↦ (Gamma s)⁻¹) ((j : ℝ) + κ + 1) : ℝ) : ℂ) := by
    set s₀ : ℝ := (j : ℝ) + κ + 1
    have hdiff0 := (Complex.differentiable_one_div_Gamma (s₀ : ℂ)).hasDerivAt
    have hdiff : HasDerivAt (fun t : ℝ ↦ ((Gamma t)⁻¹ : ℂ))
        (deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (s₀ : ℂ)) s₀ := by
      refine hdiff0.comp_ofReal.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← Complex.ofReal_inv, Complex.Gamma_ofReal, Complex.ofReal_inv]
    have hre : HasDerivAt (fun t : ℝ ↦ (Gamma t)⁻¹)
        (deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (s₀ : ℂ)).re s₀ := by
      simpa [Function.comp_def, Complex.reCLM_apply] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ hdiff
    have him : (deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (s₀ : ℂ)).im = 0 := by
      have him1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
          (deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (s₀ : ℂ)).im s₀ := by
        simpa [Function.comp_def, Complex.imCLM_apply] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ hdiff
      exact (him1.unique (hasDerivAt_const s₀ (0 : ℝ)))
    rw [show (j : ℂ) + (κ : ℂ) + 1 = (s₀ : ℂ) by push_cast [s₀]; rfl]
    exact Complex.ext (by simp [← hre.deriv]) (by simpa using him)
  rw [hlog, hpow, hgam, hderiv]
  norm_cast

/-- Termwise `κ`-derivative series of `Real.besselJ κ x` at natural order `k : ℕ` (`x > 0`). -/
theorem hasSum_deriv_order_besselJ_natCast {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasSum (fun j : ℕ ↦
        (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + k) / ((j.factorial : ℝ) * (j + k).factorial) *
          (log (x / 2) + eulerMascheroniConstant - harmonic (j + k)))
      (deriv (fun t : ℝ ↦ besselJ t x) k) := by
  have hc := Complex.hasSum_re (Complex.hasSum_deriv_order_besselJ_natCast
    (Complex.ofReal_ne_zero.mpr hx.ne') k)
  have hdk : deriv (fun κ : ℂ ↦ Complex.besselJ κ (x : ℂ)) (k : ℂ) =
      ((deriv (fun t : ℝ ↦ besselJ t x) (k : ℝ) : ℝ) : ℂ) := by
    simpa using (deriv_besselJ_order_ofReal hx (k : ℝ)).symm
  rw [hdk, Complex.ofReal_re] at hc
  refine hc.congr_fun fun j ↦ ?_
  have hlog : Complex.log ((x : ℂ) / 2) = (log (x / 2) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_log (half_pos hx).le]
  rw [hlog]; norm_cast

/-- Termwise `κ`-derivative series of `Real.besselJ κ x` at negative integer order `-(k : ℕ)`
(`x > 0`), separating the singular `j < k` polynomial sum from the `j ≥ k` series. -/
theorem hasSum_deriv_order_besselJ_neg_natCast {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasSum (fun m : ℕ ↦
        (-1 : ℝ) ^ m * (x / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * (m + k).factorial) *
          (log (x / 2) + eulerMascheroniConstant - harmonic m))
      ((-1 : ℝ) ^ k * deriv (fun t : ℝ ↦ besselJ t x) (-(k : ℝ)) +
        ∑ j ∈ Finset.range k,
          ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (x / 2) ^ (2 * (j : ℤ) - k)) := by
  have hc := Complex.hasSum_re (Complex.hasSum_deriv_order_besselJ_neg_natCast
    (Complex.ofReal_ne_zero.mpr hx.ne') k)
  have hdk : deriv (fun ν : ℂ ↦ Complex.besselJ ν (x : ℂ)) (-(k : ℂ)) =
      ((deriv (fun t : ℝ ↦ besselJ t x) (-(k : ℝ)) : ℝ) : ℂ) := by
    simpa using (deriv_besselJ_order_ofReal hx (-(k : ℝ))).symm
  have hlog : Complex.log ((x : ℂ) / 2) = (log (x / 2) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_log (half_pos hx).le]
  rw [hdk] at hc
  have hre : ((-1 : ℂ) ^ k * ((deriv (fun t : ℝ ↦ besselJ t x) (-(k : ℝ)) : ℝ) : ℂ) +
      ∑ j ∈ Finset.range k, ((k - 1 - j).factorial : ℂ) / (j.factorial : ℂ) *
        ((x : ℂ) / 2) ^ (2 * (j : ℤ) - k)).re =
      (-1 : ℝ) ^ k * deriv (fun t : ℝ ↦ besselJ t x) (-(k : ℝ)) +
        ∑ j ∈ Finset.range k,
          ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (x / 2) ^ (2 * (j : ℤ) - k) := by
    rw [Complex.add_re, Complex.re_sum]
    have h1 : ((-1 : ℂ) ^ k * ((deriv (fun t : ℝ ↦ besselJ t x) (-(k : ℝ)) : ℝ) : ℂ)).re =
        (-1 : ℝ) ^ k * deriv (fun t : ℝ ↦ besselJ t x) (-(k : ℝ)) := by norm_cast
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (((k - 1 - j).factorial : ℂ) / (j.factorial : ℂ) *
        ((x : ℂ) / 2) ^ (2 * (j : ℤ) - k)) =
      ((((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (x / 2) ^ (2 * (j : ℤ) - k) : ℝ) : ℂ)
      by push_cast; rfl, Complex.ofReal_re]
  rw [hre] at hc
  refine hc.congr_fun fun m ↦ ?_
  rw [hlog]; norm_cast

/-- **Integer factorial bound**: `|J_k(2 L)| ≤ L^{|k|} / |k|!` for all `k : ℤ` and `L ≥ 0`. -/
theorem abs_besselJ_int_le_pow_div_factorial (k : ℤ) {L : ℝ} (hL : 0 ≤ L) :
    |besselJ (k : ℝ) (2 * L)| ≤ L ^ k.natAbs / (k.natAbs.factorial : ℝ) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]
  · have h2L : 0 < 2 * L := mul_pos two_pos hL_pos
    have hnat : |besselJ (k : ℝ) (2 * L)| = |besselJ (k.natAbs : ℝ) (2 * L)| := by
      rcases Int.natAbs_eq k with hk | hk
      · conv_lhs => rw [hk, Int.cast_natCast]
      · have hk' : (k : ℝ) = ((-(k.natAbs : ℤ) : ℤ) : ℝ) := by
          conv_lhs => rw [hk, Int.cast_neg, Int.cast_natCast]
          norm_cast
        rw [hk', besselJ_neg_int (k.natAbs : ℤ) (2 * L), abs_mul, abs_zpow, abs_neg, abs_one,
          one_zpow, one_mul, Int.cast_natCast]
    rw [hnat]
    have h := abs_besselJ_le_div_Gamma (ν := (k.natAbs : ℝ)) (x := 2 * L)
      (by linarith [k.natAbs.cast_nonneg (α := ℝ)]) h2L
    rw [mul_div_cancel_left₀ _ two_ne_zero, rpow_natCast,
      show (k.natAbs : ℝ) + 1 = ((k.natAbs : ℕ) : ℝ) + 1 by rfl, Gamma_nat_eq_factorial] at h
    exact h

/-! ### Large-order asymptotics of `Real.besselJ` and its order derivative at `2 * L` -/

private lemma harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  have hrat : harmonic n ≤ (n : ℚ) := by
    rw [harmonic]
    calc ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℚ)⁻¹
        ≤ ∑ _ ∈ Finset.range n, (1 : ℚ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ i.zero_le)
      _ = n := by simp
  exact_mod_cast hrat

private lemma harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  have hrat : (0 : ℚ) ≤ harmonic n := by
    rw [harmonic]
    exact Finset.sum_nonneg fun i _ ↦ by positivity
  exact_mod_cast hrat

private lemma isBigO_rel_comp {a b c ε : ℕ → ℝ}
    (hab : (fun k ↦ a k / b k - 1) =O[atTop] ε)
    (hbc : (fun k ↦ b k / c k - 1) =O[atTop] ε)
    (hε : ε =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hb : ∀ᶠ k in atTop, b k ≠ 0) :
    (fun k ↦ a k / c k - 1) =O[atTop] ε := by
  have hbc1 : (fun k ↦ b k / c k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [sub_add_cancel] using (hbc.trans hε).add (isBigO_refl (fun _ : ℕ ↦ (1 : ℝ)) atTop)
  have hmul : (fun k ↦ (a k / b k - 1) * (b k / c k) + (b k / c k - 1)) =O[atTop] ε :=
    ((hab.mul hbc1).congr_right fun _ ↦ mul_one _).add hbc
  refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hb] with k hbk
  rw [sub_mul, one_mul, div_mul_div_cancel₀ hbk]
  ring

private lemma factorial_div_stirling_eq {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) / (√(2 * π * k) * (k / exp 1) ^ k) = Stirling.stirlingSeq k / √π := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Stirling.stirlingSeq, show 2 * π * (k : ℝ) = π * (2 * k) by ring, sqrt_mul pi_pos.le]
  have h2k : √(2 * (k : ℝ)) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hpow : (k / exp 1) ^ k ≠ 0 := by positivity
  field_simp [h2k, hpi, hpow]

private lemma stirlingSeq_div_sqrt_pi_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ Stirling.stirlingSeq k / √π ∧ Stirling.stirlingSeq k / √π - 1 ≤ 1 / (6 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : log √π ≤ log (Stirling.stirlingSeq k) :=
    log_le_log (sqrt_pos.mpr pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (Nat.ne_of_gt hk))
  have hstep (j : ℕ) :
      log (Stirling.stirlingSeq (k + j)) - log (Stirling.stirlingSeq (k + (j + 1))) ≤
        1 / (12 * ((k + j : ℕ) : ℝ)) - 1 / (12 * ((k + (j + 1) : ℕ) : ℝ)) := by
    have h1 := Stirling.log_stirlingSeq_sdiff_le (k + j)
    have hkj : (0 : ℝ) < ((k + j : ℕ) : ℝ) := by positivity
    rw [show k + (j + 1) = k + j + 1 by omega]
    refine h1.trans_eq ?_
    push_cast; field_simp; ring
  have hsum (m : ℕ) :
      log (Stirling.stirlingSeq k) - log (Stirling.stirlingSeq (k + m)) ≤
        1 / (12 * k) - 1 / (12 * ((k + m : ℕ) : ℝ)) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.range m) ↦ hstep j
    rw [Finset.sum_range_sub' (fun j ↦ log (Stirling.stirlingSeq (k + j))) m,
      Finset.sum_range_sub' (fun j ↦ 1 / (12 * ((k + j : ℕ) : ℝ))) m] at h
    simpa using h
  have hlim :
      Tendsto (fun m : ℕ ↦ log (Stirling.stirlingSeq k) - log (Stirling.stirlingSeq (k + m)))
        atTop (𝓝 (log (Stirling.stirlingSeq k) - log √π)) := by
    refine tendsto_const_nhds.sub ?_
    have hlog : Tendsto (fun m : ℕ ↦ log (Stirling.stirlingSeq m)) atTop (𝓝 (log √π)) :=
      (continuousAt_log (sqrt_pos.mpr pi_pos).ne').tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi
    exact hlog.comp ((tendsto_add_atTop_nat k).congr fun m ↦ add_comm m k)
  set t : ℝ := log (Stirling.stirlingSeq k) - log √π
  have ht0 : 0 ≤ t := sub_nonneg.mpr hlow
  have ht1 : t ≤ 1 / (12 * k) := by
    refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ (hsum m).trans ?_)
    have hm_nonneg : 0 ≤ 1 / (12 * ((k + m : ℕ) : ℝ)) := by positivity
    linarith
  have ht_half : t ≤ 1 / 2 := ht1.trans (by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith)
  have hst_pos : 0 < Stirling.stirlingSeq k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact Stirling.stirlingSeq'_pos m
  have hexp_t : exp t = Stirling.stirlingSeq k / √π := by
    rw [show t = log (Stirling.stirlingSeq k / √π) by
      rw [log_div hst_pos.ne' (sqrt_pos.mpr pi_pos).ne'], exp_log (by positivity)]
  have hexp_le : exp t - 1 ≤ 2 * t := by
    have h1 : 1 - t ≤ exp (-t) := by linarith [add_one_le_exp (-t)]
    have h1_pos : 0 < 1 - t := by linarith
    have h2 : exp t ≤ (1 - t)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos t).le
      rw [← exp_add, add_neg_cancel, exp_zero] at hmul
      linarith
    have h3 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1_pos.ne']; ring
    have h4 : t / (1 - t) ≤ 2 * t := by rw [div_le_iff₀ h1_pos]; nlinarith
    linarith
  refine ⟨by rw [← hexp_t]; exact one_le_exp ht0, ?_⟩
  rw [← hexp_t]
  calc exp t - 1
      ≤ 2 * t := hexp_le
    _ ≤ 2 * (1 / (12 * k)) := by gcongr
    _ = 1 / (6 * k) := by ring

/-- Stirling relative error `k! / (√(2 π k) (k / e)^k) - 1 = O(1 / k)`. -/
theorem isBigO_factorial_div_stirling_sub_one :
    (fun k : ℕ ↦ (k.factorial : ℝ) / (√(2 * π * k) * (k / exp 1) ^ k) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  refine IsBigO.of_bound (1 / 6) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  obtain ⟨hge1, hle⟩ := stirlingSeq_div_sqrt_pi_sub_one_le hk
  rw [factorial_div_stirling_eq hk, norm_of_nonneg (sub_nonneg.mpr hge1), norm_inv,
    Real.norm_natCast]
  exact hle.trans_eq (by ring)

/-- Reciprocal Stirling relative error `(√(2 π k) (k / e)^k) / k! - 1 = O(1 / k)`. -/
theorem isBigO_stirling_div_factorial_sub_one :
    (fun k : ℕ ↦ (√(2 * π * k) * (k / exp 1) ^ k) / (k.factorial : ℝ) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  refine IsBigO.of_bound (1 / 6) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  obtain ⟨hge1, hle⟩ := stirlingSeq_div_sqrt_pi_sub_one_le hk
  set r : ℝ := (k.factorial : ℝ) / (√(2 * π * k) * (k / exp 1) ^ k)
  have hr_eq : r = Stirling.stirlingSeq k / √π := factorial_div_stirling_eq hk
  rw [← hr_eq] at hge1 hle
  have hr_pos : 0 < r := zero_lt_one.trans_le hge1
  have hinv_eq : (√(2 * π * k) * (k / exp 1) ^ k) / (k.factorial : ℝ) - 1 = -(1 - r⁻¹) := by
    simp only [r, inv_div]; ring
  have hneg : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hge1)
  have hle_sub : 1 - r⁻¹ ≤ r - 1 := by
    rw [show 1 - r⁻¹ = (r - 1) / r by field_simp [hr_pos.ne']]
    exact div_le_self (sub_nonneg.mpr hge1) hge1
  rw [hinv_eq, norm_neg, norm_of_nonneg hneg, norm_inv, Real.norm_natCast]
  exact hle_sub.trans (hle.trans_eq (by ring))

/-- **Large-order asymptotic for `J_k(2 L)`** (`L > 0`) in factorial-ratio form:
`J_k(2 L) / (L^k / k!) - 1 = O(1 / k)` as `k → ∞`. -/
theorem isBigO_besselJ_natCast_div_pow_div_factorial_sub_one {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦ besselJ (k : ℝ) (2 * L) / (L ^ k / k.factorial) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  refine IsBigO.of_bound (L ^ 2 * exp (L ^ 2)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := hasSum_besselJ_natCast k (2 * L)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hsum
  have htail := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero,
    zero_add, one_mul, Nat.factorial_zero, Nat.cast_one] at htail
  have hdom : HasSum (fun m : ℕ ↦ (L ^ k / k.factorial) * (L ^ 2 / (k + 1)) *
      ((L ^ 2) ^ m / m.factorial))
      ((L ^ k / k.factorial) * (L ^ 2 / (k + 1)) * exp (L ^ 2)) := by
    have hexp : HasSum (fun m : ℕ ↦ (L ^ 2) ^ m / m.factorial) (exp (L ^ 2)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (L ^ 2)
    exact hexp.mul_left _
  have hle_term (m : ℕ) :
      ‖(-1 : ℝ) ^ (m + 1) * L ^ (2 * (m + 1) + k) /
          (((m + 1).factorial : ℝ) * ((m + 1 + k).factorial : ℝ))‖ ≤
        (L ^ k / k.factorial) * (L ^ 2 / (k + 1)) * ((L ^ 2) ^ m / m.factorial) := by
    rw [norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hL _), abs_of_pos (by positivity : (0 : ℝ) < _)]
    have hfac_m : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ m))
    have hfac_k : ((k.factorial : ℝ) * (k + 1)) ≤ ((m + 1 + k).factorial : ℝ) := by
      have h1 : (k + 1).factorial ≤ (m + 1 + k).factorial := Nat.factorial_le (by omega)
      rw [Nat.factorial_succ, mul_comm (k + 1)] at h1
      exact_mod_cast h1
    have hpow : L ^ (2 * (m + 1) + k) = L ^ k * L ^ 2 * (L ^ 2) ^ m := by
      rw [← pow_mul, show 2 * (m + 1) + k = k + 2 + 2 * m by omega, pow_add, pow_add]
    rw [hpow]
    calc L ^ k * L ^ 2 * (L ^ 2) ^ m / (((m + 1).factorial : ℝ) * (m + 1 + k).factorial)
        ≤ L ^ k * L ^ 2 * (L ^ 2) ^ m / ((m.factorial : ℝ) * (k.factorial * (k + 1))) := by
          gcongr
      _ = (L ^ k / k.factorial) * (L ^ 2 / (k + 1)) * ((L ^ 2) ^ m / m.factorial) := by
          field_simp
  have hdiff_le :
      ‖besselJ (k : ℝ) (2 * L) - L ^ k / k.factorial‖ ≤
        (L ^ k / k.factorial) * (L ^ 2 / (k + 1)) * exp (L ^ 2) := by
    rw [← htail.tsum_eq]
    have hsumm : Summable fun m : ℕ ↦ ‖(-1 : ℝ) ^ (m + 1) * L ^ (2 * (m + 1) + k) /
        (((m + 1).factorial : ℝ) * ((m + 1 + k).factorial : ℝ))‖ :=
      hdom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term
    exact (norm_tsum_le_tsum_norm hsumm).trans
      ((hsumm.tsum_le_tsum hle_term hdom.summable).trans hdom.tsum_eq.le)
  have hLk_pos : 0 < L ^ k / k.factorial := by positivity
  rw [norm_eq_abs] at hdiff_le
  rw [norm_eq_abs, norm_inv, Real.norm_natCast]
  have heq : besselJ (k : ℝ) (2 * L) / (L ^ k / k.factorial) - 1 =
      (besselJ (k : ℝ) (2 * L) - L ^ k / k.factorial) / (L ^ k / k.factorial) := by
    field_simp [hLk_pos.ne']
  rw [heq, abs_div, abs_of_pos hLk_pos, div_le_iff₀ hLk_pos]
  calc |besselJ (k : ℝ) (2 * L) - L ^ k / k.factorial|
      ≤ (L ^ k / k.factorial) * (L ^ 2 / (k + 1)) * exp (L ^ 2) := hdiff_le
    _ ≤ L ^ 2 * exp (L ^ 2) * (k : ℝ)⁻¹ * (L ^ k / k.factorial) := by
        have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
        have hinv : ((k : ℝ) + 1)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk_pos hk1
        rw [show (L ^ k / k.factorial) * (L ^ 2 / (k + 1)) * exp (L ^ 2) =
            L ^ 2 * exp (L ^ 2) * ((k : ℝ) + 1)⁻¹ * (L ^ k / k.factorial) by ring]
        gcongr

/-- **Large-order asymptotic for `J_k(2 L)`** (`L > 0`) in Stirling form:
`J_k(2 L) / ((1 / √(2 π k)) (e L / k)^k) - 1 = O(1 / k)` as `k → ∞`. -/
theorem isBigO_besselJ_natCast_div_stirling_sub_one {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦
        besselJ (k : ℝ) (2 * L) / ((1 / √(2 * π * k)) * (exp 1 * L / k) ^ k) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  have h1 := isBigO_besselJ_natCast_div_pow_div_factorial_sub_one hL
  have h2 : (fun k : ℕ ↦ (L ^ k / k.factorial) /
        ((1 / √(2 * π * k)) * (exp 1 * L / k) ^ k) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine isBigO_stirling_div_factorial_sub_one.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hL_pow : L ^ k ≠ 0 := pow_ne_zero k hL.ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hsq : √(2 * π * k) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hdiv : (exp 1 * L / k) ^ k = L ^ k / (k / exp 1) ^ k := by
      rw [div_pow, div_pow, mul_pow, div_div_eq_mul_div, mul_comm (L ^ k)]
    rw [hdiv]
    field_simp [hL_pow, hfac, hsq]
  have hε : (fun k : ℕ ↦ (k : ℝ)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [norm_inv, Real.norm_natCast, norm_one, one_mul]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  exact isBigO_rel_comp h1 h2 hε (Eventually.of_forall fun k ↦ by positivity)

/-- **Large-order asymptotic for `∂_κ J_κ(2 L)|_{κ = k}`** (`L > 0`), shifted-logarithm form:
`∂_κ J_κ(2 L)|_{κ = k} / (L^k / k!) + log k = O(1)` as `k → ∞`. -/
theorem isBigO_deriv_order_besselJ_natCast_div_add_log {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦
        deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (k : ℝ) / (L ^ k / k.factorial) + log k) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have h2L : 0 < 2 * L := mul_pos two_pos hL
  set C : ℝ := ∑' m : ℕ, (L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + 1 + m) / m.factorial
  have hC_sum : Summable fun m : ℕ ↦
      (L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + 1 + m) / m.factorial := by
    have hs1 : Summable fun m : ℕ ↦
        (|log L| + eulerMascheroniConstant + 1) * ((L ^ 2) ^ m / m.factorial) :=
      (Real.summable_pow_div_factorial (L ^ 2)).mul_left _
    have hs2 : Summable fun m : ℕ ↦ L ^ 2 * ((L ^ 2) ^ m / m.factorial) :=
      (Real.summable_pow_div_factorial (L ^ 2)).mul_left (L ^ 2)
    have hs2' : Summable fun m : ℕ ↦ (m : ℝ) * (L ^ 2) ^ m / m.factorial := by
      rw [← summable_nat_add_iff 1]
      refine hs2.congr fun m ↦ ?_
      rw [Nat.factorial_succ, pow_succ]
      push_cast; field_simp; ring
    refine (hs1.add hs2').congr fun m ↦ ?_
    ring
  have hharm : (fun k : ℕ ↦ (harmonic k : ℝ) - log k) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (tendsto_harmonic_sub_log.isBigO_one ℝ)
  obtain ⟨M, hM⟩ := hharm.bound
  have hmain : ∀ k : ℕ, 1 ≤ k →
      |deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (k : ℝ) / (L ^ k / k.factorial) + log k| ≤
        |log L| + eulerMascheroniConstant + |(harmonic k : ℝ) - log k| + L ^ 2 * C := by
    intro k hk
    have hsum := hasSum_deriv_order_besselJ_natCast h2L k
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hsum
    have htail := (hasSum_nat_add_iff' 1).mpr hsum
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero,
      zero_add, one_mul, Nat.factorial_zero, Nat.cast_one] at htail
    have htail_le : ‖∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * L ^ (2 * (m + 1) + k) /
          (((m + 1).factorial : ℝ) * ((m + 1 + k).factorial : ℝ)) *
          (log L + eulerMascheroniConstant - harmonic (m + 1 + k))‖ ≤
        (L ^ k / k.factorial) * (L ^ 2 * C) := by
      have hdom : HasSum (fun m : ℕ ↦ (L ^ k / k.factorial) * L ^ 2 *
          ((L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + 1 + m) / m.factorial))
          ((L ^ k / k.factorial) * (L ^ 2 * C)) := by
        simpa [mul_assoc] using (hC_sum.hasSum.mul_left (L ^ 2)).mul_left (L ^ k / k.factorial)
      have hterm (m : ℕ) :
          ‖(-1 : ℝ) ^ (m + 1) * L ^ (2 * (m + 1) + k) /
              (((m + 1).factorial : ℝ) * ((m + 1 + k).factorial : ℝ)) *
              (log L + eulerMascheroniConstant - harmonic (m + 1 + k))‖ ≤
            (L ^ k / k.factorial) * L ^ 2 *
              ((L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + 1 + m) / m.factorial) := by
        have hfac_m : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ m))
        have hfac_k : ((k.factorial : ℝ) * (k + 1)) ≤ ((m + 1 + k).factorial : ℝ) := by
          have h1 : (k + 1).factorial ≤ (m + 1 + k).factorial := Nat.factorial_le (by omega)
          rw [Nat.factorial_succ, mul_comm (k + 1)] at h1
          exact_mod_cast h1
        have hpow : L ^ (2 * (m + 1) + k) = L ^ k * L ^ 2 * (L ^ 2) ^ m := by
          rw [← pow_mul, show 2 * (m + 1) + k = k + 2 + 2 * m by omega, pow_add, pow_add]
        have hharm_le : |log L + eulerMascheroniConstant - (harmonic (m + 1 + k) : ℝ)| ≤
            ((k : ℝ) + 1) * (|log L| + eulerMascheroniConstant + 1 + m) := by
          have hhn := harmonic_nonneg (m + 1 + k)
          have hhm := harmonic_le_nat (m + 1 + k)
          have hγ : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
          have hsub1 : |log L + eulerMascheroniConstant - (harmonic (m + 1 + k) : ℝ)| ≤
              |log L + eulerMascheroniConstant| + |(harmonic (m + 1 + k) : ℝ)| := abs_sub _ _
          have hsub2 : |log L + eulerMascheroniConstant| ≤ |log L| + |eulerMascheroniConstant| :=
            abs_add_le _ _
          rw [abs_of_nonneg hγ] at hsub2
          rw [abs_of_nonneg hhn] at hsub1
          have hsub : |log L + eulerMascheroniConstant - (harmonic (m + 1 + k) : ℝ)| ≤
              |log L| + eulerMascheroniConstant + (m + 1 + k) := by
            push_cast at hhm ⊢; linarith
          have hm1 : (m : ℝ) + 1 + k ≤ ((k : ℝ) + 1) * (1 + m) := by
            nlinarith [k.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
          have hnonneg : (|log L| + eulerMascheroniConstant) * 1 ≤
              (|log L| + eulerMascheroniConstant) * ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hk1 (by positivity)
          linarith
        rw [norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (pow_pos hL _), abs_of_pos (by positivity : (0 : ℝ) < _), hpow]
        calc L ^ k * L ^ 2 * (L ^ 2) ^ m / (((m + 1).factorial : ℝ) * (m + 1 + k).factorial) *
              |log L + eulerMascheroniConstant - (harmonic (m + 1 + k) : ℝ)|
            ≤ L ^ k * L ^ 2 * (L ^ 2) ^ m / ((m.factorial : ℝ) * (k.factorial * (k + 1))) *
              (((k : ℝ) + 1) * (|log L| + eulerMascheroniConstant + 1 + m)) := by gcongr
          _ = (L ^ k / k.factorial) * L ^ 2 *
              ((L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + 1 + m) / m.factorial) := by
              have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
              have hm' : (m.factorial : ℝ) ≠ 0 := by positivity
              have hkf' : (k.factorial : ℝ) ≠ 0 := by positivity
              field_simp [hk1', hm', hkf']
      have hsumm : Summable fun m : ℕ ↦ ‖(-1 : ℝ) ^ (m + 1) * L ^ (2 * (m + 1) + k) /
          (((m + 1).factorial : ℝ) * ((m + 1 + k).factorial : ℝ)) *
          (log L + eulerMascheroniConstant - harmonic (m + 1 + k))‖ :=
        hdom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      exact (norm_tsum_le_tsum_norm hsumm).trans
        ((hsumm.tsum_le_tsum hterm hdom.summable).trans hdom.tsum_eq.le)
    have hLk_pos : 0 < L ^ k / k.factorial := by positivity
    set T : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * L ^ (2 * (m + 1) + k) /
        (((m + 1).factorial : ℝ) * ((m + 1 + k).factorial : ℝ)) *
        (log L + eulerMascheroniConstant - harmonic (m + 1 + k))
    have hderiv_eq : deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (k : ℝ) =
        (L ^ k / k.factorial) * (log L + eulerMascheroniConstant - harmonic k) + T := by
      have ht := htail.tsum_eq
      change T = _ at ht
      linarith
    rw [hderiv_eq, add_div, mul_div_cancel_left₀ _ hLk_pos.ne']
    have hT_div : |T / (L ^ k / k.factorial)| ≤ L ^ 2 * C := by
      rw [abs_div, abs_of_pos hLk_pos, div_le_iff₀ hLk_pos]
      simpa [norm_eq_abs, mul_comm (L ^ k / k.factorial)] using htail_le
    have hsplit : log L + eulerMascheroniConstant - harmonic k + T / (L ^ k / k.factorial) + log k =
        log L + eulerMascheroniConstant - (harmonic k - log k) + T / (L ^ k / k.factorial) := by
      ring
    rw [hsplit]
    have hγ : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
    calc |log L + eulerMascheroniConstant - ((harmonic k : ℝ) - log k) + T / (L ^ k / k.factorial)|
        ≤ |log L + eulerMascheroniConstant - ((harmonic k : ℝ) - log k)| +
            |T / (L ^ k / k.factorial)| := abs_add_le _ _
      _ ≤ (|log L| + eulerMascheroniConstant + |(harmonic k : ℝ) - log k|) + L ^ 2 * C := by
          gcongr
          calc |log L + eulerMascheroniConstant - ((harmonic k : ℝ) - log k)|
              ≤ |log L + eulerMascheroniConstant| + |(harmonic k : ℝ) - log k| := abs_sub _ _
            _ ≤ |log L| + |eulerMascheroniConstant| + |(harmonic k : ℝ) - log k| := by
                gcongr; exact abs_add_le _ _
            _ = |log L| + eulerMascheroniConstant + |(harmonic k : ℝ) - log k| := by
                rw [abs_of_nonneg hγ]
  refine IsBigO.of_bound (|log L| + eulerMascheroniConstant + M + L ^ 2 * C) ?_
  filter_upwards [hM, eventually_ge_atTop (1 : ℕ)] with k hMk hk
  rw [norm_one, mul_one, norm_eq_abs]
  rw [norm_one, mul_one, norm_eq_abs] at hMk
  exact (hmain k hk).trans (by linarith)

/-- **Large-order asymptotic for `∂_κ J_κ(2 L)|_{κ = k}`** (`L > 0`) in factorial-ratio form:
`∂_κ J_κ(2 L)|_{κ = k} / (-(log k) * (L^k / k!)) - 1 = O(1 / log k)` as `k → ∞`. -/
theorem isBigO_deriv_order_besselJ_natCast_sub_one {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦
        deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (k : ℝ) / (-(log k) * (L ^ k / k.factorial)) - 1)
      =O[atTop] (fun k : ℕ ↦ (log k)⁻¹) := by
  have hneg : (fun k : ℕ ↦ -(log k)⁻¹) =O[atTop] (fun k : ℕ ↦ (log k)⁻¹) :=
    isBigO_neg_left.mpr (isBigO_refl _ _)
  have h1 := (isBigO_deriv_order_besselJ_natCast_div_add_log hL).mul hneg
  refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hlog : log (k : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hk)).ne'
  field_simp [hlog]
  ring

/-- **Large-order asymptotic for `∂_κ J_κ(2 L)|_{κ = k}`** (`L > 0`) in Stirling form:
`∂_κ J_κ(2 L)|_{κ = k} / (-(log k / √(2 π k)) (e L / k)^k) - 1 = O(1 / log k)` as `k → ∞`. -/
theorem isBigO_deriv_order_besselJ_natCast_stirling_sub_one {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦
        deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (k : ℝ) /
          (-(log k / √(2 * π * k)) * (exp 1 * L / k) ^ k) - 1) =O[atTop]
      (fun k : ℕ ↦ (log k)⁻¹) := by
  have hlog_le : (fun k : ℕ ↦ (k : ℝ)⁻¹) =O[atTop] (fun k : ℕ ↦ (log k)⁻¹) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog_pos : 0 < log (k : ℝ) := log_pos (by linarith)
    rw [norm_inv, norm_inv, Real.norm_natCast, Real.norm_of_nonneg hlog_pos.le, one_mul]
    exact inv_anti₀ hlog_pos ((log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have h1 := isBigO_deriv_order_besselJ_natCast_sub_one hL
  have h2_raw : (fun k : ℕ ↦ (-(log k) * (L ^ k / k.factorial)) /
        (-(log k / √(2 * π * k)) * (exp 1 * L / k) ^ k) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine isBigO_stirling_div_factorial_sub_one.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlog : log (k : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hk)).ne'
    have hL_pow : L ^ k ≠ 0 := pow_ne_zero k hL.ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hsq : √(2 * π * k) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hdiv : (exp 1 * L / k) ^ k = L ^ k / (k / exp 1) ^ k := by
      rw [div_pow, div_pow, mul_pow, div_div_eq_mul_div, mul_comm (L ^ k)]
    rw [hdiv]
    field_simp [hlog, hL_pow, hfac, hsq]
  have hε : (fun k : ℕ ↦ (log k)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h1log : 1 ≤ log (k : ℝ) := by
      rw [← log_exp 1]
      exact log_le_log (exp_pos 1) (exp_one_lt_d9.le.trans (by linarith))
    rw [norm_inv, Real.norm_of_nonneg (by positivity), norm_one, one_mul]
    exact inv_le_one_of_one_le₀ h1log
  have hne : ∀ᶠ k : ℕ in atTop, -(log (k : ℝ)) * (L ^ k / k.factorial) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hlog : log (k : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hk)).ne'
    have hLk : L ^ k / (k.factorial : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero (neg_ne_zero.mpr hlog) hLk
  exact isBigO_rel_comp h1 (h2_raw.trans hlog_le) hε hne

/-- **Large-order asymptotic for `J_{-k}(2 L)`** (`L > 0`) in factorial-ratio form:
`J_{-k}(2 L) / ((-1)^k L^k / k!) - 1 = O(1 / k)` as `k → ∞`. -/
theorem isBigO_besselJ_neg_natCast_div_pow_div_factorial_sub_one {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦ besselJ (-(k : ℝ)) (2 * L) / ((-1 : ℝ) ^ k * (L ^ k / k.factorial)) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  refine (isBigO_besselJ_natCast_div_pow_div_factorial_sub_one hL).congr'
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hneg : besselJ (-(k : ℝ)) (2 * L) = (-1 : ℝ) ^ k * besselJ (k : ℝ) (2 * L) := by
    have hk' : -(k : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hk', besselJ_neg_int (k : ℤ) (2 * L), zpow_natCast, Int.cast_natCast]
  rw [hneg, mul_div_mul_left _ _ (pow_ne_zero k (by norm_num))]

/-- **Large-order asymptotic for `J_{-k}(2 L)`** (`L > 0`) in Stirling form:
`J_{-k}(2 L) / (((-1)^k / √(2 π k)) (e L / k)^k) - 1 = O(1 / k)` as `k → ∞`. -/
theorem isBigO_besselJ_neg_natCast_div_stirling_sub_one {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦
        besselJ (-(k : ℝ)) (2 * L) /
          ((-1 : ℝ) ^ k / √(2 * π * k) * (exp 1 * L / k) ^ k) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  refine (isBigO_besselJ_natCast_div_stirling_sub_one hL).congr'
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hneg : besselJ (-(k : ℝ)) (2 * L) = (-1 : ℝ) ^ k * besselJ (k : ℝ) (2 * L) := by
    have hk' : -(k : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hk', besselJ_neg_int (k : ℤ) (2 * L), zpow_natCast, Int.cast_natCast]
  rw [hneg,
    show (-1 : ℝ) ^ k / √(2 * π * k) * (exp 1 * L / k) ^ k =
        (-1 : ℝ) ^ k * (1 / √(2 * π * k) * (exp 1 * L / k) ^ k) by ring,
    mul_div_mul_left _ _ (pow_ne_zero k (by norm_num))]

/-- **Large-order asymptotic for `∂_κ J_κ(2 L)|_{κ = -k}`** (`L > 0`) in factorial-ratio form:
`∂_κ J_κ(2 L)|_{κ = -k} / (-(-1)^k (k - 1)! / L^k) - 1 = O(1 / k)` as `k → ∞`. -/
theorem isBigO_deriv_order_besselJ_neg_natCast_sub_one {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦
        deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(k : ℝ)) /
          (-(-1 : ℝ) ^ k * ((k - 1).factorial / L ^ k)) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  have h2L : 0 < 2 * L := mul_pos two_pos hL
  set Ctail : ℝ := ∑' m : ℕ, (L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + m) / m.factorial
  have hCtail_sum : Summable fun m : ℕ ↦
      (L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + m) / m.factorial := by
    have hs1 : Summable fun m : ℕ ↦
        (|log L| + eulerMascheroniConstant) * ((L ^ 2) ^ m / m.factorial) :=
      (Real.summable_pow_div_factorial (L ^ 2)).mul_left _
    have hs2 : Summable fun m : ℕ ↦ (m : ℝ) * (L ^ 2) ^ m / m.factorial := by
      rw [← summable_nat_add_iff 1]
      refine ((Real.summable_pow_div_factorial (L ^ 2)).mul_left (L ^ 2)).congr fun m ↦ ?_
      rw [Nat.factorial_succ, pow_succ]
      push_cast; field_simp; ring
    refine (hs1.add hs2).congr fun m ↦ ?_
    ring
  have hpow_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, (L ^ 2) ^ k / k.factorial ≤ M := by
    have ht := (Real.summable_pow_div_factorial (L ^ 2)).tendsto_atTop_zero
    obtain ⟨K0, hK0⟩ := (ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
    let K := max K0 1
    let M₀ := (Finset.range K).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      fun k ↦ (L ^ 2) ^ k / k.factorial
    refine ⟨max M₀ 1, by positivity, fun k ↦ ?_⟩
    by_cases hk : k < K
    · exact (Finset.le_sup' (fun j ↦ (L ^ 2) ^ j / j.factorial) (Finset.mem_range.mpr hk)).trans
        (le_max_left _ _)
    · have h1 := hK0 k ((le_max_left K0 1).trans (not_lt.mp hk))
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h1
      exact h1.le.trans (le_max_right _ _)
  obtain ⟨M, hM0, hM⟩ := hpow_bdd
  refine IsBigO.of_bound (2 * exp (L ^ 2) + 2 * Ctail * M) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsum := hasSum_deriv_order_besselJ_neg_natCast h2L k
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hsum
  set S_tail : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ m * L ^ (2 * m + k) /
      ((m.factorial : ℝ) * (m + k).factorial) *
      (log L + eulerMascheroniConstant - harmonic m)
  set S_sing : ℝ := ∑ j ∈ Finset.range k,
      ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * L ^ (2 * (j : ℤ) - k)
  have hrel : (-1 : ℝ) ^ k * deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(k : ℝ)) + S_sing = S_tail :=
    hsum.tsum_eq.symm
  have hsplit_sing : S_sing = ((k - 1).factorial : ℝ) / L ^ k +
      ∑ j ∈ Finset.Ico 1 k,
        ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * L ^ (2 * (j : ℤ) - k) := by
    dsimp [S_sing]
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.cast_zero, mul_zero, zero_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]
    congr 1
    refine Finset.sum_congr (by ext j; simp; omega) fun _ _ ↦ rfl
  set R_sing : ℝ := ∑ j ∈ Finset.Ico 1 k,
      ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * L ^ (2 * (j : ℤ) - k)
  set D : ℝ := ((k - 1).factorial : ℝ) / L ^ k
  have hD_pos : 0 < D := by positivity
  have hderiv_eq : deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(k : ℝ)) / (-(-1 : ℝ) ^ k * D) - 1 =
      (R_sing - S_tail) / D := by
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsub : (-1 : ℝ) ^ k * deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(k : ℝ)) =
        S_tail - (D + R_sing) := by linarith [hrel, hsplit_sing]
    have hd : deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(k : ℝ)) =
        (-1 : ℝ) ^ k * (S_tail - (D + R_sing)) := by
      calc deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(k : ℝ))
          = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(k : ℝ))) := by
            rw [← mul_assoc, hsign, one_mul]
        _ = (-1 : ℝ) ^ k * (S_tail - (D + R_sing)) := by rw [hsub]
    rw [hd]
    have hp : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [hp, hD_pos.ne']
    ring
  have hR_sing_le : |R_sing| / D ≤ exp (L ^ 2) / (k - 1 : ℝ) := by
    have hR_nn : 0 ≤ R_sing := Finset.sum_nonneg fun j _ ↦ by positivity
    rw [abs_of_nonneg hR_nn]
    have hterm_le : ∀ j ∈ Finset.Ico 1 k,
        ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * L ^ (2 * (j : ℤ) - k) / D ≤
          (1 / ((k : ℝ) - 1)) * ((L ^ 2) ^ j / (j.factorial : ℝ)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1 : k - 1 - j ≤ k - 2 := by omega
      have hfac_sub : ((k - 1 - j).factorial : ℝ) ≤ ((k - 2).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le hj1)
      have hfac_km1 : ((k - 1).factorial : ℝ) = ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) := by
        have hk2 : k - 1 = (k - 2) + 1 := by omega
        conv_lhs => rw [hk2, Nat.factorial_succ]
        push_cast [show 2 ≤ k by exact hk]; ring
      have hpow_eq : L ^ (2 * (j : ℤ) - k) * L ^ k = (L ^ 2) ^ j := by
        rw [← zpow_natCast L k, ← zpow_add₀ hL.ne',
          show 2 * (j : ℤ) - k + k = ((2 * j : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
      have hkm1_pos : 0 < (k : ℝ) - 1 := by
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hkm2_pos : (0 : ℝ) < (k - 2).factorial := by positivity
      calc ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * L ^ (2 * (j : ℤ) - k) / D
          = ((k - 1 - j).factorial : ℝ) / (((k : ℝ) - 1) * (k - 2).factorial) *
              ((L ^ 2) ^ j / j.factorial) := by
            dsimp only [D]
            rw [div_div_eq_mul_div, div_mul_div_comm, mul_assoc _ (L ^ (2 * (j : ℤ) - k)),
              hpow_eq, hfac_km1]
            have hj_pos : (0 : ℝ) < j.factorial := by positivity
            field_simp [hkm1_pos.ne', hkm2_pos.ne', hj_pos.ne']
        _ ≤ ((k - 2).factorial : ℝ) / (((k : ℝ) - 1) * (k - 2).factorial) *
              ((L ^ 2) ^ j / j.factorial) := by gcongr
        _ = (1 / ((k : ℝ) - 1)) * ((L ^ 2) ^ j / j.factorial) := by
              field_simp [hkm1_pos.ne', hkm2_pos.ne']
    have hsum_le : R_sing / D ≤ (1 / ((k : ℝ) - 1)) *
        ∑ j ∈ Finset.Ico 1 k, (L ^ 2) ^ j / (j.factorial : ℝ) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hexp_ge : ∑ j ∈ Finset.Ico 1 k, (L ^ 2) ^ j / (j.factorial : ℝ) ≤ exp (L ^ 2) := by
      have hsub : Finset.Ico 1 k ⊆ Finset.range k :=
        fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (Real.sum_le_exp_of_nonneg (sq_nonneg L) k)
    have hk1_pos : 0 < (k : ℝ) - 1 := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hle' := hsum_le.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
    simpa [one_div, inv_mul_eq_div] using hle'
  have hS_tail_le : |S_tail| / D ≤ 2 * Ctail * M * (k : ℝ)⁻¹ := by
    have hdom : HasSum (fun m : ℕ ↦ (L ^ k / k.factorial) *
        ((L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + m) / m.factorial))
        ((L ^ k / k.factorial) * Ctail) := hCtail_sum.hasSum.mul_left _
    have hterm (m : ℕ) :
        ‖(-1 : ℝ) ^ m * L ^ (2 * m + k) / ((m.factorial : ℝ) * (m + k).factorial) *
            (log L + eulerMascheroniConstant - harmonic m)‖ ≤
          (L ^ k / k.factorial) *
            ((L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + m) / m.factorial) := by
      have hfac : (k.factorial : ℝ) ≤ ((m + k).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left k m))
      have hpow : L ^ (2 * m + k) = L ^ k * (L ^ 2) ^ m := by
        rw [← pow_mul, add_comm (2 * m) k, pow_add]
      have hharm : |log L + eulerMascheroniConstant - (harmonic m : ℝ)| ≤
          |log L| + eulerMascheroniConstant + m := by
        have hγ : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
        have h1 : |log L + eulerMascheroniConstant - (harmonic m : ℝ)| ≤
            |log L + eulerMascheroniConstant| + |(harmonic m : ℝ)| := abs_sub _ _
        have h2 : |log L + eulerMascheroniConstant| ≤ |log L| + |eulerMascheroniConstant| :=
          abs_add_le _ _
        rw [abs_of_nonneg hγ] at h2
        rw [abs_of_nonneg (harmonic_nonneg m)] at h1
        linarith [harmonic_le_nat m]
      rw [norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos hL _), abs_of_pos (by positivity : (0 : ℝ) < _), hpow]
      calc L ^ k * (L ^ 2) ^ m / ((m.factorial : ℝ) * (m + k).factorial) *
            |log L + eulerMascheroniConstant - (harmonic m : ℝ)|
          ≤ L ^ k * (L ^ 2) ^ m / ((m.factorial : ℝ) * k.factorial) *
            (|log L| + eulerMascheroniConstant + m) := by gcongr
        _ = (L ^ k / k.factorial) *
            ((L ^ 2) ^ m * (|log L| + eulerMascheroniConstant + m) / m.factorial) := by
            ring
    have hsumm : Summable fun m : ℕ ↦ ‖(-1 : ℝ) ^ m * L ^ (2 * m + k) /
        ((m.factorial : ℝ) * (m + k).factorial) *
        (log L + eulerMascheroniConstant - harmonic m)‖ :=
      hdom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    have hS_abs : |S_tail| ≤ (L ^ k / k.factorial) * Ctail := by
      simpa [norm_eq_abs] using (norm_tsum_le_tsum_norm hsumm).trans
        ((hsumm.tsum_le_tsum hterm hdom.summable).trans hdom.tsum_eq.le)
    have hkm1_le : (k : ℝ) / 2 ≤ ((k - 1).factorial : ℝ) := by
      have hk1_le : k - 1 ≤ (k - 1).factorial := by
        rcases eq_or_ne (k - 1) 0 with h0 | hne
        · rw [h0]; norm_num
        · exact Nat.self_le_factorial _
      have h1 : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast [show 1 ≤ k by omega]; linarith
      have h2 : ((k - 1 : ℕ) : ℝ) ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast hk1_le
      linarith
    have hγ : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
    have hCtail_nn : 0 ≤ Ctail := tsum_nonneg fun m ↦ by positivity
    calc |S_tail| / D
        ≤ ((L ^ k / k.factorial) * Ctail) / D := by gcongr
      _ = Ctail * (((L ^ 2) ^ k / (k.factorial : ℝ)) / ((k - 1).factorial : ℝ)) := by
          dsimp [D]; rw [← pow_mul, mul_comm 2 k, pow_mul]; field_simp
      _ ≤ Ctail * (M / ((k : ℝ) / 2)) := by
          have hk2_pos : 0 < (k : ℝ) / 2 := by positivity
          have hm1 : (L ^ 2) ^ k / (k.factorial : ℝ) ≤ M := hM k
          gcongr
      _ = 2 * Ctail * M * (k : ℝ)⁻¹ := by ring
  have hkm1_inv : ((k : ℝ) - 1)⁻¹ ≤ 2 * (k : ℝ)⁻¹ := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by linarith) hk_pos]
    linarith
  rw [norm_eq_abs, hderiv_eq, norm_inv, Real.norm_natCast]
  calc |(R_sing - S_tail) / D|
      = |R_sing - S_tail| / D := by rw [abs_div, abs_of_pos hD_pos]
    _ ≤ (|R_sing| + |S_tail|) / D := by gcongr; exact abs_sub _ _
    _ = |R_sing| / D + |S_tail| / D := add_div _ _ _
    _ ≤ exp (L ^ 2) / (k - 1 : ℝ) + 2 * Ctail * M * (k : ℝ)⁻¹ := add_le_add hR_sing_le hS_tail_le
    _ ≤ exp (L ^ 2) * (2 * (k : ℝ)⁻¹) + 2 * Ctail * M * (k : ℝ)⁻¹ := by
        gcongr; rw [div_eq_mul_inv]; gcongr
    _ = (2 * exp (L ^ 2) + 2 * Ctail * M) * (k : ℝ)⁻¹ := by ring

/-- **Large-order asymptotic for `∂_κ J_κ(2 L)|_{κ = -k}`** (`L > 0`) in Stirling form:
`∂_κ J_κ(2 L)|_{κ = -k} / (-(-1)^k √(2 π / k) (k / (e L))^k) - 1 = O(1 / k)` as `k → ∞`. -/
theorem isBigO_deriv_order_besselJ_neg_natCast_stirling_sub_one {L : ℝ} (hL : 0 < L) :
    (fun k : ℕ ↦
        deriv (fun κ : ℝ ↦ besselJ κ (2 * L)) (-(k : ℝ)) /
          (-(-1 : ℝ) ^ k * √(2 * π / k) * (k / (exp 1 * L)) ^ k) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  have h1 := isBigO_deriv_order_besselJ_neg_natCast_sub_one hL
  have h2 : (fun k : ℕ ↦ (-(-1 : ℝ) ^ k * ((k - 1).factorial / L ^ k)) /
        (-(-1 : ℝ) ^ k * √(2 * π / k) * (k / (exp 1 * L)) ^ k) - 1) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    refine isBigO_factorial_div_stirling_sub_one.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hfac_eq : ((k.factorial : ℝ)) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, Nat.factorial_succ]
      push_cast [hk]; ring
    have hsqrt_eq : √(2 * π / k) = √(2 * π * k) / k := by
      rw [show 2 * π / (k : ℝ) = (2 * π * k) / k ^ 2 by field_simp [hk_pos.ne'],
        sqrt_div (by positivity), sqrt_sq hk_pos.le]
    have hpow_eq : ((k : ℝ) / (exp 1 * L)) ^ k = (k / exp 1) ^ k / L ^ k := by
      rw [div_pow, div_pow, mul_pow, div_div]
    have hp : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hLk : L ^ k ≠ 0 := pow_ne_zero k hL.ne'
    have hsq : √(2 * π * k) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hkep : ((k : ℝ) / exp 1) ^ k ≠ 0 := by positivity
    rw [hsqrt_eq, hpow_eq, hfac_eq]
    field_simp [hp, hLk, hsq, hkep, hk_pos.ne']
  have hε : (fun k : ℕ ↦ (k : ℝ)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [norm_inv, Real.norm_natCast, norm_one, one_mul]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hne : ∀ᶠ k : ℕ in atTop, -(-1 : ℝ) ^ k * ((k - 1).factorial / L ^ k) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k _
    have hp : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hdiv : ((k - 1).factorial : ℝ) / L ^ k ≠ 0 := by positivity
    exact mul_ne_zero (neg_ne_zero.mpr hp) hdiv
  exact isBigO_rel_comp h1 h2 hε hne

end Real
