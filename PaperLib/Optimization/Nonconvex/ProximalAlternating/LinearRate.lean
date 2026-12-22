/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# R-Linear Convergence and Finite Termination of Proximal KL Descent

This module establishes the Attouch–Bolte–Redont–Soubeyran R-linear convergence theorem (and
`θ = 0` finite termination) for abstract nonsmooth Kurdyka–Łojasiewicz (`KL`) descent sequences
whose relative subgradient error is controlled at the **successor** iterate `z (k + 1)` rather than
at `z k`, as produced by proximal point, proximal alternating minimization (`PALM`), and inertial
splitting schemes, proved under standard Lean axioms:

1. **Successor-error KL R-linear convergence
   (`PaperLib.Optimization.convergesRLinearlyTo_of_kl_descent_succ_error`)**:
   under `VariationalAnalysis.HasSubdiffLojasiewiczAt φ z_star θ` with `θ ∈ Set.Ioc 0 (1 / 2)`
   on an arbitrary real normed space `E`, sufficient decrease
   `a * ‖z (k + 1) - z k‖ ^ 2 ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal`, and successor
   relative error `∃ w ∈ limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖`, the
   step-length tail `Δ k = ∑' m, ‖z (k + m + 1) - z (k + m)‖` decays geometrically and
   `z` converges R-linearly to `z_star`.
2. **Two-sided KL `θ = 0` finite termination and `[0, 1 / 2]` R-linear convergence**:
   `PaperLib.Optimization.exists_forall_eq_of_twoSided_kl_descent_zero_succ_error` and
   `PaperLib.Optimization.convergesRLinearlyTo_of_twoSided_kl_descent_succ_error`.
3. **Global finite-dimensional proximal KL R-linear convergence**:
   `PaperLib.Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_kl` and
   `PaperLib.Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_twoSided_kl`, combining
   `PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent` with
   `VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff`.
4. **Private positive and negative sharpness witnesses on `ℝ`**:
   `φ x = x ^ 2` with `z k = (1 / 2) ^ k` (`θ = 1 / 2`) and `φ x = x ^ 4` with
   `z k = (k + 1) ^ (-1 / 2)` (`θ = 3 / 4`, failing R-linear convergence via
   `Optimization.not_convergesRLinearlyTo_inv_sqrt`).

## Main definitions

None (uses `Optimization.ConvergesRLinearlyTo`, `VariationalAnalysis.HasSubdiffLojasiewiczAt`,
`VariationalAnalysis.HasTwoSidedLojasiewiczAt`, and `PaperLib.Optimization.omegaLimitSet`).

## Main results

* `PaperLib.Optimization.convergesRLinearlyTo_of_kl_descent_succ_error`
* `PaperLib.Optimization.exists_forall_eq_of_twoSided_kl_descent_zero_succ_error`
* `PaperLib.Optimization.convergesRLinearlyTo_of_twoSided_kl_descent_succ_error`
* `PaperLib.Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_kl`
* `PaperLib.Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_twoSided_kl`

## References

* H. Attouch, J. Bolte, P. Redont, and A. Soubeyran, "Proximal Alternating Minimization and
  Projection Methods for Nonconvex Problems: An Approach Based on the Kurdyka–Łojasiewicz
  Inequality," *Mathematics of Operations Research* 35 (2010), 438–457,
  DOI `10.1287/moor.1100.0449`.
* H. Attouch, J. Bolte, and B. F. Svaiter, "Convergence of descent methods for semi-algebraic
  and tame problems: proximal algorithms, forward-backward splitting, and regularized
  Gauss-Seidel methods," *Mathematical Programming* 137 (2013; published online 2011), 91–129,
  DOI `10.1007/s10107-011-0484-9`.
* J. Bolte, S. Sabach, and M. Teboulle, "Proximal alternating linearized minimization for
  nonconvex and nonsmooth problems," *Mathematical Programming* 146 (2014; published online 2013),
  459–494, DOI `10.1007/s10107-013-0701-9`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  DOI `10.1007/978-3-642-02431-3`.
* Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018,
  DOI `10.1007/978-3-319-91578-4`.
* Peng Wang, Huikang Liu, Anthony Man-Cho So, *Linear Convergence of a Proximal Alternating
  Minimization Method with Extrapolation for $\ell_1$-Norm Principal Component Analysis*,
  arXiv:2107.07107 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology
open Optimization (ConvergesRLinearlyTo convergesRLinearlyTo_of_eventually_le
  not_convergesRLinearlyTo_inv_sqrt)

namespace PaperLib.Optimization

/-! ### R-linear convergence and finite termination with successor-step subgradient errors -/

section SuccessorErrorKLRate

private lemma sum_range_sub_succ_eq {α : Type*} [AddCommGroup α] (f : ℕ → α) (k M : ℕ) :
    ∑ j ∈ Finset.range M, (f (k + j) - f (k + j + 1)) = f k - f (k + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hidx : k + M + 1 = k + (M + 1) := by omega
    rw [hidx]
    abel

private lemma sum_range_shift_le_add_succ (s : ℕ → ℝ) (hs : ∀ j, 0 ≤ s j) (k M : ℕ) :
    ∑ j ∈ Finset.range M, s (k + j) ≤ s k + ∑ j ∈ Finset.range M, s (k + j + 1) := by
  induction M with
  | zero => simp [hs k]
  | succ M _ =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hcongr : ∑ j ∈ Finset.range M, s (k + (j + 1)) =
        ∑ j ∈ Finset.range M, s (k + j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_assoc]
    rw [add_zero, hcongr]
    linarith [hs (k + M + 1)]

private lemma sum_range_vec_diff_eq {E : Type*} [AddCommGroup E] (z : ℕ → E) (k M : ℕ) :
    ∑ j ∈ Finset.range M, (z (k + j + 1) - z (k + j)) = z (k + M) - z k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hidx : k + M + 1 = k + (M + 1) := by omega
    rw [hidx]
    abel

private lemma isSubdiffKLFun_of_forall_crit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (hbot : ∀ x, φ x ≠ ⊥)
    (hcrit : ∀ x, (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x →
      VariationalAnalysis.HasLocalSubdiffKLAt φ x) :
    VariationalAnalysis.IsSubdiffKLFun φ := by
  rw [VariationalAnalysis.isSubdiffKLFun_iff]
  intro x ⟨ξ, hξ⟩
  by_cases h0 : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x
  · exact hcrit x h0
  · exact VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
      (hbot x) (VariationalAnalysis.ne_top_of_mem_limitingSubdiff hξ) h0

/-- **R-linear convergence under Kurdyka–Łojasiewicz descent with successor-step subgradient
error**: if `z : ℕ → E` converges to `z_star`, `(φ (z k)).toReal` converges downward to
`(φ z_star).toReal`, `φ` satisfies `VariationalAnalysis.HasSubdiffLojasiewiczAt φ z_star θ` with
`θ ∈ Set.Ioc 0 (1 / 2)`, and from index `N` onward `z` satisfies sufficient decrease
`a * ‖z (k + 1) - z k‖ ^ 2 ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal` and successor relative
error `∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖`,
then `z` converges R-linearly to `z_star`. -/
theorem convergesRLinearlyTo_of_kl_descent_succ_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {z : ℕ → E} {z_star : E} {θ a b : ℝ} {N : ℕ}
    (hθ : θ ∈ Set.Ioc 0 (1 / 2))
    (ha : 0 < a) (hb : 0 < b)
    (hloj : VariationalAnalysis.HasSubdiffLojasiewiczAt φ z_star θ)
    (hz : Tendsto z atTop (𝓝 z_star))
    (hφ_lim : Tendsto (fun k ↦ (φ (z k)).toReal) atTop (𝓝 (φ z_star).toReal))
    (hbot : ∀ k ≥ N, φ (z k) ≠ ⊥)
    (htop : ∀ k ≥ N, φ (z k) ≠ ⊤)
    (hge : ∀ k ≥ N, (φ z_star).toReal ≤ (φ (z k)).toReal)
    (hdesc : ∀ k ≥ N,
      a * ‖z (k + 1) - z k‖ ^ 2 ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal)
    (hrel : ∀ k ≥ N,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
        ‖w‖ ≤ b * ‖z (k + 1) - z k‖) :
    ConvergesRLinearlyTo z z_star := by
  obtain ⟨hθ_ioo, _, _, U, hU, η, c, hc, hsat⟩ :=
    VariationalAnalysis.hasSubdiffLojasiewiczAt_iff.1 hloj
  obtain ⟨hdes, hkl_ineq⟩ := VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hsat
  let ψ : ℝ → ℝ := TauCeti.lojasiewiczProfile c θ
  have hη : 0 < η := hdes.eta_pos
  let s : ℕ → ℝ := fun k ↦ ‖z (k + 1) - z k‖
  let e : ℕ → ℝ := fun k ↦ (φ (z k)).toReal - (φ z_star).toReal
  have he_nn : ∀ k ≥ N, 0 ≤ e k := fun k hk ↦ sub_nonneg.2 (hge k hk)
  have he_anti : ∀ k ≥ N, e (k + 1) ≤ e k := fun k hk ↦ by
    have hd := hdesc k hk
    have hsq : 0 ≤ a * s k ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    dsimp [e]
    linarith
  have he_lim : Tendsto e atTop (𝓝 0) := by
    simpa [e] using hφ_lim.sub_const (φ z_star).toReal
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have he_diff : Tendsto (fun k ↦ (φ (z k)).toReal - (φ (z (k + 1))).toReal) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ e k - e (k + 1)) atTop (𝓝 0) := by
        simpa using he_lim.sub (he_lim.comp (tendsto_add_atTop_nat 1))
      exact h1.congr fun k ↦ by dsimp [e]; ring
    have ha_sq_lim : Tendsto (fun k ↦ a * s k ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg ha.le (sq_nonneg _))
        (eventually_atTop.2 ⟨N, hdesc⟩) he_diff
    have hsq_lim : Tendsto (fun k ↦ s k ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ ha.ne'] using ha_sq_lim.const_mul a⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hzU_ev : ∀ᶠ k in atTop, z k ∈ U := hz.eventually hU
  have he_ev : ∀ᶠ k in atTop, e k < η := he_lim.eventually (Iio_mem_nhds hη)
  have hs_ev : ∀ᶠ k in atTop, s k ≤ 1 := hs_lim.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and (hzU_ev.and (he_ev.and hs_ev)))
  have hK₀_N : N ≤ K₀ := (hK₀ K₀ le_rfl).1
  have hstep : ∀ m ≥ K₀,
      2 * s (m + 1) ≤ s m + (b / a) * (ψ (e (m + 1)) - ψ (e (m + 2))) := by
    intro m hm
    have hmN : N ≤ m := hK₀_N.trans hm
    have hm1K : K₀ ≤ m + 1 := hm.trans (Nat.le_succ m)
    have hm1N : N ≤ m + 1 := hK₀_N.trans hm1K
    have hm2N : N ≤ m + 2 := hm1N.trans (Nat.le_succ (m + 1))
    obtain ⟨_, hz_m1, he_m1_lt, _⟩ := hK₀ (m + 1) hm1K
    rcases eq_or_lt_of_le (he_nn (m + 1) hm1N) with he0 | he_pos
    · have he1 : e (m + 1) = 0 := he0.symm
      have he2 : e (m + 2) = 0 := le_antisymm ((he_anti (m + 1) hm1N).trans_eq he1)
        (he_nn (m + 2) hm2N)
      have hs1_sq : a * s (m + 1) ^ 2 ≤ 0 := by
        have hd := hdesc (m + 1) hm1N
        dsimp [e] at he1 he2
        dsimp [s]
        linarith
      have hs1_0 : s (m + 1) = 0 :=
        sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right hs1_sq ha) (sq_nonneg _))
      rw [hs1_0, he1, he2, mul_zero, sub_self, mul_zero, add_zero]
      exact norm_nonneg _
    · obtain ⟨w, hw_mem, hw_norm⟩ := hrel m hmN
      have hφ_mem : (φ (z (m + 1))).toReal ∈ Ioo (φ z_star).toReal ((φ z_star).toReal + η) :=
        ⟨by dsimp [e] at he_pos; linarith, by dsimp [e] at he_m1_lt; linarith⟩
      have hkl_m1 := hkl_ineq (z (m + 1)) hz_m1 (hbot (m + 1) hm1N) (htop (m + 1) hm1N)
        hφ_mem w hw_mem
      change 1 ≤ deriv ψ (e (m + 1)) * ‖w‖ at hkl_m1
      have hderiv_pos : 0 < deriv ψ (e (m + 1)) := hdes.deriv_pos ⟨he_pos, he_m1_lt⟩
      have h1_le : 1 ≤ deriv ψ (e (m + 1)) * (b * s m) :=
        hkl_m1.trans (mul_le_mul_of_nonneg_left hw_norm hderiv_pos.le)
      have hconc : deriv ψ (e (m + 1)) * (e (m + 1) - e (m + 2)) ≤
          ψ (e (m + 1)) - ψ (e (m + 2)) :=
        hdes.mul_sub_le_sub (he_nn (m + 2) hm2N) (he_anti (m + 1) hm1N) he_m1_lt he_pos
      have hψ_diff_nn : 0 ≤ ψ (e (m + 1)) - ψ (e (m + 2)) :=
        (mul_nonneg hderiv_pos.le (sub_nonneg.2 (he_anti (m + 1) hm1N))).trans hconc
      have ha_d : a * s (m + 1) ^ 2 ≤ e (m + 1) - e (m + 2) := by
        simpa [s, e] using hdesc (m + 1) hm1N
      have hmul1 : a * s (m + 1) ^ 2 ≤
          (deriv ψ (e (m + 1)) * (b * s m)) * (e (m + 1) - e (m + 2)) :=
        calc a * s (m + 1) ^ 2 = 1 * (a * s (m + 1) ^ 2) := (one_mul _).symm
          _ ≤ (deriv ψ (e (m + 1)) * (b * s m)) * (e (m + 1) - e (m + 2)) :=
              mul_le_mul h1_le ha_d (mul_nonneg ha.le (sq_nonneg _))
                (mul_nonneg hderiv_pos.le (mul_nonneg hb.le (norm_nonneg _)))
      have hmul2 : a * s (m + 1) ^ 2 ≤ b * s m * (ψ (e (m + 1)) - ψ (e (m + 2))) := by
        calc a * s (m + 1) ^ 2
            ≤ b * s m * (deriv ψ (e (m + 1)) * (e (m + 1) - e (m + 2))) := by linarith
          _ ≤ b * s m * (ψ (e (m + 1)) - ψ (e (m + 2))) :=
              mul_le_mul_of_nonneg_left hconc (mul_nonneg hb.le (norm_nonneg _))
      have hquad : s (m + 1) ^ 2 ≤ s m * ((b / a) * (ψ (e (m + 1)) - ψ (e (m + 2)))) := by
        rw [show s m * ((b / a) * (ψ (e (m + 1)) - ψ (e (m + 2)))) =
            (b * s m * (ψ (e (m + 1)) - ψ (e (m + 2)))) / a by ring]
        exact (le_div_iff₀ ha).2 (by linarith)
      have hba_nn : 0 ≤ (b / a) * (ψ (e (m + 1)) - ψ (e (m + 2))) :=
        mul_nonneg (div_pos hb ha).le hψ_diff_nn
      have hsq : (2 * s (m + 1)) ^ 2 ≤
          (s m + (b / a) * (ψ (e (m + 1)) - ψ (e (m + 2)))) ^ 2 := by
        nlinarith [sq_nonneg (s m - (b / a) * (ψ (e (m + 1)) - ψ (e (m + 2))))]
      nlinarith [norm_nonneg (z (m + 2) - z (m + 1)), norm_nonneg (z (m + 1) - z m)]
  have hpartial : ∀ k ≥ K₀, ∀ M : ℕ,
      ∑ j ∈ Finset.range M, s (k + j + 1) ≤ s k + (b / a) * ψ (e (k + 1)) := by
    intro k hk M
    have hsum_ineq : 2 * ∑ j ∈ Finset.range M, s (k + j + 1) ≤
        (∑ j ∈ Finset.range M, s (k + j)) +
          (b / a) * ∑ j ∈ Finset.range M, (ψ (e (k + j + 1)) - ψ (e (k + j + 2))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hstep (k + j) (hk.trans (Nat.le_add_right k j))
    have htel : ∑ j ∈ Finset.range M, (ψ (e (k + j + 1)) - ψ (e (k + j + 2))) =
        ψ (e (k + 1)) - ψ (e (k + M + 1)) := by
      have hcongr : ∑ j ∈ Finset.range M, (ψ (e (k + j + 1)) - ψ (e (k + j + 2))) =
          ∑ j ∈ Finset.range M, (ψ (e ((k + 1) + j)) - ψ (e ((k + 1) + j + 1))) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have h1 : k + j + 1 = (k + 1) + j := by omega
          have h2 : k + j + 2 = (k + 1) + j + 1 := by omega
          rw [h1, h2]
      rw [hcongr, sum_range_sub_succ_eq (fun j ↦ ψ (e j)) (k + 1) M]
      have h3 : k + 1 + M = k + M + 1 := by omega
      rw [h3]
    have hshift : ∑ j ∈ Finset.range M, s (k + j) ≤
        s k + ∑ j ∈ Finset.range M, s (k + j + 1) :=
      sum_range_shift_le_add_succ s (fun _ ↦ norm_nonneg _) k M
    have hkM1_K : K₀ ≤ k + M + 1 := hk.trans (by omega)
    have hkM1_N : N ≤ k + M + 1 := hK₀_N.trans hkM1_K
    have hψ_nn : 0 ≤ ψ (e (k + M + 1)) :=
      hdes.nonneg ⟨he_nn (k + M + 1) hkM1_N, (hK₀ (k + M + 1) hkM1_K).2.2.1⟩
    rw [htel] at hsum_ineq
    have hba_nn : 0 ≤ b / a := (div_pos hb ha).le
    nlinarith
  have hsumm_shift : Summable (fun j ↦ s (j + (K₀ + 1))) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) fun M ↦ by
      convert hpartial K₀ le_rfl M using 1
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  have hsumm : Summable s := (summable_nat_add_iff (K₀ + 1)).1 hsumm_shift
  let Δ : ℕ → ℝ := fun k ↦ ∑' m, s (k + m)
  have hsumm_k : ∀ k, Summable (fun m ↦ s (k + m)) := fun k ↦ by
    simpa [add_comm] using (summable_nat_add_iff k).2 hsumm
  have hΔ_diff : ∀ k, Δ k - Δ (k + 1) = s k := fun k ↦ by
    have hsplit : Δ k = s k + ∑' m, s (k + (m + 1)) := by
      simpa [Δ] using (hsumm_k k).tsum_eq_zero_add
    have hshift : ∑' m, s (k + (m + 1)) = Δ (k + 1) := by
      dsimp [Δ]
      refine tsum_congr fun m ↦ ?_
      congr 1
      omega
    linarith
  have hdist_le_Δ : ∀ k, ‖z k - z_star‖ ≤ Δ k := fun k ↦ by
    have hpart : ∀ M : ℕ, ‖z (k + M) - z k‖ ≤ Δ k := fun M ↦ by
      rw [← sum_range_vec_diff_eq z k M]
      calc ‖∑ j ∈ Finset.range M, (z (k + j + 1) - z (k + j))‖
          ≤ ∑ j ∈ Finset.range M, s (k + j) := norm_sum_le _ _
        _ ≤ Δ k := (hsumm_k k).sum_le_tsum (Finset.range M) fun _ _ ↦ norm_nonneg _
    have hlim_norm : Tendsto (fun M ↦ ‖z (k + M) - z k‖) atTop (𝓝 ‖z_star - z k‖) :=
      (((hz.comp (tendsto_add_atTop_nat k)).sub_const (z k)).norm).congr
        fun M ↦ by simp [Function.comp_apply, add_comm]
    rw [norm_sub_rev]
    exact le_of_tendsto hlim_norm (Eventually.of_forall hpart)
  have hΔ_succ_le : ∀ k ≥ K₀, Δ (k + 1) ≤ s k + (b / a) * ψ (e (k + 1)) := fun k hk ↦ by
    have hlim_sum : Tendsto (fun M ↦ ∑ j ∈ Finset.range M, s (k + j + 1))
        atTop (𝓝 (Δ (k + 1))) := by
      have h1 := (hsumm_k (k + 1)).hasSum.tendsto_sum_nat
      refine h1.congr fun M ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      omega
    exact le_of_tendsto hlim_sum (Eventually.of_forall (hpartial k hk))
  let p : ℝ := (1 - θ) / θ
  have hp_ge1 : 1 ≤ p := (one_le_div hθ.1).2 (by linarith [hθ.2])
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp_ge1
  let C₀ : ℝ := (c / (1 - θ)) * (c * b) ^ p
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ_ioo.2
  have hC₀_pos : 0 < C₀ := by positivity
  have hψ_le : ∀ k ≥ K₀, ψ (e (k + 1)) ≤ C₀ * s k := by
    intro k hk
    have hkN : N ≤ k := hK₀_N.trans hk
    have hk1K : K₀ ≤ k + 1 := hk.trans (Nat.le_succ k)
    have hk1N : N ≤ k + 1 := hK₀_N.trans hk1K
    obtain ⟨_, hz_k1, he_k1_lt, _⟩ := hK₀ (k + 1) hk1K
    have hs_le1 : s k ≤ 1 := (hK₀ k hk).2.2.2
    rcases eq_or_lt_of_le (he_nn (k + 1) hk1N) with he0 | he1_pos
    · rw [← he0]
      dsimp [ψ]
      rw [TauCeti.lojasiewiczProfile_zero]
      exact mul_nonneg hC₀_pos.le (norm_nonneg _)
    · obtain ⟨w, hw_mem, hw_norm⟩ := hrel k hkN
      have hφ_mem : (φ (z (k + 1))).toReal ∈ Ioo (φ z_star).toReal ((φ z_star).toReal + η) :=
        ⟨by dsimp [e] at he1_pos; linarith, by dsimp [e] at he_k1_lt; linarith⟩
      have hkl_k1 := hkl_ineq (z (k + 1)) hz_k1 (hbot (k + 1) hk1N) (htop (k + 1) hk1N)
        hφ_mem w hw_mem
      change 1 ≤ deriv ψ (e (k + 1)) * ‖w‖ at hkl_k1
      have hderiv_eq : deriv ψ (e (k + 1)) = c * (e (k + 1)) ^ (-θ) :=
        TauCeti.deriv_lojasiewiczProfile hθ_ioo.2 he1_pos
      have hderiv_nn : 0 ≤ deriv ψ (e (k + 1)) := by
        rw [hderiv_eq]
        exact mul_nonneg hc.le (Real.rpow_nonneg he1_pos.le _)
      have h1 : 1 ≤ c * (e (k + 1)) ^ (-θ) * (b * s k) := by
        rw [← hderiv_eq]
        exact hkl_k1.trans (mul_le_mul_of_nonneg_left hw_norm hderiv_nn)
      have heθ_pos : 0 < (e (k + 1)) ^ θ := Real.rpow_pos_of_pos he1_pos θ
      have heθ_le : (e (k + 1)) ^ θ ≤ (c * b) * s k := by
        rw [Real.rpow_neg he1_pos.le] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 heθ_pos.le
        have hlhs : (e (k + 1)) ^ θ * (c * ((e (k + 1)) ^ θ)⁻¹ * (b * s k)) =
            (c * b) * s k := by
          field_simp [heθ_pos.ne']
        linarith
      have hrpow_p : ((e (k + 1)) ^ θ) ^ p ≤ ((c * b) * s k) ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg he1_pos.le θ) heθ_le hp_pos.le
      have hlhs_p : ((e (k + 1)) ^ θ) ^ p = (e (k + 1)) ^ (1 - θ) := by
        rw [← Real.rpow_mul he1_pos.le]
        congr 1
        dsimp [p]
        field_simp [hθ.1.ne']
      have hs_p : s k ^ p ≤ s k := by
        rcases eq_or_lt_of_le (norm_nonneg (z (k + 1) - z k)) with hs0 | hs_pos
        · change 0 = s k at hs0
          rw [← hs0, Real.zero_rpow hp_pos.ne']
        · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 hp_ge1
      have hrhs_p : ((c * b) * s k) ^ p ≤ (c * b) ^ p * s k := by
        rw [Real.mul_rpow (mul_nonneg hc.le hb.le) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left hs_p (Real.rpow_nonneg (mul_nonneg hc.le hb.le) p)
      have he1θ_le : (e (k + 1)) ^ (1 - θ) ≤ (c * b) ^ p * s k :=
        (hlhs_p ▸ hrpow_p).trans hrhs_p
      dsimp [ψ]
      rw [TauCeti.lojasiewiczProfile_of_pos he1_pos]
      calc (c / (1 - θ)) * (e (k + 1)) ^ (1 - θ)
          ≤ (c / (1 - θ)) * ((c * b) ^ p * s k) :=
            mul_le_mul_of_nonneg_left he1θ_le (div_pos hc h1θ).le
        _ = C₀ * s k := by dsimp [C₀]; ring
  let C_lin : ℝ := 1 + (b / a) * C₀
  have hC_lin_pos : 0 < C_lin := by positivity
  let μ : ℝ := C_lin / (1 + C_lin)
  have hμ_pos : 0 < μ := div_pos hC_lin_pos (by linarith)
  have hμ_lt : μ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hΔ_decay : ∀ k ≥ K₀, Δ (k + 1) ≤ μ * Δ k := fun k hk ↦ by
    have h1 : Δ (k + 1) ≤ C_lin * s k := by
      calc Δ (k + 1) ≤ s k + (b / a) * ψ (e (k + 1)) := hΔ_succ_le k hk
        _ ≤ s k + (b / a) * (C₀ * s k) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hψ_le k hk) (div_pos hb ha).le)
        _ = C_lin * s k := by dsimp [C_lin]; ring
    rw [← hΔ_diff k] at h1
    calc Δ (k + 1) ≤ (C_lin * Δ k) / (1 + C_lin) := (le_div_iff₀ (by linarith)).2 (by linarith)
      _ = μ * Δ k := by dsimp [μ]; ring
  have hΔ_pow : ∀ m : ℕ, Δ (K₀ + m) ≤ μ ^ m * Δ K₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc Δ (K₀ + (m + 1)) = Δ (K₀ + m + 1) := by rw [Nat.add_assoc]
        _ ≤ μ * Δ (K₀ + m) := hΔ_decay (K₀ + m) (Nat.le_add_right K₀ m)
        _ ≤ μ * (μ ^ m * Δ K₀) := mul_le_mul_of_nonneg_left ih hμ_pos.le
        _ = μ ^ (m + 1) * Δ K₀ := by rw [pow_succ']; ring
  refine convergesRLinearlyTo_of_eventually_le (C := Δ K₀ / μ ^ K₀) hμ_pos hμ_lt
    (eventually_atTop.2 ⟨K₀, fun k hk ↦ ?_⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dist_eq_norm]
  calc ‖z (K₀ + m) - z_star‖ ≤ Δ (K₀ + m) := hdist_le_Δ (K₀ + m)
    _ ≤ μ ^ m * Δ K₀ := hΔ_pow m
    _ = (Δ K₀ / μ ^ K₀) * μ ^ (K₀ + m) := by
        rw [pow_add]
        field_simp [(pow_pos hμ_pos K₀).ne']

/-- **Finite termination under two-sided Łojasiewicz exponent `θ = 0` with successor-step
subgradient errors**: under `VariationalAnalysis.HasTwoSidedLojasiewiczAt φ z_star 0`, sufficient
decrease, and successor relative subgradient error bounds, `z` reaches `z_star` in finitely many
steps (`∃ k₀ : ℕ, ∀ k ≥ k₀, z k = z_star`). -/
theorem exists_forall_eq_of_twoSided_kl_descent_zero_succ_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {z : ℕ → E} {z_star : E} {a b : ℝ} {N : ℕ}
    (ha : 0 < a)
    (hloj : VariationalAnalysis.HasTwoSidedLojasiewiczAt φ z_star 0)
    (hz : Tendsto z atTop (𝓝 z_star))
    (hφ_lim : Tendsto (fun k ↦ (φ (z k)).toReal) atTop (𝓝 (φ z_star).toReal))
    (hbot : ∀ k ≥ N, φ (z k) ≠ ⊥)
    (htop : ∀ k ≥ N, φ (z k) ≠ ⊤)
    (hge : ∀ k ≥ N, (φ z_star).toReal ≤ (φ (z k)).toReal)
    (hdesc : ∀ k ≥ N,
      a * ‖z (k + 1) - z k‖ ^ 2 ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal)
    (hrel : ∀ k ≥ N,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
        ‖w‖ ≤ b * ‖z (k + 1) - z k‖) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, z k = z_star := by
  obtain ⟨_, _, _, U, hU, η, hη, c, hc, hkl⟩ :=
    VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm.1 hloj
  let s : ℕ → ℝ := fun k ↦ ‖z (k + 1) - z k‖
  let e : ℕ → ℝ := fun k ↦ (φ (z k)).toReal - (φ z_star).toReal
  have he_nn : ∀ k ≥ N, 0 ≤ e k := fun k hk ↦ sub_nonneg.2 (hge k hk)
  have he_anti : ∀ k ≥ N, e (k + 1) ≤ e k := fun k hk ↦ by
    have hd := hdesc k hk
    have hsq : 0 ≤ a * s k ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    dsimp [e]
    linarith
  have he_lim : Tendsto e atTop (𝓝 0) := by
    simpa [e] using hφ_lim.sub_const (φ z_star).toReal
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have he_diff : Tendsto (fun k ↦ (φ (z k)).toReal - (φ (z (k + 1))).toReal) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ e k - e (k + 1)) atTop (𝓝 0) := by
        simpa using he_lim.sub (he_lim.comp (tendsto_add_atTop_nat 1))
      exact h1.congr fun k ↦ by dsimp [e]; ring
    have ha_sq_lim : Tendsto (fun k ↦ a * s k ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg ha.le (sq_nonneg _))
        (eventually_atTop.2 ⟨N, hdesc⟩) he_diff
    have hsq_lim : Tendsto (fun k ↦ s k ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ ha.ne'] using ha_sq_lim.const_mul a⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hsb_lim : Tendsto (fun k ↦ b * s k) atTop (𝓝 0) := by
    simpa using hs_lim.const_mul b
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and ((hz.eventually hU).and
      ((he_lim.eventually (Iio_mem_nhds hη)).and (hsb_lim.eventually (Iio_mem_nhds hc)))))
  have hK₀_N : N ≤ K₀ := (hK₀ K₀ le_rfl).1
  have he_K1 : e (K₀ + 1) = 0 := by
    by_contra hne
    have he_pos : 0 < e (K₀ + 1) := lt_of_le_of_ne (he_nn (K₀ + 1) (by omega)) (Ne.symm hne)
    obtain ⟨_, hz_K1, he_K1_lt, _⟩ := hK₀ (K₀ + 1) (Nat.le_succ K₀)
    have hbs_K0 : b * s K₀ < c := (hK₀ K₀ le_rfl).2.2.2
    obtain ⟨w, hw_mem, hw_norm⟩ := hrel K₀ hK₀_N
    have hkl_w := hkl (z (K₀ + 1)) hz_K1 (hbot (K₀ + 1) (by omega)) (htop (K₀ + 1) (by omega))
      (by dsimp [e] at he_pos; rwa [abs_of_pos he_pos])
      (by dsimp [e] at he_pos he_K1_lt; rwa [abs_of_pos he_pos]) w hw_mem
    rw [Real.rpow_zero, mul_one] at hkl_w
    linarith
  have he_zero : ∀ k ≥ K₀ + 1, e k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => exact he_K1
    | succ m ih =>
      have hm_le : e (K₀ + 1 + (m + 1)) ≤ e (K₀ + 1 + m) :=
        he_anti (K₀ + 1 + m) (by omega)
      exact le_antisymm (hm_le.trans_eq ih) (he_nn (K₀ + 1 + (m + 1)) (by omega))
  have hz_succ_eq : ∀ k ≥ K₀ + 1, z (k + 1) = z k := fun k hk ↦ by
    have h1 := he_zero k hk
    have h2 := he_zero (k + 1) (hk.trans (Nat.le_succ k))
    have hsq : a * ‖z (k + 1) - z k‖ ^ 2 ≤ 0 := by
      have hd := hdesc k (by omega)
      dsimp [e] at h1 h2
      linarith
    have hnorm0 : ‖z (k + 1) - z k‖ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right hsq ha) (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hz_const : ∀ k ≥ K₀ + 1, z k = z (K₀ + 1) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih, ← Nat.add_assoc]
      exact hz_succ_eq (K₀ + 1 + m) (Nat.le_add_right (K₀ + 1) m)
  have hlim_const : z (K₀ + 1) = z_star :=
    tendsto_nhds_unique tendsto_const_nhds
      (hz.congr' ((eventually_ge_atTop (K₀ + 1)).mono hz_const))
  exact ⟨K₀ + 1, fun k hk ↦ (hz_const k hk).trans hlim_const⟩

/-- **R-linear convergence under two-sided Łojasiewicz exponent `θ ∈ [0, 1 / 2]` with
successor-step subgradient errors**: extends
`PaperLib.Optimization.convergesRLinearlyTo_of_kl_descent_succ_error` to `θ ∈ Set.Icc 0 (1 / 2)`
under `VariationalAnalysis.HasTwoSidedLojasiewiczAt`. -/
theorem convergesRLinearlyTo_of_twoSided_kl_descent_succ_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {z : ℕ → E} {z_star : E} {θ a b : ℝ} {N : ℕ}
    (hθ : θ ∈ Set.Icc 0 (1 / 2))
    (ha : 0 < a) (hb : 0 < b)
    (hloj : VariationalAnalysis.HasTwoSidedLojasiewiczAt φ z_star θ)
    (hz : Tendsto z atTop (𝓝 z_star))
    (hφ_lim : Tendsto (fun k ↦ (φ (z k)).toReal) atTop (𝓝 (φ z_star).toReal))
    (hbot : ∀ k ≥ N, φ (z k) ≠ ⊥)
    (htop : ∀ k ≥ N, φ (z k) ≠ ⊤)
    (hge : ∀ k ≥ N, (φ z_star).toReal ≤ (φ (z k)).toReal)
    (hdesc : ∀ k ≥ N,
      a * ‖z (k + 1) - z k‖ ^ 2 ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal)
    (hrel : ∀ k ≥ N,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
        ‖w‖ ≤ b * ‖z (k + 1) - z k‖) :
    ConvergesRLinearlyTo z z_star :=
  convergesRLinearlyTo_of_kl_descent_succ_error ⟨by norm_num, le_rfl⟩ ha hb
    ((hloj.mono_exponent hθ.2 (by norm_num)).hasSubdiffLojasiewiczAt (by norm_num))
    hz hφ_lim hbot htop hge hdesc hrel

end SuccessorErrorKLRate

/-! ### Global proximal KL R-linear convergence in finite dimensions -/

section ProximalKLGlobal

/-- **Global R-linear convergence of proximal KL descent trajectories**: on a finite-dimensional
real normed space `E`, if `φ` is bounded below away from `⊥` and satisfies
`VariationalAnalysis.HasSubdiffLojasiewiczAt φ x θ` with `θ ∈ Set.Ioc 0 (1 / 2)` at every
critical point `(0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x`, then any bounded sequence `z : ℕ → E`
satisfying sufficient decrease `(H1)`, successor relative error `(H2)`, and subsequence continuity
`(H3)` converges R-linearly to a critical point `z_star` of `φ`. -/
theorem tendsto_and_convergesRLinearlyTo_of_proximal_kl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} {z : ℕ → E} {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 (1 / 2))
    (hbot : ∀ x, φ x ≠ ⊥)
    (hloj : ∀ x, (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x →
      VariationalAnalysis.HasSubdiffLojasiewiczAt φ x θ)
    (hbdd : Bornology.IsBounded (Set.range z))
    (htop : ∀ k, φ (z k) ≠ ⊤)
    (hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k))
    (hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖)
    (hH3 : ∀ (x : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal)) :
    ∃ z_star : E, Tendsto z atTop (𝓝 z_star) ∧
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ z_star ∧
      ConvergesRLinearlyTo z z_star := by
  have hkl : VariationalAnalysis.IsSubdiffKLFun φ :=
    isSubdiffKLFun_of_forall_crit hbot fun x h0 ↦ (hloj x h0).hasLocalSubdiffKLAt
  rcases hH1 with ⟨a, ha, hdesc_ereal⟩
  rcases hH2 with ⟨b, hb, hrel⟩
  obtain ⟨_, ⟨c_star, hc_lim, hΩ_const⟩, _, z_star, hz_lim, hz_crit⟩ :=
    summable_norm_sub_and_tendsto_of_kl_descent hbot hkl hbdd htop
      ⟨a, ha, hdesc_ereal⟩ ⟨b, hb, hrel⟩ hH3
  have hz_mem : z_star ∈ omegaLimitSet z := mem_omegaLimitSet_of_tendsto hz_lim
  have hφ_zstar : (φ z_star).toReal = c_star := by
    rw [hΩ_const z_star hz_mem, EReal.toReal_coe]
  have hφ_lim : Tendsto (fun k ↦ (φ (z k)).toReal) atTop (𝓝 (φ z_star).toReal) := by
    rwa [hφ_zstar]
  have hdesc_real : ∀ k,
      a * ‖z (k + 1) - z k‖ ^ 2 ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal := fun k ↦ by
    have hk := hdesc_ereal k
    rw [← EReal.coe_toReal (htop (k + 1)) (hbot (z (k + 1))),
      ← EReal.coe_toReal (htop k) (hbot (z k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    linarith
  have he_anti : Antitone (fun k ↦ (φ (z k)).toReal) := antitone_nat_of_succ_le fun k ↦ by
    linarith [hdesc_real k, mul_nonneg ha.le (sq_nonneg ‖z (k + 1) - z k‖)]
  have hge : ∀ k, (φ z_star).toReal ≤ (φ (z k)).toReal := fun k ↦
    le_of_tendsto hφ_lim (eventually_atTop.2 ⟨k, fun j hj ↦ he_anti hj⟩)
  exact ⟨z_star, hz_lim, hz_crit,
    convergesRLinearlyTo_of_kl_descent_succ_error (N := 0) hθ ha hb (hloj z_star hz_crit)
      hz_lim hφ_lim (fun k _ ↦ hbot (z k)) (fun k _ ↦ htop k) (fun k _ ↦ hge k)
      (fun k _ ↦ hdesc_real k) (fun k _ ↦ hrel k)⟩

/-- **Global R-linear convergence under two-sided Łojasiewicz exponent `θ ∈ [0, 1 / 2]`**:
companion to `PaperLib.Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_kl` accepting
`VariationalAnalysis.HasTwoSidedLojasiewiczAt φ x θ` for `θ ∈ Set.Icc 0 (1 / 2)`. -/
theorem tendsto_and_convergesRLinearlyTo_of_proximal_twoSided_kl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} {z : ℕ → E} {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (1 / 2))
    (hbot : ∀ x, φ x ≠ ⊥)
    (hloj : ∀ x, (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x →
      VariationalAnalysis.HasTwoSidedLojasiewiczAt φ x θ)
    (hbdd : Bornology.IsBounded (Set.range z))
    (htop : ∀ k, φ (z k) ≠ ⊤)
    (hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k))
    (hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖)
    (hH3 : ∀ (x : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal)) :
    ∃ z_star : E, Tendsto z atTop (𝓝 z_star) ∧
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ z_star ∧
      ConvergesRLinearlyTo z z_star :=
  tendsto_and_convergesRLinearlyTo_of_proximal_kl ⟨by norm_num, le_rfl⟩ hbot
    (fun x h0 ↦ ((hloj x h0).mono_exponent hθ.2 (by norm_num)).hasSubdiffLojasiewiczAt
      (by norm_num))
    hbdd htop hH1 hH2 hH3

end ProximalKLGlobal

/-! ### Positive and negative sharpness witnesses on `ℝ` -/

section Witnesses

/-- `[Nontrivial]` positive witness on `ℝ`: `φ x = x ^ 2` and `z k = (1 / 2) ^ k` satisfy all
hypotheses of `PaperLib.Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_kl` with
`θ = 1 / 2`, `a = 3`, `b = 2`, and `z 0 ≠ 0`, converging R-linearly to the critical point `0`. -/
private theorem exists_proximal_kl_quadratic_rLinear_witness :
    ∃ (φ : ℝ → EReal) (z : ℕ → ℝ),
      z 0 ≠ 0 ∧
      (∀ x, φ x ≠ ⊥) ∧
      (∀ x, (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x →
        VariationalAnalysis.HasSubdiffLojasiewiczAt φ x (1 / 2)) ∧
      Bornology.IsBounded (Set.range z) ∧
      (∀ k, φ (z k) ≠ ⊤) ∧
      (∃ a > (0 : ℝ), ∀ k,
        φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k)) ∧
      (∃ b > (0 : ℝ), ∀ k,
        ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
          ‖w‖ ≤ b * ‖z (k + 1) - z k‖) ∧
      (∀ (x : ℝ) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
        φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal)) ∧
      Tendsto z atTop (𝓝 0) ∧
      (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ 0 ∧
      ConvergesRLinearlyTo z 0 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  let φ : ℝ → EReal := fun t ↦ (g t : EReal)
  let z : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hg_cd : ∀ y : ℝ, ContDiffAt ℝ 1 g y := fun y ↦ (contDiff_id.pow 2).contDiffAt
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (2 * y) y := fun y ↦ by
    simpa [g] using hasDerivAt_pow 2 y
  have hsub_eq : ∀ y : ℝ, VariationalAnalysis.limitingSubdiff φ y = {fderiv ℝ g y} := fun y ↦
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd y)
  have hfderiv_one : ∀ y : ℝ, (fderiv ℝ g y) 1 = 2 * y := fun y ↦ by
    rw [(hg_deriv y).hasFDerivAt.fderiv]
    simp
  have hloj0 : VariationalAnalysis.HasSubdiffLojasiewiczAt φ 0 (1 / 2) := by
    rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 2, by norm_num,
      fun y _ _ _ _ ξ hξ ↦ ?_⟩
    rw [hsub_eq y, Set.mem_singleton_iff] at hξ
    have hnorm : 2 * |y| ≤ ‖ξ‖ := by
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      have hξ1 : ξ 1 = 2 * y := by rw [hξ, hfderiv_one y]
      rw [hξ1, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      exact h1
    have hrpow : ((φ y).toReal - (φ 0).toReal) ^ (1 / 2 : ℝ) = |y| := by
      simp only [φ, g, EReal.toReal_coe, zero_pow two_ne_zero, sub_zero,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [hrpow]
    exact hnorm
  have hloj_crit : ∀ x : ℝ, (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x →
      VariationalAnalysis.HasSubdiffLojasiewiczAt φ x (1 / 2) := fun x h0 ↦ by
    rw [hsub_eq x, Set.mem_singleton_iff] at h0
    have hx0 : 2 * x = 0 := by
      simpa [hfderiv_one x] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h0.symm
    have hx : x = 0 := by linarith
    rwa [hx]
  have hbdd : Bornology.IsBounded (Set.range z) :=
    Metric.isBounded_closedBall.subset <| Set.range_subset_iff.2 fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by norm_num) k)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  have hnorm_step : ∀ k : ℕ, ‖z (k + 1) - z k‖ = (1 / 2 : ℝ) * z k := fun k ↦ by
    dsimp only [z]
    rw [Real.norm_eq_abs, pow_succ', abs_of_nonpos (by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      linarith)]
    ring
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k) := by
    refine ⟨3, by norm_num, fun k ↦ ?_⟩
    dsimp only [φ, g]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, hnorm_step k]
    dsimp only [z]
    have hsq1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [pow_succ']
      ring
    rw [hsq1]
    linarith
  have hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
        ‖w‖ ≤ b * ‖z (k + 1) - z k‖ := by
    refine ⟨2, by norm_num, fun k ↦ ⟨fderiv ℝ g (z (k + 1)), by rw [hsub_eq]; rfl, ?_⟩⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv : (fderiv ℝ g (z (k + 1))) v = v * (2 * z (k + 1)) := by
      calc (fderiv ℝ g (z (k + 1))) v = (fderiv ℝ g (z (k + 1))) (v • (1 : ℝ)) := by simp
        _ = v * (fderiv ℝ g (z (k + 1))) 1 := by rw [map_smul, smul_eq_mul]
        _ = v * (2 * z (k + 1)) := by rw [hfderiv_one]
    have hz_eq : 2 * z (k + 1) = z k := by
      dsimp only [z]
      rw [pow_succ']
      ring
    have hz_nn : 0 ≤ z k := by dsimp only [z]; positivity
    rw [hv, hz_eq, Real.norm_eq_abs, abs_mul, hnorm_step k, abs_of_nonneg hz_nn,
      ← Real.norm_eq_abs v]
    linarith
  have hH3 : ∀ (x : ℝ) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal) := by
    intro x σ _ hlim
    refine ⟨EReal.coe_ne_top _, ?_⟩
    have hlim2 : Tendsto (fun j ↦ z (σ j) ^ 2) atTop (𝓝 (x ^ 2)) := hlim.pow 2
    simpa only [φ, g, EReal.toReal_coe, Function.comp_apply] using hlim2
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hres := tendsto_and_convergesRLinearlyTo_of_proximal_kl ⟨by norm_num, le_rfl⟩
    (fun _ ↦ EReal.coe_ne_bot _) hloj_crit hbdd (fun _ ↦ EReal.coe_ne_top _) hH1 hH2 hH3
  rcases hres with ⟨z_star, hz_star_lim, hz_star_crit, hconv⟩
  have hz_eq : z_star = 0 := tendsto_nhds_unique hz_star_lim hz_lim
  rw [hz_eq] at hz_star_crit hconv
  exact ⟨φ, z, by simp [z], fun _ ↦ EReal.coe_ne_bot _, hloj_crit, hbdd,
    fun _ ↦ EReal.coe_ne_top _, hH1, hH2, hH3, hz_lim, hz_star_crit, hconv⟩

/-- `[Nontrivial]` negative sharpness witness on `ℝ`: `φ x = x ^ 4` and
`z k = ((k : ℝ) + 1) ^ (-1 / 2 : ℝ)` (`z 0 ≠ 0`) satisfy `HasSubdiffLojasiewiczAt φ 0 (3 / 4)`,
`(0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ 0`, convergence `z k → 0`, `(φ (z k)).toReal → (φ 0).toReal`,
sufficient decrease with `a = 1`, and successor relative error with `b = 24`, yet `z` does **not**
converge R-linearly to `0` (confirming sharpness of `θ ≤ 1 / 2`). -/
private theorem exists_kl_descent_succ_error_three_quarters_not_rLinear_witness :
    ∃ (φ : ℝ → EReal) (z : ℕ → ℝ),
      z 0 ≠ 0 ∧
      VariationalAnalysis.HasSubdiffLojasiewiczAt φ 0 (3 / 4) ∧
      (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ 0 ∧
      Tendsto z atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (φ (z k)).toReal) atTop (𝓝 (φ 0).toReal) ∧
      (∀ k, φ (z k) ≠ ⊥) ∧
      (∀ k, φ (z k) ≠ ⊤) ∧
      (∀ k, (φ 0).toReal ≤ (φ (z k)).toReal) ∧
      (∃ a > (0 : ℝ), ∀ k,
        a * ‖z (k + 1) - z k‖ ^ 2 ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal) ∧
      (∃ b > (0 : ℝ), ∀ k,
        ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
          ‖w‖ ≤ b * ‖z (k + 1) - z k‖) ∧
      ¬ ConvergesRLinearlyTo z 0 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 4
  let φ : ℝ → EReal := fun t ↦ (g t : EReal)
  let z : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-1 / 2 : ℝ)
  have hg_cd : ∀ y : ℝ, ContDiffAt ℝ 1 g y := fun y ↦ (contDiff_id.pow 4).contDiffAt
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (4 * y ^ 3) y := fun y ↦ by
    simpa [g] using hasDerivAt_pow 4 y
  have hsub_eq : ∀ y : ℝ, VariationalAnalysis.limitingSubdiff φ y = {fderiv ℝ g y} := fun y ↦
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd y)
  have hfderiv_one : ∀ y : ℝ, (fderiv ℝ g y) 1 = 4 * y ^ 3 := fun y ↦ by
    rw [(hg_deriv y).hasFDerivAt.fderiv]
    simp
  have h0_crit : (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ 0 := by
    rw [hsub_eq 0, Set.mem_singleton_iff, (hg_deriv 0).hasFDerivAt.fderiv]
    ext
    simp
  have hloj : VariationalAnalysis.HasSubdiffLojasiewiczAt φ 0 (3 / 4) := by
    rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 4, by norm_num,
      fun y _ _ _ _ ξ hξ ↦ ?_⟩
    rw [hsub_eq y, Set.mem_singleton_iff] at hξ
    have hnorm : 4 * |y| ^ 3 ≤ ‖ξ‖ := by
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      have hξ1 : ξ 1 = 4 * y ^ 3 := by rw [hξ, hfderiv_one y]
      rw [hξ1, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow] at h1
      exact h1
    have hrpow : ((φ y).toReal - (φ 0).toReal) ^ (3 / 4 : ℝ) = |y| ^ 3 := by
      have hy4 : y ^ 4 = |y| ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc y ^ 4 = (y ^ 2) ^ 2 := by ring
          _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |y| ^ 4 := by ring
      simp only [φ, g, EReal.toReal_coe, zero_pow (by norm_num : 4 ≠ 0), sub_zero]
      rw [hy4, ← Real.rpow_mul (abs_nonneg y)]
      norm_num
    rw [hrpow]
    exact hnorm
  have hz_eq_inv_sqrt : ∀ k : ℕ, z k = (Real.sqrt ((k : ℝ) + 1))⁻¹ := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp only [z]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow]
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (Real.sqrt ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact h1.congr fun k ↦ (hz_eq_inv_sqrt k).symm
  have hφ_lim : Tendsto (fun k ↦ (φ (z k)).toReal) atTop (𝓝 (φ 0).toReal) := by
    have hlim4 : Tendsto (fun k ↦ z k ^ 4) atTop (𝓝 ((0 : ℝ) ^ 4)) := hz_lim.pow 4
    simpa only [φ, g, EReal.toReal_coe, zero_pow (by norm_num : 4 ≠ 0)] using hlim4
  have hφ_z : ∀ k : ℕ, (φ (z k)).toReal = ((k : ℝ) + 1) ^ (-2 : ℝ) := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp only [φ, g, z]
    rw [EReal.toReal_coe, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-1 / 2 : ℝ)) 4,
      ← Real.rpow_mul hk.le]
    norm_num
  have hs_bounds : ∀ k : ℕ,
      (6 * (Real.sqrt ((k : ℝ) + 1)) ^ 3)⁻¹ ≤ ‖z (k + 1) - z k‖ ∧
        ‖z (k + 1) - z k‖ ≤ (2 * (Real.sqrt ((k : ℝ) + 1)) ^ 3)⁻¹ := fun k ↦ by
    let s₁ : ℝ := Real.sqrt ((k : ℝ) + 1)
    let s₂ : ℝ := Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.2 (by positivity)
    have hs₂_pos : 0 < s₂ := Real.sqrt_pos.2 (by positivity)
    have hs₁_le : s₁ ≤ s₂ := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hs₂_le : s₂ ≤ 2 * s₁ := by
      have hsq : ((k + 1 : ℕ) : ℝ) + 1 ≤ 4 * ((k : ℝ) + 1) := by push_cast; linarith
      calc s₂ ≤ Real.sqrt (4 * ((k : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
        _ = 2 * s₁ := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
              Real.sqrt_sq zero_le_two]
    have hdiff_sq : s₂ ^ 2 - s₁ ^ 2 = 1 := by
      dsimp [s₁, s₂]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hz_anti : z (k + 1) ≤ z k := by
      rw [hz_eq_inv_sqrt (k + 1), hz_eq_inv_sqrt k]
      exact inv_anti₀ hs₁_pos hs₁_le
    have hnorm_eq : ‖z (k + 1) - z k‖ = (s₁ * s₂ * (s₂ + s₁))⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hz_anti), neg_sub,
        hz_eq_inv_sqrt k, hz_eq_inv_sqrt (k + 1)]
      change s₁⁻¹ - s₂⁻¹ = (s₁ * s₂ * (s₂ + s₁))⁻¹
      have hsum_pos : 0 < s₂ + s₁ := add_pos hs₂_pos hs₁_pos
      have hdiff_eq : s₂ - s₁ = (s₂ + s₁)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
      field_simp [hs₁_pos.ne', hs₂_pos.ne']
      rw [hdiff_eq]
      field_simp [hsum_pos.ne']
    have hdenom_ub : s₁ * s₂ * (s₂ + s₁) ≤ 6 * s₁ ^ 3 := by
      calc s₁ * s₂ * (s₂ + s₁) ≤ s₁ * (2 * s₁) * (2 * s₁ + s₁) := by gcongr
        _ = 6 * s₁ ^ 3 := by ring
    have hdenom_lb : 2 * s₁ ^ 3 ≤ s₁ * s₂ * (s₂ + s₁) := by
      calc 2 * s₁ ^ 3 = s₁ * s₁ * (s₁ + s₁) := by ring
        _ ≤ s₁ * s₂ * (s₂ + s₁) := by gcongr
    rw [hnorm_eq]
    exact ⟨inv_anti₀ (by positivity) hdenom_ub, inv_anti₀ (by positivity) hdenom_lb⟩
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      a * ‖z (k + 1) - z k‖ ^ 2 ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal := by
    refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hsqrt_sq : (Real.sqrt ((k : ℝ) + 1)) ^ 6 = ((k : ℝ) + 1) ^ 3 := by
      calc (Real.sqrt ((k : ℝ) + 1)) ^ 6 = ((Real.sqrt ((k : ℝ) + 1)) ^ 2) ^ 3 := by ring
        _ = ((k : ℝ) + 1) ^ 3 := by rw [Real.sq_sqrt hk1.le]
    have hstep_sq : 1 * ‖z (k + 1) - z k‖ ^ 2 ≤ (4 * ((k : ℝ) + 1) ^ 3)⁻¹ := by
      have hub := (hs_bounds k).2
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hub 2
      rw [one_mul]
      calc ‖z (k + 1) - z k‖ ^ 2 ≤ ((2 * (Real.sqrt ((k : ℝ) + 1)) ^ 3)⁻¹) ^ 2 := hsq
        _ = (4 * (Real.sqrt ((k : ℝ) + 1)) ^ 6)⁻¹ := by rw [inv_pow]; ring_nf
        _ = (4 * ((k : ℝ) + 1) ^ 3)⁻¹ := by rw [hsqrt_sq]
    have hgap : (4 * ((k : ℝ) + 1) ^ 3)⁻¹ ≤ (φ (z k)).toReal - (φ (z (k + 1))).toReal := by
      rw [hφ_z k, hφ_z (k + 1), Real.rpow_neg hk1.le, Real.rpow_neg hk2.le,
        Real.rpow_two, Real.rpow_two]
      have hk2_eq : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hk2_eq]
      have hgap_eq : (((k : ℝ) + 1) ^ 2)⁻¹ - (((k : ℝ) + 2) ^ 2)⁻¹ =
          (2 * (k : ℝ) + 3) / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ^ 2) := by
        field_simp [hk1.ne', (by linarith : (k : ℝ) + 2 ≠ 0)]
        ring
      have hdiv1 : (4 * ((k : ℝ) + 1) ^ 3)⁻¹ ≤
          (2 * ((k : ℝ) + 1)) / (((k : ℝ) + 1) ^ 2 * (4 * ((k : ℝ) + 1) ^ 2)) := by
        have hpos : (0 : ℝ) < 4 * ((k : ℝ) + 1) ^ 3 := by positivity
        rw [inv_eq_one_div, div_le_div_iff₀ hpos (by positivity)]
        nlinarith [sq_pos_of_pos hk1]
      have hdiv2 : (2 * ((k : ℝ) + 1)) / (((k : ℝ) + 1) ^ 2 * (4 * ((k : ℝ) + 1) ^ 2)) ≤
          (2 * (k : ℝ) + 3) / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ^ 2) := by
        have hk2_le : ((k : ℝ) + 2) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by nlinarith
        refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hk2_le (sq_nonneg _)
      calc (4 * ((k : ℝ) + 1) ^ 3)⁻¹
          ≤ (2 * ((k : ℝ) + 1)) / (((k : ℝ) + 1) ^ 2 * (4 * ((k : ℝ) + 1) ^ 2)) := hdiv1
        _ ≤ (2 * (k : ℝ) + 3) / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ^ 2) := hdiv2
        _ = (((k : ℝ) + 1) ^ 2)⁻¹ - (((k : ℝ) + 2) ^ 2)⁻¹ := hgap_eq.symm
    exact hstep_sq.trans hgap
  have hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
        ‖w‖ ≤ b * ‖z (k + 1) - z k‖ := by
    refine ⟨24, by norm_num, fun k ↦ ⟨fderiv ℝ g (z (k + 1)), by rw [hsub_eq]; rfl, ?_⟩⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv : (fderiv ℝ g (z (k + 1))) v = v * (4 * z (k + 1) ^ 3) := by
      calc (fderiv ℝ g (z (k + 1))) v = (fderiv ℝ g (z (k + 1))) (v • (1 : ℝ)) := by simp
        _ = v * (fderiv ℝ g (z (k + 1))) 1 := by rw [map_smul, smul_eq_mul]
        _ = v * (4 * z (k + 1) ^ 3) := by rw [hfderiv_one]
    have hz1_pos : 0 < z (k + 1) := by dsimp only [z]; positivity
    have hs1_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hs_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hz_ub : z (k + 1) ^ 3 ≤ ((Real.sqrt ((k : ℝ) + 1)) ^ 3)⁻¹ := by
      rw [hz_eq_inv_sqrt (k + 1), inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_left₀ hs1_pos.le hs_le 3
    have hcoeff_le : 4 * z (k + 1) ^ 3 ≤ 24 * ‖z (k + 1) - z k‖ := by
      calc 4 * z (k + 1) ^ 3 ≤ 4 * ((Real.sqrt ((k : ℝ) + 1)) ^ 3)⁻¹ := by gcongr
        _ = 24 * (6 * (Real.sqrt ((k : ℝ) + 1)) ^ 3)⁻¹ := by
            field_simp [hs1_pos.ne']
            ring
        _ ≤ 24 * ‖z (k + 1) - z k‖ := by gcongr; exact (hs_bounds k).1
    have hcoeff_pos : 0 < 4 * z (k + 1) ^ 3 := mul_pos (by norm_num) (pow_pos hz1_pos 3)
    rw [hv, Real.norm_eq_abs, abs_mul, abs_of_pos hcoeff_pos]
    calc |v| * (4 * z (k + 1) ^ 3) ≤ |v| * (24 * ‖z (k + 1) - z k‖) := by gcongr
      _ = 24 * ‖z (k + 1) - z k‖ * ‖v‖ := by rw [Real.norm_eq_abs v]; ring
  exact ⟨φ, z, by dsimp [z]; simp, hloj, h0_crit, hz_lim, hφ_lim,
    fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_top _,
    fun k ↦ by
      dsimp only [φ, g]
      rw [EReal.toReal_coe, EReal.toReal_coe, zero_pow (by norm_num : 4 ≠ 0)]
      positivity,
    hH1, hH2, not_convergesRLinearlyTo_inv_sqrt⟩

end Witnesses

end PaperLib.Optimization
