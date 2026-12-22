/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries

/-!
# Generalized Kurdyka–Łojasiewicz Finite-Length Descent Convergence

This module extends the Attouch–Bolte–Svaiter / Bolte–Sabach–Teboulle finite-length convergence
theorem (`PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent`) to Lyapunov descent
trajectories whose sufficient decrease and subgradient error are controlled by an auxiliary
nonnegative step sequence `d : ℕ → ℝ` (for instance,
`√(‖Δx^{k+1}‖² + ‖Δx^k‖² + ‖Δy^{k+1}‖² + ‖Δy^k‖²)` in multi-block inertial ADMM with nonlinear
constraints).

## Main results

- `PaperLib.Optimization.summable_step_and_tendsto_of_kl_descent`: under sufficient decrease
  `E (z (k + 1)) + a * (d k)² ≤ E (z k)` (`a > 0`), subgradient relative error
  `∃ w ∈ limitingSubdiff E (z (k + 1)), ‖w‖ ≤ b * d k` (`b > 0`), and subsequence energy
  continuity for a bounded sequence `z : ℕ → H` in a finite-dimensional real normed space `H`
  and a Kurdyka–Łojasiewicz functional `E : H → EReal`, every ω-limit point of `z` is critical,
  `(E (z k)).toReal` converges to a constant value on `PaperLib.Optimization.omegaLimitSet z`,
  and `Summable d`.
- `PaperLib.Optimization.tendsto_of_kl_descent_with_dominance`: under the additional step-norm
  domination `‖z (k + 1) - z k‖ ≤ c₀ * (d k + d (k + 1))`, the trajectory has finite length
  `Summable (fun k ↦ ‖z (k + 1) - z k‖)` and converges to a critical point of `E`.

## References

- Hedy Attouch, Jérôme Bolte, Patrick Redont, and Antoine Soubeyran, *Proximal Alternating
  Minimization and Projection Methods for Nonconvex Problems: An Approach Based on the
  Kurdyka-Łojasiewicz Inequality*, Mathematics of Operations Research **35** (2010), no. 2,
  438–457. DOI: `10.1287/moor.1100.0449`.
- Hedy Attouch, Jérôme Bolte, and Benar Fux Svaiter, *Convergence of descent methods for
  semi-algebraic and tame problems: proximal algorithms, forward–backward splitting, and
  regularized Gauss–Seidel methods*, Mathematical Programming **137** (2013), 91–129 (published
  online 2011). DOI: `10.1007/s10107-011-0484-9`.
- Jérôme Bolte, Shoham Sabach, and Marc Teboulle, *Proximal alternating linearized minimization
  for nonconvex and nonsmooth problems*, Mathematical Programming **146** (2014), 459–494
  (published online 2013). DOI: `10.1007/s10107-013-0701-9`.
* Le Thi Khanh Hien, Dimitri Papadimitriou, *An inertial ADMM for a class of nonconvex composite
  optimization with nonlinear coupling constraints*, arXiv:2212.11336 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Optimization

section GeneralizedKLDescent

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Generalized nonsmooth Kurdyka–Łojasiewicz finite-length descent theorem**: for an
extended-real functional `E : H → EReal` never taking `-∞` and satisfying `IsSubdiffKLFun E` on a
finite-dimensional real normed space `H`, if a bounded sequence `z : ℕ → H` (`E (z k) ≠ ⊤`) and a
nonnegative sequence `d : ℕ → ℝ` satisfy:
- (H1) `E (z (k + 1)) + a * (d k)² ≤ E (z k)` (`a > 0`),
- (H2) `∃ w ∈ limitingSubdiff E (z (k + 1)), ‖w‖ ≤ b * d k` (`b > 0`),
- (H3) subsequence continuity of `E` along convergent subsequences of `z`,
then every ω-limit point of `z` is a critical point of `E`, `(E (z k)).toReal → c_star` where `E`
equals `c_star` on `omegaLimitSet z`, and `Summable d`. -/
theorem summable_step_and_tendsto_of_kl_descent {E : H → EReal} {z : ℕ → H} {d : ℕ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbot : ∀ x, E x ≠ ⊥)
    (hkl : VariationalAnalysis.IsSubdiffKLFun E)
    (hbdd : Bornology.IsBounded (range z))
    (htop : ∀ k, E (z k) ≠ ⊤)
    (hd_nn : ∀ k, 0 ≤ d k)
    (hH1 : ∀ k, E (z (k + 1)) + ((a * (d k) ^ 2 : ℝ) : EReal) ≤ E (z k))
    (hH2 : ∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff E (z (k + 1)), ‖w‖ ≤ b * d k)
    (hH3 : ∀ (x : H) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      E x ≠ ⊤ ∧ Tendsto (fun j ↦ (E (z (σ j))).toReal) atTop (𝓝 (E x).toReal)) :
    (∀ x ∈ PaperLib.Optimization.omegaLimitSet z,
      (0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff E x) ∧
      (∃ c_star : ℝ, Tendsto (fun k ↦ (E (z k)).toReal) atTop (𝓝 c_star) ∧
        ∀ x ∈ PaperLib.Optimization.omegaLimitSet z, E x = (c_star : EReal)) ∧
      Summable d := by
  let e : ℕ → ℝ := fun k ↦ (E (z k)).toReal
  have he_desc : ∀ k, e (k + 1) + a * (d k) ^ 2 ≤ e k := fun k ↦ by
    have hk := hH1 k
    rw [← EReal.coe_toReal (htop (k + 1)) (hbot (z (k + 1))),
      ← EReal.coe_toReal (htop k) (hbot (z k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    exact hk
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    linarith [he_desc k, mul_nonneg ha.le (sq_nonneg (d k))]
  have hΩ_ne : (PaperLib.Optimization.omegaLimitSet z).Nonempty :=
    PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd
  have hΩ_comp : IsCompact (PaperLib.Optimization.omegaLimitSet z) :=
    PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hbdd
  obtain ⟨x₀, hx₀Ω⟩ := hΩ_ne
  obtain ⟨σ₀, hσ₀_mono, hσ₀_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hx₀Ω
  obtain ⟨_, hσ₀_val⟩ := hH3 x₀ σ₀ hσ₀_mono hσ₀_lim
  let c_star : ℝ := (E x₀).toReal
  have hc_le : ∀ k, c_star ≤ e k := fun k ↦ by
    refine le_of_tendsto hσ₀_val ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    exact he_anti (hj.trans (hσ₀_mono.id_le j))
  have he_lim : Tendsto e atTop (𝓝 c_star) := by
    have hbdd_e : BddBelow (range e) := ⟨c_star, by rintro _ ⟨k, rfl⟩; exact hc_le k⟩
    have hconv := tendsto_atTop_ciInf he_anti hbdd_e
    have heq : (⨅ k, e k) = c_star :=
      tendsto_nhds_unique (hconv.comp hσ₀_mono.tendsto_atTop) hσ₀_val
    rwa [heq] at hconv
  have hΩ_const : ∀ x ∈ PaperLib.Optimization.omegaLimitSet z, E x = (c_star : EReal) := by
    intro x hx
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hx
    obtain ⟨hx_top, hσ_val⟩ := hH3 x σ hσ_mono hσ_lim
    have htr : (E x).toReal = c_star :=
      tendsto_nhds_unique hσ_val (he_lim.comp hσ_mono.tendsto_atTop)
    rw [← htr, EReal.coe_toReal hx_top (hbot x)]
  have hstep_sq_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, a * (d k) ^ 2 ≤ e 0 - c_star := by
    intro N
    have htel : ∑ k ∈ Finset.range N, (e k - e (k + 1)) = e 0 - e N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, a * (d k) ^ 2
        ≤ ∑ k ∈ Finset.range N, (e k - e (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [he_desc k]
      _ = e 0 - e N := htel
      _ ≤ e 0 - c_star := by linarith [hc_le N]
  have hd_tendsto : Tendsto d atTop (𝓝 0) := by
    have hsum_sq : Summable (fun k ↦ a * (d k) ^ 2) :=
      summable_of_sum_range_le (fun k ↦ mul_nonneg ha.le (sq_nonneg _)) hstep_sq_sum
    have hsq0 : Tendsto (fun k ↦ (d k) ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ ha.ne'] using hsum_sq.tendsto_atTop_zero.const_mul a⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (hd_nn k)
  have hΩ_crit : ∀ x ∈ PaperLib.Optimization.omegaLimitSet z,
      (0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff E x := by
    intro x hx
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hx
    have hσ_succ : ∀ j, ∃ m, σ (j + 1) = m + 1 := fun j ↦
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by
        have hpos : 0 < σ (j + 1) := (Nat.zero_le (σ 0)).trans_lt (hσ_mono (Nat.succ_pos j))
        exact hpos.ne')).ne'
    choose m hm using hσ_succ
    choose w hw_mem hw_norm using hH2
    have hm_tendsto : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ_mono.tendsto_atTop (N + 1)
      refine ⟨J, fun j hj ↦ ?_⟩
      have h1 : N + 1 ≤ σ (j + 1) := hJ (j + 1) (hj.trans (Nat.le_succ j))
      rw [hm j] at h1
      omega
    have hw_zero : Tendsto (fun j ↦ w (m j)) atTop (𝓝 (0 : H →L[ℝ] ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hw_norm (m j))
        (by simpa using (hd_tendsto.comp hm_tendsto).const_mul b)
    have hu_lim : Tendsto (fun j ↦ z (m j + 1)) atTop (𝓝 x) :=
      (hσ_lim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [Function.comp_apply, hm j]
    have hval_lim : Tendsto (fun j ↦ (E (z (m j + 1))).toReal) atTop (𝓝 (E x).toReal) := by
      have hEx : (E x).toReal = c_star := by rw [hΩ_const x hx, EReal.toReal_coe]
      rw [hEx]
      exact (he_lim.comp (hσ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).congr fun j ↦ by
        simp [e, Function.comp_apply, hm j]
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto (hbot x)
      (by rw [hΩ_const x hx]; exact EReal.coe_ne_top _) (fun j ↦ hw_mem (m j))
      hu_lim hval_lim hw_zero
  have hsumm : Summable d := by
    by_cases hhit : ∃ k₀, e k₀ = c_star
    · rcases hhit with ⟨k₀, hk₀⟩
      have hzero : ∀ k ≥ k₀, d k = 0 := fun k hk ↦ by
        have h1 : e (k + 1) = c_star :=
          le_antisymm ((he_anti (hk.trans (Nat.le_succ k))).trans_eq hk₀) (hc_le (k + 1))
        have h2 : e k = c_star := le_antisymm ((he_anti hk).trans_eq hk₀) (hc_le k)
        have hsq : a * (d k) ^ 2 ≤ 0 := by linarith [he_desc k]
        have hsq0 : (d k) ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hsq ha) (sq_nonneg _)
        exact sq_eq_zero_iff.1 hsq0
      rw [← summable_nat_add_iff k₀]
      exact (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦
        (hzero (k + k₀) (Nat.le_add_left k₀ k)).symm
    · push Not at hhit
      have he_gt : ∀ k, c_star < e k := fun k ↦ lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k))
      obtain ⟨ε, hε_pos, η, ψ, hKL⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
        hΩ_comp ⟨x₀, hx₀Ω⟩ hΩ_const (fun x hx ↦ hkl x ⟨0, hΩ_crit x hx⟩)
      have hdist_ev : ∀ᶠ k in atTop,
          Metric.infDist (z k) (PaperLib.Optimization.omegaLimitSet z) < ε :=
        (PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd).eventually
          (Iio_mem_nhds hε_pos)
      have he_ev : ∀ᶠ k in atTop, e k < c_star + η :=
        he_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_star hKL.1.eta_pos))
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hdist_ev.and he_ev)
      let Δ : ℕ → ℝ := fun k ↦ ψ (e k - c_star) - ψ (e (k + 1) - c_star)
      have hstep_ineq : ∀ m ≥ K, 2 * d (m + 1) ≤ d m + (b / a) * Δ (m + 1) := fun m hm ↦ by
        have hm1 : K ≤ m + 1 := hm.trans (Nat.le_succ m)
        obtain ⟨hdist_m1, he_m1⟩ := hK (m + 1) hm1
        obtain ⟨w, hw_mem, hw_norm⟩ := hH2 m
        have he_mem : (E (z (m + 1))).toReal ∈ Ioo c_star (c_star + η) := ⟨he_gt (m + 1), he_m1⟩
        have hkl_m1 := hKL.2 (z (m + 1)) hdist_m1 (hbot _) (htop _) he_mem w hw_mem
        have hderiv_pos : 0 < deriv ψ (e (m + 1) - c_star) :=
          hKL.1.deriv_pos ⟨sub_pos.2 (he_gt (m + 1)), by linarith⟩
        have h1_le : 1 ≤ deriv ψ (e (m + 1) - c_star) * (b * d m) :=
          hkl_m1.trans (mul_le_mul_of_nonneg_left hw_norm hderiv_pos.le)
        have htan : deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2)) ≤ Δ (m + 1) := by
          have h := hKL.1.mul_sub_le_sub (sub_nonneg.2 (hc_le (m + 2)))
            (sub_le_sub_right (he_anti (Nat.le_succ (m + 1))) c_star) (by linarith)
            (sub_pos.2 (he_gt (m + 1)))
          simpa [Δ, sub_sub_sub_cancel_right] using h
        have hΔ_nonneg : 0 ≤ Δ (m + 1) :=
          (mul_nonneg hderiv_pos.le (sub_nonneg.2 (he_anti (Nat.le_succ (m + 1))))).trans htan
        have hquad : d (m + 1) ^ 2 ≤ ((b / a) * Δ (m + 1)) * d m := by
          have ha_d : a * d (m + 1) ^ 2 ≤ e (m + 1) - e (m + 2) := by linarith [he_desc (m + 1)]
          have hmul : a * d (m + 1) ^ 2 ≤
              (deriv ψ (e (m + 1) - c_star) * (b * d m)) * (e (m + 1) - e (m + 2)) :=
            calc a * d (m + 1) ^ 2
                = 1 * (a * d (m + 1) ^ 2) := (one_mul _).symm
              _ ≤ (deriv ψ (e (m + 1) - c_star) * (b * d m)) * (e (m + 1) - e (m + 2)) :=
                  mul_le_mul h1_le ha_d (mul_nonneg ha.le (sq_nonneg _))
                    (mul_nonneg hderiv_pos.le (mul_nonneg hb.le (hd_nn m)))
          have hmul2 : a * d (m + 1) ^ 2 ≤ b * d m * Δ (m + 1) := by
            calc a * d (m + 1) ^ 2
                ≤ b * d m * (deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2))) := by
                  linarith
              _ ≤ b * d m * Δ (m + 1) :=
                  mul_le_mul_of_nonneg_left htan (mul_nonneg hb.le (hd_nn m))
          rw [show ((b / a) * Δ (m + 1)) * d m = (b * d m * Δ (m + 1)) / a by ring]
          exact (le_div_iff₀ ha).2 (by linarith)
        have hC_nn : 0 ≤ (b / a) * Δ (m + 1) := mul_nonneg (div_pos hb ha).le hΔ_nonneg
        have hsq : (2 * d (m + 1)) ^ 2 ≤ (d m + (b / a) * Δ (m + 1)) ^ 2 := by
          nlinarith [sq_nonneg (d m - (b / a) * Δ (m + 1))]
        nlinarith [hd_nn (m + 1), hd_nn m]
      have htel_Δ : ∀ N : ℕ, ∑ j ∈ Finset.range N, Δ (K + j + 1) =
          ψ (e (K + 1) - c_star) - ψ (e (K + N + 1) - c_star) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have hidx : K + N + 1 + 1 = K + (N + 1) + 1 := by omega
          simp only [Δ, hidx]
          ring
      have hpartial : ∀ N : ℕ, ∑ j ∈ Finset.range N, d (K + j + 1) ≤
          d K + (b / a) * ψ (e (K + 1) - c_star) := fun N ↦ by
        have hsum_ineq : 2 * ∑ j ∈ Finset.range N, d (K + j + 1) ≤
            (∑ j ∈ Finset.range N, d (K + j)) + (b / a) * ∑ j ∈ Finset.range N, Δ (K + j + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ hstep_ineq (K + j) (Nat.le_add_right K j)
        have hshift : ∑ j ∈ Finset.range N, d (K + j) ≤
            d K + ∑ j ∈ Finset.range N, d (K + j + 1) := by
          induction N with
          | zero => simp [hd_nn]
          | succ N _ =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ]
            have hcongr : ∑ j ∈ Finset.range N, d (K + (j + 1)) =
                ∑ j ∈ Finset.range N, d (K + j + 1) := rfl
            rw [add_zero, hcongr]
            linarith [hd_nn (K + N + 1)]
        have hψ_nn : 0 ≤ ψ (e (K + N + 1) - c_star) :=
          hKL.1.nonneg ⟨sub_nonneg.2 (hc_le _), by
            linarith [(hK (K + N + 1) (by omega)).2]⟩
        rw [htel_Δ N] at hsum_ineq
        have hba_nn : 0 ≤ b / a := (div_pos hb ha).le
        nlinarith
      have hsumm_shift : Summable (fun j ↦ d (j + (K + 1))) :=
        summable_of_sum_range_le (fun _ ↦ hd_nn _) (fun N ↦ by
          convert hpartial N using 1
          exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega)
      exact (summable_nat_add_iff (K + 1)).1 hsumm_shift
  exact ⟨hΩ_crit, ⟨c_star, he_lim, hΩ_const⟩, hsumm⟩

/-- **Whole-sequence finite-length convergence from step-norm dominance**: under the hypotheses
of `summable_step_and_tendsto_of_kl_descent`, if `‖z (k + 1) - z k‖ ≤ c₀ * (d k + d (k + 1))`
for some `c₀ : ℝ`, then `z` has finite length `Summable (fun k ↦ ‖z (k + 1) - z k‖)` and
converges to a critical point `z_star` of `E`. -/
theorem tendsto_of_kl_descent_with_dominance {E : H → EReal} {z : ℕ → H} {d : ℕ → ℝ}
    {a b c₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbot : ∀ x, E x ≠ ⊥)
    (hkl : VariationalAnalysis.IsSubdiffKLFun E)
    (hbdd : Bornology.IsBounded (range z))
    (htop : ∀ k, E (z k) ≠ ⊤)
    (hd_nn : ∀ k, 0 ≤ d k)
    (hdom : ∀ k, ‖z (k + 1) - z k‖ ≤ c₀ * (d k + d (k + 1)))
    (hH1 : ∀ k, E (z (k + 1)) + ((a * (d k) ^ 2 : ℝ) : EReal) ≤ E (z k))
    (hH2 : ∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff E (z (k + 1)), ‖w‖ ≤ b * d k)
    (hH3 : ∀ (x : H) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      E x ≠ ⊤ ∧ Tendsto (fun j ↦ (E (z (σ j))).toReal) atTop (𝓝 (E x).toReal)) :
    (∀ x ∈ PaperLib.Optimization.omegaLimitSet z,
      (0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff E x) ∧
      (∃ c_star : ℝ, Tendsto (fun k ↦ (E (z k)).toReal) atTop (𝓝 c_star) ∧
        ∀ x ∈ PaperLib.Optimization.omegaLimitSet z, E x = (c_star : EReal)) ∧
      Summable d ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star : H, Tendsto z atTop (𝓝 z_star) ∧
        (0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff E z_star := by
  obtain ⟨hΩ, hc, hsumm_d⟩ :=
    summable_step_and_tendsto_of_kl_descent ha hb hbot hkl hbdd htop hd_nn hH1 hH2 hH3
  have hsumm_z : Summable (fun k ↦ ‖z (k + 1) - z k‖) := by
    have hsum2 : Summable (fun k ↦ c₀ * (d k + d (k + 1))) :=
      (hsumm_d.add ((summable_nat_add_iff 1).2 hsumm_d)).mul_left c₀
    exact hsum2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  have hcauchy : CauchySeq z := cauchySeq_of_summable_dist (by
    simpa [dist_eq_norm, norm_sub_rev] using hsumm_z)
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨hΩ, hc, hsumm_d, hsumm_z, z_star, hz_lim,
    hΩ z_star (PaperLib.Optimization.mem_omegaLimitSet_of_tendsto hz_lim)⟩

end GeneralizedKLDescent

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem exists_nontrivial_kl_descent_step_witness :
    ∃ (E : ℝ → EReal) (z : ℕ → ℝ) (d : ℕ → ℝ),
      VariationalAnalysis.IsSubdiffKLFun E ∧
      Summable d ∧ Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      Tendsto z atTop (𝓝 0) := by
  let E : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  let z : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let d : ℕ → ℝ := fun k ↦ ‖z (k + 1) - z k‖
  have hc1_sq : ContDiff ℝ 1 (fun t : ℝ ↦ t ^ 2) := (contDiff_id (E := ℝ)).pow 2
  have hderiv_sq : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    simpa using (hasDerivAt_pow 2 t)
  have hkl : VariationalAnalysis.IsSubdiffKLFun E := by
    intro x _
    by_cases hx : x = 0
    · subst hx
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem,
        1, TauCeti.lojasiewiczProfile 1 (1 / 2),
        TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos
          ⟨by norm_num, by norm_num⟩, fun y _ _ _ hyval ξ hξ ↦ ?_⟩
      have hξeq : ξ = fderiv ℝ (fun t : ℝ ↦ t ^ 2) y := by
        have heq := VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
          (g := fun t : ℝ ↦ t ^ 2) (x := y) hc1_sq.contDiffAt
        rwa [heq, Set.mem_singleton_iff] at hξ
      have hfd : fderiv ℝ (fun t : ℝ ↦ t ^ 2) y = (2 * y) • ContinuousLinearMap.id ℝ ℝ := by
        ext
        have hd := (hderiv_sq y).hasFDerivAt.fderiv
        rw [hd]
        simp [mul_comm]
      have hnorm : ‖ξ‖ = 2 * |y| := by
        rw [hξeq, hfd, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos two_pos]
      dsimp only [E] at hyval ⊢
      simp only [EReal.toReal_coe, zero_pow two_ne_zero] at hyval ⊢
      have hy_pos : (0 : ℝ) < y ^ 2 := by linarith [hyval.1]
      rw [sub_zero, TauCeti.deriv_lojasiewiczProfile (by norm_num) hy_pos, hnorm, one_mul,
        Real.rpow_neg hy_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
      have hpos_abs : 0 < |y| := abs_pos.2 (sq_pos_iff.1 hy_pos)
      field_simp [hpos_abs.ne']
      norm_num
    · have h0 : (0 : ℝ →L[ℝ] ℝ) ∉ VariationalAnalysis.limitingSubdiff E x := by
        rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hc1_sq.contDiffAt,
          Set.mem_singleton_iff]
        intro h
        have h1 := congrArg (· (1 : ℝ)) h
        have hd := (hderiv_sq x).hasFDerivAt.fderiv
        rw [hd] at h1
        have hx0 : (0 : ℝ) = 2 * x := by simpa using h1
        exact hx (by linarith)
      exact VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _) h0
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd_sum : Summable d := by
    have hEq : d = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := funext fun k ↦ by
      dsimp [d, z, Real.norm_eq_abs]
      rw [pow_succ, show (1 / 2 : ℝ) ^ k * (1 / 2) - (1 / 2 : ℝ) ^ k =
        -((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [hEq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact ⟨E, z, d, hkl, hd_sum, hd_sum, hz_lim⟩

private theorem exists_nontrivial_not_summable_without_relError :
    ∃ (E : ℝ → EReal) (z : ℕ → ℝ) (d : ℕ → ℝ),
      VariationalAnalysis.IsSubdiffKLFun E ∧
      Bornology.IsBounded (range z) ∧
      (∀ k, 0 ≤ d k) ∧
      (∀ k, E (z (k + 1)) + (((d k) ^ 2 : ℝ) : EReal) ≤ E (z k)) ∧
      ¬ Summable d := by
  let E : ℝ → EReal := fun x ↦ (x : EReal)
  let z : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  let d : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
  have hkl : VariationalAnalysis.IsSubdiffKLFun E := by
    intro x _
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem,
      1, TauCeti.lojasiewiczProfile 1 0,
      TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos ⟨le_rfl, zero_lt_one⟩,
      fun y _ _ _ hyval ξ hξ ↦ ?_⟩
    have hξeq : ξ = ContinuousLinearMap.id ℝ ℝ := by
      have heq := VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (g := fun t : ℝ ↦ t) (x := y) contDiffAt_id
      rwa [heq, Set.mem_singleton_iff, fderiv_fun_id] at hξ
    rw [hξeq, ContinuousLinearMap.norm_id,
      TauCeti.deriv_lojasiewiczProfile zero_lt_one (sub_pos.2 hyval.1)]
    simp
  have hbdd : Bornology.IsBounded (range z) := by
    rw [Metric.isBounded_iff]
    refine ⟨2, fun x hx y hy ↦ ?_⟩
    rcases hx with ⟨k, rfl⟩
    rcases hy with ⟨m, rfl⟩
    have hk0 : 0 ≤ z k := by dsimp [z]; positivity
    have hm0 : 0 ≤ z m := by dsimp [z]; positivity
    have hk1 : z k ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hm1 : z m ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ by dsimp [d]; positivity
  have hdec : ∀ k, E (z (k + 1)) + (((d k) ^ 2 : ℝ) : EReal) ≤ E (z k) := fun k ↦ by
    dsimp only [E, z, d]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2' : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have heq : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [heq]
    have h1 : 1 / ((k : ℝ) + 2) + (1 / ((k : ℝ) + 2)) ^ 2 =
        ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2 := by
      field_simp; ring
    rw [h1, div_le_div_iff₀ (sq_pos_of_pos hk2') hk1]
    nlinarith
  have hnot_sum : ¬ Summable d := by
    intro hs
    have hnat := (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 2).1
      (hs.congr fun k ↦ by dsimp [d]; push_cast; ring_nf)
    exact Real.not_summable_one_div_natCast hnat
  exact ⟨E, z, d, hkl, hbdd, hd_nn, hdec, hnot_sum⟩

end Witnesses

end PaperLib.Optimization

end
