/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.Coefficients

import PaperLib.NumberTheory.Analytic.SelbergDelange.CesaroAsymptotic
import PaperLib.NumberTheory.Analytic.SelbergDelange.CesaroPerron

/-!
# The Selberg–Delange Theorem

This module completes the proof of the uniform Selberg–Delange theorem for Dirichlet series
satisfying `HasPropertyP a G w c₀ δ M` with `‖w‖ ≤ 1` and bounded coefficients, together with
explicit coefficient recurrences linking the Cesàro-1 and unsmoothed asymptotic expansions and
base-case instantiations at `w = 0` and `w = 1`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `AnalyticNumberTheory.selbergDelangeKappa_succ_eq_cesaro`,
  `AnalyticNumberTheory.selbergDelangeMu_succ_eq_cesaro`: exact recurrences connecting
  `selbergDelangeKappa` / `selbergDelangeMu` with `selbergDelangeCesaroKappa` /
  `selbergDelangeCesaroMu`.
- `AnalyticNumberTheory.selberg_delange_of_bound`: uniform Selberg–Delange asymptotic for
  general bounded coefficients `‖a n‖ ≤ M_a` (`0 ≤ M_a`) with error
  `C * (M + M_a) * x * (Real.log x) ^ (w.re - 1 - J)` for all `3 ≤ x`.
- `AnalyticNumberTheory.selberg_delange_bounded`: unit-bounded specialization (`‖a n‖ ≤ 1`,
  `1 ≤ M`) with error `C * M * x * (Real.log x) ^ (w.re - 1 - J)` for all `3 ≤ x`.
- `AnalyticNumberTheory.selbergDelangeMu_one_zero`,
  `AnalyticNumberTheory.selbergDelangeMu_one_one`,
  `AnalyticNumberTheory.hasPropertyP_indicator_one`,
  `AnalyticNumberTheory.hasPropertyP_const_one`,
  `AnalyticNumberTheory.sum_indicator_one_eq`: base-case specializations at `w = 0` and `w = 1`.

## References

- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. 163, Amer. Math. Soc., 2015, Ch. II.5, Theorem 5.2, `doi:10.1090/gsm/163`.
- H. Delange, *Sur des formules de Atle Selberg*, Acta Arith. **19** (1971), no. 2, 105–146,
  `doi:10.4064/aa-19-2-105-146`.
- A. Selberg, *Note on a paper by L. G. Sathe*, J. Indian Math. Soc. (N.S.) **18** (1954),
  83–87, `doi:10.18311/jims/1954/17018`.
* Nicolas Robles, *Heath-Brown identities for fractional powers of $ζ$*, arXiv:2608.07198 (2026)
  (source licensed under CC BY 4.0).

## Tags

Selberg–Delange theorem, Dirichlet series, analytic number theory, Cesàro summation,
asymptotic expansion
-/

public section

namespace AnalyticNumberTheory

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Part 1: Recurrences Between Cesàro-1 and Unsmoothed Coefficients -/

private lemma iteratedDeriv_add_one_mul {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    ∀ (n : ℕ), ∀ s ∈ U,
      iteratedDeriv n (fun z ↦ (z + 1) * f z) s =
        (s + 1) * iteratedDeriv n f s + (n : ℂ) * iteratedDeriv (n - 1) f s := by
  have hdiff_k : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) U := fun k ↦ by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      have h1 : DifferentiableOn ℂ (deriv (iteratedDeriv k f)) U := ih.deriv hU
      simpa only [iteratedDeriv_succ] using h1
  intro n
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    have heq : iteratedDeriv n (fun z ↦ (z + 1) * f z) =ᶠ[𝓝 s]
        fun z ↦ (z + 1) * iteratedDeriv n f z + (n : ℂ) * iteratedDeriv (n - 1) f z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hs, fun z hz ↦ ih z hz⟩
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hd1 : HasDerivAt (fun z : ℂ ↦ (z + 1) * iteratedDeriv n f z)
        (1 * iteratedDeriv n f s + (s + 1) * iteratedDeriv (n + 1) f s) s := by
      have hdn : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f s) s := by
        rw [iteratedDeriv_succ]; exact ((hdiff_k n).differentiableAt (hU.mem_nhds hs)).hasDerivAt
      exact ((hasDerivAt_id s).add_const (1 : ℂ)).mul hdn
    cases n with
    | zero =>
      have hzero : (fun z : ℂ ↦ (z + 1) * iteratedDeriv 0 f z + (0 : ℂ) * iteratedDeriv 0 f z) =
          fun z : ℂ ↦ (z + 1) * iteratedDeriv 0 f z := by funext z; simp
      rw [Nat.cast_zero, Nat.zero_sub, hzero, hd1.deriv]
      simp only [iteratedDeriv_zero, one_mul]
      ring
    | succ m =>
      have hdm : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f s) s := by
        rw [iteratedDeriv_succ]; exact ((hdiff_k m).differentiableAt (hU.mem_nhds hs)).hasDerivAt
      have hdtot : HasDerivAt
          (fun z : ℂ ↦ (z + 1) * iteratedDeriv (m + 1) f z +
            ((m + 1 : ℕ) : ℂ) * iteratedDeriv m f z)
          ((1 * iteratedDeriv (m + 1) f s + (s + 1) * iteratedDeriv (m + 2) f s) +
            ((m + 1 : ℕ) : ℂ) * iteratedDeriv (m + 1) f s) s :=
        hd1.add (hdm.const_mul ((m + 1 : ℕ) : ℂ))
      rw [Nat.add_sub_cancel, hdtot.deriv]; push_cast; ring

/-- Recurrence connecting `selbergDelangeKappa` to `selbergDelangeCesaroKappa`:
`κ_{j + 1} = 2 κ^I_{j + 1} + κ^I_j` whenever `selbergDelangeCesaroHolFactor G w` is holomorphic on
an open disk `ball 1 r` (`0 < r ≤ 1`). -/
theorem selbergDelangeKappa_succ_eq_cesaro {G : ℂ → ℂ} {w : ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hdiff : DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Metric.ball (1 : ℂ) r))
    (j : ℕ) :
    selbergDelangeKappa G w (j + 1) =
      2 * selbergDelangeCesaroKappa G w (j + 1) + selbergDelangeCesaroKappa G w j := by
  have heq : selbergDelangeHolFactor G w =ᶠ[𝓝 (1 : ℂ)]
      fun s ↦ (s + 1) * selbergDelangeCesaroHolFactor G w s := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball (1 : ℂ) r, Metric.ball_mem_nhds 1 hr0, fun s hs ↦ ?_⟩
    have hs1_ne : s + 1 ≠ 0 := fun h0 ↦ by
      have hd : ‖s - 1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre := abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hd.le)
      have hre0 := congrArg Complex.re h0
      simp only [sub_re, one_re, add_re, zero_re] at hre hre0; linarith
    dsimp only
    rw [selbergDelangeHolFactor_def, selbergDelangeCesaroHolFactor_def]
    field_simp [hs1_ne]
  have h1mem : (1 : ℂ) ∈ Metric.ball (1 : ℂ) r := Metric.mem_ball_self hr0
  have hderiv := iteratedDeriv_add_one_mul Metric.isOpen_ball hdiff (j + 1) 1 h1mem
  rw [selbergDelangeKappa_def, selbergDelangeCesaroKappa_def, selbergDelangeCesaroKappa_def,
    heq.iteratedDeriv_eq (j + 1), hderiv, Nat.add_sub_cancel, Nat.factorial_succ]
  have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1_ne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  push_cast; field_simp [hfac_ne, hj1_ne]; ring

/-- Recurrence connecting `selbergDelangeMu` to `selbergDelangeCesaroMu`:
`μ_{j + 1} = 2 μ^I_{j + 1} + (w - (j + 1)) μ^I_j` (valid for all `w : ℂ`, including poles of `Γ`).
-/
theorem selbergDelangeMu_succ_eq_cesaro {G : ℂ → ℂ} {w : ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hdiff : DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Metric.ball (1 : ℂ) r))
    (j : ℕ) :
    selbergDelangeMu G w (j + 1) =
      2 * selbergDelangeCesaroMu G w (j + 1) +
        (w - ((j + 1 : ℕ) : ℂ)) * selbergDelangeCesaroMu G w j := by
  have hΓ := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (w - ((j + 1 : ℕ) : ℂ))
  have hshift : w - ((j + 1 : ℕ) : ℂ) + 1 = w - (j : ℂ) := by push_cast; ring
  rw [hshift] at hΓ
  rw [selbergDelangeMu_def, selbergDelangeCesaroMu_def, selbergDelangeCesaroMu_def,
    selbergDelangeKappa_succ_eq_cesaro hr0 hr1 hdiff j, add_div, mul_div_assoc,
    div_eq_mul_inv (selbergDelangeCesaroKappa G w j), hΓ, div_eq_mul_inv]
  ring

private lemma sum_cesaro_deriv_eq {G : ℂ → ℂ} {w : ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hdiff : DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Metric.ball (1 : ℂ) r))
    (P : ℕ → ℂ) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1),
        selbergDelangeCesaroMu G w k * (2 * P k + (w - 1 - (k : ℂ)) * P (k + 1)) =
      (∑ j ∈ Finset.range (m + 1), selbergDelangeMu G w j * P j) +
        (w - 1 - (m : ℂ)) * selbergDelangeCesaroMu G w m * P (m + 1) := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero,
      selbergDelangeMu_zero, selbergDelangeCesaroMu_zero]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m + 1),
      selbergDelangeMu_succ_eq_cesaro hr0 hr1 hdiff m]
    push_cast; ring

/-! ### Part 2: Second-Order Finite-Difference Expansion of Cesàro Main Terms -/

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx)

private lemma norm_sub_one_sub_nat_le {w : ℂ} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖w - 1 - (k : ℂ)‖ ≤ (k : ℝ) + 2 := by
  calc ‖w - 1 - (k : ℂ)‖ ≤ ‖w - 1‖ + ‖(k : ℂ)‖ := norm_sub_le _ _
    _ ≤ (‖w‖ + ‖(1 : ℂ)‖) + (k : ℝ) := add_le_add (norm_sub_le w 1) (by simp)
    _ ≤ (k : ℝ) + 2 := by simp only [norm_one]; linarith

private noncomputable def cesaroTerm (α : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ 2 * (Real.log y : ℂ) ^ α

private noncomputable def cesaroTermDeriv (α : ℂ) (y : ℝ) : ℂ :=
  2 * (y : ℂ) * (Real.log y : ℂ) ^ α + α * (y : ℂ) * (Real.log y : ℂ) ^ (α - 1)

private noncomputable def cesaroTermDeriv2 (α : ℂ) (y : ℝ) : ℂ :=
  2 * (Real.log y : ℂ) ^ α + 3 * α * (Real.log y : ℂ) ^ (α - 1) +
    α * (α - 1) * (Real.log y : ℂ) ^ (α - 2)

private lemma hasDerivAt_ofReal_log_cpow {y : ℝ} (hy : 1 < y) (α : ℂ) :
    HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ) ^ α)
      (α * (Real.log y : ℂ) ^ (α - 1) * ((y : ℂ)⁻¹)) y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hslit : (Real.log y : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hlog)
  have hcpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ α)
      (α * (Real.log y : ℂ) ^ (α - 1)) (Real.log y) :=
    (Complex.hasStrictDerivAt_cpow_const (x := (Real.log y : ℂ)) (c := α)
      hslit).hasDerivAt.comp_ofReal
  refine (hcpow.scomp y (Real.hasDerivAt_log hy0.ne')).congr_deriv ?_
  rw [Complex.real_smul, Complex.ofReal_inv, mul_comm]

private lemma hasDerivAt_cesaroTerm {y : ℝ} (hy : 1 < y) (α : ℂ) :
    HasDerivAt (cesaroTerm α) (cesaroTermDeriv α y) y := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hy).ne'
  have hsq : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    have h := (hasDerivAt_pow 2 y).ofReal_comp
    have hfn : (fun u : ℝ ↦ ((u ^ 2 : ℝ) : ℂ)) = fun u : ℝ ↦ (u : ℂ) ^ 2 :=
      funext fun u ↦ by simp
    rw [hfn] at h
    exact h.congr_deriv (by simp)
  have hmul := hsq.mul (hasDerivAt_ofReal_log_cpow hy α)
  refine hmul.congr_deriv ?_
  dsimp only [cesaroTermDeriv]; field_simp [hy0]

private lemma hasDerivAt_cesaroTermDeriv {y : ℝ} (hy : 1 < y) (α : ℂ) :
    HasDerivAt (cesaroTermDeriv α) (cesaroTermDeriv2 α y) y := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hy).ne'
  have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have h1 := (hid.const_mul (2 : ℂ)).mul (hasDerivAt_ofReal_log_cpow hy α)
  have h2 := (hid.const_mul α).mul (hasDerivAt_ofReal_log_cpow hy (α - 1))
  refine (h1.add h2).congr_deriv ?_
  dsimp only [cesaroTermDeriv2]
  have hsub : α - 1 - 1 = α - 2 := by ring
  rw [hsub]; field_simp [hy0]; ring

private lemma norm_cesaroTermDeriv2_le {w : ℂ} {u : ℝ} (hw : ‖w‖ ≤ 1) (hu : 3 ≤ u) (k : ℕ) :
    ‖cesaroTermDeriv2 (w - 1 - (k : ℂ)) u‖ ≤
      2 + 3 * ((k : ℝ) + 2) + ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
  set α : ℂ := w - 1 - (k : ℂ)
  have hL1 : 1 < Real.log u := one_lt_log_of_three_le hu
  have hL_pos : 0 < Real.log u := zero_lt_one.trans hL1
  have hw_hi : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  have hpow_le : ∀ m : ℝ, 0 ≤ m → ‖(Real.log u : ℂ) ^ (α - (m : ℂ))‖ ≤ 1 := fun m hm ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hL_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hL1.le (by simp [α]; linarith)).trans_eq
      (Real.rpow_zero _)
  have hα0 : ‖(Real.log u : ℂ) ^ α‖ ≤ 1 := by simpa using hpow_le 0 le_rfl
  have hα1 : ‖(Real.log u : ℂ) ^ (α - 1)‖ ≤ 1 := by simpa using hpow_le 1 zero_le_one
  have hα2 : ‖(Real.log u : ℂ) ^ (α - 2)‖ ≤ 1 := by simpa using hpow_le 2 (by norm_num)
  have hnα : ‖α‖ ≤ (k : ℝ) + 2 := norm_sub_one_sub_nat_le hw k
  have hnα1 : ‖α - 1‖ ≤ (k : ℝ) + 3 := (norm_sub_le α 1).trans (by simp only [norm_one]; linarith)
  dsimp only [cesaroTermDeriv2]
  have h1 : ‖2 * (Real.log u : ℂ) ^ α‖ ≤ 2 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have h2 : ‖3 * α * (Real.log u : ℂ) ^ (α - 1)‖ ≤ 3 * ((k : ℝ) + 2) := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    exact (mul_le_of_le_one_right (by positivity) hα1).trans (by linarith)
  have h3 : ‖α * (α - 1) * (Real.log u : ℂ) ^ (α - 2)‖ ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hα2).trans
      (mul_le_mul hnα hnα1 (norm_nonneg _) (by positivity))
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

private lemma norm_cesaroTerm_diff_sub_deriv_le {w : ℂ} {x h : ℝ} (hw : ‖w‖ ≤ 1) (hx : 3 ≤ x)
    (hh : 0 < h) (k : ℕ) :
    ‖(cesaroTerm (w - 1 - (k : ℂ)) (x + h) - cesaroTerm (w - 1 - (k : ℂ)) x) / (h : ℂ) -
        cesaroTermDeriv (w - 1 - (k : ℂ)) x‖ ≤
      (2 + 3 * ((k : ℝ) + 2) + ((k : ℝ) + 2) * ((k : ℝ) + 3)) * h := by
  set α : ℂ := w - 1 - (k : ℂ)
  set B : ℝ := 2 + 3 * ((k : ℝ) + 2) + ((k : ℝ) + 2) * ((k : ℝ) + 3)
  have hB : 0 ≤ B := by positivity
  -- Step 1: Show `cesaroTermDeriv2` is continuous and bound the increment of `cesaroTermDeriv`.
  have hcpow_cont : ∀ (β : ℂ) (a b : ℝ), 3 ≤ a → a ≤ b →
      ContinuousOn (fun u : ℝ ↦ (Real.log u : ℂ) ^ β) (Set.uIcc a b) := fun β a b ha hab u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hu1 : 1 < u := by linarith [hu.1]
    exact (hasDerivAt_ofReal_log_cpow hu1 β).continuousAt.continuousWithinAt
  have hd2_int : ∀ t ∈ Set.uIcc x (x + h),
      IntervalIntegrable (cesaroTermDeriv2 α) volume x t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hcont : ContinuousOn (cesaroTermDeriv2 α) (Set.uIcc x t) := by
      change ContinuousOn (fun y : ℝ ↦ 2 * (Real.log y : ℂ) ^ α +
        3 * α * (Real.log y : ℂ) ^ (α - 1) + α * (α - 1) * (Real.log y : ℂ) ^ (α - 2))
        (Set.uIcc x t)
      exact ((continuousOn_const.mul (hcpow_cont α x t hx ht.1)).add
        (continuousOn_const.mul (hcpow_cont (α - 1) x t hx ht.1))).add
        (continuousOn_const.mul (hcpow_cont (α - 2) x t hx ht.1))
    exact hcont.intervalIntegrable
  have hd1_diff : ∀ t ∈ Set.uIcc x (x + h),
      ‖cesaroTermDeriv α t - cesaroTermDeriv α x‖ ≤ B * h := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hasDerivAt_cesaroTermDeriv (by
        rw [Set.uIcc_of_le ht.1] at hu; linarith [hu.1]) α) (hd2_int t (by
          rw [Set.uIcc_of_le (by linarith)]; exact ht))
    rw [← hftc]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (f := cesaroTermDeriv2 α)
      (C := B) fun u hu ↦ by
        rw [Set.uIoc_of_le ht.1] at hu
        exact norm_cesaroTermDeriv2_le hw (by linarith [hu.1]) k
    rw [abs_of_nonneg (by linarith [ht.1])] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (show t - x ≤ h by linarith [ht.2]) hB)
  -- Step 2: Integrate `cesaroTermDeriv α t - cesaroTermDeriv α x` on `[x, x + h]`, divide by `h`.
  have hd1_int : IntervalIntegrable (fun t : ℝ ↦ cesaroTermDeriv α t - cesaroTermDeriv α x)
      volume x (x + h) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.sub ?_ continuousOn_const)
    change ContinuousOn (fun y : ℝ ↦
      2 * (y : ℂ) * (Real.log y : ℂ) ^ α + α * (y : ℂ) * (Real.log y : ℂ) ^ (α - 1))
      (Set.uIcc x (x + h))
    have hofR : ContinuousOn (fun u : ℝ ↦ (u : ℂ)) (Set.uIcc x (x + h)) := by fun_prop
    exact ((continuousOn_const.mul hofR).mul (hcpow_cont α x (x + h) hx (by linarith))).add
      ((continuousOn_const.mul hofR).mul (hcpow_cont (α - 1) x (x + h) hx (by linarith)))
  have hftc1 : ∫ t in x..(x + h), (cesaroTermDeriv α t - cesaroTermDeriv α x) =
      (cesaroTerm α (x + h) - cesaroTerm α x) - (h : ℂ) * cesaroTermDeriv α x := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ cesaroTerm α u - (u : ℂ) * cesaroTermDeriv α x)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu
        have hlin : HasDerivAt (fun v : ℝ ↦ (v : ℂ) * cesaroTermDeriv α x)
            (cesaroTermDeriv α x) u := by
          simpa using ((hasDerivAt_id u).ofReal_comp).mul_const (cesaroTermDeriv α x)
        exact (hasDerivAt_cesaroTerm (by linarith [hu.1]) α).sub hlin) hd1_int
    rw [h1]; push_cast; ring
  have hmain : ‖(cesaroTerm α (x + h) - cesaroTerm α x) - (h : ℂ) * cesaroTermDeriv α x‖ ≤
      B * h * h := by
    rw [← hftc1]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := B * h) fun t ht ↦
      hd1_diff t (Set.uIoc_subset_uIcc ht)
    simpa [abs_of_pos hh] using hbd
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [show (cesaroTerm α (x + h) - cesaroTerm α x) / (h : ℂ) - cesaroTermDeriv α x =
      ((cesaroTerm α (x + h) - cesaroTerm α x) - (h : ℂ) * cesaroTermDeriv α x) / (h : ℂ) by
    field_simp [hhC]]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, div_le_iff₀ hh]
  exact hmain

/-! ### Part 3: The Selberg–Delange Theorem -/

private lemma norm_cesaroDerivSum_sub_main_le {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (J m : ℕ) (hJ_le : J ≤ m + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M x : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → 3 ≤ x →
      ‖(∑ k ∈ Finset.range (m + 1),
          selbergDelangeCesaroMu G w k * cesaroTermDeriv (w - 1 - (k : ℂ)) x) -
        (x : ℂ) * ∑ j ∈ Finset.range J,
          selbergDelangeMu G w j * ((Real.log x : ℂ) ^ (w - 1 - (j : ℂ)))‖ ≤
        C * M * x * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨r₁, _, hr₁, hr₁_le, _, _, hhol⟩ :=
    exists_selbergDelangeHolFactor_closedBall_bound hc₀ hδ₀ hδ₁
  choose Cμ hCμ_pos hCμ_bd using fun j : ℕ ↦ exists_norm_selbergDelangeMu_le hc₀ hδ₀ hδ₁ j
  choose CμI hCμI_pos hCμI_bd using fun k : ℕ ↦ exists_norm_selbergDelangeCesaroMu_le hc₀ hδ₀ hδ₁ k
  let C_tail : ℝ := (∑ j ∈ Finset.Ico J (m + 1), Cμ j) + ((m : ℝ) + 2) * CμI m
  have hC_tail : 0 < C_tail :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ (hCμ_pos j).le)
      (mul_pos (by positivity) (hCμI_pos m))
  refine ⟨C_tail, hC_tail, fun a G w M x hw hP hx ↦ ?_⟩
  have hM := hP.hM; set L : ℝ := Real.log x; have hx0 : 0 < x := by linarith
  have hL1 : 1 < L := one_lt_log_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  -- Step 1: Telescope the Cesàro derivative sum into unsmoothed main terms plus the `Ico` tail.
  obtain ⟨_, hH_ball, _, _⟩ := hhol a G w M hw hP
  have hH_open : DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Metric.ball (1 : ℂ) r₁) :=
    hH_ball.mono Metric.ball_subset_closedBall
  have htele := sum_cesaro_deriv_eq hr₁ (by linarith [hr₁_le.trans (min_le_right _ _)])
    hH_open (fun k ↦ (L : ℂ) ^ (w - 1 - (k : ℂ))) m
  have hDx_rew : (∑ k ∈ Finset.range (m + 1),
        selbergDelangeCesaroMu G w k * cesaroTermDeriv (w - 1 - (k : ℂ)) x) =
      (x : ℂ) * ∑ k ∈ Finset.range (m + 1), selbergDelangeCesaroMu G w k *
        (2 * ((L : ℂ) ^ (w - 1 - (k : ℂ))) +
          (w - 1 - (k : ℂ)) * ((L : ℂ) ^ (w - 1 - ((k + 1 : ℕ) : ℂ)))) := by
    dsimp only [cesaroTermDeriv]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show w - 1 - ((k + 1 : ℕ) : ℂ) = w - 1 - (k : ℂ) - 1 by push_cast; ring]; ring
  have hsplit_sum : ∑ j ∈ Finset.range (m + 1),
        selbergDelangeMu G w j * ((L : ℂ) ^ (w - 1 - (j : ℂ))) =
      (∑ j ∈ Finset.range J, selbergDelangeMu G w j * ((L : ℂ) ^ (w - 1 - (j : ℂ)))) +
      ∑ j ∈ Finset.Ico J (m + 1), selbergDelangeMu G w j * ((L : ℂ) ^ (w - 1 - (j : ℂ))) :=
    (Finset.sum_range_add_sum_Ico _ hJ_le).symm
  have hsub : (∑ k ∈ Finset.range (m + 1),
        selbergDelangeCesaroMu G w k * cesaroTermDeriv (w - 1 - (k : ℂ)) x) -
      (x : ℂ) * ∑ j ∈ Finset.range J, selbergDelangeMu G w j * ((L : ℂ) ^ (w - 1 - (j : ℂ))) =
      (x : ℂ) * ((∑ j ∈ Finset.Ico J (m + 1),
          selbergDelangeMu G w j * ((L : ℂ) ^ (w - 1 - (j : ℂ)))) +
        (w - 1 - (m : ℂ)) * selbergDelangeCesaroMu G w m *
          ((L : ℂ) ^ (w - 1 - ((m + 1 : ℕ) : ℂ)))) := by
    rw [hDx_rew, htele, hsplit_sum]; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  -- Step 2: Bound the truncated `Ico J (m + 1)` sum and the trailing boundary term.
  have hIco : ‖∑ j ∈ Finset.Ico J (m + 1),
        selbergDelangeMu G w j * ((L : ℂ) ^ (w - 1 - (j : ℂ)))‖ ≤
      (∑ j ∈ Finset.Ico J (m + 1), Cμ j) * (M * L ^ (w.re - 1 - (J : ℝ))) := by
    calc _ ≤ ∑ j ∈ Finset.Ico J (m + 1), Cμ j * (M * L ^ (w.re - 1 - (J : ℝ))) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
            have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
            have hpow : L ^ (w - 1 - (j : ℂ)).re ≤ L ^ (w.re - 1 - (J : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hL1.le (by simp; linarith)
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hL_pos]
            exact (mul_le_mul (hCμ_bd j a G w M hw hP) hpow (by positivity)
              (mul_nonneg (hCμ_pos j).le hM)).trans_eq (by ring)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hlast : ‖(w - 1 - (m : ℂ)) * selbergDelangeCesaroMu G w m *
        ((L : ℂ) ^ (w - 1 - ((m + 1 : ℕ) : ℂ)))‖ ≤
      ((m : ℝ) + 2) * CμI m * (M * L ^ (w.re - 1 - (J : ℝ))) := by
    have hn : ‖w - 1 - (m : ℂ)‖ ≤ (m : ℝ) + 2 := norm_sub_one_sub_nat_le hw m
    have hJm : (J : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hJ_le
    have hpow : L ^ (w - 1 - ((m + 1 : ℕ) : ℂ)).re ≤ L ^ (w.re - 1 - (J : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1.le (by simp; linarith)
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hL_pos]
    exact (mul_le_mul (mul_le_mul hn (hCμI_bd m a G w M hw hP) (norm_nonneg _) (by positivity))
      hpow (by positivity) (mul_nonneg (by positivity) (mul_nonneg (hCμI_pos m).le hM))).trans_eq
      (by ring)
  calc x * _ ≤ x * (C_tail * (M * L ^ (w.re - 1 - (J : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (by dsimp only [C_tail]; linarith)) hx0.le
    _ = C_tail * M * x * L ^ (w.re - 1 - (J : ℝ)) := by ring

/-- **Selberg–Delange theorem (general bounded coefficients)**: for `0 < c₀`, `0 < δ ≤ 1`, and
`J : ℕ`, there exists a positive constant `C` such that uniformly for `‖w‖ ≤ 1`,
`HasPropertyP a G w c₀ δ M`, `0 ≤ M_a`, `∀ n ≥ 1, ‖a n‖ ≤ M_a`, and all `3 ≤ x`,
`∑_{1 ≤ n ≤ x} a n = x ∑_{j < J} μ_j (log x)^{w - 1 - j} + O((M + M_a) x (log x)^{Re w - 1 - J})`.
-/
theorem selberg_delange_of_bound {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M M_a : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → 0 ≤ M_a →
      (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M_a) →
      ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (x : ℂ) * ∑ j ∈ Finset.range J,
            selbergDelangeMu G w j * ((Real.log x : ℂ) ^ (w - 1 - (j : ℂ)))‖ ≤
          C * (M + M_a) * x * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  let m : ℕ := 2 * J + 3
  obtain ⟨C₁, hC₁, hcesaro⟩ := selberg_delange_cesaro_asymptotic hc₀ hδ₀ hδ₁ (m + 1)
  obtain ⟨C_tail, hC_tail, htail_le⟩ :=
    norm_cesaroDerivSum_sub_main_le hc₀ hδ₀ hδ₁ J m (by omega)
  choose CμI hCμI_pos hCμI_bd using fun k : ℕ ↦ exists_norm_selbergDelangeCesaroMu_le hc₀ hδ₀ hδ₁ k
  let Bterm : ℕ → ℝ := fun k ↦ 2 + 3 * ((k : ℝ) + 2) + ((k : ℝ) + 2) * ((k : ℝ) + 3)
  let C_un : ℝ := 1 + ((J + 2).factorial : ℝ)
  let C_ftc : ℝ := ∑ k ∈ Finset.range (m + 1), CμI k * Bterm k
  have hC_ftc : 0 ≤ C_ftc := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hCμI_pos k).le (by dsimp only [Bterm]; positivity)
  let C_tot : ℝ := C_un + 5 * C₁ + C_ftc + C_tail
  refine ⟨C_tot, by positivity, fun a G w M M_a hw hP hM_a ha x hx ↦ ?_⟩
  -- Step 1: Set `h = x (log x)^{-(J + 2)}` and establish `h ≤ x` and `1 ≤ (J + 2)! h`.
  have hM := hP.hM; set L : ℝ := Real.log x; have hx0 : 0 < x := by linarith
  have hL1 : 1 < L := one_lt_log_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hw_lo : -1 ≤ w.re := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have hw_hi : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  set h : ℝ := x * L ^ (-((J : ℝ) + 2))
  have hh_pos : 0 < h := by positivity
  have hh_le_x : h ≤ x := mul_le_of_le_one_right hx0.le <|
    (Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith : -((J : ℝ) + 2) ≤ 0)).trans_eq
      (Real.rpow_zero L)
  have hh_le_err : h ≤ x * L ^ (w.re - 1 - (J : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)) hx0.le
  have h1_le_h : 1 ≤ ((J + 2).factorial : ℝ) * h := by
    have hfac := Real.pow_div_factorial_le_exp L hL_pos.le (J + 2)
    rw [Real.exp_log hx0, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (J + 2)))] at hfac
    have hpow_mul : L ^ (J + 2) * L ^ (-((J : ℝ) + 2)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL_pos,
        show ((J + 2 : ℕ) : ℝ) + -((J : ℝ) + 2) = 0 by push_cast; ring, Real.rpow_zero]
    calc (1 : ℝ) = L ^ (J + 2) * L ^ (-((J : ℝ) + 2)) := hpow_mul.symm
      _ ≤ (x * ((J + 2).factorial : ℝ)) * L ^ (-((J : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = ((J + 2).factorial : ℝ) * h := by ring
  -- Step 2: Bound the Cesàro-1 error `E_I` at `x` and `x + h` and the unsmoothing difference.
  let I_sum : ℝ → ℂ := fun y ↦ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * ((y - (n : ℝ) : ℝ) : ℂ)
  let M_I : ℝ → ℂ := fun y ↦
    ∑ k ∈ Finset.range (m + 1), selbergDelangeCesaroMu G w k * cesaroTerm (w - 1 - (k : ℂ)) y
  let E_I : ℝ → ℂ := fun y ↦ I_sum y - M_I y
  have hM_I_eq : ∀ y : ℝ, M_I y = (y : ℂ) ^ 2 * ∑ k ∈ Finset.range (m + 1),
      selbergDelangeCesaroMu G w k * ((Real.log y : ℂ) ^ (w - 1 - (k : ℂ))) := fun y ↦ by
    dsimp only [M_I, cesaroTerm]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hE_x : ‖E_I x‖ ≤ C₁ * (M + M_a) * x ^ 2 * L ^ (w.re - 1 - ((m + 1 : ℕ) : ℝ)) := by
    dsimp only [E_I, I_sum]; rw [hM_I_eq x]; exact hcesaro a G w M M_a hw hP hM_a ha x hx
  have hE_xh : ‖E_I (x + h)‖ ≤ 4 * C₁ * (M + M_a) * x ^ 2 * L ^ (w.re - 1 - ((m + 1 : ℕ) : ℝ)) := by
    have h1 := hcesaro a G w M M_a hw hP hM_a ha (x + h) (by linarith)
    dsimp only [E_I, I_sum]; rw [hM_I_eq (x + h)]
    have hx2 : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have hlog_xh_pos : 0 < Real.log (x + h) := hL_pos.trans_le (Real.log_le_log hx0 (by linarith))
    have hlog_le : (Real.log (x + h)) ^ (w.re - 1 - ((m + 1 : ℕ) : ℝ)) ≤
        L ^ (w.re - 1 - ((m + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL_pos (Real.log_le_log hx0 (by linarith))
        (by push_cast; linarith)
    exact (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx2 (by positivity)) hlog_le
      (Real.rpow_nonneg hlog_xh_pos.le _) (by positivity))).trans_eq (by ring)
  have hunsmooth : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) - (I_sum (x + h) - I_sum x) / (h : ℂ)‖ ≤
      C_un * M_a * x * L ^ (w.re - 1 - (J : ℝ)) := by
    have h1 := norm_sum_sub_cesaroDiff_le_of_bound hM_a ha hx0.le hh_pos
    calc _ ≤ M_a * (h + 1) := h1
      _ ≤ M_a * (C_un * h) := mul_le_mul_of_nonneg_left (by dsimp only [C_un]; linarith) hM_a
      _ ≤ M_a * (C_un * (x * L ^ (w.re - 1 - (J : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_le_err (by positivity)) hM_a
      _ = C_un * M_a * x * L ^ (w.re - 1 - (J : ℝ)) := by ring
  -- Step 3: Bound the divided difference `(E_I (x + h) - E_I x) / h` of the Cesàro remainder.
  have hE_diff : ‖(E_I (x + h) - E_I x) / (h : ℂ)‖ ≤
      5 * C₁ * (M + M_a) * x * L ^ (w.re - 1 - (J : ℝ)) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh_pos.le, div_le_iff₀ hh_pos]
    have hpow : L ^ (w.re - 1 - ((m + 1 : ℕ) : ℝ)) ≤
        L ^ (w.re - 1 - (J : ℝ)) * L ^ (-((J : ℝ) + 2)) := by
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by dsimp only [m]; push_cast; linarith)
    calc ‖E_I (x + h) - E_I x‖ ≤ 5 * C₁ * (M + M_a) * x ^ 2 * L ^ (w.re - 1 - ((m + 1 : ℕ) : ℝ)) :=
          (norm_sub_le _ _).trans (by linarith)
      _ ≤ 5 * C₁ * (M + M_a) * x ^ 2 * (L ^ (w.re - 1 - (J : ℝ)) * L ^ (-((J : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 5 * C₁ * (M + M_a) * x * L ^ (w.re - 1 - (J : ℝ)) * h := by ring
  -- Step 4: Bound the finite-difference Taylor error for `M_I` and combine with the tail estimate.
  let D_x : ℂ := ∑ k ∈ Finset.range (m + 1),
    selbergDelangeCesaroMu G w k * cesaroTermDeriv (w - 1 - (k : ℂ)) x
  have hftc_bd : ‖(M_I (x + h) - M_I x) / (h : ℂ) - D_x‖ ≤
      C_ftc * M * x * L ^ (w.re - 1 - (J : ℝ)) := by
    have hrew : (M_I (x + h) - M_I x) / (h : ℂ) - D_x = ∑ k ∈ Finset.range (m + 1),
        selbergDelangeCesaroMu G w k *
          ((cesaroTerm (w - 1 - (k : ℂ)) (x + h) - cesaroTerm (w - 1 - (k : ℂ)) x) / (h : ℂ) -
            cesaroTermDeriv (w - 1 - (k : ℂ)) x) := by
      dsimp only [M_I, D_x]
      rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    calc _ ≤ ∑ k ∈ Finset.range (m + 1), (CμI k * Bterm k) * (M * h) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]
            exact (mul_le_mul (hCμI_bd k a G w M hw hP)
              (norm_cesaroTerm_diff_sub_deriv_le hw hx hh_pos k) (norm_nonneg _)
              (mul_nonneg (hCμI_pos k).le hM)).trans_eq (by ring)
      _ = C_ftc * M * h := by rw [← Finset.sum_mul]; ring
      _ ≤ C_ftc * M * (x * L ^ (w.re - 1 - (J : ℝ))) :=
          mul_le_mul_of_nonneg_left hh_le_err (by positivity)
      _ = C_ftc * M * x * L ^ (w.re - 1 - (J : ℝ)) := by ring
  have htail_bd := htail_le a G w M x hw hP hx
  have hdecomp : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
        (x : ℂ) * ∑ j ∈ Finset.range J, selbergDelangeMu G w j * ((L : ℂ) ^ (w - 1 - (j : ℂ))) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) - (I_sum (x + h) - I_sum x) / (h : ℂ)) +
      (((E_I (x + h) - E_I x) / (h : ℂ)) +
      (((M_I (x + h) - M_I x) / (h : ℂ) - D_x) +
      (D_x - (x : ℂ) * ∑ j ∈ Finset.range J,
        selbergDelangeMu G w j * ((L : ℂ) ^ (w - 1 - (j : ℂ)))))) := by
    dsimp only [E_I]; ring
  rw [hdecomp]
  have hcoeff := mul_le_mul_of_nonneg_right
    (show C_un * M_a + (5 * C₁ * (M + M_a) + (C_ftc * M + C_tail * M)) ≤ C_tot * (M + M_a) by
      dsimp only [C_tot]; nlinarith)
    (by positivity : 0 ≤ x * L ^ (w.re - 1 - (J : ℝ)))
  refine ((norm_add_le _ _).trans <| add_le_add hunsmooth <| (norm_add_le _ _).trans <|
    add_le_add hE_diff <| (norm_add_le _ _).trans <| add_le_add hftc_bd htail_bd).trans ?_
  linarith

/-- **Selberg–Delange theorem (unit-bounded coefficients)**: for `0 < c₀`, `0 < δ ≤ 1`, and
`J : ℕ`, there exists `C > 0` such that uniformly for `‖w‖ ≤ 1`, `1 ≤ M`,
`HasPropertyP a G w c₀ δ M`, `∀ n ≥ 1, ‖a n‖ ≤ 1`, and all `3 ≤ x`,
`‖∑_{1 ≤ n ≤ x} a n - x ∑_{j < J} μ_j (log x)^{w - 1 - j}‖ ≤ C * M * x * (log x)^{Re w - 1 - J}`.
-/
theorem selberg_delange_bounded {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ 1 → 1 ≤ M → HasPropertyP a G w c₀ δ M →
      (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 1) →
      ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (x : ℂ) * ∑ j ∈ Finset.range J,
            selbergDelangeMu G w j * ((Real.log x : ℂ) ^ (w - 1 - (j : ℂ)))‖ ≤
          C * M * x * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := selberg_delange_of_bound hc₀ hδ₀ hδ₁ J
  refine ⟨2 * C, by positivity, fun a G w M hw hM1 hP ha x hx ↦ ?_⟩
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := hbd a G w M 1 hw hP zero_le_one ha x hx
  have hM2 : M + 1 ≤ 2 * M := by linarith
  calc _ ≤ C * (M + 1) * x * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := h1
    _ ≤ C * (2 * M) * x * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by gcongr
    _ = 2 * C * M * x * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by ring

/-! ### Part 4: Base-Case Specializations at `w = 0` and `w = 1` -/

/-- At `w = 0` with `G = 1`, the leading Selberg–Delange coefficient vanishes: `μ_0 = 1 / Γ(0) = 0`.
-/
theorem selbergDelangeMu_one_zero : selbergDelangeMu (fun _ ↦ 1) 0 0 = 0 := by
  simp [selbergDelangeMu_zero, Complex.Gamma_zero]

/-- At `w = 1` with `G = 1`, the leading Selberg–Delange coefficient equals `1 / Γ(1) = 1`. -/
theorem selbergDelangeMu_one_one : selbergDelangeMu (fun _ ↦ 1) 1 0 = 1 := by
  simp [selbergDelangeMu_zero, Complex.Gamma_one]

/-- Non-vacuity check at `w = 0`: the unit indicator `a n = (if n = 1 then 1 else 0)` satisfies
`HasPropertyP` with `G = 1`, `c₀ = 1/2`, `δ = 1`, `M = 1`. -/
theorem hasPropertyP_indicator_one :
    HasPropertyP (fun n ↦ if n = 1 then (1 : ℂ) else 0) (fun _ ↦ 1) 0 (1 / 2) 1 1 where
  hc₀ := by norm_num
  hδ₀ := zero_lt_one
  hδ₁ := le_rfl
  hM := zero_le_one
  hdiff := differentiableOn_const 1
  hbound := fun s _ ↦ by simp
  hmul := fun s _ ↦ by
    rw [zetaPow_zero, one_mul, LSeries]
    rw [tsum_eq_single 1 (fun n hn ↦ by simp [LSeries.term, hn])]
    simp [LSeries.term]

/-- Non-vacuity check at `w = 1`: the constant sequence `a n = 1` satisfies `HasPropertyP` with
`G = 1`, `c₀ = 1/2`, `δ = 1`, `M = 1`, corresponding to `L(1, s) = ζ(s)`. -/
theorem hasPropertyP_const_one :
    HasPropertyP (fun _ ↦ (1 : ℂ)) (fun _ ↦ 1) 1 (1 / 2) 1 1 where
  hc₀ := by norm_num
  hδ₀ := zero_lt_one
  hδ₁ := le_rfl
  hM := zero_le_one
  hdiff := differentiableOn_const 1
  hbound := fun s _ ↦ by simp
  hmul := fun s hs ↦ by
    rw [zetaPow_one hs, mul_one]
    exact LSeries_one_eq_riemannZeta hs

/-- Exact partial sum evaluation at `w = 0` for the unit indicator sequence:
`∑_{1 ≤ n ≤ x} δ_{n,1} = 1` for every `1 ≤ x`. -/
theorem sum_indicator_one_eq {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if n = 1 then (1 : ℂ) else 0) = 1 := by
  have h1 : 1 ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hx)⟩
  simp [h1]

end AnalyticNumberTheory

end
