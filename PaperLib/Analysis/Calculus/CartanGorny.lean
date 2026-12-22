module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Cartan–Gorny Derivative Interpolation Inequality on Compact Intervals

Kolmogorov–Cartan–Gorny pointwise and uniform interpolation inequalities for intermediate iterated
derivatives of $C^m$ functions on a compact real interval $[a, b]$ ($a < b$), proved via Taylor
approximation on an interior-matched subinterval, affine rescaling to $[-1, 1]$, A. A. Markov's
Chebyshev endpoint derivative bound, and Hahn–Banach scalarization.

## Main declarations

- `ContDiffOn.abs_iteratedDerivWithin_le_cartanGorny`: pointwise scalar Cartan–Gorny bound for
  $|D^l_{[a,b]} g(x)|$ in terms of $\sup_{[a,b]} |g|$ and $\sup_{[a,b]} |D^m_{[a,b]} g|$.
- `ContDiffOn.norm_iteratedDerivWithin_le_cartanGorny`: vector-valued Cartan–Gorny bound in any
  real normed space $F$ (covering $F = \mathbb{C}$).
- `ContDiffOn.sSup_norm_iteratedDerivWithin_le_cartanGorny`: uniform-norm Cartan–Gorny inequality
  in terms of `sSup` on $[a, b]$.
- `ContDiffOn.sSup_abs_iteratedDerivWithin_le_cartanGorny`: scalar uniform-norm Cartan–Gorny
  inequality in terms of `sSup` on $[a, b]$.
- `ContDiff.norm_iteratedDeriv_le_cartanGorny`, `ContDiff.abs_iteratedDeriv_le_cartanGorny`:
  global `ContDiff ℝ m g` specializations using `iteratedDeriv`.
- `ContDiff.cartanGorny_sq_witness`, `ContDiff.cartanGorny_cos_witness`: nontrivial concrete
  witnesses for $g(x) = x^2$ on $[0, 1]$ ($m = 2, l = 1$) and $g(x) = \cos x$ on $[0, 1]$
  ($m = 3, l = 1$).

## References

* Jelena Dimitrić, Đorđe Vučković, Milica Žigić, *An interpolation problem for extended Gevrey
  regularity*, arXiv:2609.06258 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology Nat

namespace ContDiffOn

section Helpers

private lemma log_succ_sub_log_le_one {l : ℕ} (hl : 1 ≤ l) :
    ((l : ℝ) + 1) * Real.log ((l : ℝ) + 1) - (l : ℝ) * Real.log (l : ℝ) -
      Real.log ((l : ℝ) + 1 / 2) ≤ 1 := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hhalf_pos : (0 : ℝ) < (l : ℝ) + 1 / 2 := by positivity
  let F : ℝ → ℝ := fun u ↦
    (1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u) - 2 * u
  have hF_cont : ContinuousOn F (Set.Ico (0 : ℝ) 1) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (continuousOn_const.mul continuousOn_id)
    · refine (continuousOn_const.add continuousOn_id).mul ?_
      exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun u hu ↦ Set.mem_compl_singleton_iff.mpr (by linarith [hu.1])
    · refine (continuousOn_const.sub continuousOn_id).mul ?_
      exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ Set.mem_compl_singleton_iff.mpr (by linarith [hu.2])
  have hF_deriv : ∀ u ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt F (Real.log (1 - u ^ 2)) (interior (Set.Ico (0 : ℝ) 1)) u := by
    intro u hu
    rw [interior_Ico] at hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hu2 : 0 < 1 - u := by linarith [hu.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u :=
      h1.mul (h1.log hu1.ne')
    have h4 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - u) + (1 - u) * (-1 / (1 - u))) u :=
      h2.mul (h2.log hu2.ne')
    have h5 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have hF_at : HasDerivAt F (Real.log (1 - u ^ 2)) u := by
      refine ((h3.sub h4).sub h5).congr_deriv ?_
      have hlog : Real.log (1 + u) + Real.log (1 - u) = Real.log (1 - u ^ 2) := by
        rw [← Real.log_mul hu1.ne' hu2.ne']
        congr 1
        ring
      rw [← hlog]
      field_simp [hu1.ne', hu2.ne']
      ring
    exact hF_at.hasDerivWithinAt
  have hF_nonpos : ∀ u ∈ interior (Set.Ico (0 : ℝ) 1), Real.log (1 - u ^ 2) ≤ 0 := by
    intro u hu
    rw [interior_Ico] at hu
    exact Real.log_nonpos (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
  have hF_anti : AntitoneOn F (Set.Ico (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 1) hF_cont hF_deriv hF_nonpos
  set x : ℝ := 1 / (2 * (l : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hx_lt : x < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hFx_le : F x ≤ F 0 :=
    hF_anti ⟨le_rfl, zero_lt_one⟩ ⟨hx_pos.le, hx_lt⟩ hx_pos.le
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hFx_le
  have h1px : 1 + x = ((l : ℝ) + 1) / ((l : ℝ) + 1 / 2) := by
    dsimp [x]
    field_simp [hhalf_pos.ne']
    ring
  have h1mx : 1 - x = (l : ℝ) / ((l : ℝ) + 1 / 2) := by
    dsimp [x]
    field_simp [hhalf_pos.ne']
    ring
  have hmul_le : ((l : ℝ) + 1 / 2) * F x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hhalf_pos.le hFx_le
  dsimp [F] at hmul_le
  rw [h1px, h1mx, Real.log_div (by positivity) hhalf_pos.ne',
    Real.log_div hl_pos.ne' hhalf_pos.ne'] at hmul_le
  have h2x : ((l : ℝ) + 1 / 2) * (2 * x) = 1 := by
    dsimp [x]
    field_simp
  rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hhalf_pos.ne',
    mul_div_cancel₀ _ hhalf_pos.ne', h2x] at hmul_le
  linarith

private lemma two_pow_mul_div_exp_pow_div_prod_le_one :
    ∀ {l : ℕ}, 1 ≤ l →
      (2 : ℝ) ^ l * ((l : ℝ) / Real.exp 1) ^ l /
        ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1) ≤ 1 := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    have hexp : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    simp only [Nat.cast_one, pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
      mul_zero, zero_add, div_one]
    rw [← div_eq_mul_one_div, div_le_one (Real.exp_pos 1)]
    exact hexp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hhalf_pos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have hprod_pos : 0 < ∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) :=
      Finset.prod_pos fun j _ ↦ by positivity
    have hlog := log_succ_sub_log_le_one hk
    have hlog_eq : Real.log (((k : ℝ) + 1) ^ (k + 1) /
        ((k : ℝ) ^ k * ((k : ℝ) + 1 / 2))) =
        ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - (k : ℝ) * Real.log (k : ℝ) -
          Real.log ((k : ℝ) + 1 / 2) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hhalf_pos.ne',
        Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
      ring
    have hexp_le : ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) ^ k * ((k : ℝ) + 1 / 2)) ≤
        Real.exp 1 := by
      rw [← Real.exp_log (by positivity : 0 < ((k : ℝ) + 1) ^ (k + 1) /
        ((k : ℝ) ^ k * ((k : ℝ) + 1 / 2))), hlog_eq]
      exact Real.exp_le_exp.mpr hlog
    have hratio : ((k : ℝ) + 1) ^ (k + 1) /
        ((k : ℝ) ^ k * ((k : ℝ) + 1 / 2) * Real.exp 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hmul := (div_le_iff₀ (by positivity)).mp hexp_le
      linarith
    have hstep :
        (2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) /
            ∏ j ∈ Finset.range (k + 1), (2 * (j : ℝ) + 1) =
          ((2 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k /
            ∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1)) *
          (((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) ^ k * ((k : ℝ) + 1 / 2) * Real.exp 1)) := by
      rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, div_pow, div_pow,
        pow_succ (2 : ℝ) k, pow_succ ((k : ℝ) + 1) k, pow_succ (Real.exp 1) k]
      have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [hprod_pos.ne', hk_pos.ne', hhalf_pos.ne', hexp_ne]
    rw [hstep]
    exact (mul_le_mul ih hratio (by positivity) zero_le_one).trans_eq (one_mul 1)

private lemma pow_div_factorial_le_exp (m : ℕ) :
    (m : ℝ) ^ m / (m ! : ℝ) ≤ Real.exp m := by
  have hsingle : (m : ℝ) ^ m / (m ! : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i ! : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (m : ℝ) ^ i / (i ! : ℝ)) (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact hsingle.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))

private lemma factorial_inv_rpow_le {m l : ℕ} (hm : 1 ≤ m) :
    ((m ! : ℝ)⁻¹) ^ ((l : ℝ) / (m : ℝ)) ≤ Real.exp 1 ^ l / (m : ℝ) ^ l := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_fact : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  have hexp_m : Real.exp (m : ℝ) = Real.exp 1 ^ m := by simp
  have hbase : (m ! : ℝ)⁻¹ ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    have hpow := pow_div_factorial_le_exp m
    rw [hexp_m] at hpow
    rw [div_pow, le_div_iff₀ (pow_pos hm_pos m), inv_mul_eq_div, div_le_iff₀ hm_fact]
    have h1 := (div_le_iff₀ hm_fact).mp hpow
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ (l : ℝ) / m)
  have hsimpl : ((Real.exp 1 / (m : ℝ)) ^ m) ^ ((l : ℝ) / (m : ℝ)) =
      Real.exp 1 ^ l / (m : ℝ) ^ l := by
    rw [← Real.rpow_natCast (Real.exp 1 / (m : ℝ)) m,
      ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hm_pos.ne',
      Real.rpow_natCast, div_pow]
  exact hrpow.trans_eq hsimpl

private lemma eval_one_iterate_derivative_T_le {m l : ℕ} (hm : 1 ≤ m) (hlm : l ≤ m) :
    (Polynomial.derivative^[l] (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1 ≤
      (m : ℝ) ^ (2 * l) / ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1) := by
  rw [Polynomial.eval_one_iterate_derivative_T (m - 1) l, Finset.prod_div_distrib]
  have hnum : ∏ j ∈ Finset.range l, (((m - 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) ≤
      (m : ℝ) ^ (2 * l) := by
    have hprod_le : ∏ j ∈ Finset.range l, (((m - 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) ≤
        ∏ _j ∈ Finset.range l, (m : ℝ) ^ 2 := by
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
      · have hjm : j ≤ m - 1 := by
          have hjl := Finset.mem_range.mp hj
          omega
        have hjr : (j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hjm
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      · have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
        nlinarith [Nat.cast_nonneg (α := ℝ) (m - 1), Nat.cast_nonneg (α := ℝ) j]
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  have hden_pos : 0 < ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1) :=
    Finset.prod_pos fun j _ ↦ by positivity
  exact div_le_div_of_nonneg_right hnum hden_pos.le

private lemma taylorPoly_degree_le {g : ℝ → ℝ} {s : Set ℝ} {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (∑ k ∈ Finset.range m,
      Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g s x) * Polynomial.X ^ k).degree ≤
      ((m - 1 : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkm : k ≤ m - 1 := by
    have hk_lt := Finset.mem_range.mp hk
    omega
  refine (Polynomial.degree_mul_le _ _).trans ?_
  calc
    (Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g s x)).degree +
        (Polynomial.X ^ k : Polynomial ℝ).degree
        ≤ 0 + k := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le k)
    _ = k := zero_add _
    _ ≤ ((m - 1 : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr hkm

private lemma taylorPoly_iterate_derivative_eval_zero {g : ℝ → ℝ} {s : Set ℝ} {m l : ℕ}
    (hlm : l < m) (x : ℝ) :
    (Polynomial.derivative^[l] (∑ k ∈ Finset.range m,
      Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g s x) * Polynomial.X ^ k)).eval 0 =
      iteratedDerivWithin l g s x := by
  set P : Polynomial ℝ := ∑ k ∈ Finset.range m,
    Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g s x) * Polynomial.X ^ k
  have hev : (Polynomial.derivative^[l] P).eval 0 = (l ! : ℝ) * P.coeff l := by
    rw [← congrFun (Polynomial.iteratedDeriv P l) 0, Polynomial.iteratedDeriv_eval_zero]
  have hcoeff : P.coeff l = (l ! : ℝ)⁻¹ * iteratedDerivWithin l g s x := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single l (fun k _ hkl ↦ by simp [hkl.symm])
      (fun hl_mem ↦ (hl_mem (Finset.mem_range.mpr hlm)).elim)]
    simp
  rw [hev, hcoeff, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr l.factorial_ne_zero)]

private lemma abs_taylorPoly_eval_sub_le {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ m g (Set.Icc a b)) {G₀ Gₘ M h : ℝ}
    (hG₀ : ∀ z ∈ Set.Icc a b, |g z| ≤ G₀)
    (hGₘ : ∀ z ∈ Set.Icc a b, |iteratedDerivWithin m g (Set.Icc a b) z| ≤ Gₘ)
    (hGM : Gₘ ≤ M) (hMh : M * h ^ m / (m ! : ℝ) ≤ G₀)
    {x y : ℝ} (hsub : Set.uIcc x y ⊆ Set.Icc a b) (hyx : |y - x| ≤ h) :
    |(∑ k ∈ Finset.range m,
        Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc a b) x) *
          Polynomial.X ^ k).eval (y - x)| ≤ 2 * G₀ := by
  set P : Polynomial ℝ := ∑ k ∈ Finset.range m,
    Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc a b) x) * Polynomial.X ^ k
  have hx_mem : x ∈ Set.Icc a b := hsub Set.left_mem_uIcc
  have hy_mem : y ∈ Set.Icc a b := hsub Set.right_mem_uIcc
  have hG₀_nn : 0 ≤ G₀ := (abs_nonneg (g x)).trans (hG₀ x hx_mem)
  rcases eq_or_ne x y with rfl | hne
  · have hP0 : P.eval 0 = g x := by
      have h0 := taylorPoly_iterate_derivative_eval_zero (g := g) (s := Set.Icc a b)
        (m := m) (l := 0) (by omega) x
      simpa only [P, Function.iterate_zero, id_eq, iteratedDerivWithin_zero] using h0
    rw [sub_self, hP0]
    linarith [hG₀ x hx_mem]
  · have hu_diff : UniqueDiffOn ℝ (Set.uIcc x y) := uniqueDiffOn_uIcc hne
    have hab_diff : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hg_xy : ContDiffOn ℝ m g (Set.uIcc x y) := hg.mono hsub
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
    have hf_tay : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) g (Set.uIcc x y) :=
      hg_xy.of_le (by exact_mod_cast Nat.sub_le m 1)
    have hf'_tay : DifferentiableOn ℝ (iteratedDerivWithin (m - 1) g (Set.uIcc x y))
        (Set.uIoo x y) := by
      have hlt : ((m - 1 : ℕ) : WithTop ℕ∞) < (m : WithTop ℕ∞) := by
        exact_mod_cast Nat.sub_lt (by omega) zero_lt_one
      exact (hg_xy.differentiableOn_iteratedDerivWithin hlt hu_diff).mono Set.Ioo_subset_Icc_self
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange hne hf_tay hf'_tay
    have htay_eq : taylorWithinEval g (m - 1) (Set.uIcc x y) x y = P.eval (y - x) := by
      rw [taylor_within_apply, hm1]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_range.mp hk).le
      have hiter : iteratedDerivWithin k g (Set.uIcc x y) x =
          iteratedDerivWithin k g (Set.Icc a b) x := by
        simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
        rw [iteratedFDerivWithin_subset hsub hu_diff hab_diff
          (hg.of_le (Nat.cast_le.mpr hkm)) Set.left_mem_uIcc]
      rw [hiter]
      ring
    have hderiv_eq : iteratedDerivWithin ((m - 1) + 1) g (Set.uIcc x y) ξ =
        iteratedDerivWithin m g (Set.Icc a b) ξ := by
      rw [hm1]
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub hu_diff hab_diff hg (Set.Ioo_subset_Icc_self hξ)]
    rw [htay_eq, hderiv_eq, hm1] at hrem
    have hP_eq : P.eval (y - x) =
        g y - iteratedDerivWithin m g (Set.Icc a b) ξ * (y - x) ^ m / (m ! : ℝ) := by
      linarith
    have hξ_mem : ξ ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hξ)
    have hpow_le : |y - x| ^ m ≤ h ^ m := pow_le_pow_left₀ (abs_nonneg _) hyx m
    have hrem_le : |iteratedDerivWithin m g (Set.Icc a b) ξ * (y - x) ^ m / (m ! : ℝ)| ≤ G₀ := by
      rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
      have hnum : |iteratedDerivWithin m g (Set.Icc a b) ξ| * |y - x| ^ m ≤ M * h ^ m :=
        mul_le_mul ((hGₘ ξ hξ_mem).trans hGM) hpow_le (pow_nonneg (abs_nonneg _) m)
          ((abs_nonneg _).trans ((hGₘ ξ hξ_mem).trans hGM))
      exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans hMh
    calc
      |P.eval (y - x)| =
          |g y - iteratedDerivWithin m g (Set.Icc a b) ξ * (y - x) ^ m / (m ! : ℝ)| := by
        rw [hP_eq]
      _ ≤ |g y| + |iteratedDerivWithin m g (Set.Icc a b) ξ * (y - x) ^ m / (m ! : ℝ)| :=
        abs_sub _ _
      _ ≤ G₀ + G₀ := add_le_add (hG₀ y hy_mem) hrem_le
      _ = 2 * G₀ := by ring

private lemma affine_comp_degree_le {P : Polynomial ℝ} {n : ℕ} (hP : P.degree ≤ n)
    (a b : ℝ) : (P.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).degree ≤ n := by
  by_cases hP0 : P = 0
  · simp [hP0]
  have hP_nd : P.natDegree ≤ n := by
    rw [Polynomial.degree_eq_natDegree hP0] at hP
    exact WithBot.coe_le_coe.mp hP
  have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  have hcomp_nd : (P.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree ≤ n :=
    (Polynomial.natDegree_comp_le).trans (by nlinarith)
  exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hcomp_nd)

private lemma rescaled_markov_endpoint_bound {P : Polynomial ℝ} {m l : ℕ}
    (hP_deg : P.degree ≤ ((m - 1 : ℕ) : WithBot ℕ)) {h G₀ : ℝ}
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hP_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval (h / 2 * u + s * (h / 2))| ≤ 2 * G₀) :
    |(h / 2) ^ l * (Polynomial.derivative^[l] P).eval 0| ≤
      (Polynomial.derivative^[l] (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1 *
        (2 * G₀) := by
  set Q : Polynomial ℝ := P.comp (Polynomial.C (h / 2) * Polynomial.X + Polynomial.C (s * (h / 2)))
  have hQ_deg : Q.degree ≤ ((m - 1 : ℕ) : WithBot ℕ) :=
    affine_comp_degree_le hP_deg (h / 2) (s * (h / 2))
  have hQ_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ 2 * G₀ := by
    intro u hu
    simpa [Q, Polynomial.eval_comp] using hP_bnd u hu
  have hQ_deriv : (Polynomial.derivative^[l] Q).eval (-s) =
      (h / 2) ^ l * (Polynomial.derivative^[l] P).eval 0 := by
    dsimp [Q]
    rw [Polynomial.iterate_derivative_comp_C_mul_X_add_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
    have hzero : h / 2 * (-s) + s * (h / 2) = 0 := by ring
    rw [hzero]
  rcases hs with rfl | rfl
  · rw [← hQ_deriv]
    exact Polynomial.abs_eval_iterate_derivative_neg_one_le hQ_deg hQ_bnd l
  · rw [neg_neg] at hQ_deriv
    rw [← hQ_deriv]
    exact Polynomial.abs_eval_iterate_derivative_one_le hQ_deg hQ_bnd l

private lemma cartanGorny_combine_bound {m l : ℕ} (hm : 2 ≤ m) (hl1 : 1 ≤ l) (hlm : l < m)
    {G₀ M A : ℝ} (hG₀_pos : 0 < G₀) (hM_pos : 0 < M)
    (hmarkov : (((m ! : ℝ) * G₀ / M) ^ ((m : ℝ)⁻¹) / 2) ^ l * A ≤
      (Polynomial.derivative^[l] (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1 *
        (2 * G₀)) :
    A ≤ 2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
      G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) := by
  set h : ℝ := ((m ! : ℝ) * G₀ / M) ^ ((m : ℝ)⁻¹)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
  have hbase_pos : 0 < (m ! : ℝ) * G₀ / M := by positivity
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hbase_pos _
  have hh2_pos : 0 < (h / 2) ^ l := pow_pos (by positivity) l
  have hdiv_step : A ≤
      2 * ((2 : ℝ) ^ l *
          (Polynomial.derivative^[l] (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1) *
        (h ^ (-(l : ℝ)) * G₀) := by
    have hmul := mul_le_mul_of_nonneg_left hmarkov (inv_pos.mpr hh2_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hh2_pos.ne', one_mul] at hmul
    have hrpow_inv : ((h / 2) ^ l)⁻¹ = (2 : ℝ) ^ l * h ^ (-(l : ℝ)) := by
      rw [div_pow, inv_div, div_eq_mul_inv, Real.rpow_neg hh_pos.le, Real.rpow_natCast]
    rw [hrpow_inv] at hmul
    refine hmul.trans_eq ?_
    ring
  have hT_bnd := eval_one_iterate_derivative_T_le (by omega) hlm.le
  have hcoeff_prod : (2 : ℝ) ^ l *
      (Polynomial.derivative^[l] (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1 ≤
      (2 : ℝ) ^ l * ((m : ℝ) ^ (2 * l) / ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hT_bnd (by positivity)
  have hrpow_hG₀ : h ^ (-(l : ℝ)) * G₀ =
      ((m ! : ℝ)⁻¹) ^ ((l : ℝ) / (m : ℝ)) *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) := by
    have h1 : h ^ (-(l : ℝ)) = ((m ! : ℝ) * G₀ / M) ^ (-((l : ℝ) / (m : ℝ))) := by
      dsimp [h]
      rw [← Real.rpow_mul hbase_pos.le]
      congr 1
      ring
    have h2 : ((m ! : ℝ) * G₀ / M) ^ (-((l : ℝ) / (m : ℝ))) =
        (M / ((m ! : ℝ) * G₀)) ^ ((l : ℝ) / (m : ℝ)) := by
      rw [Real.rpow_neg hbase_pos.le, ← Real.inv_rpow hbase_pos.le, inv_div]
    have h3 : (M / ((m ! : ℝ) * G₀)) ^ ((l : ℝ) / (m : ℝ)) =
        ((m ! : ℝ)⁻¹) ^ ((l : ℝ) / (m : ℝ)) *
          (G₀⁻¹) ^ ((l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) := by
      rw [div_eq_mul_inv, mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      ring
    have h4 : G₀ * (G₀⁻¹) ^ ((l : ℝ) / (m : ℝ)) = G₀ ^ (1 - (l : ℝ) / (m : ℝ)) := by
      rw [Real.inv_rpow hG₀_pos.le, ← Real.rpow_neg hG₀_pos.le]
      nth_rw 1 [← Real.rpow_one G₀]
      rw [← Real.rpow_add hG₀_pos, sub_eq_add_neg]
    rw [h1, h2, h3]
    linear_combination ((m ! : ℝ)⁻¹) ^ ((l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) * h4
  have hfact_rpow : ((m ! : ℝ)⁻¹) ^ ((l : ℝ) / (m : ℝ)) ≤ Real.exp 1 ^ l / (m : ℝ) ^ l :=
    factorial_inv_rpow_le (by omega)
  have hhrpow_bnd : h ^ (-(l : ℝ)) * G₀ ≤
      (Real.exp 1 ^ l / (m : ℝ) ^ l) *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) := by
    rw [hrpow_hG₀]
    have hG_nn : 0 ≤ G₀ ^ (1 - (l : ℝ) / (m : ℝ)) := Real.rpow_nonneg hG₀_pos.le _
    have hM_nn : 0 ≤ M ^ ((l : ℝ) / (m : ℝ)) := Real.rpow_nonneg hM_pos.le _
    gcongr
  have hcombine :
      2 * ((2 : ℝ) ^ l *
          (Polynomial.derivative^[l] (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1) *
        (h ^ (-(l : ℝ)) * G₀) ≤
        2 * ((2 : ℝ) ^ l * ((m : ℝ) ^ (2 * l) /
            ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1))) *
          ((Real.exp 1 ^ l / (m : ℝ) ^ l) *
            G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ))) := by
    have h1_nn : 0 ≤ 2 * ((2 : ℝ) ^ l *
        (Polynomial.derivative^[l] (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1) := by
      have hT0 : 0 ≤ (Polynomial.derivative^[l]
          (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1 := by
        rw [Polynomial.eval_one_iterate_derivative_T (m - 1) l]
        refine Finset.prod_nonneg fun j hj ↦ ?_
        have hjm : j ≤ m - 1 := by
          have := Finset.mem_range.mp hj
          omega
        have hjr : (j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hjm
        exact div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      positivity
    have h2_nn : 0 ≤ (Real.exp 1 ^ l / (m : ℝ) ^ l) *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hG₀_pos.le _))
        (Real.rpow_nonneg hM_pos.le _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcoeff_prod zero_le_two) hhrpow_bnd
      (mul_nonneg (Real.rpow_nonneg hh_pos.le _) hG₀_pos.le) (by positivity)
  have hprod_pos : 0 < ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have halg :
      2 * ((2 : ℝ) ^ l * ((m : ℝ) ^ (2 * l) / ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1))) *
          ((Real.exp 1 ^ l / (m : ℝ) ^ l) *
            G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ))) =
        2 * ((2 : ℝ) ^ l * ((l : ℝ) / Real.exp 1) ^ l /
            ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1)) *
          (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
          G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) := by
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    rw [div_pow, div_pow, mul_pow, ← pow_mul,
      show (m : ℝ) ^ (2 * l) = (m : ℝ) ^ l * (m : ℝ) ^ l by rw [← pow_add, two_mul]]
    field_simp [hl_pos.ne', hm_pos.ne', hexp_ne, hprod_pos.ne']
    ring
  have hconst_le := two_pow_mul_div_exp_pow_div_prod_le_one hl1
  have hfinal :
      2 * ((2 : ℝ) ^ l * ((l : ℝ) / Real.exp 1) ^ l /
          ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1)) *
        (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) ≤
      2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) := by
    have hG_nn : 0 ≤ G₀ ^ (1 - (l : ℝ) / (m : ℝ)) := Real.rpow_nonneg hG₀_pos.le _
    have hM_nn : 0 ≤ M ^ ((l : ℝ) / (m : ℝ)) := Real.rpow_nonneg hM_pos.le _
    have hpart : 2 * ((2 : ℝ) ^ l * ((l : ℝ) / Real.exp 1) ^ l /
        ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1)) ≤ 2 * 1 :=
      mul_le_mul_of_nonneg_left hconst_le zero_le_two
    rw [mul_one] at hpart
    have hterm_nn : 0 ≤ (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) hG_nn) hM_nn
    calc
      2 * ((2 : ℝ) ^ l * ((l : ℝ) / Real.exp 1) ^ l /
          ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1)) *
        (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ))
          = (2 * ((2 : ℝ) ^ l * ((l : ℝ) / Real.exp 1) ^ l /
              ∏ j ∈ Finset.range l, (2 * (j : ℝ) + 1))) *
            ((Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
              G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ))) := by ring
      _ ≤ 2 * ((Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
            G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hpart hterm_nn
      _ = 2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
            G₀ ^ (1 - (l : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) := by ring
  exact hdiv_step.trans (hcombine.trans (halg ▸ hfinal))

end Helpers

/-- **Scalar Cartan–Gorny derivative interpolation inequality on a compact interval $[a, b]$**:
for $a < b$, $2 \le m$, $1 \le l < m$, and $g \in C^m([a, b], \mathbb{R})$ satisfying $|g| \le G_0$
and $|D^m_{[a, b]} g| \le G_m$ on $[a, b]$, every $x \in [a, b]$ satisfies
$$|D^l_{[a, b]} g(x)| \le 2 \left(\frac{\mathrm{e}^2 m}{l}\right)^l G_0^{1 - l/m}
\max\!\left(m!\, G_0 \left(\frac{2}{b - a}\right)^m,\; G_m\right)^{l/m}.$$ -/
theorem abs_iteratedDerivWithin_le_cartanGorny {a b : ℝ} (hab : a < b) {m l : ℕ} (hm : 2 ≤ m)
    (hl1 : 1 ≤ l) (hlm : l < m) {g : ℝ → ℝ} (hg : ContDiffOn ℝ m g (Set.Icc a b))
    {G₀ Gₘ : ℝ} (hG₀ : ∀ y ∈ Set.Icc a b, |g y| ≤ G₀)
    (hGₘ : ∀ y ∈ Set.Icc a b, |iteratedDerivWithin m g (Set.Icc a b) y| ≤ Gₘ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |iteratedDerivWithin l g (Set.Icc a b) x| ≤
      2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) *
        (max ((m ! : ℝ) * G₀ * (2 / (b - a)) ^ m) Gₘ) ^ ((l : ℝ) / (m : ℝ)) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hG₀_nn : 0 ≤ G₀ := (abs_nonneg (g a)).trans (hG₀ a ha_mem)
  have hGₘ_nn : 0 ≤ Gₘ := (abs_nonneg _).trans (hGₘ a ha_mem)
  rcases eq_or_lt_of_le hG₀_nn with rfl | hG₀_pos
  · have hzero : Set.EqOn g 0 (Set.Icc a b) := fun y hy ↦ abs_nonpos_iff.mp (hG₀ y hy)
    have hderiv_zero : iteratedDerivWithin l g (Set.Icc a b) x = 0 :=
      (iteratedDerivWithin_congr (n := l) hzero hx).trans iteratedDerivWithin_const_zero
    rw [hderiv_zero, abs_zero]
    have hM_nn : 0 ≤ max ((m ! : ℝ) * 0 * (2 / (b - a)) ^ m) Gₘ := le_max_of_le_right hGₘ_nn
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity))
      (Real.rpow_nonneg le_rfl _)) (Real.rpow_nonneg hM_nn _)
  · set M : ℝ := max ((m ! : ℝ) * G₀ * (2 / (b - a)) ^ m) Gₘ
    have hfirst_pos : 0 < (m ! : ℝ) * G₀ * (2 / (b - a)) ^ m := by positivity
    have hM_pos : 0 < M := lt_of_lt_of_le hfirst_pos (le_max_left _ _)
    have hfirst_le_M : (m ! : ℝ) * G₀ * (2 / (b - a)) ^ m ≤ M := le_max_left _ _
    have hGₘ_le_M : Gₘ ≤ M := le_max_right _ _
    set R : ℝ := (b - a) / 2
    have hR_pos : 0 < R := by positivity
    set h : ℝ := ((m ! : ℝ) * G₀ / M) ^ ((m : ℝ)⁻¹)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hbase_pos : 0 < (m ! : ℝ) * G₀ / M := by positivity
    have hh_pos : 0 < h := Real.rpow_pos_of_pos hbase_pos _
    have hbase_le_Rm : (m ! : ℝ) * G₀ / M ≤ R ^ m := by
      have hinv : (2 / (b - a)) ^ m = (R ^ m)⁻¹ := by
        dsimp [R]
        rw [div_pow, div_pow, inv_div]
      rw [hinv] at hfirst_le_M
      rw [div_le_iff₀ hM_pos]
      have hmul := mul_le_mul_of_nonneg_right hfirst_le_M (pow_pos hR_pos m).le
      rwa [mul_assoc, inv_mul_cancel₀ (pow_pos hR_pos m).ne', mul_one, mul_comm M _] at hmul
    have hh_le_R : h ≤ R := by
      calc
        h ≤ (R ^ m) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow hbase_pos.le hbase_le_Rm (by positivity)
        _ = R := by
          rw [← Real.rpow_natCast R m, ← Real.rpow_mul hR_pos.le,
            mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    have hh_pow : h ^ m = (m ! : ℝ) * G₀ / M := by
      dsimp [h]
      rw [← Real.rpow_natCast (((m ! : ℝ) * G₀ / M) ^ ((m : ℝ)⁻¹)) m,
        ← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
    have hMh : M * h ^ m / (m ! : ℝ) = G₀ := by
      rw [hh_pow]
      field_simp [hM_pos.ne', (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m ! : ℝ) ≠ 0)]
    set P : Polynomial ℝ := ∑ k ∈ Finset.range m,
      Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc a b) x) * Polynomial.X ^ k
    have hP_deg : P.degree ≤ ((m - 1 : ℕ) : WithBot ℕ) := taylorPoly_degree_le (by omega) x
    have hP_deriv0 : (Polynomial.derivative^[l] P).eval 0 =
        iteratedDerivWithin l g (Set.Icc a b) x :=
      taylorPoly_iterate_derivative_eval_zero hlm x
    have hmarkov : |(h / 2) ^ l * iteratedDerivWithin l g (Set.Icc a b) x| ≤
        (Polynomial.derivative^[l] (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ))).eval 1 *
          (2 * G₀) := by
      rw [← hP_deriv0]
      by_cases hxb : x + h ≤ b
      · refine rescaled_markov_endpoint_bound hP_deg 1 (Or.inl rfl) fun u hu ↦ ?_
        have hstep_nn : 0 ≤ h / 2 * u + 1 * (h / 2) := by nlinarith [hu.1, hh_pos]
        have hstep_le : h / 2 * u + 1 * (h / 2) ≤ h := by nlinarith [hu.2, hh_pos]
        set y : ℝ := x + (h / 2 * u + 1 * (h / 2))
        have hy_mem : y ∈ Set.Icc a b := by
          dsimp [y]
          exact ⟨by linarith [hx.1], by linarith⟩
        have hyx_eq : y - x = h / 2 * u + 1 * (h / 2) := by dsimp [y]; ring
        rw [← hyx_eq]
        exact abs_taylorPoly_eval_sub_le hab hm hg hG₀ hGₘ hGₘ_le_M hMh.le
          (Set.uIcc_subset_Icc hx hy_mem) (by rw [hyx_eq, abs_of_nonneg hstep_nn]; exact hstep_le)
      · have hax : a ≤ x - h := by
          have h2R : 2 * R = b - a := by dsimp [R]; ring
          linarith
        refine rescaled_markov_endpoint_bound hP_deg (-1) (Or.inr rfl) fun u hu ↦ ?_
        have hstep_ge : -h ≤ h / 2 * u + (-1) * (h / 2) := by nlinarith [hu.1, hh_pos]
        have hstep_np : h / 2 * u + (-1) * (h / 2) ≤ 0 := by nlinarith [hu.2, hh_pos]
        set y : ℝ := x + (h / 2 * u + (-1) * (h / 2))
        have hy_mem : y ∈ Set.Icc a b := by
          dsimp [y]
          exact ⟨by linarith, by linarith [hx.2]⟩
        have hyx_eq : y - x = h / 2 * u + (-1) * (h / 2) := by dsimp [y]; ring
        rw [← hyx_eq]
        exact abs_taylorPoly_eval_sub_le hab hm hg hG₀ hGₘ hGₘ_le_M hMh.le
          (Set.uIcc_subset_Icc hx hy_mem)
          (by rw [hyx_eq, abs_of_nonpos hstep_np]; linarith)
    have hh2_pos : 0 < (h / 2) ^ l := pow_pos (by positivity) l
    rw [abs_mul, abs_of_pos hh2_pos] at hmarkov
    exact cartanGorny_combine_bound hm hl1 hlm hG₀_pos hM_pos hmarkov

/-- **Vector-valued Cartan–Gorny derivative interpolation inequality on $[a, b]$**:
for any real normed space $F$ (including $\mathbb{C}$), $a < b$, $2 \le m$, $1 \le l < m$, and
$g \in C^m([a, b], F)$ satisfying $\|g\| \le G_0$ and $\|D^m_{[a, b]} g\| \le G_m$ on $[a, b]$,
every $x \in [a, b]$ satisfies
$$\|D^l_{[a, b]} g(x)\| \le 2 \left(\frac{\mathrm{e}^2 m}{l}\right)^l G_0^{1 - l/m}
\max\!\left(m!\, G_0 \left(\frac{2}{b - a}\right)^m,\; G_m\right)^{l/m}.$$ -/
theorem norm_iteratedDerivWithin_le_cartanGorny {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (hab : a < b) {m l : ℕ} (hm : 2 ≤ m) (hl1 : 1 ≤ l)
    (hlm : l < m) {g : ℝ → F} (hg : ContDiffOn ℝ m g (Set.Icc a b)) {G₀ Gₘ : ℝ}
    (hG₀ : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ G₀)
    (hGₘ : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin m g (Set.Icc a b) y‖ ≤ Gₘ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖iteratedDerivWithin l g (Set.Icc a b) x‖ ≤
      2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) *
        (max ((m ! : ℝ) * G₀ * (2 / (b - a)) ^ m) Gₘ) ^ ((l : ℝ) / (m : ℝ)) := by
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ (iteratedDerivWithin l g (Set.Icc a b) x)
  have hℓ_cd : ContDiffOn ℝ m (fun t ↦ ℓ (g t)) (Set.Icc a b) :=
    ℓ.contDiff.comp_contDiffOn hg
  have hcomm : ∀ {k : ℕ} (hk : k ≤ m) {y : ℝ} (hy : y ∈ Set.Icc a b),
      iteratedDerivWithin k (fun t ↦ ℓ (g t)) (Set.Icc a b) y =
        ℓ (iteratedDerivWithin k g (Set.Icc a b) y) := by
    intro k hk y hy
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    change (iteratedFDerivWithin ℝ k (ℓ ∘ g) (Set.Icc a b) y) (fun _ ↦ 1) = _
    rw [ℓ.iteratedFDerivWithin_comp_left (hg y hy) (uniqueDiffOn_Icc hab) hy (Nat.cast_le.mpr hk)]
    rfl
  have hℓ₀ : ∀ y ∈ Set.Icc a b, |ℓ (g y)| ≤ G₀ := fun y hy ↦ by
    rw [← Real.norm_eq_abs]
    calc
      ‖ℓ (g y)‖ ≤ ‖ℓ‖ * ‖g y‖ := ℓ.le_opNorm (g y)
      _ ≤ 1 * G₀ := mul_le_mul hℓ_norm (hG₀ y hy) (norm_nonneg _) zero_le_one
      _ = G₀ := one_mul G₀
  have hℓₘ : ∀ y ∈ Set.Icc a b, |iteratedDerivWithin m (fun t ↦ ℓ (g t)) (Set.Icc a b) y| ≤ Gₘ :=
    fun y hy ↦ by
    rw [hcomm le_rfl hy, ← Real.norm_eq_abs]
    calc
      ‖ℓ (iteratedDerivWithin m g (Set.Icc a b) y)‖ ≤
          ‖ℓ‖ * ‖iteratedDerivWithin m g (Set.Icc a b) y‖ := ℓ.le_opNorm _
      _ ≤ 1 * Gₘ := mul_le_mul hℓ_norm (hGₘ y hy) (norm_nonneg _) zero_le_one
      _ = Gₘ := one_mul Gₘ
  have hscalar := hℓ_cd.abs_iteratedDerivWithin_le_cartanGorny hab hm hl1 hlm hℓ₀ hℓₘ hx
  rw [hcomm hlm.le hx, hℓ_apply] at hscalar
  simpa [abs_of_nonneg (norm_nonneg _)] using hscalar

/-- **Supremum-norm Cartan–Gorny inequality on $[a, b]$** for vector-valued functions in any real
normed space $F$. -/
theorem sSup_norm_iteratedDerivWithin_le_cartanGorny {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (hab : a < b) {m l : ℕ} (hm : 2 ≤ m) (hl1 : 1 ≤ l)
    (hlm : l < m) {g : ℝ → F} (hg : ContDiffOn ℝ m g (Set.Icc a b)) :
    sSup ((fun x ↦ ‖iteratedDerivWithin l g (Set.Icc a b) x‖) '' Set.Icc a b) ≤
      2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        (sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b)) ^ (1 - (l : ℝ) / (m : ℝ)) *
        (max ((m ! : ℝ) * sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b) * (2 / (b - a)) ^ m)
          (sSup ((fun x ↦ ‖iteratedDerivWithin m g (Set.Icc a b) x‖) '' Set.Icc a b))) ^
          ((l : ℝ) / (m : ℝ)) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  have hbdd₀ : BddAbove ((fun x ↦ ‖g x‖) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hg.continuousOn.norm).bddAbove
  have hbddₘ : BddAbove ((fun x ↦ ‖iteratedDerivWithin m g (Set.Icc a b) x‖) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn
      (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).norm).bddAbove
  refine csSup_le (Set.Nonempty.image _ hne) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hg.norm_iteratedDerivWithin_le_cartanGorny hab hm hl1 hlm
    (fun y hy ↦ le_csSup hbdd₀ ⟨y, hy, rfl⟩)
    (fun y hy ↦ le_csSup hbddₘ ⟨y, hy, rfl⟩) hx

/-- **Scalar supremum-norm Cartan–Gorny inequality on $[a, b]$**. -/
theorem sSup_abs_iteratedDerivWithin_le_cartanGorny {a b : ℝ} (hab : a < b) {m l : ℕ}
    (hm : 2 ≤ m) (hl1 : 1 ≤ l) (hlm : l < m) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ m g (Set.Icc a b)) :
    sSup ((fun x ↦ |iteratedDerivWithin l g (Set.Icc a b) x|) '' Set.Icc a b) ≤
      2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        (sSup ((fun x ↦ |g x|) '' Set.Icc a b)) ^ (1 - (l : ℝ) / (m : ℝ)) *
        (max ((m ! : ℝ) * sSup ((fun x ↦ |g x|) '' Set.Icc a b) * (2 / (b - a)) ^ m)
          (sSup ((fun x ↦ |iteratedDerivWithin m g (Set.Icc a b) x|) '' Set.Icc a b))) ^
          ((l : ℝ) / (m : ℝ)) := by
  simpa only [Real.norm_eq_abs] using
    hg.sSup_norm_iteratedDerivWithin_le_cartanGorny hab hm hl1 hlm

end ContDiffOn

namespace ContDiff

/-- **Global $C^m$ Cartan–Gorny derivative interpolation inequality on $[a, b]$**:
for a globally $C^m$ function $g : \mathbb{R} \to F$ into a real normed space $F$,
$a < b$, $2 \le m$, and $1 \le l < m$, any uniform bounds $\|g\| \le G_0$ and
$\|g^{(m)}\| \le G_m$ on $[a, b]$ yield the Cartan–Gorny pointwise bound on $\|g^{(l)}(x)\|$ for
all $x \in [a, b]$. -/
theorem norm_iteratedDeriv_le_cartanGorny {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (hab : a < b) {m l : ℕ} (hm : 2 ≤ m) (hl1 : 1 ≤ l)
    (hlm : l < m) {g : ℝ → F} (hg : ContDiff ℝ m g) {G₀ Gₘ : ℝ}
    (hG₀ : ∀ y ∈ Set.Icc a b, ‖g y‖ ≤ G₀)
    (hGₘ : ∀ y ∈ Set.Icc a b, ‖iteratedDeriv m g y‖ ≤ Gₘ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖iteratedDeriv l g x‖ ≤
      2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) *
        (max ((m ! : ℝ) * G₀ * (2 / (b - a)) ^ m) Gₘ) ^ ((l : ℝ) / (m : ℝ)) := by
  have hdiff := uniqueDiffOn_Icc hab
  have hwithin_m : ∀ y ∈ Set.Icc a b, ‖iteratedDerivWithin m g (Set.Icc a b) y‖ ≤ Gₘ :=
    fun y hy ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff hg.contDiffAt hy]
    exact hGₘ y hy
  have hwithin_l : iteratedDerivWithin l g (Set.Icc a b) x = iteratedDeriv l g x :=
    iteratedDerivWithin_eq_iteratedDeriv hdiff
      (hg.contDiffAt.of_le (Nat.cast_le.mpr hlm.le)) hx
  rw [← hwithin_l]
  exact hg.contDiffOn.norm_iteratedDerivWithin_le_cartanGorny hab hm hl1 hlm hG₀ hwithin_m hx

/-- **Scalar global $C^m$ Cartan–Gorny derivative interpolation inequality on $[a, b]$**. -/
theorem abs_iteratedDeriv_le_cartanGorny {a b : ℝ} (hab : a < b) {m l : ℕ} (hm : 2 ≤ m)
    (hl1 : 1 ≤ l) (hlm : l < m) {g : ℝ → ℝ} (hg : ContDiff ℝ m g) {G₀ Gₘ : ℝ}
    (hG₀ : ∀ y ∈ Set.Icc a b, |g y| ≤ G₀)
    (hGₘ : ∀ y ∈ Set.Icc a b, |iteratedDeriv m g y| ≤ Gₘ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |iteratedDeriv l g x| ≤
      2 * (Real.exp 1 ^ 2 * (m : ℝ) / (l : ℝ)) ^ l *
        G₀ ^ (1 - (l : ℝ) / (m : ℝ)) *
        (max ((m ! : ℝ) * G₀ * (2 / (b - a)) ^ m) Gₘ) ^ ((l : ℝ) / (m : ℝ)) := by
  simpa only [Real.norm_eq_abs] using
    hg.norm_iteratedDeriv_le_cartanGorny hab hm hl1 hlm hG₀ hGₘ hx

section Witnesses

/-- Nontrivial quadratic witness for Cartan–Gorny interpolation on $[0, 1]$ ($m = 2, l = 1$):
$g(x) = x^2$ has $g'(1) = 2 \ne 0$, $|g| \le 1$, and $|g''| \le 2$ on $[0, 1]$, giving
$|g'(x)| \le 8 \sqrt{2}\, \mathrm{e}^2$ across $[0, 1]$. -/
theorem cartanGorny_sq_witness :
    iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2) 1 = 2 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2) x| ≤ 8 * Real.sqrt 2 * Real.exp 1 ^ 2 := by
  refine ⟨by simp, fun x hx ↦ ?_⟩
  have hcd : ContDiff ℝ (2 : ℕ) (fun t : ℝ ↦ t ^ 2) := by fun_prop
  have hG₀ : ∀ y ∈ Set.Icc (0 : ℝ) 1, |y ^ 2| ≤ (1 : ℝ) := fun y hy ↦ by
    rw [abs_of_nonneg (sq_nonneg y)]
    nlinarith [hy.1, hy.2]
  have hG₂ : ∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) y| ≤ (2 : ℝ) :=
    fun y _ ↦ by simp
  have hcg := hcd.abs_iteratedDeriv_le_cartanGorny (a := 0) (b := 1) zero_lt_one
    (m := 2) (l := 1) le_rfl le_rfl (by omega) hG₀ hG₂ hx
  refine hcg.trans_eq ?_
  have hmax : max (((2 : ℕ)! : ℝ) * 1 * (2 / (1 - 0)) ^ 2) 2 = 8 := by norm_num
  have hsqrt8 : (8 : ℝ) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  push_cast
  rw [hmax, pow_one, Real.one_rpow, hsqrt8]
  ring

/-- Nontrivial trigonometric witness for Cartan–Gorny interpolation on $[0, 1]$ ($m = 3, l = 1$):
$\cos$ satisfies $|\cos'(1)| = \sin 1 > 0$, $|\cos| \le 1$, and $|\cos'''| \le 1$ on $[0, 1]$,
giving $|\cos'(x)| \le 6 \mathrm{e}^2 \cdot 48^{1/3}$ across $[0, 1]$. -/
theorem cartanGorny_cos_witness :
    0 < |iteratedDeriv 1 Real.cos 1| ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv 1 Real.cos x| ≤ 6 * Real.exp 1 ^ 2 * (48 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have h1 : iteratedDeriv 1 Real.cos 1 = -Real.sin 1 := by simp
    have hsin : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    rw [h1, abs_neg, abs_of_pos hsin]
    exact hsin
  · have hcd : ContDiff ℝ (3 : ℕ) Real.cos := by fun_prop
    have hG₀ : ∀ y ∈ Set.Icc (0 : ℝ) 1, |Real.cos y| ≤ (1 : ℝ) := fun y _ ↦ Real.abs_cos_le_one y
    have hG₃ : ∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 3 Real.cos y| ≤ (1 : ℝ) :=
      fun y _ ↦ Real.abs_iteratedDeriv_cos_le_one 3 y
    have hcg := hcd.abs_iteratedDeriv_le_cartanGorny (a := 0) (b := 1) zero_lt_one
      (m := 3) (l := 1) (by omega) le_rfl (by omega) hG₀ hG₃ hx
    refine hcg.trans_eq ?_
    have hmax : max (((3 : ℕ)! : ℝ) * 1 * (2 / (1 - 0)) ^ 3) 1 = 48 := by norm_num
    push_cast
    rw [hmax, pow_one, Real.one_rpow]
    ring

end Witnesses

end ContDiff
