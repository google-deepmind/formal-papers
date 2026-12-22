module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.Coefficients

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.NumberTheory.Analytic.SelbergDelange.CesaroPerron
import PaperLib.NumberTheory.Analytic.SelbergDelange.HankelGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Cesàro-1 Selberg–Delange Asymptotic via Hankel Contour Deformation

This module proves the uniform Cesàro-1 (once-integrated) Selberg–Delange asymptotic expansion
`selberg_delange_cesaro_asymptotic` for Dirichlet series satisfying `HasPropertyP a G w c₀ δ M`
with `‖w‖ ≤ 1` and bounded coefficients `‖a n‖ ≤ M_a` (Tenenbaum, *Introduction to Analytic
and Probabilistic Number Theory*, GSM 163, Ch. II.5, Theorem 5.2).

Starting from `cesaroPerron_LSeries`, the vertical segment `[c - i T, c + i T]` at
`c = 1 + (log x)⁻¹` and `T = exp (sqrt (log x))` is deformed via `slitKeyhole_vertical_integral_eq`
onto a stadium keyhole around `[1 - r, 1]` inside both `selbergDelangeRegion c₀` and
`zetaZeroFreeDomain zetaZeroFreeConst`. The keyhole is evaluated by complex Taylor expansion and
Hankel's reciprocal Gamma bound, while the horizontal and left-vertical segments are controlled by
the Borel–Carathéodory bounds for `zetaPow` and `zetaOnePow`.

## Main declarations

- `AnalyticNumberTheory.selberg_delange_cesaro_asymptotic`: uniform Cesàro-1 asymptotic for
  `∑_{1 ≤ n ≤ x} a n * (x - n)` for all `3 ≤ x` and `‖w‖ ≤ 1`.

## References

* Nicolas Robles, *Heath-Brown identities for fractional powers of $ζ$*, arXiv:2608.07198 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace AnalyticNumberTheory

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Part 1: Auxiliary Analytic Estimates -/

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx)

private lemma exp_neg_mul_sqrt_le_w_rpow {α k : ℝ} (hα : 0 < α) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w : ℂ, ‖w‖ ≤ 1 →
      L ^ k * Real.exp (-α * Real.sqrt L) ≤ C * L ^ (w.re - 1 - (J : ℝ)) := by
  let p : ℝ := k + (J : ℝ) + 2
  let m : ℕ := ⌈2 * p⌉₊
  have hm : 2 * p ≤ (m : ℝ) := Nat.le_ceil (2 * p)
  refine ⟨(m.factorial : ℝ) / α ^ m, by positivity, fun L hL w hw ↦ ?_⟩
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hS_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hw_lo : -1 ≤ w.re := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have hfac := Real.pow_div_factorial_le_exp (α * Real.sqrt L) (by positivity) m
  have hinv : Real.exp (-α * Real.sqrt L) ≤ ((m.factorial : ℝ) / α ^ m) * L ^ (-(m : ℝ) / 2) := by
    rw [show -α * Real.sqrt L = -(α * Real.sqrt L) by ring, Real.exp_neg,
      show -(m : ℝ) / 2 = (1 / 2 : ℝ) * -(m : ℝ) by ring, Real.rpow_mul hL_pos.le,
      ← Real.sqrt_eq_rpow, Real.rpow_neg hS_pos.le, Real.rpow_natCast]
    exact (inv_anti₀ (by positivity) hfac).trans_eq <| by rw [inv_div, mul_pow]; ring
  calc L ^ k * Real.exp (-α * Real.sqrt L)
      ≤ L ^ k * (((m.factorial : ℝ) / α ^ m) * L ^ (-(m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hL_pos.le _)
    _ = ((m.factorial : ℝ) / α ^ m) * L ^ (k + -(m : ℝ) / 2) := by rw [Real.rpow_add hL_pos]; ring
    _ ≤ ((m.factorial : ℝ) / α ^ m) * L ^ (w.re - 1 - (J : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by dsimp only [p] at hm; linarith)) (by positivity)

private lemma lseriesSummable_and_tsum_norm_le {a : ℕ → ℂ} {M_a c : ℝ} (hM_a : 0 ≤ M_a)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M_a) (hc : 1 < c) :
    LSeriesSummable a (c : ℂ) ∧
      ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_a * (1 / (c - 1) + 2) := by
  have hc_re : 1 < (c : ℂ).re := by simpa using hc
  have hsum1 : LSeriesSummable (1 : ℕ → ℂ) (c : ℂ) := LSeriesSummable_one_iff.mpr hc_re
  have hterm_re : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ =
      (LSeries.term (1 : ℕ → ℂ) (c : ℂ) n).re := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, Pi.one_apply, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_one, ← Complex.ofReal_div,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.ofReal_re]
  have hle : ∀ n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤
      M_a * ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_div,
        norm_one, mul_one_div]
      exact div_le_div_of_nonneg_right (ha n (Nat.one_le_iff_ne_zero.mpr hn)) (norm_nonneg _)
  have hsum_a : LSeriesSummable a (c : ℂ) := Summable.of_norm_bounded (hsum1.norm.mul_left M_a) hle
  have hζ_le : (riemannZeta (c : ℂ)).re ≤ 1 / (c - 1) + 2 := by
    rw [riemannZeta_eq_inv_sub_add (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 1), Complex.add_re]
    have hinv : (((c : ℂ) - 1)⁻¹).re = 1 / (c - 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re,
        one_div]
    have hζ0 : ‖riemannZeta₀ (c : ℂ)‖ ≤ 2 := by
      have h := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₀_le
        (s := (c : ℂ)) (by simpa using zero_lt_one.trans hc)
      have hdiv : ‖(c : ℂ)‖ / (c : ℂ).re = 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hc).le, Complex.ofReal_re,
          div_self (zero_lt_one.trans hc).ne']
      linarith
    linarith [le_abs_self (riemannZeta₀ (c : ℂ)).re, Complex.abs_re_le_norm (riemannZeta₀ (c : ℂ))]
  refine ⟨hsum_a, (hsum_a.norm.tsum_le_tsum hle (hsum1.norm.mul_left M_a)).trans ?_⟩
  rw [tsum_mul_left]; simp_rw [hterm_re]
  rw [← Complex.re_tsum hsum1, ← LSeries, LSeries_one_eq_riemannZeta hc_re]
  exact mul_le_mul_of_nonneg_left hζ_le hM_a

private lemma integral_one_add_rpow_le {q T : ℝ} (hq : 0 < q) (hT : 2 ≤ T) :
    ∫ t in (2 : ℝ)..T, (1 + t) ^ (-(1 + q)) ≤ 1 / q := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ -(1 / q) * (1 + u) ^ (-q)) ((1 + t) ^ (-(1 + q))) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht; have hpos : 0 < 1 + t := by linarith [ht.1]
    refine (((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hpos.ne')).comp t
      ((hasDerivAt_id t).const_add (1 : ℝ))).const_mul (-(1 / q))).congr_deriv ?_
    rw [mul_one, show -q - 1 = -(1 + q) by ring]; field_simp [hq.ne']
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-(1 + q))) (Set.uIcc 2 T) :=
    ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
      Or.inl (by rw [Set.uIcc_of_le hT] at ht; linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    show -(1 / q) * (1 + T) ^ (-q) - -(1 / q) * (1 + 2) ^ (-q) =
      (1 / q) * ((3 : ℝ) ^ (-q) - (1 + T) ^ (-q)) by norm_num; ring]
  have h3 : (3 : ℝ) ^ (-q) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num) (by linarith)).trans_eq
      (Real.rpow_zero 3)
  nlinarith [div_pos one_pos hq, Real.rpow_nonneg (show 0 ≤ 1 + T by linarith) (-q)]

private lemma norm_cpow_neg_le_pi {u w : ℂ} (hu : u ≠ 0) (hw : ‖w‖ ≤ 1) :
    ‖u ^ (-w)‖ ≤ ‖u‖ ^ (-w.re) * Real.exp π := by
  have hw_im : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
  rw [Complex.cpow_def_of_ne_zero hu, Complex.norm_exp,
    show (Complex.log u * -w).re = -w.re * Real.log ‖u‖ + w.im * Complex.arg u by
      simp [Complex.log_re, Complex.log_im]; ring,
    Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hu), mul_comm (-w.re)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have h1 : w.im * Complex.arg u ≤ |w.im| * |Complex.arg u| := by
    simpa [abs_mul] using le_abs_self (w.im * Complex.arg u)
  nlinarith [Complex.abs_arg_le_pi u, abs_nonneg (Complex.arg u), Real.pi_pos]

private lemma norm_ofReal_cpow_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ (s + 1)‖ = x ^ 2 * Real.exp ((s.re - 1) * Real.log x) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re, ← Real.rpow_two x,
    Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, ← Real.exp_add]; congr 1; ring

private lemma rect_mem_regions {c₀ c_ζ r T : ℝ} (hc₀ : 0 < c₀) (hc_ζ : 0 < c_ζ)
    (hc_ζ_le : c_ζ ≤ zetaZeroFreeConst / 2) (hT : 0 ≤ T)
    (hr_min : r ≤ min c₀ c_ζ / (Real.log (T + 3) + 2)) {s : ℂ}
    (hre : 1 - r ≤ s.re) (him : |s.im| ≤ T) :
    s ∈ selbergDelangeRegion c₀ ∧ 1 - c_ζ / (Real.log (|s.im| + 3) + 2) ≤ s.re ∧
      s ∈ zetaZeroFreeDomain zetaZeroFreeConst := by
  have hlog_T : Real.log (|s.im| + 3) + 2 ≤ Real.log (T + 3) + 2 := by gcongr
  have hlog_pos : 0 < Real.log (|s.im| + 3) + 2 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 3 by linarith [abs_nonneg s.im])]
  have h1 : r ≤ c_ζ / (Real.log (|s.im| + 3) + 2) := hr_min.trans
    ((div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)).trans
      (div_le_div_of_nonneg_left hc_ζ.le hlog_pos hlog_T))
  have hlog_reg : 1 + max 0 (Real.log |s.im|) ≤ Real.log (T + 3) + 2 := by
    have h0 : max 0 (Real.log |s.im|) ≤ Real.log (T + 3) :=
      max_le (Real.log_nonneg (by linarith)) <| (eq_or_lt_of_le (abs_nonneg s.im)).elim
        (fun h0' ↦ by rw [← h0', Real.log_zero]; exact Real.log_nonneg (by linarith))
        (fun hpos ↦ Real.log_le_log hpos (by linarith))
    linarith
  have h2 : r ≤ c₀ / (1 + max 0 (Real.log |s.im|)) := hr_min.trans
    ((div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)).trans
      (div_le_div_of_nonneg_left hc₀.le (by linarith [le_max_left 0 (Real.log |s.im|)]) hlog_reg))
  have h3 : c_ζ / (Real.log (|s.im| + 3) + 2) < zetaZeroFreeConst / (Real.log (|s.im| + 3) + 2) :=
    div_lt_div_of_pos_right (by linarith [zetaZeroFreeConst_pos]) hlog_pos
  exact ⟨by rw [mem_selbergDelangeRegion]; linarith, by linarith,
    by rw [mem_zetaZeroFreeDomain]; linarith⟩

private lemma norm_cesaro_integrand_hi_le {a : ℕ → ℂ} {G : ℂ → ℂ} {w s : ℂ}
    {c₀ δ M C_ζ x : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hC_ζ : 0 < C_ζ)
    (hP : HasPropertyP a G w c₀ δ M) (hx : 0 < x)
    (hs_reg : s ∈ selbergDelangeRegion c₀) (him2 : 2 ≤ |s.im|)
    (hζ : ‖zetaPow w s‖ ≤ C_ζ * (|s.im| + 4) ^ (δ / 4)) :
    ‖(s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1)‖ ≤
      16 * C_ζ * M * x ^ 2 * Real.exp ((s.re - 1) * Real.log x) *
        (1 + |s.im|) ^ (-(1 + 3 * δ / 4)) := by
  have hM := hP.hM; have h1im : 0 < 1 + |s.im| := by positivity
  have hf_rew : (s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1) =
      zetaPow w s * G s / (s * (s + 1)) * (x : ℂ) ^ (s + 1) := by
    simp only [selbergDelangeCesaroHolFactor_def, zetaPow_def]; ring
  have hζ' : ‖zetaPow w s‖ ≤ 4 * C_ζ * (1 + |s.im|) ^ (δ / 4) := by
    have ha : (|s.im| + 4) ^ (δ / 4) ≤ (4 * (1 + |s.im|)) ^ (δ / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg s.im]) (by positivity)
    have hb : (4 : ℝ) ^ (δ / 4) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (x := (4 : ℝ)) (by norm_num) (by linarith)).trans_eq
        (Real.rpow_one 4)
    calc ‖zetaPow w s‖ ≤ C_ζ * ((4 : ℝ) ^ (δ / 4) * (1 + |s.im|) ^ (δ / 4)) :=
          hζ.trans ((mul_le_mul_of_nonneg_left ha hC_ζ.le).trans_eq
            (by rw [Real.mul_rpow (by norm_num) (by positivity)]))
      _ ≤ 4 * C_ζ * (1 + |s.im|) ^ (δ / 4) := (by gcongr : _ ≤ C_ζ * (4 * _)).trans_eq (by ring)
  have hden : (1 + |s.im|) ^ 2 / 4 ≤ ‖s * (s + 1)‖ := by
    have hs1 : (1 + |s.im|) / 2 ≤ ‖s‖ :=
      (by linarith : (1 + |s.im|) / 2 ≤ |s.im|).trans (Complex.abs_im_le_norm s)
    have hs2 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := (by linarith : (1 + |s.im|) / 2 ≤ |s.im|).trans
      ((show |(s + 1).im| = |s.im| by simp) ▸ Complex.abs_im_le_norm (s + 1))
    rw [norm_mul]; nlinarith [abs_nonneg s.im]
  rw [hf_rew, norm_mul, norm_div, norm_mul, norm_ofReal_cpow_add_one hx s]
  have hfrac : ‖zetaPow w s‖ * ‖G s‖ / ‖s * (s + 1)‖ ≤
      16 * C_ζ * M * (1 + |s.im|) ^ (-(1 + 3 * δ / 4)) := by
    calc _ ≤ (4 * C_ζ * (1 + |s.im|) ^ (δ / 4)) * (M * (1 + |s.im|) ^ (1 - δ)) /
            ((1 + |s.im|) ^ 2 / 4) := div_le_div₀ (by positivity)
          (mul_le_mul hζ' (hP.hbound s hs_reg) (norm_nonneg _) (by positivity)) (by positivity) hden
      _ = 16 * C_ζ * M * ((1 + |s.im|) ^ (δ / 4) * (1 + |s.im|) ^ (1 - δ) /
            (1 + |s.im|) ^ (2 : ℝ)) := by rw [Real.rpow_two, div_div_eq_mul_div]; ring
      _ = 16 * C_ζ * M * (1 + |s.im|) ^ (-(1 + 3 * δ / 4)) := by
          rw [← Real.rpow_add h1im, ← Real.rpow_sub h1im]; congr 2; ring
  exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq (by ring)


/-! ### Part 2: Keyhole, Horizontal, Left-Vertical, and Small-`x` Estimates -/

private lemma cesaro_keyhole_bound {c₀ δ r₁ B₁ κ : ℝ} {J : ℕ}
    (hr₁ : 0 < r₁) (hB₁ : 0 < B₁) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M r x : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M →
      DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Metric.closedBall (1 : ℂ) r₁) →
      (∀ s ∈ Metric.closedBall (1 : ℂ) r₁, ‖selbergDelangeCesaroHolFactor G w s‖ ≤ B₁ * M) →
      3 ≤ x → 0 ≤ r → r ≤ r₁ / 4 → (Real.log x)⁻¹ ≤ r₁ / 8 →
      κ * Real.sqrt (Real.log x) ≤ r * Real.log x →
      ‖slitKeyholeIntegral r (Real.log x)⁻¹ w x (selbergDelangeCesaroHolFactor G w) -
        (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
          selbergDelangeCesaroMu G w k * ((Real.log x : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
        C * M * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨Ce, hCe, hCe_bd⟩ := exp_neg_mul_sqrt_le_w_rpow (α := κ / 2) (k := 0) (by positivity) J
  let CH : ℝ := (2 * Real.exp (1 / 2) / π) *
    ((2 : ℝ) ^ (J + 1) * ((J + 1).factorial : ℝ)) * Real.exp π
  let Ck : ℝ := ∑ k ∈ Finset.range J, B₁ / r₁ ^ k
  let Crem : ℝ := (3 * Real.exp (π + 2) / π) *
    ((2 : ℝ) ^ (J + 1) * ((J + 1).factorial : ℝ)) * (2 * B₁ / r₁ ^ J)
  refine ⟨Ck * CH * Ce + Crem, by positivity,
    fun a G w M r x hw hP hdiff hbd hx hr0 hrr₁ hρr₁ hrL ↦ ?_⟩
  have hM := hP.hM; set L : ℝ := Real.log x; set ρ : ℝ := L⁻¹
  have hL1 : 1 < L := one_lt_log_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hρ_pos : 0 < ρ := inv_pos.mpr hL_pos
  have hx0 : 0 < x := by linarith
  have hw_re_hi : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  let H_I := selbergDelangeCesaroHolFactor G w
  let P_I : ℂ → ℂ := fun s ↦ ∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k * (s - 1) ^ k
  let R_I : ℂ → ℂ := fun s ↦ H_I s - P_I s
  have hbox : Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ ⊆ Metric.closedBall (1 : ℂ) (r₁ / 2) :=
    stadiumBox_subset_closedBall
      ((add_le_add (max_le hrr₁ (by linarith)) hρr₁).trans (by linarith))
  have hP_cont : ContinuousOn P_I (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ) := by fun_prop
  have hR_cont : ContinuousOn R_I (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ) :=
    (hdiff.continuousOn.mono (hbox.trans (Metric.closedBall_subset_closedBall (by linarith)))).sub
      hP_cont
  have hdiff_eq : slitKeyholeIntegral r ρ w x H_I -
      (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
        selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ))) =
      ((x : ℂ) ^ 2 * ∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k *
        ((L : ℂ) ^ (w - 1 - (k : ℂ))) *
        (hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) - (Complex.Gamma (w - (k : ℂ)))⁻¹)) +
      slitKeyholeIntegral r ρ w x R_I := by
    have hH_split : slitKeyholeIntegral r ρ w x H_I =
        slitKeyholeIntegral r ρ w x P_I + slitKeyholeIntegral r ρ w x R_I := by
      rw [← slitKeyholeIntegral_add hr0 hρ_pos hx0 w hP_cont hR_cont]
      congr 1; funext s; simp only [R_I, add_sub_cancel]
    have hP_eval : slitKeyholeIntegral r ρ w x P_I =
        (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k *
          ((L : ℂ) ^ (w - 1 - (k : ℂ))) * hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) := by
      rw [show P_I = fun s ↦ ∑ k ∈ Finset.range J,
          (fun k s ↦ selbergDelangeCesaroKappa G w k * (s - 1) ^ k) k s from rfl,
        slitKeyholeIntegral_finset_sum (Finset.range J) hr0 hρ_pos hx0 w
          (H := fun k s ↦ selbergDelangeCesaroKappa G w k * (s - 1) ^ k) (fun _ _ ↦ by fun_prop),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [slitKeyholeIntegral_const_mul, slitKeyholeIntegral_sub_one_pow hρ_pos (by linarith) w k,
        show ρ * L = 1 from inv_mul_cancel₀ hL_pos.ne']; ring
    rw [hH_split, hP_eval, add_sub_right_comm, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ by
      rw [selbergDelangeCesaroMu_def, div_eq_mul_inv]; ring
  have hrem_bd :
      ‖slitKeyholeIntegral r ρ w x R_I‖ ≤ Crem * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) :=
    (norm_slitKeyholeIntegral_le (B := 2 * B₁ / r₁ ^ J * M) hr0 (by linarith) hw (by positivity)
      hR_cont fun s hs ↦ (norm_selbergDelangeCesaroHolFactor_sub_taylor_le hr₁ (by positivity)
        hdiff hbd J (hbox hs)).trans_eq (by ring)).trans_eq (by dsimp only [Crem]; ring)
  have htail_bd : ‖(x : ℂ) ^ 2 * ∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k *
        ((L : ℂ) ^ (w - 1 - (k : ℂ))) *
        (hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) - (Complex.Gamma (w - (k : ℂ)))⁻¹)‖ ≤
      (Ck * CH * Ce) * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hCk_nn : 0 ≤ Ck := Finset.sum_nonneg fun k _ ↦ by positivity
    have hsum_le : ‖∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k *
          ((L : ℂ) ^ (w - 1 - (k : ℂ))) *
          (hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) - (Complex.Gamma (w - (k : ℂ)))⁻¹)‖ ≤
        Ck * M * CH * Real.exp (-(κ / 2) * Real.sqrt L) := by
      calc _ ≤ ∑ k ∈ Finset.range J,
              (B₁ / r₁ ^ k) * (M * CH * Real.exp (-(κ / 2) * Real.sqrt L)) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k hk ↦ by
              have hkJ : (k : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
              have hκk : ‖selbergDelangeCesaroKappa G w k‖ ≤ (B₁ / r₁ ^ k) * M :=
                (norm_selbergDelangeCesaroKappa_le_of_closedBall hr₁ hdiff hbd k).trans_eq (by ring)
              have hLpow : ‖(L : ℂ) ^ (w - 1 - (k : ℂ))‖ ≤ 1 := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hL_pos]
                exact (Real.rpow_le_rpow_of_exponent_le hL1.le (by simp; linarith)).trans_eq
                  (Real.rpow_zero L)
              have hH : ‖hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) -
                  (Complex.Gamma (w - (k : ℂ)))⁻¹‖ ≤ CH * Real.exp (-(κ / 2) * Real.sqrt L) := by
                set m : ℕ := ⌈max (-(w - (k : ℂ)).re) 0⌉₊
                have hm_le : m ≤ J + 1 := Nat.ceil_le.mpr (max_le (by
                  simp only [sub_re, natCast_re, neg_sub]; push_cast
                  linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]) (by positivity))
                have hpow2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (J + 1) :=
                  pow_le_pow_right₀ (by norm_num) hm_le
                have hfacm : (m.factorial : ℝ) ≤ ((J + 1).factorial : ℝ) := by
                  exact_mod_cast Nat.factorial_le hm_le
                have him1 : |(w - (k : ℂ)).im| ≤ 1 := by
                  simpa using (Complex.abs_im_le_norm w).trans hw
                have hexp_im : Real.exp (π * |(w - (k : ℂ)).im|) ≤ Real.exp π :=
                  Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
                have hexp_r : Real.exp (-(r * L) / 2) ≤ Real.exp (-(κ / 2) * Real.sqrt L) :=
                  Real.exp_le_exp.mpr (by linarith)
                exact (norm_hankelPowerKeyhole_sub_inv_Gamma_le (mul_nonneg hr0 hL_pos.le)
                  (w - (k : ℂ))).trans (by dsimp only [CH]; gcongr)
              rw [norm_mul, norm_mul]
              exact (mul_le_mul (mul_le_mul hκk hLpow (norm_nonneg _) (by positivity)) hH
                (norm_nonneg _) (by positivity)).trans_eq (by ring)
        _ = Ck * M * CH * Real.exp (-(κ / 2) * Real.sqrt L) := by
            rw [← Finset.sum_mul]; dsimp only [Ck]; ring
    have hexp_L : Real.exp (-(κ / 2) * Real.sqrt L) ≤ Ce * L ^ (w.re - 1 - (J : ℝ)) := by
      simpa [Real.rpow_zero] using hCe_bd L hL1.le w hw
    calc x ^ 2 * _ ≤ x ^ 2 * (Ck * M * CH * (Ce * L ^ (w.re - 1 - (J : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (by gcongr)) (by positivity)
      _ = Ck * CH * Ce * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by ring
  rw [hdiff_eq]; exact (norm_add_le _ _).trans (by linarith)

private lemma cesaro_horiz_edges_bound {c₀ δ c_ζ C_ζ : ℝ} {J : ℕ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hc_ζ : 0 < c_ζ)
    (hc_ζ_le : c_ζ ≤ zetaZeroFreeConst / 2) (hC_ζ : 0 < C_ζ)
    (hζ_hi : ∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ (s : ℂ),
      1 - c_ζ / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖zetaPow w s‖ ≤ C_ζ * (|s.im| + 4) ^ (δ / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M r x : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → 3 ≤ x → 0 < r → r ≤ 1 / 4 →
      r ≤ min c₀ c_ζ / (Real.log (Real.exp (Real.sqrt (Real.log x)) + 3) + 2) →
      (Real.log x)⁻¹ ≤ 1 / 2 → 2 ≤ Real.exp (Real.sqrt (Real.log x)) →
      let c := 1 + (Real.log x)⁻¹; let T := Real.exp (Real.sqrt (Real.log x))
      let f := fun s : ℂ ↦ (s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1)
      ‖(2 * π * I)⁻¹ * ((∫ σ in (1 - r)..c, f ((σ : ℂ) + T * I)) -
          (∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I)))‖ ≤
        C * M * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨Ce, hCe, hCe_bd⟩ := exp_neg_mul_sqrt_le_w_rpow (α := 1) (k := 0) one_pos J
  refine ⟨(16 * C_ζ * Real.exp 1 / π) * Ce, by positivity,
    fun a G w M r x hw hP hx hr_pos hr4 hr_min hρ_half hT2 ↦ ?_⟩
  intro c T f; have hM := hP.hM; set L := Real.log x; set S := Real.sqrt L
  have hL1 : 1 < L := one_lt_log_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hx0 : 0 < x := by linarith
  have hrc : 1 - r ≤ c := by dsimp only [c]; linarith [inv_pos.mpr hL_pos]
  have hT_pos : 0 < T := Real.exp_pos S
  have hedge : ∀ y : ℝ, |y| = T →
      ‖∫ σ in (1 - r)..c, f ((σ : ℂ) + y * I)‖ ≤
        16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S) := fun y hy ↦ by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun σ : ℝ ↦ f ((σ : ℂ) + y * I))
      (C := 16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S)) fun σ hσ ↦ by
        rw [Set.uIoc_of_le hrc] at hσ; set s : ℂ := (σ : ℂ) + y * I
        have hs_re : s.re = σ := by simp [s]
        have him : |s.im| = T := by simpa [s] using hy
        have hs_re_le2 : s.re ≤ 2 := by rw [hs_re]; dsimp only [c] at hσ; linarith [hσ.2]
        obtain ⟨hs_reg, hs_zbd, _⟩ := rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le hr_min
          (s := s) (by rw [hs_re]; linarith [hσ.1]) (by rw [him])
        have h1 := norm_cesaro_integrand_hi_le hδ₀ hδ₁ hC_ζ hP hx0 hs_reg
          (by rw [him]; exact hT2) (hζ_hi w hw s hs_zbd hs_re_le2 (by rw [him]; exact hT2))
        have hexp1 : Real.exp ((s.re - 1) * L) ≤ Real.exp 1 := Real.exp_le_exp.mpr <| by
          have hσ1 : s.re - 1 ≤ L⁻¹ := by rw [hs_re]; dsimp only [c] at hσ; linarith [hσ.2]
          exact (mul_le_mul_of_nonneg_right hσ1 hL_pos.le).trans_eq (inv_mul_cancel₀ hL_pos.ne')
        have hTpow : (1 + |s.im|) ^ (-(1 + 3 * δ / 4)) ≤ Real.exp (-S) := by
          rw [him]
          calc (1 + T) ^ (-(1 + 3 * δ / 4)) ≤ (1 + T) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = (1 + T)⁻¹ := Real.rpow_neg_one _
            _ ≤ T⁻¹ := inv_anti₀ hT_pos (by linarith)
            _ = Real.exp (-S) := (Real.exp_neg S).symm
        exact h1.trans ((by gcongr : _ ≤ 16 * C_ζ * M * x ^ 2 * Real.exp 1 * Real.exp (-S)).trans_eq
          (by ring))
    exact hbd.trans (mul_le_of_le_one_right (by positivity)
      (by rw [abs_of_nonneg (by linarith)]; dsimp only [c]; linarith))
  have htop := hedge T (abs_of_pos hT_pos)
  have hbot : ‖∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I)‖ ≤
      16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S) := by
    simpa [sub_eq_add_neg] using hedge (-T) (by rw [abs_neg, abs_of_pos hT_pos])
  have hexp_L : Real.exp (-S) ≤ Ce * L ^ (w.re - 1 - (J : ℝ)) := by
    simpa [Real.rpow_zero, neg_one_mul] using hCe_bd L hL1.le w hw
  rw [norm_mul, norm_inv, show ‖(2 * (π : ℂ) * I)‖ = 2 * π by simp [abs_of_pos Real.pi_pos]]
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (2 * (16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S))) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity)
    _ = (16 * C_ζ * Real.exp 1 / π) * M * x ^ 2 * Real.exp (-S) := by field_simp [Real.pi_ne_zero]
    _ ≤ (16 * C_ζ * Real.exp 1 / π) * M * x ^ 2 * (Ce * L ^ (w.re - 1 - (J : ℝ))) := by gcongr
    _ = _ := by ring

private lemma left_edge_intervalIntegrable {G : ℂ → ℂ} {w : ℂ} {r c T ρ x sgn a₁ b₁ : ℝ}
    (hx0 : 0 < x) (hρ : 0 < ρ) (hre_u : 1 - r ≤ c) (habs : |sgn| = 1)
    (ha₁ : ρ ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ T)
    (hH_rect : DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w)
      (Icc (1 - r) c ×ℂ Icc (-T) T)) :
    IntervalIntegrable (fun t : ℝ ↦ (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I - 1) ^ (-w) *
      selbergDelangeCesaroHolFactor G w (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I) *
      (x : ℂ) ^ ((((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I) + 1)) volume a₁ b₁ := by
  let γ : ℝ → ℂ := fun t ↦ ((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I
  have hγ : Continuous γ := by fun_prop
  have hmaps : ∀ t ∈ Set.uIcc a₁ b₁, γ t ∈ Icc (1 - r) c ×ℂ Icc (-T) T := fun t ht ↦ by
    rw [Set.uIcc_of_le hab₁] at ht
    have hiu : |sgn * t| = t := by rw [abs_mul, habs, one_mul, abs_of_pos (by linarith [ht.1])]
    exact ⟨⟨by simp [γ], by simp [γ, hre_u]⟩,
      by simpa [γ] using abs_le.mp (by rw [hiu]; exact ht.2.trans hb₁)⟩
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  have ht' := (Set.uIcc_of_le hab₁) ▸ ht
  have hslit : γ t - 1 ∈ Complex.slitPlane := Or.inr fun h0 ↦ by
    have h0' : |sgn * t| = 0 := by simpa [γ] using congrArg abs h0
    rw [abs_mul, habs, one_mul, abs_of_pos (by linarith [ht'.1])] at h0'; linarith [ht'.1]
  exact (((continuousAt_cpow_const (b := -w) hslit).comp (f := fun u ↦ γ u - 1)
      (by fun_prop)).continuousWithinAt.mul
    ((hH_rect.continuousOn _ (hmaps t ht)).comp (f := γ) hγ.continuousWithinAt hmaps)).mul
    ((continuousAt_const_cpow (Complex.ofReal_ne_zero.mpr hx0.ne')).comp (f := fun u ↦ γ u + 1)
      (by fun_prop)).continuousWithinAt


private lemma norm_cesaro_integrand_lo_le {a : ℕ → ℂ} {G : ℂ → ℂ} {w s : ℂ}
    {c₀ δ M C_ζ r x : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hC_ζ : 0 < C_ζ) (hw : ‖w‖ ≤ 1)
    (hP : HasPropertyP a G w c₀ δ M) (hx : 3 ≤ x) (hr0 : 0 < r) (hr4 : r ≤ 1 / 4)
    (hs_re : s.re = 1 - r) (hs_reg : s ∈ selbergDelangeRegion c₀)
    (him_lo : (Real.log x)⁻¹ ≤ |s.im|) (him_hi : |s.im| ≤ 2) (hZ : ‖zetaOnePow w s‖ ≤ C_ζ) :
    ‖(s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1)‖ ≤
      18 * Real.exp π * C_ζ * M * x ^ 2 * Real.log x * Real.exp (-r * Real.log x) := by
  have hM := hP.hM; set L := Real.log x
  have hL1 : 1 < L := one_lt_log_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hρ_pos : 0 < L⁻¹ := inv_pos.mpr hL_pos
  have hw_lo : -1 ≤ w.re := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have hw_hi : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  have hs1_lo : L⁻¹ ≤ ‖s - 1‖ := him_lo.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hs1_hi : ‖s - 1‖ ≤ 3 := (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans <| by
    have hre1 : |(s - 1).re| = r := by simp [hs_re, abs_of_pos hr0]
    simp only [sub_im, one_im, sub_zero]; linarith
  have hs1_ne : s - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hρ_pos hs1_lo)
  have hpow : ‖s - 1‖ ^ (-w.re) ≤ 3 * L := by
    rcases le_or_gt ‖s - 1‖ 1 with hle1 | hgt1
    · have h1 := Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hs1_ne) hle1
        (show -1 ≤ -w.re by linarith)
      rw [Real.rpow_neg_one] at h1
      linarith [h1.trans ((inv_anti₀ hρ_pos hs1_lo).trans_eq (inv_inv L))]
    · have h1 := (Real.rpow_le_rpow_of_exponent_le hgt1.le
        (show -w.re ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
      linarith [h1.trans hs1_hi]
  have hcpow := (norm_cpow_neg_le_pi hs1_ne hw).trans
    (mul_le_mul_of_nonneg_right hpow (Real.exp_pos π).le)
  have hG : ‖G s‖ ≤ 3 * M := (hP.hbound s hs_reg).trans <| by
    have hp3 : (1 + |s.im|) ^ (1 - δ) ≤ 3 :=
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)).trans <|
        (Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num) (by linarith)).trans_eq
          (Real.rpow_one 3)
    nlinarith
  have hden : (1 / 2 : ℝ) ≤ ‖s * (s + 1)‖ := by
    have h1 : (1 / 2 : ℝ) ≤ ‖s‖ := (by linarith : (1 / 2 : ℝ) ≤ s.re).trans (Complex.re_le_norm s)
    have h2 : (1 : ℝ) ≤ ‖s + 1‖ :=
      (show (1 : ℝ) ≤ (s + 1).re by simp [hs_re]; linarith).trans (Complex.re_le_norm _)
    rw [norm_mul]; nlinarith
  have hH : ‖selbergDelangeCesaroHolFactor G w s‖ ≤ 6 * C_ζ * M := by
    rw [selbergDelangeCesaroHolFactor_def, norm_div, norm_mul]
    exact (div_le_div₀ (by positivity) (mul_le_mul hG hZ (norm_nonneg _) (by positivity))
      (by norm_num) hden).trans_eq (by ring)
  rw [norm_mul, norm_mul, norm_ofReal_cpow_add_one (by linarith) s,
    show (s.re - 1) * L = -r * L by rw [hs_re]; ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hcpow hH (norm_nonneg _) (by positivity))
    (by positivity)).trans_eq (by ring)

private lemma cesaro_left_edge_bound {c₀ δ c_ζ C_ζ κ : ℝ} {J : ℕ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hc_ζ : 0 < c_ζ)
    (hc_ζ_le : c_ζ ≤ zetaZeroFreeConst / 2) (hC_ζ : 0 < C_ζ) (hκ : 0 < κ)
    (hζ_hi : ∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ (s : ℂ),
      1 - c_ζ / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖zetaPow w s‖ ≤ C_ζ * (|s.im| + 4) ^ (δ / 4))
    (hζ_lo : ∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ (s : ℂ),
      1 - c_ζ / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      ‖zetaOnePow w s‖ ≤ C_ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M r x : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → 3 ≤ x → 0 < r → r ≤ 1 / 4 →
      r ≤ min c₀ c_ζ / (Real.log (Real.exp (Real.sqrt (Real.log x)) + 3) + 2) →
      (Real.log x)⁻¹ ≤ 1 / 2 → 2 ≤ Real.exp (Real.sqrt (Real.log x)) →
      κ * Real.sqrt (Real.log x) ≤ r * Real.log x →
      let c := 1 + (Real.log x)⁻¹; let T := Real.exp (Real.sqrt (Real.log x))
      let ρ := (Real.log x)⁻¹
      DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Icc (1 - r) c ×ℂ Icc (-T) T) →
      let f := fun s : ℂ ↦ (s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1)
      ‖((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)) +
          (∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I)))‖ ≤
        C * M * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨Ce, hCe, hCe_bd⟩ := exp_neg_mul_sqrt_le_w_rpow (α := κ) (k := 1) hκ J
  let B := 16 * C_ζ * (4 / (3 * δ)) + 36 * Real.exp π * C_ζ
  refine ⟨(B / π) * Ce, by positivity,
    fun a G w M r x hw hP hx hr_pos hr4 hr_min hρ_half hT2 hrL ↦ ?_⟩
  intro c T ρ hH_rect f; have hM := hP.hM; set L := Real.log x; set S := Real.sqrt L
  have hL1 : 1 < L := one_lt_log_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hρ_pos : 0 < ρ := inv_pos.mpr hL_pos
  have hx0 : 0 < x := by linarith
  have hT_pos : 0 < T := Real.exp_pos S
  have hre_u : 1 - r ≤ c := by dsimp only [c]; linarith
  have hexp_r : Real.exp (-r * L) ≤ Real.exp (-κ * S) := Real.exp_le_exp.mpr (by linarith)
  have hbranch : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ ≤
        B * M * x ^ 2 * (L * Real.exp (-κ * S)) := fun sgn hsgn ↦ by
    have habs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (left_edge_intervalIntegrable hx0 hρ_pos hre_u habs le_rfl (by linarith) hT2 hH_rect)
      (left_edge_intervalIntegrable hx0 hρ_pos hre_u habs (by linarith) hT2 le_rfl hH_rect)).symm
    have hsm : ‖∫ t in ρ..2, f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ ≤
        36 * Real.exp π * C_ζ * M * x ^ 2 * (L * Real.exp (-κ * S)) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ ↦ f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I))
        (C := 18 * Real.exp π * C_ζ * M * x ^ 2 * L * Real.exp (-κ * S)) fun t ht ↦ by
          rw [Set.uIoc_of_le (by linarith : ρ ≤ 2)] at ht
          set s : ℂ := ((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I
          have him : |s.im| = t := by
            simp [s, abs_mul, habs, abs_of_pos (show 0 < t by linarith [ht.1])]
          have hs_re : s.re = 1 - r := by simp [s]
          obtain ⟨hs_reg, hs_zbd, _⟩ := rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le hr_min
            (s := s) (by rw [hs_re]) (by rw [him]; exact ht.2.trans hT2)
          exact (norm_cesaro_integrand_lo_le hδ₀ hδ₁ hC_ζ hw hP hx hr_pos hr4 hs_re hs_reg
            (by rw [him]; exact ht.1.le) (by rw [him]; exact ht.2)
            (hζ_lo w hw s hs_zbd (by rw [hs_re]; linarith) (by rw [him]; exact ht.2))).trans
            (mul_le_mul_of_nonneg_left hexp_r (by positivity))
      rw [abs_of_nonneg (by linarith)] at hbd
      exact (hbd.trans (mul_le_mul_of_nonneg_left (show 2 - ρ ≤ 2 by linarith)
        (by positivity))).trans_eq (by ring)
    have hlg : ‖∫ t in (2 : ℝ)..T, f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ ≤
        16 * C_ζ * (4 / (3 * δ)) * M * x ^ 2 * (L * Real.exp (-κ * S)) := by
      have hint_g : IntervalIntegrable (fun t : ℝ ↦ (16 * C_ζ * M * x ^ 2 * Real.exp (-κ * S)) *
          (1 + t) ^ (-(1 + 3 * δ / 4))) volume 2 T :=
        (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by
          rw [Set.uIcc_of_le hT2] at ht; linarith [ht.1])).intervalIntegrable.const_mul _
      calc _ ≤ ∫ t in (2 : ℝ)..T, ‖f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hT2
        _ ≤ ∫ t in (2 : ℝ)..T, (16 * C_ζ * M * x ^ 2 * Real.exp (-κ * S)) *
              (1 + t) ^ (-(1 + 3 * δ / 4)) :=
            intervalIntegral.integral_mono_on hT2
              (left_edge_intervalIntegrable hx0 hρ_pos hre_u habs (by linarith) hT2 le_rfl
                hH_rect).norm hint_g fun t ht ↦ by
                set s : ℂ := ((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I
                have him : |s.im| = t := by
                  simp [s, abs_mul, habs, abs_of_pos (show 0 < t by linarith [ht.1])]
                have hs_re : s.re = 1 - r := by simp [s]
                obtain ⟨hs_reg, hs_zbd, _⟩ := rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le hr_min
                  (s := s) (by rw [hs_re]) (by rw [him]; exact ht.2)
                have h1 := norm_cesaro_integrand_hi_le hδ₀ hδ₁ hC_ζ hP hx0 hs_reg
                  (by rw [him]; exact ht.1)
                  (hζ_hi w hw s hs_zbd (by rw [hs_re]; linarith) (by rw [him]; exact ht.1))
                rw [him, show (s.re - 1) * L = -r * L by rw [hs_re]; ring] at h1
                exact h1.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_r (by positivity))
                  (Real.rpow_nonneg (by linarith [ht.1]) _))
        _ = (16 * C_ζ * M * x ^ 2 * Real.exp (-κ * S)) *
              ∫ t in (2 : ℝ)..T, (1 + t) ^ (-(1 + 3 * δ / 4)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (16 * C_ζ * M * x ^ 2 * Real.exp (-κ * S)) * (1 / (3 * δ / 4)) :=
            mul_le_mul_of_nonneg_left (integral_one_add_rpow_le (by positivity) hT2) (by positivity)
        _ ≤ 16 * C_ζ * (4 / (3 * δ)) * M * x ^ 2 * (L * Real.exp (-κ * S)) := by
            have hE := le_mul_of_one_le_left (Real.exp_pos (-κ * S)).le hL1.le
            calc _ = 16 * C_ζ * (4 / (3 * δ)) * M * x ^ 2 * Real.exp (-κ * S) := by
                  field_simp [hδ₀.ne']
              _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
    rw [hsplit]; exact (norm_add_le _ _).trans (by dsimp only [B]; linarith)
  have hpos : ‖∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I)‖ ≤
      B * M * x ^ 2 * (L * Real.exp (-κ * S)) := by
    simpa only [one_mul] using hbranch 1 (Or.inl rfl)
  have hneg : ‖∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)‖ ≤
      B * M * x ^ 2 * (L * Real.exp (-κ * S)) := by
    rw [← intervalIntegral.integral_comp_neg (a := ρ) (b := T)
      (f := fun t : ℝ ↦ f (((1 - r : ℝ) : ℂ) + t * I))]
    simpa only [neg_one_mul] using hbranch (-1) (Or.inr rfl)
  have hLexp : L * Real.exp (-κ * S) ≤ Ce * L ^ (w.re - 1 - (J : ℝ)) := by
    simpa [Real.rpow_one] using hCe_bd L hL1.le w hw
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (2 * (B * M * x ^ 2 * (L * Real.exp (-κ * S)))) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by positivity)
    _ = (B / π) * M * x ^ 2 * (L * Real.exp (-κ * S)) := by field_simp [Real.pi_ne_zero]
    _ ≤ (B / π) * M * x ^ 2 * (Ce * L ^ (w.re - 1 - (J : ℝ))) := by gcongr
    _ = _ := by ring

private lemma cesaro_small_x_bound {c₀ δ L₀ : ℝ} {J : ℕ}
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hL₀ : 0 < L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M M_a x : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → 0 ≤ M_a →
      (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M_a) → 3 ≤ x → Real.log x < L₀ →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) -
        (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
          selbergDelangeCesaroMu G w k * ((Real.log x : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
        C * (M + M_a) * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  choose Ck hCk_pos hCk_bd using fun k : ℕ ↦ exists_norm_selbergDelangeCesaroMu_le hc₀ hδ₀ hδ₁ k
  let C_μ : ℝ := (∑ k ∈ Finset.range J, Ck k) + 1
  have hC_μ : 0 < C_μ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le) one_pos
  refine ⟨(C_μ + 1) * L₀ ^ (J + 2), by positivity, fun a G w M M_a x hw hP hM_a ha hx hL_lt ↦ ?_⟩
  have hM := hP.hM; set L := Real.log x; have hx0 : 0 < x := by linarith
  have hL1 : 1 < L := one_lt_log_of_three_le hx; have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hw_lo : -1 ≤ w.re := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have hw_hi : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  have hsum_bd : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)‖ ≤ M_a * x ^ 2 := by
    have hcard : ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) ≤ x := by
      rw [Nat.card_Icc, show ⌊x⌋₊ + 1 - 1 = ⌊x⌋₊ by omega]; exact Nat.floor_le hx0.le
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, M_a * x := (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun n hn ↦ by
            rw [Finset.mem_Icc] at hn; have hnx := (Nat.le_floor_iff hx0.le).mp hn.2
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            exact mul_le_mul (ha n hn.1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
              (by linarith) hM_a
      _ = ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) * (M_a * x) := by simp
      _ ≤ M_a * x ^ 2 :=
          (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hmain_bd : ‖(x : ℂ) ^ 2 * ∑ k ∈ Finset.range J, selbergDelangeCesaroMu G w k *
        ((L : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤ C_μ * M * x ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hs : ‖∑ k ∈ Finset.range J, selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
        C_μ * M := by
      calc _ ≤ ∑ k ∈ Finset.range J, Ck k * M := (norm_sum_le _ _).trans <|
            Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hL_pos]
              exact (mul_le_of_le_one_right (norm_nonneg _)
                ((Real.rpow_le_rpow_of_exponent_le hL1.le (by simp; linarith)).trans_eq
                  (Real.rpow_zero L))).trans (hCk_bd k a G w M hw hP)
        _ ≤ C_μ * M := by rw [← Finset.sum_mul]; dsimp only [C_μ]; nlinarith
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg x)).trans_eq (by ring)
  have hL_inv : 1 ≤ L₀ ^ (J + 2) * L ^ (w.re - 1 - (J : ℝ)) := by
    have h1 := (Real.rpow_le_rpow_of_nonpos hL_pos hL_lt.le (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith : -((J : ℝ) + 2) ≤ w.re - 1 - (J : ℝ)))
    calc (1 : ℝ) = L₀ ^ (J + 2) * L₀ ^ (-((J : ℝ) + 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hL₀,
            show ((J + 2 : ℕ) : ℝ) + -((J : ℝ) + 2) = 0 by push_cast; ring, Real.rpow_zero]
      _ ≤ L₀ ^ (J + 2) * L ^ (w.re - 1 - (J : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have htot : M_a * x ^ 2 + C_μ * M * x ^ 2 ≤ (C_μ + 1) * (M + M_a) * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_right
      (show M_a + C_μ * M ≤ (C_μ + 1) * (M + M_a) by nlinarith) (sq_nonneg x)
    linarith
  exact (((norm_sub_le _ _).trans (add_le_add hsum_bd hmain_bd)).trans (htot.trans
    (le_mul_of_one_le_right (by positivity) hL_inv))).trans_eq (by ring)

/-! ### Part 3: The Main Cesàro-1 Asymptotic Theorem -/

/-- **Uniform Cesàro-1 Selberg–Delange asymptotic**: for `0 < c₀`, `0 < δ ≤ 1`, and `J : ℕ`,
there exists a positive constant `C` such that uniformly for `‖w‖ ≤ 1`, `HasPropertyP a G w c₀ δ M`,
`‖a n‖ ≤ M_a` (`n ≥ 1`), and all `3 ≤ x`, the Cesàro-1 sum `∑_{1 ≤ n ≤ x} a n * (x - n)` equals
`x ^ 2 * ∑_{k < J} μ^I_k * (log x) ^ (w - 1 - k)` up to
`C * (M + M_a) * x ^ 2 * (log x) ^ (w.re - 1 - J)`. -/
theorem selberg_delange_cesaro_asymptotic {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M M_a : ℝ),
      ‖w‖ ≤ 1 → HasPropertyP a G w c₀ δ M → 0 ≤ M_a →
      (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M_a) →
      ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) -
          (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
            selbergDelangeCesaroMu G w k * ((Real.log x : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
          C * (M + M_a) * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨r₁, B₁, hr₁, hr₁_le, hB₁, _, hhol⟩ :=
    exists_selbergDelangeHolFactor_closedBall_bound hc₀ hδ₀ hδ₁
  obtain ⟨c_ζ, C_ζ, hc_ζ, hc_ζ_le, hC_ζ, hζ_hi, hζ_lo⟩ := exists_norm_zetaPow_le_of_pos hδ₀
  let κ : ℝ := min (min c₀ c_ζ / 3) (r₁ / 4)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  obtain ⟨C_key, hC_key, hkey_bd⟩ := cesaro_keyhole_bound (c₀ := c₀) (δ := δ) (J := J) hr₁ hB₁ hκ
  obtain ⟨C_hor, hC_hor, hhor_bd⟩ := cesaro_horiz_edges_bound (J := J) hc₀ hδ₀ hδ₁ hc_ζ hc_ζ_le
    hC_ζ hζ_hi
  obtain ⟨C_lft, hC_lft, hlft_bd⟩ := cesaro_left_edge_bound (J := J) hc₀ hδ₀ hδ₁ hc_ζ hc_ζ_le
    hC_ζ hκ hζ_hi hζ_lo
  obtain ⟨Ce_tail, hCe_tail, hCe_tail_bd⟩ := exp_neg_mul_sqrt_le_w_rpow (α := 1) (k := 1) one_pos J
  let C_tail : ℝ := (3 * Real.exp 1 / π) * Ce_tail; let L₀ : ℝ := max 4 (8 / r₁)
  obtain ⟨C_small, hC_small, hsmall_bd⟩ := cesaro_small_x_bound (J := J) hc₀ hδ₀ hδ₁
    (lt_of_lt_of_le (by norm_num) (le_max_left 4 (8 / r₁)))
  let C_large : ℝ := C_tail + C_key + C_hor + C_lft
  refine ⟨max C_large C_small, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun a G w M M_a hw hP hM_a ha x hx ↦ ?_⟩
  have hM := hP.hM; set L := Real.log x; have hL1 : 1 < L := one_lt_log_of_three_le hx
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  by_cases hL_ge : L₀ ≤ L
  · set S := Real.sqrt L; set ρ := L⁻¹; set c := 1 + ρ; set T := Real.exp S
    set r := min (min c₀ c_ζ / (Real.log (T + 3) + 2)) (r₁ / 4); have hx0 : 0 < x := by linarith
    have hS2 : 2 ≤ S := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]; exact Real.sqrt_le_sqrt ((le_max_left 4 (8 / r₁)).trans hL_ge)
    have hT3 : 3 ≤ T := by linarith [Real.add_one_le_exp S]
    have hT_pos : 0 < T := by linarith
    have hρ_r₁ : ρ ≤ r₁ / 8 := by
      rw [show ρ = L⁻¹ from rfl, inv_le_comm₀ hL_pos (by positivity)]
      simpa [div_eq_mul_inv] using (le_max_right 4 (8 / r₁)).trans hL_ge
    have hr₁_half : r₁ ≤ 1 / 2 := hr₁_le.trans (min_le_right _ _)
    have hr_pos : 0 < r := lt_min (div_pos (lt_min hc₀ hc_ζ)
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith)])) (by positivity)
    have hr_le_quarter : r ≤ 1 / 4 := (min_le_right _ _).trans (by linarith)
    have hlogT3 : Real.log (T + 3) + 2 ≤ 3 * S := by
      have h1 := Real.log_le_log (by linarith) (show T + 3 ≤ 2 * T by linarith)
      rw [Real.log_mul (by norm_num) hT_pos.ne', Real.log_exp] at h1
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hr_lo : κ / S ≤ r := le_min
      ((div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)).trans <| by
        rw [div_div]; exact div_le_div_of_nonneg_left (lt_min hc₀ hc_ζ).le
          (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith)]) hlogT3)
      ((div_le_self (by positivity) (by linarith)).trans'
        (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)))
    have hrL : κ * S ≤ r * L := by
      have hSL : κ / S * L = κ * S := by
        rw [show L = S ^ 2 from (Real.sq_sqrt hL_pos.le).symm]; field_simp [(by linarith : S ≠ 0)]
      linarith [mul_le_mul_of_nonneg_right hr_lo hL_pos.le]
    have hc1 : 1 < c := by simp only [c, ρ]; linarith [inv_pos.mpr hL_pos]
    obtain ⟨hsum, htsum⟩ := lseriesSummable_and_tsum_norm_le hM_a ha hc1
    let H_I := selbergDelangeCesaroHolFactor G w
    have hH_eq : H_I = fun s ↦ G s * zetaOnePow w s / (s * (s + 1)) :=
      funext fun s ↦ selbergDelangeCesaroHolFactor_def G w s
    have hsub_reg : Icc (1 - r) c ×ℂ Icc (-T) T ⊆ selbergDelangeRegion c₀ := fun s hs ↦
      (rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le (min_le_left _ _) hs.1.1 (abs_le.mpr hs.2)).1
    have hsub_zf : Icc (1 - r) c ×ℂ Icc (-T) T ⊆ zetaZeroFreeDomain zetaZeroFreeConst := fun s hs ↦
      (rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le (min_le_left _ _) hs.1.1 (abs_le.mpr hs.2)).2.2
    have hH_rect : DifferentiableOn ℂ H_I (Icc (1 - r) c ×ℂ Icc (-T) T) := by
      rw [hH_eq]
      exact ((hP.hdiff.mono hsub_reg).mul
        ((analyticOnNhd_zetaOnePow w).differentiableOn.mono hsub_zf)).div
        (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1))) fun s hs ↦
          mul_ne_zero (fun h0 ↦ by have h1 := hs.1.1; rw [h0, zero_re] at h1; linarith)
            (fun h0 ↦ by have h1 := congrArg Complex.re h0; simp at h1; linarith [hs.1.1])
    have hline_eq : ∫ t in (-T)..T, LSeries a ((c : ℂ) + t * I) * cesaroPerronIntegrand x c t =
        ∫ t in (-T)..T, ((c : ℂ) + t * I - 1) ^ (-w) * H_I ((c : ℂ) + t * I) *
          (x : ℂ) ^ ((c : ℂ) + t * I + 1) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [hP.hmul ((c : ℂ) + t * I) (by simpa using hc1), zetaPow_def, cesaroPerronIntegrand_def,
          hH_eq]; ring
    have htail_bd : ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, LSeries a ((c : ℂ) + t * I) *
          cesaroPerronIntegrand x c t) - ((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries a ((c : ℂ) + t * I) * cesaroPerronIntegrand x c t)‖ ≤
        C_tail * M_a * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by
      have hxpow : x ^ (c + 1) = x ^ 2 * Real.exp 1 := by
        rw [show c + 1 = 2 + L⁻¹ by dsimp only [c, ρ]; ring, Real.rpow_add hx0, Real.rpow_two,
          Real.rpow_def_of_pos hx0, mul_inv_cancel₀ hL_pos.ne']
      have hLexp : L * Real.exp (-S) ≤ Ce_tail * L ^ (w.re - 1 - (J : ℝ)) := by
        simpa [Real.rpow_one, neg_one_mul] using hCe_tail_bd L hL1.le w hw
      calc _ ≤ (x ^ (c + 1) / (π * T)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ :=
            norm_cesaroPerron_tail_le (by linarith) hx0 hT_pos hsum
        _ ≤ (x ^ 2 * Real.exp 1 / (π * T)) * (M_a * (3 * L)) := by
            rw [hxpow]; gcongr
            exact htsum.trans (mul_le_mul_of_nonneg_left (by
              rw [show c - 1 = L⁻¹ by dsimp only [c, ρ]; ring, one_div, inv_inv]; linarith) hM_a)
        _ = (3 * Real.exp 1 / π) * M_a * x ^ 2 * (L * Real.exp (-S)) := by
            rw [Real.exp_neg]; field_simp [Real.pi_ne_zero, hT_pos.ne']; dsimp only [T]; ring
        _ ≤ (3 * Real.exp 1 / π) * M_a * x ^ 2 * (Ce_tail * L ^ (w.re - 1 - (J : ℝ))) := by gcongr
        _ = C_tail * M_a * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by dsimp only [C_tail]; ring
    obtain ⟨_, hH_ball, _, hH_bd⟩ := hhol a G w M hw hP
    have hkey := hkey_bd a G w M r x hw hP hH_ball hH_bd hx hr_pos.le (min_le_right _ _) hρ_r₁ hrL
    have hhor := hhor_bd a G w M r x hw hP hx hr_pos hr_le_quarter (min_le_left _ _)
      (by linarith) (by linarith)
    have hlft := hlft_bd a G w M r x hw hP hx hr_pos hr_le_quarter (min_le_left _ _)
      (by linarith) (by linarith) hrL hH_rect
    let f := fun s : ℂ ↦ (s - 1) ^ (-w) * H_I s * (x : ℂ) ^ (s + 1)
    have hsplit : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) -
        (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
          selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ))) =
        (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, LSeries a ((c : ℂ) + t * I) *
            cesaroPerronIntegrand x c t) - ((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ t in (-T)..T, LSeries a ((c : ℂ) + t * I) * cesaroPerronIntegrand x c t)) +
        ((slitKeyholeIntegral r ρ w x H_I - (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
            selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ)))) +
        ((2 * π * I)⁻¹ * ((∫ σ in (1 - r)..c, f ((σ : ℂ) + T * I)) -
            (∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I))) +
          ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)) +
            (∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I))))) := by
      rw [cesaroPerron_LSeries (by linarith) hx0 hsum, hline_eq,
        slitKeyhole_vertical_integral_eq hr_pos (inv_pos.mpr hL_pos) le_rfl (by linarith) hx0
          hH_rect]; ring
    rw [hsplit]
    have hC_tail : 0 ≤ C_tail := by positivity
    have h1 := mul_le_mul_of_nonneg_right (show C_tail * M_a + (C_key * M + (C_hor * M +
      C_lft * M)) ≤ C_large * (M + M_a) by dsimp only [C_large]; nlinarith)
      (by positivity : 0 ≤ x ^ 2 * L ^ (w.re - 1 - (J : ℝ)))
    refine ((norm_add_le _ _).trans <| add_le_add htail_bd <| (norm_add_le _ _).trans <|
      add_le_add hkey <| (norm_add_le _ _).trans <| add_le_add hhor hlft).trans ?_
    exact (by linarith : _ ≤ C_large * (M + M_a) * x ^ 2 * L ^ (w.re - 1 - (J : ℝ))).trans
      (by gcongr; exact le_max_left _ _)
  · exact (hsmall_bd a G w M M_a x hw hP hM_a ha hx (lt_of_not_ge hL_ge)).trans
      (by gcongr; exact le_max_right _ _)

end AnalyticNumberTheory

end
