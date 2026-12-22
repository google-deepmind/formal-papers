module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.EulerMaclaurinZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.WeylExpSums
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log

/-!
# Weyl Subconvexity Bound for the Riemann Zeta Function

This module establishes the classical Weyl--Hardy--Littlewood subconvexity bound on the critical
line,
$$\bigl|\zeta\bigl(\tfrac{1}{2} + it\bigr)\bigr| \ll (|t| + 2)^{1/6} \log(|t| + 2)$$
for all $t \in \mathbb{R}$ (Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*,
3rd ed., Corollary II.3.7; Titchmarsh, *The Theory of the Riemann Zeta-Function*, Section 5.5).

The proof combines Weyl--van der Corput differencing (Process A) with van der Corput's
$(1/2, 1/2)$ second-derivative bound and Kusmin--Landau estimates across four dyadic ranges of
the partial sum $\sum_{n \le N} n^{-1/2 - it}$ with $N = \lfloor t^{6/5} \rfloor$, then passes to
$\zeta(1/2 + it)$ via the order-$3$ Euler--Maclaurin representation, Schwarz reflection symmetry,
and compactness on $[0, 1]$.

## Main declarations

- `RiemannZeta.exists_norm_sum_cpow_neg_I_le_half_half`: dyadic exponential-sum bound
  $\bigl|\sum_{M < n \le K} n^{-it}\bigr| \le C M^{1/2} t^{1/6}$ in the range
  $t^{2/3} \le M \le t$, $K \le 2M$.
- `RiemannZeta.exists_norm_sum_cpow_neg_I_le_third_two_thirds`: dyadic exponential-sum bound
  $\bigl|\sum_{M < n \le K} n^{-it}\bigr| \le C M^{1/2} t^{1/6}$ in the range
  $t^{1/3} \le M \le t^{2/3}$, $K \le 2M$, via Weyl--van der Corput differencing and the
  $(1/2, 1/2)$ bound.
- `RiemannZeta.exists_norm_sum_cpow_neg_half_sub_I_le`: weighted Dirichlet partial-sum bound
  $\bigl|\sum_{1 \le n \le N} n^{-1/2 - it}\bigr| \le C t^{1/6} \log(t + 2)$ for $t \ge 1$ and
  $N \le 2 t^{6/5}$.
- `RiemannZeta.exists_norm_riemannZeta_half_le`: global Weyl subconvexity bound
  $\bigl|\zeta(1/2 + it)\bigr| \le C (|t| + 2)^{1/6} \log(|t| + 2)$ for all $t \in \mathbb{R}$.

## References

* Alexander P. Mangerel, *On a Goldbach-type problem for the Liouville function*,
  arXiv:2404.12117 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace RiemannZeta

/-! ### Phase identities and smooth derivative scales -/

private lemma cpow_neg_I_eq_stdExp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      CircleMethod.stdExp (-(t / (2 * Real.pi)) * Real.log n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n), CircleMethod.stdExp_def]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma cpow_neg_half_sub_I_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      (-(1 / 2 : ℂ)) + (-(Complex.I * (t : ℂ))) := by ring
  rw [hexp, Complex.cpow_add _ _ hn0, Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_natCast]
  congr 2
  push_cast
  ring

private lemma iteratedDeriv_const_mul_log (c : ℝ) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv (k + 1) (fun u : ℝ ↦ c * Real.log u) x =
        c * (-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-((k + 1 : ℕ) : ℤ))
  | 0, x, hx => by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (fun u : ℝ ↦ c * Real.log u) (c * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').const_mul c
    rw [hd.deriv]
    simp
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (k + 1) (fun u : ℝ ↦ c * Real.log u) =ᶠ[nhds x]
        fun u : ℝ ↦ c * (-1 : ℝ) ^ k * (k.factorial : ℝ) * u ^ (-((k + 1 : ℕ) : ℤ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
      exact iteratedDeriv_const_mul_log c k hu
    rw [hev.deriv_eq,
      ((hasDerivAt_zpow (-((k + 1 : ℕ) : ℤ)) x (Or.inl hx.ne')).const_mul _).deriv,
      Nat.factorial_succ,
      show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 1 + 1 : ℕ) : ℤ) by omega]
    push_cast
    ring

private lemma iteratedDeriv_const_mul_log_diff (c h : ℝ) (hh : 0 ≤ h) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv (k + 1) (fun u : ℝ ↦ c * (Real.log (u + h) - Real.log u)) x =
        c * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          ((x + h) ^ (-((k + 1 : ℕ) : ℤ)) - x ^ (-((k + 1 : ℕ) : ℤ)))
  | 0, x, hx => by
    rw [iteratedDeriv_one]
    have hxh : 0 < x + h := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (u + h)) (x + h)⁻¹ x := by
      simpa [Function.comp_def] using
        HasDerivAt.scomp (𝕜 := ℝ) x (Real.hasDerivAt_log hxh.ne') ((hasDerivAt_id x).add_const h)
    have hd : HasDerivAt (fun u : ℝ ↦ c * (Real.log (u + h) - Real.log u))
        (c * ((x + h)⁻¹ - x⁻¹)) x := (hd1.sub (Real.hasDerivAt_log hx.ne')).const_mul c
    rw [hd.deriv]
    simp
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hxh : 0 < x + h := by linarith
    have hev : iteratedDeriv (k + 1) (fun u : ℝ ↦ c * (Real.log (u + h) - Real.log u)) =ᶠ[nhds x]
        fun u : ℝ ↦ c * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          ((u + h) ^ (-((k + 1 : ℕ) : ℤ)) - u ^ (-((k + 1 : ℕ) : ℤ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
      exact iteratedDeriv_const_mul_log_diff c h hh k hu
    let m : ℤ := -((k + 1 : ℕ) : ℤ)
    have hd1 : HasDerivAt (fun u : ℝ ↦ (u + h) ^ m) ((m : ℝ) * (x + h) ^ (m - 1)) x := by
      simpa [Function.comp_def] using
        HasDerivAt.scomp (𝕜 := ℝ) x (hasDerivAt_zpow m (x + h) (Or.inl hxh.ne'))
          ((hasDerivAt_id x).add_const h)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ m) ((m : ℝ) * x ^ (m - 1)) x :=
      hasDerivAt_zpow m x (Or.inl hx.ne')
    have hd : HasDerivAt
        (fun u : ℝ ↦ c * (-1 : ℝ) ^ k * (k.factorial : ℝ) * ((u + h) ^ m - u ^ m))
        (c * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          ((m : ℝ) * (x + h) ^ (m - 1) - (m : ℝ) * x ^ (m - 1))) x :=
      (hd1.sub hd2).const_mul _
    rw [hev.deriv_eq, hd.deriv, Nat.factorial_succ]
    have hm1 : m - 1 = -((k + 1 + 1 : ℕ) : ℤ) := by dsimp [m]; omega
    rw [hm1]
    dsimp [m]
    push_cast
    ring

private lemma hasSmoothDerivScale_neg_log {t B Δ : ℝ} (ht : 0 < t) (hB : 1 ≤ B)
    (hΔB : Δ ≤ B) :
    CircleMethod.HasSmoothDerivScale (fun u : ℝ ↦ -(t / (2 * Real.pi)) * Real.log u)
      B Δ (t / (2 * Real.pi * B))
      (fun j ↦ ((j - 1).factorial : ℝ) / (2 : ℝ) ^ j)
      (fun j ↦ ((j - 1).factorial : ℝ)) := by
  have hBpos : 0 < B := by linarith
  rw [CircleMethod.hasSmoothDerivScale_iff]
  refine ⟨fun x hx ↦ ?_, fun j hj ↦ ?_⟩
  · have hxpos : 0 < x := lt_of_lt_of_le hBpos hx.1
    exact (contDiffAt_const.mul (Real.contDiffAt_log.mpr hxpos.ne')).contDiffWithinAt
  · have hfac_pos : (0 : ℝ) < ((j - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))
    refine ⟨div_pos hfac_pos (by positivity),
      div_le_self hfac_pos.le (one_le_pow₀ (by norm_num)), fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le hBpos hx.1
    have hx2B : x ≤ 2 * B := by linarith [hx.2]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [iteratedDeriv_const_mul_log (-(t / (2 * Real.pi))) k hxpos, Nat.add_sub_cancel]
    have habs : |-(t / (2 * Real.pi)) * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        x ^ (-((k + 1 : ℕ) : ℤ))| =
        (t / (2 * Real.pi)) * (k.factorial : ℝ) / x ^ (k + 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < t / (2 * Real.pi)),
        abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), zpow_neg, zpow_natCast, abs_inv,
        abs_of_pos (pow_pos hxpos _)]
      ring
    have hscale_eq : t / (2 * Real.pi * B) * B ^ (1 - ((k + 1 : ℕ) : ℤ)) =
        (t / (2 * Real.pi)) / B ^ (k + 1) := by
      rw [show (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = 1 + (-((k + 1 : ℕ) : ℤ)) by omega,
        zpow_add₀ hBpos.ne', zpow_one, zpow_neg, zpow_natCast]
      field_simp [Real.pi_ne_zero, hBpos.ne']
    rw [habs, hscale_eq]
    constructor
    · calc ((k.factorial : ℝ) / (2 : ℝ) ^ (k + 1)) * (t / (2 * Real.pi) / B ^ (k + 1))
          = (t / (2 * Real.pi)) * (k.factorial : ℝ) / (2 * B) ^ (k + 1) := by
            rw [mul_pow]; ring
        _ ≤ (t / (2 * Real.pi)) * (k.factorial : ℝ) / x ^ (k + 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hxpos _)
              (pow_le_pow_left₀ hxpos.le hx2B (k + 1))
    · calc (t / (2 * Real.pi)) * (k.factorial : ℝ) / x ^ (k + 1)
          ≤ (t / (2 * Real.pi)) * (k.factorial : ℝ) / B ^ (k + 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hBpos _)
              (pow_le_pow_left₀ hBpos.le hx.1 (k + 1))
        _ = (k.factorial : ℝ) * (t / (2 * Real.pi) / B ^ (k + 1)) := by ring

private lemma zpow_neg_sub_mvt {j : ℕ} {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ∃ ξ ∈ Set.Ioo x (x + h),
      x ^ (-(j : ℤ)) - (x + h) ^ (-(j : ℤ)) =
        (j : ℝ) * h * ξ ^ (-((j + 1 : ℕ) : ℤ)) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-(j : ℤ))) (Set.Icc x (x + h)) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
    exact (hasDerivAt_zpow (-(j : ℤ)) u (Or.inl hu0.ne')).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo x (x + h),
      HasDerivAt (fun v : ℝ ↦ v ^ (-(j : ℤ)))
        ((-(j : ℝ)) * u ^ (-((j + 1 : ℕ) : ℤ))) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hx hu.1
    have hd := hasDerivAt_zpow (-(j : ℤ)) u (Or.inl hu0.ne')
    refine hd.congr_deriv ?_
    rw [show (-(j : ℤ) : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by omega]
    push_cast
    ring
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun v : ℝ ↦ v ^ (-(j : ℤ)))
      (fun u : ℝ ↦ (-(j : ℝ)) * u ^ (-((j + 1 : ℕ) : ℤ))) (by linarith) hcont hderiv
  refine ⟨ξ, hξ, ?_⟩
  rw [add_sub_cancel_left] at hslope
  have hmul : (-(j : ℝ)) * ξ ^ (-((j + 1 : ℕ) : ℤ)) * h =
      (x + h) ^ (-(j : ℤ)) - x ^ (-(j : ℤ)) := (eq_div_iff hh.ne').mp hslope
  linarith

private lemma hasSmoothDerivScale_neg_log_diff {t B Δ h : ℝ} (ht : 0 < t) (hB : 1 ≤ B)
    (hΔB : Δ ≤ B) (hh0 : 0 < h) (hhB : h ≤ B) :
    CircleMethod.HasSmoothDerivScale
      (fun u : ℝ ↦ -(t / (2 * Real.pi)) * (Real.log (u + h) - Real.log u))
      B Δ (t * h / (2 * Real.pi * B ^ 2))
      (fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1))
      (fun j ↦ (j.factorial : ℝ)) := by
  have hBpos : 0 < B := by linarith
  rw [CircleMethod.hasSmoothDerivScale_iff]
  refine ⟨fun x hx ↦ ?_, fun j hj ↦ ?_⟩
  · have hxpos : 0 < x := lt_of_lt_of_le hBpos hx.1
    have hxh : 0 < x + h := by linarith
    have h1 : ContDiffAt ℝ ⊤ (fun u : ℝ ↦ Real.log (u + h)) x :=
      (Real.contDiffAt_log.mpr hxh.ne').comp x (contDiffAt_id.add contDiffAt_const)
    exact (contDiffAt_const.mul (h1.sub (Real.contDiffAt_log.mpr hxpos.ne'))).contDiffWithinAt
  · have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    refine ⟨div_pos hfac_pos (by positivity),
      div_le_self hfac_pos.le (one_le_pow₀ (by norm_num)), fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le hBpos hx.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [iteratedDeriv_const_mul_log_diff (-(t / (2 * Real.pi))) h hh0.le k hxpos]
    obtain ⟨ξ, hξ, hmvt⟩ := zpow_neg_sub_mvt (j := k + 1) hxpos hh0
    have hξ_lo : B ≤ ξ := le_trans hx.1 hξ.1.le
    have hξ_hi : ξ ≤ 3 * B := by linarith [hξ.2, hx.2]
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hBpos hξ_lo
    have hdiff_eq : (x + h) ^ (-((k + 1 : ℕ) : ℤ)) - x ^ (-((k + 1 : ℕ) : ℤ)) =
        -(((k + 1 : ℕ) : ℝ) * h * ξ ^ (-((k + 2 : ℕ) : ℤ))) := by linarith
    have habs : |-(t / (2 * Real.pi)) * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ((x + h) ^ (-((k + 1 : ℕ) : ℤ)) - x ^ (-((k + 1 : ℕ) : ℤ)))| =
        ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / ξ ^ (k + 2) := by
      rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < t / (2 * Real.pi)),
        abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), abs_neg,
        abs_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ) * h * ξ ^ (-((k + 2 : ℕ) : ℤ))),
        zpow_neg, zpow_natCast, Nat.factorial_succ]
      push_cast
      ring
    have hscale_eq : t * h / (2 * Real.pi * B ^ 2) * B ^ (1 - ((k + 1 : ℕ) : ℤ)) =
        (t * h / (2 * Real.pi)) / B ^ (k + 2) := by
      rw [show (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = 2 + (-((k + 2 : ℕ) : ℤ)) by omega,
        zpow_add₀ hBpos.ne', zpow_two, zpow_neg, zpow_natCast]
      field_simp [Real.pi_ne_zero, hBpos.ne']
    rw [habs, hscale_eq]
    constructor
    · calc (((k + 1).factorial : ℝ) / (3 : ℝ) ^ (k + 1 + 1)) *
            (t * h / (2 * Real.pi) / B ^ (k + 2))
          = ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / (3 * B) ^ (k + 2) := by
            rw [mul_pow]; ring
        _ ≤ ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / ξ ^ (k + 2) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos _)
              (pow_le_pow_left₀ hξ_pos.le hξ_hi (k + 2))
    · calc ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / ξ ^ (k + 2)
          ≤ ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / B ^ (k + 2) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hBpos _)
              (pow_le_pow_left₀ hBpos.le hξ_lo (k + 2))
        _ = ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi) / B ^ (k + 2)) := by ring

/-! ### Harmonic, logarithmic, Abel summation, and dyadic helpers -/

private lemma sum_inv_Icc_le_one_add_log (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (1 / (d : ℝ)) ≤ 1 + Real.log (max (m : ℝ) 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hmax1 : max (k : ℝ) 1 = k := max_eq_left (by exact_mod_cast hk1)
      have hmax2 : max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
        exact max_eq_left (by linarith)
      rw [hmax1] at ih
      rw [hmax2]
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
        rw [← Real.log_div (by positivity) hkpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos
          (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / (k : ℝ))
        refine (le_of_eq ?_).trans h1
        field_simp
        ring
      push_cast
      linarith

private lemma one_add_log_le_three_mul_rpow_third {t : ℝ} (ht : 1 ≤ t) :
    1 + Real.log t ≤ 3 * t ^ (1 / 3 : ℝ) := by
  have htpos : 0 < t := by linarith
  set u : ℝ := t ^ (1 / 3 : ℝ)
  have hupos : 0 < u := Real.rpow_pos_of_pos htpos _
  have hu3 : u ^ (3 : ℕ) = t := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
    norm_num
  have hlog : Real.log t = 3 * Real.log u := by
    rw [← hu3, Real.log_pow]
    norm_num
  have hle : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
  linarith

private lemma norm_sum_Ioc_abel_antitone {M K : ℕ} {a : ℕ → ℝ} {b : ℕ → ℂ} {B : ℝ}
    (ha_nn : ∀ n ∈ Finset.Ioc M K, 0 ≤ a n)
    (ha_anti : ∀ n ∈ Finset.Ico (M + 1) K, a (n + 1) ≤ a n)
    (hS : ∀ j ∈ Finset.Ioc M K, ‖∑ n ∈ Finset.Ioc M j, b n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M K, (a n : ℂ) * b n‖ ≤
      if M < K then a (M + 1) * B else 0 := by
  split_ifs with hMK
  · let S : ℕ → ℂ := fun j ↦ ∑ n ∈ Finset.Ioc M j, b n
    have hid : ∀ J : ℕ, M < J →
        ∑ n ∈ Finset.Ioc M J, (a n : ℂ) * b n =
          (a J : ℂ) * S J +
            ∑ n ∈ Finset.Ico (M + 1) J, ((a n - a (n + 1) : ℝ) : ℂ) * S n := by
      intro J hMJ
      induction J with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMJ) with rfl | hMr
        · simp [S]
        · have hIoc : Finset.Ioc M (r + 1) = insert (r + 1) (Finset.Ioc M r) := by
            ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hIco : Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hSsucc : S (r + 1) = S r + b (r + 1) := by
            dsimp [S]
            rw [hIoc, Finset.sum_insert (by simp)]
            ring
          rw [hIoc, Finset.sum_insert (by simp), ih hMr, hIco, Finset.sum_insert (by simp),
            hSsucc]
          push_cast
          ring
    have htele : ∀ J : ℕ, M < J →
        a J + ∑ n ∈ Finset.Ico (M + 1) J, (a n - a (n + 1)) = a (M + 1) := by
      intro J hMJ
      induction J with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMJ) with rfl | hMr
        · simp
        · have hIco : Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          linarith [ih hMr]
    rw [hid K hMK]
    have h1 := norm_add_le ((a K : ℂ) * S K)
      (∑ n ∈ Finset.Ico (M + 1) K, ((a n - a (n + 1) : ℝ) : ℂ) * S n)
    have h2 : ‖(a K : ℂ) * S K‖ ≤ a K * B := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (ha_nn K (Finset.mem_Ioc.mpr ⟨hMK, le_rfl⟩))]
      exact mul_le_mul_of_nonneg_left (hS K (Finset.mem_Ioc.mpr ⟨hMK, le_rfl⟩))
        (ha_nn K (Finset.mem_Ioc.mpr ⟨hMK, le_rfl⟩))
    have h3 : ‖∑ n ∈ Finset.Ico (M + 1) K, ((a n - a (n + 1) : ℝ) : ℂ) * S n‖ ≤
        (∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1))) * B := by
      calc _ ≤ ∑ n ∈ Finset.Ico (M + 1) K, ‖((a n - a (n + 1) : ℝ) : ℂ) * S n‖ :=
              norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1)) * B := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hdiff_nn : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (ha_anti n hn)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
              rw [Finset.mem_Ico] at hn
              exact mul_le_mul_of_nonneg_left
                (hS n (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)) hdiff_nn
        _ = (∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1))) * B := by rw [← Finset.sum_mul]
    calc _ ≤ a K * B + (∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1))) * B := by linarith
      _ = (a K + ∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1))) * B := by ring
      _ = a (M + 1) * B := by rw [htele K hMK]
  · rw [Finset.Ioc_eq_empty hMK, Finset.sum_empty, norm_zero]

private lemma sum_Ioc_dyadic_partition (N : ℕ) (f : ℕ → ℂ) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m,
      ∑ n ∈ Finset.Ioc (min (2 ^ k) N) (min (2 ^ (k + 1)) N), f n =
      ∑ n ∈ Finset.Ioc (min 1 N) (min (2 ^ m) N), f n
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_Ioc_dyadic_partition N f m]
    have hle1 : min 1 N ≤ min (2 ^ m) N := min_le_min_right N Nat.one_le_two_pow
    have hle2 : min (2 ^ m) N ≤ min (2 ^ (m + 1)) N :=
      min_le_min_right N (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
    have hdisj : Disjoint (Finset.Ioc (min 1 N) (min (2 ^ m) N))
        (Finset.Ioc (min (2 ^ m) N) (min (2 ^ (m + 1)) N)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_Ioc] at h1 h2
      omega
    have hunion : Finset.Ioc (min 1 N) (min (2 ^ m) N) ∪
        Finset.Ioc (min (2 ^ m) N) (min (2 ^ (m + 1)) N) =
        Finset.Ioc (min 1 N) (min (2 ^ (m + 1)) N) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_union hdisj, hunion]

/-! ### Dyadic exponential-sum bounds -/

/-- Dyadic exponential-sum bound in the van der Corput $(1/2, 1/2)$ range
$t^{2/3} \le M \le t$, $K \le 2M$: there exists a constant $C > 0$ such that
$$\Bigl|\sum_{M < n \le K} n^{-it}\Bigr| \le C\,M^{1/2} t^{1/6}.$$ -/
theorem exists_norm_sum_cpow_neg_I_le_half_half :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (M K : ℕ),
      1 ≤ t → t ^ (2 / 3 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ t → K ≤ 2 * M →
        ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  let c₁ : ℕ → ℝ := fun j ↦ ((j - 1).factorial : ℝ) / (2 : ℝ) ^ j
  let c₂ : ℕ → ℝ := fun j ↦ ((j - 1).factorial : ℝ)
  set C₀ : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3
  have hc1_1 : 0 < c₁ 1 := by dsimp [c₁]; norm_num
  have hc1_2 : 0 < c₁ 2 := by dsimp [c₁]; norm_num
  have hc2_1 : 0 < c₂ 1 := by dsimp [c₂]; norm_num
  have hc2_2 : 0 < c₂ 2 := by dsimp [c₂]; norm_num
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ * (1 + 2 * Real.pi), by positivity, fun t M K ht hMlo hMhi hK2M ↦ ?_⟩
  have htpos : 0 < t := by linarith
  have hM1 : (1 : ℝ) ≤ M := (Real.one_le_rpow ht (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans hMlo
  have hMpos : (0 : ℝ) < M := by linarith
  by_cases hMK : M < K
  · set Δ : ℝ := ((K - M : ℕ) : ℝ)
    have hΔ1 : 1 ≤ Δ := by dsimp [Δ]; exact_mod_cast (show 1 ≤ K - M by omega)
    have hΔM : Δ ≤ (M : ℝ) := by dsimp [Δ]; exact_mod_cast (show K - M ≤ M by omega)
    set A : ℝ := t / (2 * Real.pi * (M : ℝ))
    have hApos : 0 < A := by dsimp [A]; positivity
    have hscale := hasSmoothDerivScale_neg_log htpos hM1 hΔM
    have hvdc := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale
      hM1 hΔ1 hΔM hApos hscale
    have hfloorB : ⌊(M : ℝ)⌋₊ = M := Nat.floor_natCast M
    have hfloorBΔ : ⌊(M : ℝ) + Δ⌋₊ = K := by
      dsimp [Δ]
      rw [← Nat.cast_add, Nat.floor_natCast]
      omega
    rw [hfloorB, hfloorBΔ] at hvdc
    have hsum_eq : ∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        ∑ n ∈ Finset.Ioc M K, CircleMethod.stdExp (-(t / (2 * Real.pi)) * Real.log n) :=
      Finset.sum_congr rfl fun n hn ↦ cpow_neg_I_eq_stdExp (by rw [Finset.mem_Ioc] at hn; omega) t
    have hAM : A ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ≤
        (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
      have h1 : A ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow hApos.le hMpos.le]
        congr 1
        dsimp [A]
        field_simp [hMpos.ne']
      have h2 : (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        exact div_le_self htpos.le (by linarith [Real.pi_gt_three])
      have h3 : t ^ (1 / 3 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
        calc t ^ (1 / 3 : ℝ) = (t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul htpos.le]; norm_num
          _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hMlo (by norm_num)
      have h4 : t ^ (1 / 2 : ℝ) = t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add htpos]; norm_num
      rw [h1]
      exact h2.trans (h4 ▸ mul_le_mul_of_nonneg_right h3 (by positivity))
    have hAinv : A⁻¹ ≤ 2 * Real.pi * ((M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) := by
      have hinv : A⁻¹ = 2 * Real.pi * ((M : ℝ) / t) := by
        dsimp [A]
        field_simp [Real.pi_ne_zero, htpos.ne', hMpos.ne']
      have hMt : (M : ℝ) / t ≤ 1 := (div_le_one htpos).mpr hMhi
      have hge1 : 1 ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 (by norm_num))
          (Real.one_le_rpow ht (by norm_num))
      rw [hinv]
      exact mul_le_mul_of_nonneg_left (hMt.trans hge1) (by positivity)
    rw [hsum_eq]
    calc _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) + A⁻¹) := hvdc
      _ ≤ C₀ * ((M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) +
            2 * Real.pi * ((M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hAM hAinv) hC₀_pos.le
      _ = C₀ * (1 + 2 * Real.pi) * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
  · rw [Finset.Ioc_eq_empty hMK, Finset.sum_empty, norm_zero]
    positivity

private lemma weyl_third_two_thirds_large {t : ℝ} {M K : ℕ} (ht : 1000 ≤ t)
    (hMlo : t ^ (1 / 3 : ℝ) ≤ (M : ℝ)) (hMhi : (M : ℝ) ≤ t ^ (2 / 3 : ℝ)) (hK2M : K ≤ 2 * M) :
    let d₁ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1)
    let d₂ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)
    let C₀ : ℝ := (18 * d₂ 2 + 112 * d₂ 1) / Real.sqrt (d₁ 2) + 1 / d₁ 1 + 3
    ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
      (2 + 8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
  intro d₁ d₂ C₀
  have htpos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have h10_le_t3 : (10 : ℝ) ≤ t ^ (1 / 3 : ℝ) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = (1000 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      _ ≤ t ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) ht (by norm_num)
  have hM10 : (10 : ℝ) ≤ M := h10_le_t3.trans hMlo
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hC₀_pos : 0 < C₀ := by
    have : 0 < d₁ 1 := by dsimp [d₁]; norm_num
    have : 0 < d₁ 2 := by dsimp [d₁]; norm_num
    have : 0 < d₂ 1 := by dsimp [d₂]; norm_num
    have : 0 < d₂ 2 := by dsimp [d₂]; norm_num
    dsimp [C₀]; positivity
  set H : ℕ := ⌊(M : ℝ) * t ^ (-(1 / 3 : ℝ))⌋₊ + 1
  have hMt3_ge1 : 1 ≤ (M : ℝ) * t ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg htpos.le, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr hMlo
  have hH_gt : (M : ℝ) * t ^ (-(1 / 3 : ℝ)) < (H : ℝ) := by
    dsimp [H]; push_cast; exact Nat.lt_floor_add_one _
  have hH_le : (H : ℝ) ≤ 2 * (M : ℝ) * t ^ (-(1 / 3 : ℝ)) := by
    have hfl : (⌊(M : ℝ) * t ^ (-(1 / 3 : ℝ))⌋₊ : ℝ) ≤ (M : ℝ) * t ^ (-(1 / 3 : ℝ)) :=
      Nat.floor_le (by positivity)
    dsimp [H]; push_cast; linarith
  have hH_le_M : (H : ℝ) ≤ (M : ℝ) := by
    have htinv : t ^ (-(1 / 3 : ℝ)) ≤ 1 / 10 := by
      rw [Real.rpow_neg htpos.le, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h10_le_t3
    have h1 : 2 * (M : ℝ) * t ^ (-(1 / 3 : ℝ)) ≤ 2 * (M : ℝ) * (1 / 10) :=
      mul_le_mul_of_nonneg_left htinv (by positivity)
    linarith
  have hH1 : 1 ≤ H := Nat.succ_le_succ (Nat.zero_le _)
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  have hM_div_H : (M : ℝ) / H ≤ t ^ (1 / 3 : ℝ) := by
    rw [div_le_iff₀ hHpos]
    have h1 : (M : ℝ) = ((M : ℝ) * t ^ (-(1 / 3 : ℝ))) * t ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add htpos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [h1, mul_comm (t ^ (1 / 3 : ℝ)) (H : ℝ)]
    exact mul_le_mul_of_nonneg_right hH_gt.le (by positivity)
  let ξ : ℕ → ℂ := fun n ↦ (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hvdc := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput
    (M₁ := M) (M₂ := K) (H := H) (ξ := ξ) hH1
  have hKM_le_M : ((K - M : ℕ) : ℝ) ≤ M := by exact_mod_cast (show K - M ≤ M by omega)
  have hpref : (((K - M : ℕ) + H : ℝ) / H) ≤ 2 * (M : ℝ) / H :=
    div_le_div_of_nonneg_right (by linarith) hHpos.le
  have hdiag : ∑ m ∈ Finset.Ioc M K, ‖ξ m‖ ^ 2 ≤ M := by
    have hterm : ∀ m ∈ Finset.Ioc M K, ‖ξ m‖ ^ 2 = 1 := fun m hm ↦ by
      dsimp [ξ]
      rw [cpow_neg_I_eq_stdExp (by rw [Finset.mem_Ioc] at hm; omega), CircleMethod.norm_stdExp,
        one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    exact hKM_le_M
  have hinner : ∀ h ∈ Finset.Ico 1 H,
      (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re ≤
        C₀ * ((t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
          2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ))) := by
    intro h hh
    rw [Finset.mem_Ico] at hh
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
    have hh_le_H : (h : ℝ) ≤ H := by exact_mod_cast hh.2.le
    have hh_le_M : (h : ℝ) ≤ M := hh_le_H.trans hH_le_M
    have hwt_nn : 0 ≤ 1 - (h : ℝ) / H := sub_nonneg.mpr ((div_le_one hHpos).mpr hh_le_H)
    have hwt_le : 1 - (h : ℝ) / H ≤ 1 := by linarith [div_nonneg hh_pos.le hHpos.le]
    have hre_le : (1 - (h : ℝ) / H) *
        (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re ≤
        ‖∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)‖ :=
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hwt_nn).trans
        (mul_le_of_le_one_left (norm_nonneg _) hwt_le)
    refine hre_le.trans ?_
    by_cases hMKh : M < K - h
    · set Δ : ℝ := ((K - h - M : ℕ) : ℝ)
      have hΔ1 : 1 ≤ Δ := by dsimp [Δ]; exact_mod_cast (show 1 ≤ K - h - M by omega)
      have hΔM : Δ ≤ M := by dsimp [Δ]; exact_mod_cast (show K - h - M ≤ M by omega)
      set A : ℝ := t * (h : ℝ) / (2 * Real.pi * (M : ℝ) ^ 2)
      have hApos : 0 < A := by dsimp [A]; positivity
      have hscale := hasSmoothDerivScale_neg_log_diff htpos hM1 hΔM hh_pos hh_le_M
      have hhh := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale
        hM1 hΔ1 hΔM hApos hscale
      have hfl1 : ⌊(M : ℝ)⌋₊ = M := Nat.floor_natCast M
      have hfl2 : ⌊(M : ℝ) + Δ⌋₊ = K - h := by
        dsimp [Δ]; rw [← Nat.cast_add, Nat.floor_natCast]; omega
      rw [hfl1, hfl2] at hhh
      have hsum_eq : ∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m) =
          ∑ m ∈ Finset.Ioc M (K - h),
            CircleMethod.stdExp (-(t / (2 * Real.pi)) * (Real.log ((m : ℝ) + (h : ℝ)) -
              Real.log (m : ℝ))) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        dsimp [ξ]
        rw [cpow_neg_I_eq_stdExp (by omega), cpow_neg_I_eq_stdExp (by omega),
          ← Complex.star_def, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
        congr 1; push_cast; ring
      have hAM_le : A ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ≤
          (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow hApos.le hMpos.le]
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        have heq : A * (M : ℝ) = (t * (h : ℝ) / (M : ℝ)) / (2 * Real.pi) := by
          dsimp [A]; field_simp [Real.pi_ne_zero, hMpos.ne']
        rw [heq]
        calc (t * (h : ℝ) / (M : ℝ)) / (2 * Real.pi)
            ≤ t * (h : ℝ) / (M : ℝ) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
          _ ≤ t * (H : ℝ) / (M : ℝ) := by gcongr
      have hAinv_eq : A⁻¹ = 2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ)) := by
        dsimp [A]; field_simp [Real.pi_ne_zero, htpos.ne', hMpos.ne', hh_pos.ne']
      rw [hsum_eq]
      exact hhh.trans (mul_le_mul_of_nonneg_left (by rw [hAinv_eq]; linarith) hC₀_pos.le)
    · rw [Finset.Ioc_eq_empty hMKh, Finset.sum_empty, norm_zero]
      positivity
  have hsum_inner : ∑ h ∈ Finset.Ico 1 H,
      (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re ≤
      C₀ * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
        2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t)) := by
    have h1 : ∑ h ∈ Finset.Ico 1 H, (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) ≤
        (H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) (by positivity)
    have h2 : ∑ h ∈ Finset.Ico 1 H, (2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ))) ≤
        2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t) := by
      have hIco_eq : Finset.Ico 1 H = Finset.Icc 1 (H - 1) := by
        ext h; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco_eq, show ∑ h ∈ Finset.Icc 1 (H - 1), (2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ))) =
          2 * Real.pi * (M : ℝ) ^ 2 / t * ∑ h ∈ Finset.Icc 1 (H - 1), (1 / (h : ℝ)) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ by ring]
      refine mul_le_mul_of_nonneg_left
        ((sum_inv_Icc_le_one_add_log (H - 1)).trans ?_) (by positivity)
      have hHt : max ((H - 1 : ℕ) : ℝ) 1 ≤ t := by
        have hM_le_t : (M : ℝ) ≤ t := hMhi.trans
          ((Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one t))
        exact max_le (((by exact_mod_cast Nat.sub_le H 1 : ((H - 1 : ℕ) : ℝ) ≤ H).trans
          hH_le_M).trans hM_le_t) ht1
      linarith [Real.log_le_log (by positivity) hHt]
    calc _ ≤ ∑ h ∈ Finset.Ico 1 H,
            C₀ * ((t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
              2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ))) := Finset.sum_le_sum hinner
      _ = C₀ * ((∑ h ∈ Finset.Ico 1 H, (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) +
            ∑ h ∈ Finset.Ico 1 H, (2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀_pos.le
  have hterm_diag : (((K - M : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M K, ‖ξ m‖ ^ 2 ≤
      2 * (M : ℝ) * t ^ (1 / 3 : ℝ) :=
    calc _ ≤ (2 * (M : ℝ) / H) * (M : ℝ) :=
          mul_le_mul hpref hdiag (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = 2 * (M : ℝ) * ((M : ℝ) / H) := by ring
      _ ≤ 2 * (M : ℝ) * t ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hM_div_H (by positivity)
  have hterm_off1 : (4 * (M : ℝ) / H) * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) ≤
      8 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
    have hcancel : (4 * (M : ℝ) / H) * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) =
        4 * (M : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
      field_simp [hHpos.ne']
    have hrad : (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * t ^ (1 / 3 : ℝ) := by
      have h1 : t * (H : ℝ) / (M : ℝ) ≤ 2 * t ^ (2 / 3 : ℝ) := by
        rw [div_le_iff₀ hMpos]
        calc t * (H : ℝ) ≤ t * (2 * (M : ℝ) * t ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hH_le htpos.le
          _ = 2 * (t * t ^ (-(1 / 3 : ℝ))) * (M : ℝ) := by ring
          _ = 2 * t ^ (2 / 3 : ℝ) * (M : ℝ) := by
              conv_lhs => rw [show t * t ^ (-(1 / 3 : ℝ)) = t ^ (2 / 3 : ℝ) by
                conv_lhs => lhs; rw [← Real.rpow_one t]
                rw [← Real.rpow_add htpos]; norm_num]
      calc (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (2 * t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 3 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul htpos.le]; norm_num
        _ ≤ 2 * t ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right
            (by calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2) (by positivity)
    rw [hcancel]
    calc 4 * (M : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)
        ≤ 4 * (M : ℝ) * (2 * t ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = 8 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring
  have hterm_off2 : (4 * (M : ℝ) / H) * (2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t)) ≤
      24 * Real.pi * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
    have hMt : (M : ℝ) / t ≤ t ^ (-(1 / 3 : ℝ)) := by
      rw [div_le_iff₀ htpos, ← Real.rpow_add_one htpos.ne',
        show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
      exact hMhi
    have hprod : ((M : ℝ) / H) * ((M : ℝ) / t) ≤ 1 := by
      calc ((M : ℝ) / H) * ((M : ℝ) / t) ≤ t ^ (1 / 3 : ℝ) * t ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul hM_div_H hMt (by positivity) (by positivity)
        _ = 1 := by rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero]
    calc (4 * (M : ℝ) / H) * (2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t))
        = 8 * Real.pi * (M : ℝ) * (((M : ℝ) / H) * ((M : ℝ) / t)) * (1 + Real.log t) := by ring
      _ ≤ 8 * Real.pi * (M : ℝ) * 1 * (3 * t ^ (1 / 3 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity))
            (one_add_log_le_three_mul_rpow_third ht1)
            (by linarith [Real.log_nonneg ht1]) (by positivity)
      _ = 24 * Real.pi * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring
  have hpref2 : 2 * ((K - M : ℕ) + H : ℝ) / H ≤ 4 * (M : ℝ) / H :=
    div_le_div_of_nonneg_right (by linarith) hHpos.le
  have hsum_nn : 0 ≤ C₀ * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
      2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t)) := by
    have : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg ht1]
    positivity
  have hoff_comb : (2 * ((K - M : ℕ) + H : ℝ) / H) *
      ∑ h ∈ Finset.Ico 1 H,
        (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re ≤
      (8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
    calc _ ≤ (2 * ((K - M : ℕ) + H : ℝ) / H) *
            (C₀ * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
              2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t))) :=
          mul_le_mul_of_nonneg_left hsum_inner (by positivity)
      _ ≤ (4 * (M : ℝ) / H) *
            (C₀ * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
              2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t))) :=
          mul_le_mul_of_nonneg_right hpref2 hsum_nn
      _ = C₀ * ((4 * (M : ℝ) / H) * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) +
            (4 * (M : ℝ) / H) * (2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t))) := by ring
      _ ≤ C₀ * (8 * (M : ℝ) * t ^ (1 / 3 : ℝ) + 24 * Real.pi * (M : ℝ) * t ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm_off1 hterm_off2) hC₀_pos.le
      _ = (8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring
  calc ‖∑ n ∈ Finset.Ioc M K, ξ n‖ ^ 2
      ≤ (((K - M : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M K, ‖ξ m‖ ^ 2 +
          (2 * ((K - M : ℕ) + H : ℝ) / H) *
            ∑ h ∈ Finset.Ico 1 H,
              (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re := hvdc
    _ ≤ 2 * (M : ℝ) * t ^ (1 / 3 : ℝ) +
          (8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) :=
        add_le_add hterm_diag hoff_comb
    _ = (2 + 8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring

/-- Dyadic exponential-sum bound in the Weyl differencing range $t^{1/3} \le M \le t^{2/3}$,
$K \le 2M$: there exists a constant $C > 0$ such that
$$\Bigl|\sum_{M < n \le K} n^{-it}\Bigr| \le C\,M^{1/2} t^{1/6}.$$ -/
theorem exists_norm_sum_cpow_neg_I_le_third_two_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (M K : ℕ),
      1 ≤ t → t ^ (1 / 3 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ t ^ (2 / 3 : ℝ) → K ≤ 2 * M →
        ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  let d₁ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1)
  let d₂ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)
  set C₀ : ℝ := (18 * d₂ 2 + 112 * d₂ 1) / Real.sqrt (d₁ 2) + 1 / d₁ 1 + 3
  have hC₀_pos : 0 < C₀ := by
    have : 0 < d₁ 1 := by dsimp [d₁]; norm_num
    have : 0 < d₁ 2 := by dsimp [d₁]; norm_num
    have : 0 < d₂ 1 := by dsimp [d₂]; norm_num
    have : 0 < d₂ 2 := by dsimp [d₂]; norm_num
    dsimp [C₀]; positivity
  set C : ℝ := max 10 (Real.sqrt (2 + 8 * C₀ + 24 * Real.pi * C₀))
  refine ⟨C, by positivity, fun t M K ht hMlo hMhi hK2M ↦ ?_⟩
  have htpos : 0 < t := by linarith
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hMlo
  by_cases ht1000 : 1000 ≤ t
  · have hsq := weyl_third_two_thirds_large ht1000 hMlo hMhi hK2M
    refine le_of_sq_le_sq ?_ (by positivity)
    have hrhs_sq : (C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) ^ 2 =
        C ^ 2 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hMpos.le, ← Real.rpow_natCast (t ^ (1 / 6 : ℝ)),
        ← Real.rpow_mul htpos.le]
      norm_num
    have hCsq : 2 + 8 * C₀ + 24 * Real.pi * C₀ ≤ C ^ 2 := by
      have hle : Real.sqrt (2 + 8 * C₀ + 24 * Real.pi * C₀) ≤ C := le_max_right _ _
      calc 2 + 8 * C₀ + 24 * Real.pi * C₀
          = (Real.sqrt (2 + 8 * C₀ + 24 * Real.pi * C₀)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [hrhs_sq]
    exact hsq.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCsq hMpos.le) (by positivity))
  · push Not at ht1000
    have htriv : ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ (M : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc M K, ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := norm_sum_le _ _
        _ = ((K - M : ℕ) : ℝ) := by
            have h1 : ∀ n ∈ Finset.Ioc M K, ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 :=
              fun n hn ↦ by
                rw [cpow_neg_I_eq_stdExp (by rw [Finset.mem_Ioc] at hn; omega),
                  CircleMethod.norm_stdExp]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        _ ≤ (M : ℝ) := by exact_mod_cast (show K - M ≤ M by omega)
    have hMhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 3 : ℝ) := by
      calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ (t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hMpos.le hMhi (by norm_num)
        _ = t ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul htpos.le]; norm_num
    have ht6 : t ^ (1 / 6 : ℝ) ≤ 10 := by
      calc t ^ (1 / 6 : ℝ) ≤ ((10 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow htpos.le (by linarith) (by norm_num)
        _ = 10 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hM_split : (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hMpos]; norm_num
    have ht3_split : t ^ (1 / 3 : ℝ) = t ^ (1 / 6 : ℝ) * t ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add htpos]; norm_num
    calc ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖
        ≤ (M : ℝ) := htriv
      _ = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := hM_split
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (t ^ (1 / 6 : ℝ) * t ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hMhalf.trans_eq ht3_split) (by positivity)
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (10 * t ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht6 (by positivity)) (by positivity)
      _ = 10 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
      _ ≤ C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (by positivity)

/-! ### Critical-line partial-sum bound -/

private lemma exists_norm_sum_cpow_neg_I_le_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (M K : ℕ),
      1 ≤ t → 1 ≤ M → (M : ℝ) ≤ 2 * t ^ (6 / 5 : ℝ) → K ≤ 2 * M →
        ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  obtain ⟨C₁, hC₁, hthird⟩ := exists_norm_sum_cpow_neg_I_le_third_two_thirds
  obtain ⟨C₂, hC₂, hhalf⟩ := exists_norm_sum_cpow_neg_I_le_half_half
  set C : ℝ := max (max C₁ C₂) 48
  refine ⟨C, by positivity, fun t M K ht hM1 hMhi hK2M ↦ ?_⟩
  have htpos : 0 < t := by linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hC1 : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
  have hC48 : (48 : ℝ) ≤ C := le_max_right _ _
  by_cases h1 : (M : ℝ) ≤ t ^ (1 / 3 : ℝ)
  · have htriv : ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ (M : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc M K, ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := norm_sum_le _ _
        _ = ((K - M : ℕ) : ℝ) := by
            have hterm : ∀ n ∈ Finset.Ioc M K, ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 :=
              fun n hn ↦ by
                rw [cpow_neg_I_eq_stdExp (by rw [Finset.mem_Ioc] at hn; omega),
                  CircleMethod.norm_stdExp]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        _ ≤ (M : ℝ) := by exact_mod_cast (show K - M ≤ M by omega)
    have hMhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 6 : ℝ) := by
      calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ (t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hMpos.le h1 (by norm_num)
        _ = t ^ (1 / 6 : ℝ) := by rw [← Real.rpow_mul htpos.le]; norm_num
    calc _ ≤ (M : ℝ) := htriv
      _ = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hMpos]; norm_num
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left hMhalf (by positivity)
      _ = 1 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
      _ ≤ C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (by positivity)
  · push Not at h1
    by_cases h2 : (M : ℝ) ≤ t ^ (2 / 3 : ℝ)
    · exact (hthird t M K ht h1.le h2 hK2M).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity))
          (by positivity))
    · push Not at h2
      by_cases h3 : (M : ℝ) ≤ t
      · exact (hhalf t M K ht h2.le h3 hK2M).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity))
            (by positivity))
      · push Not at h3
        have hIoc_eq : Finset.Ioc M K = Finset.Icc (M + 1) K := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [hIoc_eq]
        have hkl := norm_sum_cpow_neg_I_le_large ht h3.le hK2M
        have hMhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * t ^ (3 / 5 : ℝ) := by
          calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * t ^ (6 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hMpos.le hMhi (by norm_num)
            _ = (2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (3 / 5 : ℝ) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul htpos.le]; norm_num
            _ ≤ 2 * t ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_right
                (by calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := Real.rpow_one 2) (by positivity)
        have hdiv : (M : ℝ) ^ (1 / 2 : ℝ) / t ≤ 2 * t ^ (1 / 6 : ℝ) := by
          rw [div_le_iff₀ htpos]
          calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * t ^ (3 / 5 : ℝ) := hMhalf
            _ ≤ 2 * t ^ (7 / 6 : ℝ) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) (by norm_num)
            _ = 2 * t ^ (1 / 6 : ℝ) * t := by
                rw [mul_assoc, ← Real.rpow_add_one htpos.ne']; norm_num
        calc _ ≤ 24 * (M : ℝ) / t := hkl
          _ = 24 * (M : ℝ) ^ (1 / 2 : ℝ) * ((M : ℝ) ^ (1 / 2 : ℝ) / t) := by
              have : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = M := by
                rw [← Real.rpow_add hMpos]; norm_num
              rw [mul_div_assoc', mul_assoc, this]
          _ ≤ 24 * (M : ℝ) ^ (1 / 2 : ℝ) * (2 * t ^ (1 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = 48 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
          _ ≤ C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC48 (by positivity))
                (by positivity)

/-- Weighted Dirichlet partial-sum bound on the critical line: there exists a constant $C > 0$
such that for all $t \ge 1$ and $N \in \mathbb{N}$ with $N \le 2 t^{6/5}$,
$$\Bigl|\sum_{1 \le n \le N} n^{-1/2 - it}\Bigr| \le C\,t^{1/6} \log(t + 2).$$ -/
theorem exists_norm_sum_cpow_neg_half_sub_I_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (N : ℕ),
      1 ≤ t → (N : ℝ) ≤ 2 * t ^ (6 / 5 : ℝ) →
        ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
  obtain ⟨Cd, hCd, hdyad⟩ := exists_norm_sum_cpow_neg_I_le_dyadic
  refine ⟨2 + 7 * Cd, by positivity, fun t N ht hN ↦ ?_⟩
  have htpos : 0 < t := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogt2 : (1 / 2 : ℝ) ≤ Real.log (t + 2) :=
    hlog2.le.trans (Real.log_le_log (by norm_num) (by linarith))
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Finset.Icc_eq_empty_of_lt (by norm_num), Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (by linarith)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one]
  have hterm1 : ‖(1 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ = 1 := by simp
  set L : ℕ := Nat.log 2 N + 1
  have hpart : ∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.range L,
        ∑ n ∈ Finset.Ioc (min (2 ^ k) N) (min (2 ^ (k + 1)) N),
          (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have h := (sum_Ioc_dyadic_partition N
      (fun n ↦ (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) L).symm
    rwa [min_eq_left hN1, min_eq_right (Nat.lt_pow_succ_log_self (by norm_num) N).le] at h
  have hblock : ∀ k ∈ Finset.range L,
      ‖∑ n ∈ Finset.Ioc (min (2 ^ k) N) (min (2 ^ (k + 1)) N),
          (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        Cd * t ^ (1 / 6 : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : 2 ^ k ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ hk)).trans
        (Nat.pow_log_le_self 2 hN0)
    rw [min_eq_left hk_le]
    set M : ℕ := 2 ^ k
    set K : ℕ := min (2 ^ (k + 1)) N
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hMhi : (M : ℝ) ≤ 2 * t ^ (6 / 5 : ℝ) :=
      (by exact_mod_cast hk_le : (M : ℝ) ≤ N).trans hN
    have hK2M : K ≤ 2 * M := (min_le_left _ _).trans_eq (by dsimp [M]; ring)
    have hrew : ∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Ioc M K,
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) :=
      Finset.sum_congr rfl fun n hn ↦
        cpow_neg_half_sub_I_eq (by rw [Finset.mem_Ioc] at hn; omega) t
    rw [hrew]
    have habel := norm_sum_Ioc_abel_antitone (M := M) (K := K)
      (a := fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
      (b := fun n ↦ (n : ℂ) ^ (-(Complex.I * (t : ℂ))))
      (B := Cd * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ))
      (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n hn ↦ Real.rpow_le_rpow_of_nonpos
        (Nat.cast_pos.mpr (by rw [Finset.mem_Ico] at hn; omega))
        (by exact_mod_cast Nat.le_succ n) (by norm_num))
      (fun j hj ↦ hdyad t M j ht hM1 hMhi ((Finset.mem_Ioc.mp hj).2.trans hK2M))
    refine habel.trans ?_
    split_ifs
    · have hle_M : ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hMpos (by exact_mod_cast Nat.le_succ M) (by norm_num)
      calc ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (Cd * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ))
          ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Cd * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right hle_M (by positivity)
        _ = Cd * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) * t ^ (1 / 6 : ℝ) := by ring
        _ = Cd * t ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_add hMpos, neg_add_cancel, Real.rpow_zero, mul_one]
    · positivity
  have hL_le : (L : ℝ) ≤ 7 * Real.log (t + 2) := by
    have hpow : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ 2 * t ^ (6 / 5 : ℝ) :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hN0 : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ N).trans hN
    have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log 2 + (6 / 5 : ℝ) * Real.log t := by
      have h := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_rpow htpos] at h
      exact h
    have hlog_nat : (Nat.log 2 N : ℝ) ≤ 1 + (6 / 5 : ℝ) * (Real.log t / Real.log 2) := by
      have h := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mpr hlog_pow
      have heq : (Real.log 2 + (6 / 5 : ℝ) * Real.log t) / Real.log 2 =
          1 + (6 / 5 : ℝ) * (Real.log t / Real.log 2) := by
        field_simp [show Real.log 2 ≠ 0 by linarith]
      linarith
    have hlogt_div : Real.log t / Real.log 2 ≤ 2 * Real.log (t + 2) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
      have h1 : Real.log t ≤ Real.log (t + 2) := Real.log_le_log htpos (by linarith)
      have h2 : 1 ≤ 2 * Real.log 2 := by linarith
      nlinarith [Real.log_nonneg ht]
    dsimp [L]; push_cast
    linarith
  have hsum_Ioc : ‖∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      7 * Cd * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
    rw [hpart]
    calc _ ≤ ∑ k ∈ Finset.range L,
            ‖∑ n ∈ Finset.Ioc (min (2 ^ k) N) (min (2 ^ (k + 1)) N),
              (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range L, Cd * t ^ (1 / 6 : ℝ) := Finset.sum_le_sum hblock
      _ = (L : ℝ) * (Cd * t ^ (1 / 6 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (7 * Real.log (t + 2)) * (Cd * t ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = 7 * Cd * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by ring
  have h1_le : 1 ≤ 2 * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
    have ht16 : 1 ≤ t ^ (1 / 6 : ℝ) := Real.one_le_rpow ht (by norm_num)
    nlinarith
  calc ‖(1 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) +
          ∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ 1 + 7 * Cd * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
        linarith [norm_add_le ((1 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))
          (∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))),
          hterm1, hsum_Ioc]
    _ ≤ (2 + 7 * Cd) * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by linarith

/-! ### Weyl subconvexity bound on the critical line -/

private lemma norm_riemannZeta_half_large {C₃ : ℝ} (hC₃ : 0 < C₃)
    (hpart : ∀ (t : ℝ) (N : ℕ), 1 ≤ t → (N : ℝ) ≤ 2 * t ^ (6 / 5 : ℝ) →
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C₃ * t ^ (1 / 6 : ℝ) * Real.log (t + 2))
    {t : ℝ} (ht : 1 ≤ t) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (C₃ + 12) * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
  have htpos : 0 < t := by linarith
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = 1 / 2 := by dsimp [s]; simp
  have hsim : s.im = t := by dsimp [s]; simp
  have hsre_pos : 0 < s.re := by linarith
  have hsne1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h
    simp [hsre] at this
  set N : ℕ := ⌊t ^ (6 / 5 : ℝ)⌋₊
  have hN1 : 1 ≤ N :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow ht (by norm_num))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_le : (N : ℝ) ≤ t ^ (6 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hN_ge : (1 / 2 : ℝ) * t ^ (6 / 5 : ℝ) ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (t ^ (6 / 5 : ℝ))
    dsimp [N] at hN1R ⊢
    linarith
  have ht_le_2N : t ≤ 2 * (N : ℝ) := by
    have h1 : t ≤ t ^ (6 / 5 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    linarith
  have hnorm_s_add : ∀ k : ℕ, ‖s + (k : ℂ)‖ ≤ ((k : ℝ) + 2) * t := fun k ↦ by
    have h1 : ‖s‖ ≤ 2 * t := by
      have := norm_add_le (1 / 2 : ℂ) ((t : ℂ) * Complex.I)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg htpos.le,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this
      linarith
    have h2 := norm_add_le s (k : ℂ)
    rw [Complex.norm_natCast] at h2
    nlinarith
  have hnorm_s0 : ‖s‖ ≤ 2 * t := by simpa using hnorm_s_add 0
  have hnorm_sub1 : t ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, hsim, abs_of_nonneg htpos.le] at this
    exact this
  have hcpow_norm : ∀ w : ℂ, ‖(N : ℂ) ^ w‖ = (N : ℝ) ^ w.re := fun w ↦ by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
  have hT1 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      C₃ * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
    have h1 := hpart t N ht (by linarith)
    have ht_mono : t ^ (1 / 6 : ℝ) ≤ (t + 2) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow htpos.le (by linarith) (by norm_num)
    have hlog_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht_mono hC₃.le) hlog_nn)
  have hT2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, hcpow_norm, show (1 - s).re = 1 / 2 by simp [hsre]; norm_num]
    refine (div_le_one (lt_of_lt_of_le htpos hnorm_sub1)).mpr ?_
    calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (t ^ (6 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hNpos.le hN_le (by norm_num)
      _ = t ^ (3 / 5 : ℝ) := by rw [← Real.rpow_mul htpos.le]; norm_num
      _ ≤ t := by
          conv_rhs => rw [← Real.rpow_one t]
          exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ ≤ ‖s - 1‖ := hnorm_sub1
  have hT3 : ‖(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [norm_mul, hcpow_norm, show (-s).re = -(1 / 2 : ℝ) by simp [hsre],
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hle : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hN1R (by norm_num)).trans_eq (Real.one_rpow _)
    linarith
  have hT4 : ‖(s / 12) * (N : ℂ) ^ (-s - 1)‖ ≤ 1 := by
    rw [norm_mul, norm_div, hcpow_norm, show (-s - 1).re = -(3 / 2 : ℝ) by simp [hsre]; norm_num,
      show ‖(12 : ℂ)‖ = 12 by norm_num]
    have hpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    calc ‖s‖ / 12 * (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 * t) / 12 * (N : ℝ)⁻¹ :=
          mul_le_mul (div_le_div_of_nonneg_right hnorm_s0 (by norm_num)) hpow (by positivity)
            (by positivity)
      _ = t / (6 * (N : ℝ)) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hT5 : ‖(s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)‖ ≤ 1 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, hcpow_norm,
      show (-s - 3).re = -(7 / 2 : ℝ) by simp [hsre]; norm_num,
      show ‖(720 : ℂ)‖ = 720 by norm_num]
    have hpow : (N : ℝ) ^ (-(7 / 2 : ℝ)) ≤ ((N : ℝ) ^ (3 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    have hnum : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 24 * t ^ (3 : ℕ) := by
      have h1 : ‖s + 1‖ ≤ 3 * t := by have := hnorm_s_add 1; norm_num at this; linarith
      have h2 : ‖s + 2‖ ≤ 4 * t := by have := hnorm_s_add 2; norm_num at this; linarith
      have h12 : ‖s‖ * ‖s + 1‖ ≤ (2 * t) * (3 * t) :=
        mul_le_mul hnorm_s0 h1 (norm_nonneg _) (by positivity)
      calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ ((2 * t) * (3 * t)) * (4 * t) :=
            mul_le_mul h12 h2 (norm_nonneg _) (by positivity)
        _ = 24 * t ^ (3 : ℕ) := by ring
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 720 * (N : ℝ) ^ (-(7 / 2 : ℝ))
        ≤ (24 * t ^ (3 : ℕ)) / 720 * ((N : ℝ) ^ (3 : ℕ))⁻¹ :=
          mul_le_mul (div_le_div_of_nonneg_right hnum (by norm_num)) hpow (by positivity)
            (by positivity)
      _ = t ^ (3 : ℕ) / (30 * (N : ℝ) ^ (3 : ℕ)) := by ring
      _ ≤ 1 := by
          refine (div_le_one (by positivity)).mpr ?_
          have ht3 : t ^ (3 : ℕ) ≤ (2 * (N : ℝ)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ htpos.le ht_le_2N 3
          have : (2 * (N : ℝ)) ^ (3 : ℕ) = 8 * (N : ℝ) ^ (3 : ℕ) := by ring
          nlinarith [pow_nonneg hNpos.le 3]
  have hT6 : ‖riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 N s‖ ≤ 2 := by
    have hrem := Nat.ExplicitPrimeAbundancy.norm_riemannZeta_sub_zetaEM3_le hN1 hsre_pos hsne1
    rw [hsre, show (1 / 2 : ℝ) + 4 = 9 / 2 by norm_num] at hrem
    have hnum : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖ ≤ 720 * t ^ (5 : ℕ) := by
      have h1 : ‖s + 1‖ ≤ 3 * t := by have := hnorm_s_add 1; norm_num at this; linarith
      have h2 : ‖s + 2‖ ≤ 4 * t := by have := hnorm_s_add 2; norm_num at this; linarith
      have h3 : ‖s + 3‖ ≤ 5 * t := by have := hnorm_s_add 3; norm_num at this; linarith
      have h4 : ‖s + 4‖ ≤ 6 * t := by have := hnorm_s_add 4; norm_num at this; linarith
      have p1 : ‖s‖ * ‖s + 1‖ ≤ (2 * t) * (3 * t) :=
        mul_le_mul hnorm_s0 h1 (norm_nonneg _) (by positivity)
      have p2 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ ((2 * t) * (3 * t)) * (4 * t) :=
        mul_le_mul p1 h2 (norm_nonneg _) (by positivity)
      have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (((2 * t) * (3 * t)) * (4 * t)) * (5 * t) :=
        mul_le_mul p2 h3 (norm_nonneg _) (by positivity)
      calc _ ≤ ((((2 * t) * (3 * t)) * (4 * t)) * (5 * t)) * (6 * t) :=
            mul_le_mul p3 h4 (norm_nonneg _) (by positivity)
        _ = 720 * t ^ (5 : ℕ) := by ring
    have hden : (1 / 32 : ℝ) * t ^ (5 : ℕ) ≤ (N : ℝ) ^ (9 / 2 : ℝ) := by
      have hhalf9 : (1 / 32 : ℝ) ≤ (1 / 2 : ℝ) ^ (9 / 2 : ℝ) := by
        rw [one_div, one_div, Real.inv_rpow zero_le_two,
          show (32 : ℝ)⁻¹ = ((2 : ℝ) ^ (5 : ℝ))⁻¹ by norm_num]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      have ht5 : t ^ (5 : ℕ) ≤ (t ^ (6 / 5 : ℝ)) ^ (9 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
        exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      calc (1 / 32 : ℝ) * t ^ (5 : ℕ)
          ≤ (1 / 2 : ℝ) ^ (9 / 2 : ℝ) * (t ^ (6 / 5 : ℝ)) ^ (9 / 2 : ℝ) :=
            mul_le_mul hhalf9 ht5 (by positivity) (by positivity)
        _ = ((1 / 2 : ℝ) * t ^ (6 / 5 : ℝ)) ^ (9 / 2 : ℝ) :=
            (Real.mul_rpow (by norm_num) (by positivity)).symm
        _ ≤ (N : ℝ) ^ (9 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hN_ge (by norm_num)
    refine hrem.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have h18000 : 4000 * (9 / 2 : ℝ) * (N : ℝ) ^ (9 / 2 : ℝ) ≥ 4000 * (9 / 2 : ℝ) *
        ((1 / 32 : ℝ) * t ^ (5 : ℕ)) :=
      mul_le_mul_of_nonneg_left hden (by norm_num)
    linarith [pow_nonneg htpos.le 5]
  have hEM3_le : ‖Nat.ExplicitPrimeAbundancy.zetaEM3 N s‖ ≤
      C₃ * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) + 4 := by
    rw [Nat.ExplicitPrimeAbundancy.zetaEM3_def]
    have e1 := norm_sub_le ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s / 12) * (N : ℂ) ^ (-s - 1))
      ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3))
    have e2 := norm_add_le ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) ((s / 12) * (N : ℂ) ^ (-s - 1))
    have e3 := norm_sub_le ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1))
      ((1 / 2 : ℂ) * (N : ℂ) ^ (-s))
    have e4 := norm_add_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) ((N : ℂ) ^ (1 - s) / (s - 1))
    linarith
  have hzeta_le : ‖riemannZeta s‖ ≤ C₃ * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) + 6 := by
    have hsplit : riemannZeta s =
        Nat.ExplicitPrimeAbundancy.zetaEM3 N s +
          (riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 N s) := by ring
    rw [hsplit]
    linarith [norm_add_le (Nat.ExplicitPrimeAbundancy.zetaEM3 N s)
      (riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 N s)]
  have h6_le : (6 : ℝ) ≤ 12 * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
    have h1 : 1 ≤ (t + 2) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 / 2 : ℝ) ≤ Real.log (t + 2) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by linarith))
    nlinarith
  linarith

/-- **Weyl subconvexity bound for the Riemann zeta function on the critical line**
(Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Corollary II.3.7;
Titchmarsh, *The Theory of the Riemann Zeta-Function*, Section 5.5): there exists a constant
$C > 0$ such that for all $t \in \mathbb{R}$,
$$\bigl|\zeta\bigl(\tfrac{1}{2} + it\bigr)\bigr| \le C\,(|t| + 2)^{1/6} \log(|t| + 2).$$ -/
theorem exists_norm_riemannZeta_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨C₃, hC₃, hpart⟩ := exists_norm_sum_cpow_neg_half_sub_I_le
  have hcont : Continuous fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  set C : ℝ := max (C₃ + 12) (2 * max M₀ 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ↦ ?_⟩
  have hnonneg : ∀ u : ℝ, 0 ≤ u →
      ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        C * (u + 2) ^ (1 / 6 : ℝ) * Real.log (u + 2) := by
    intro u hu
    by_cases hu1 : 1 ≤ u
    · have hlg := norm_riemannZeta_half_large hC₃ hpart hu1
      have hC_ge : C₃ + 12 ≤ C := le_max_left _ _
      exact hlg.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (Real.log_nonneg (by linarith)))
    · push Not at hu1
      have hbd : ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ max M₀ 1 :=
        (hM₀ u ⟨hu, hu1.le⟩).trans (le_max_left M₀ 1)
      have h1 : 1 ≤ (u + 2) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h2 : (1 / 2 : ℝ) ≤ Real.log (u + 2) :=
        (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
          (Real.log_le_log (by norm_num) (by linarith))
      have hC_ge : 2 * max M₀ 1 ≤ C := le_max_right _ _
      have hM_pos : 0 ≤ max M₀ 1 := by positivity
      calc ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖
          ≤ max M₀ 1 := hbd
        _ = (2 * max M₀ 1) * 1 * (1 / 2 : ℝ) := by ring
        _ ≤ C * (u + 2) ^ (1 / 6 : ℝ) * Real.log (u + 2) :=
            mul_le_mul (mul_le_mul hC_ge h1 zero_le_one hC_pos.le) h2 (by norm_num) (by positivity)
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    exact hnonneg t ht0
  · rw [abs_of_nonpos ht0]
    have hconj : (1 / 2 : ℂ) + (t : ℂ) * Complex.I =
        starRingEnd ℂ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hconj, riemannZeta_conj, Complex.norm_conj]
    exact hnonneg (-t) (neg_nonneg.mpr ht0)

end RiemannZeta
