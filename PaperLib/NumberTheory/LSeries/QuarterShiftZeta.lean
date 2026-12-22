module

public import PaperLib.Analysis.SpecialFunctions.CatalanConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.NumberTheory.LSeries.HurwitzZeta.Values

/-!
# Quarter-Shift Dirichlet Beta and Odd Hurwitz Zeta Evaluations

Establishes the series, global functional scaling, special values, and functional-equation
derivatives at $s \in \{-1, 0, 1, 2\}$ of the quarter-shift Dirichlet beta series
`HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s` and odd Hurwitz zeta function
`HurwitzZeta.hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) s`, including the Berger–Malmsten
derivatives at $s = 1$.

## Main declarations

* `HurwitzZeta.hasSum_sinZeta_one_fourth`, `HurwitzZeta.sinZeta_one_fourth_eq_hurwitzZetaOdd`,
  `HurwitzZeta.sinZeta_one_fourth_two`, `HurwitzZeta.hurwitzZetaOdd_one_fourth_two`,
  `HurwitzZeta.deriv_hurwitzZetaOdd_one_fourth_neg_one`,
  `HurwitzZeta.hurwitzZetaOdd_one_fourth_zero`, `HurwitzZeta.hurwitzZetaOdd_one_fourth_one`,
  `HurwitzZeta.sinZeta_one_fourth_one`, `HurwitzZeta.deriv_hurwitzZetaOdd_one_fourth_zero`,
  `HurwitzZeta.deriv_hurwitzZetaOdd_one_fourth_one_eq_log_Gamma_one_fourth`,
  `HurwitzZeta.deriv_hurwitzZetaOdd_one_fourth_one`, `HurwitzZeta.deriv_sinZeta_one_fourth_one`.

## References

* Robert Reynolds, *A note on a generalized double series*, arXiv:2309.03342 (2023) (source
  licensed under CC BY 4.0).
-/

public section
open Filter Set
open scoped Topology

namespace HurwitzZeta

/-- Dirichlet beta series representation of `HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s`
for $\mathrm{Re}(s) > 1$:
$\zeta_{\sin}(s, 1/4) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^s}$. -/
theorem hasSum_sinZeta_one_fourth {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / (2 * (n : ℂ) + 1) ^ s)
      (sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s) := by
  let a : ℕ → ℂ := fun n ↦ Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ)) / (n : ℂ) ^ s
  have ha : HasSum a (sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s) := hasSum_nat_sinZeta (1 / 4 : ℝ) hs
  have heven_zero : ∀ k : ℕ, a (2 * k) = 0 := fun k ↦ by
    dsimp only [a]
    have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((2 * k : ℕ) : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) * ((2 * k : ℕ) : ℝ) = (k : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_nat_mul_pi k
    rw [hsin, Complex.ofReal_zero, zero_div]
  have hodd_eq : ∀ k : ℕ, (-1 : ℂ) ^ k / (2 * (k : ℂ) + 1) ^ s = a (2 * k + 1) := fun k ↦ by
    dsimp only [a]
    have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ k := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) =
          (k : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring,
        Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_pi_div_two,
        Real.cos_pi_div_two]; ring
    rw [hsin]; push_cast; rfl
  have hodd_sum : Summable fun k : ℕ ↦ a (2 * k + 1) :=
    ha.summable.comp_injective fun i j h ↦ by omega
  have heven_hs : HasSum (fun k : ℕ ↦ a (2 * k)) 0 := by simpa only [heven_zero] using hasSum_zero
  have heq : sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s = 0 + ∑' k : ℕ, a (2 * k + 1) :=
    ha.unique (heven_hs.even_add_odd hodd_sum.hasSum)
  rw [zero_add] at heq; rw [heq]
  exact hodd_sum.hasSum.congr_fun hodd_eq

/-- Global entire identity relating `sinZeta (1 / 4)` and `hurwitzZetaOdd (1 / 4)`:
$\zeta_{\sin}(s, 1/4) = 2^{1 - 2s}\,\zeta_{\mathrm{odd}}(s, 1/4)$ for all $s \in \mathbb{C}$. -/
theorem sinZeta_one_fourth_eq_hurwitzZetaOdd (s : ℂ) :
    sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s =
      (2 : ℂ) ^ (1 - 2 * s) * hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) s := by
  let g₁ : ℂ → ℂ := sinZeta ((1 / 4 : ℝ) : UnitAddCircle)
  let g₂ : ℂ → ℂ := fun z ↦
    (2 : ℂ) ^ (1 - 2 * z) * hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) z
  have hg₁_ana : AnalyticOnNhd ℂ g₁ univ :=
    (differentiableAt_sinZeta _).differentiableOn.analyticOnNhd isOpen_univ
  have hg₂_ana : AnalyticOnNhd ℂ g₂ univ := by
    have hd : Differentiable ℂ g₂ := fun z ↦
      (((differentiableAt_const 1).sub (differentiableAt_id.const_mul 2)).const_cpow
        (Or.inl two_ne_zero)).mul (differentiable_hurwitzZetaOdd _ z)
    exact hd.differentiableOn.analyticOnNhd isOpen_univ
  have heq_gt_one : ∀ z : ℂ, 1 < z.re → g₁ z = g₂ z := fun z hz ↦ by
    let b : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1) ^ z
    have hb : HasSum b (g₁ z) := hasSum_sinZeta_one_fourth hz
    have heven : Summable fun k : ℕ ↦ b (2 * k) :=
      hb.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have hodd : Summable fun k : ℕ ↦ b (2 * k + 1) :=
      hb.summable.comp_injective fun i j h ↦ by omega
    have hpair : HasSum
        (fun k : ℕ ↦ 1 / (4 * (k : ℂ) + 1) ^ z - 1 / (4 * (k : ℂ) + 3) ^ z) (g₁ z) := by
      rw [hb.unique (heven.hasSum.even_add_odd hodd.hasSum)]
      refine (heven.hasSum.add hodd.hasSum).congr_fun fun k ↦ ?_
      dsimp only [b, Pi.add_apply]
      have hp0 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hp1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hp0, one_mul]
      rw [hp0, hp1, show 2 * ((2 * k : ℕ) : ℂ) + 1 = 4 * (k : ℂ) + 1 by push_cast; ring,
        show 2 * ((2 * k + 1 : ℕ) : ℂ) + 1 = 4 * (k : ℂ) + 3 by push_cast; ring]
      ring
    have hhurw := (hasSum_nat_hurwitzZetaOdd_of_mem_Icc (a := 1 / 4) (by norm_num) hz).mul_left
      ((2 : ℂ) ^ (1 - 2 * z))
    have hfour : (4 : ℂ) ^ z = (2 : ℂ) ^ (2 * z) := by
      rw [show (4 : ℂ) = 2 * 2 by norm_num, Complex.ofNat_mul_cpow,
        ← Complex.cpow_add _ _ two_ne_zero, two_mul]
    have hpow_fac : (2 : ℂ) ^ (1 - 2 * z) / 2 = (4 : ℂ) ^ (-z) := by
      rw [Complex.cpow_neg, hfour, sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero,
        Complex.cpow_one, Complex.cpow_neg]; field_simp [two_ne_zero]
    refine hpair.unique (hhurw.congr_fun fun k ↦ ?_)
    have h1 : 4 * (k : ℂ) + 1 = 4 * ((k : ℂ) + 1 / 4) := by ring
    have h3 : 4 * (k : ℂ) + 3 = 4 * ((k : ℂ) + 1 - 1 / 4) := by ring
    rw [h1, h3, Complex.ofNat_mul_cpow, Complex.ofNat_mul_cpow]
    push_cast
    rw [show (2 : ℂ) ^ (1 - 2 * z) *
          ((1 / ((k : ℂ) + 1 / 4) ^ z - 1 / ((k : ℂ) + 1 - 1 / 4) ^ z) / 2) =
        ((2 : ℂ) ^ (1 - 2 * z) / 2) *
          (1 / ((k : ℂ) + 1 / 4) ^ z - 1 / ((k : ℂ) + 1 - 1 / 4) ^ z) by ring,
      hpow_fac, Complex.cpow_neg]; ring
  exact congr_fun (hg₁_ana.eq_of_frequently_eq hg₂_ana (by
    have hev : ∀ᶠ z in 𝓝 (2 : ℂ), g₁ z = g₂ z := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz using heq_gt_one z hz
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently))
    s

/-- Evaluation of $\zeta_{\sin}(s, 1/4)$ at $s = 2$:
$\zeta_{\sin}(2, 1/4) = G$. -/
theorem sinZeta_one_fourth_two :
    sinZeta ((1 / 4 : ℝ) : UnitAddCircle) 2 = (Real.catalanConstant : ℂ) := by
  have h1 := hasSum_sinZeta_one_fourth (s := 2) (by norm_num)
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / (2 * (n : ℂ) + 1) ^ (2 : ℂ))
      (Real.catalanConstant : ℂ) := by
    have hc := Complex.ofRealCLM.hasSum Real.hasSum_catalanConstant
    simp only [Complex.ofRealCLM_apply] at hc
    refine hc.congr_fun fun n ↦ ?_
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
  exact h1.unique h2

/-- Evaluation of $\zeta_{\mathrm{odd}}(s, 1/4)$ at $s = 2$:
$\zeta_{\mathrm{odd}}(2, 1/4) = 8 G$. -/
theorem hurwitzZetaOdd_one_fourth_two :
    hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) 2 = 8 * (Real.catalanConstant : ℂ) := by
  have h := sinZeta_one_fourth_eq_hurwitzZetaOdd 2
  rw [sinZeta_one_fourth_two, show (1 : ℂ) - 2 * 2 = (-3 : ℤ) by norm_num,
    Complex.cpow_intCast] at h
  norm_num at h; linear_combination -8 * h

/-- Derivative of $\zeta_{\mathrm{odd}}(s, 1/4)$ at $s = -1$:
$\zeta_{\mathrm{odd}}'(-1, 1/4) = \frac{G}{4\pi}$. -/
theorem deriv_hurwitzZetaOdd_one_fourth_neg_one :
    deriv (hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle)) (-1) =
      (Real.catalanConstant / (4 * Real.pi) : ℝ) := by
  let a : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have hcomp : HasDerivAt (fun u : ℂ ↦ hurwitzZetaOdd a (1 - u))
      (-deriv (hurwitzZetaOdd a) (-1)) 2 := by
    have h := ((differentiable_hurwitzZetaOdd a (1 - (2 : ℂ))).hasDerivAt.comp (2 : ℂ)
      ((hasDerivAt_const (2 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (2 : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rw [show (1 : ℂ) - 2 = -1 by norm_num] at h
    exact h.congr_deriv (by ring)
  let S : ℂ → ℂ := fun u ↦ Complex.sin (Real.pi * u / 2)
  let R : ℂ → ℂ := fun u ↦ 2 * (2 * Real.pi : ℂ) ^ (-u) * Complex.Gamma u * sinZeta a u
  have hev : (fun u : ℂ ↦ hurwitzZetaOdd a (1 - u)) =ᶠ[𝓝 (2 : ℂ)] fun u ↦ S u * R u := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (2 : ℂ).re)] with u hu
    have hnu : ∀ n : ℕ, u ≠ -(n : ℂ) := fun n h ↦ by
      have hre := congr_arg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, (hu : 0 < u.re)]
    rw [hurwitzZetaOdd_one_sub a hnu]; dsimp only [S, R]; ring
  have hS_deriv : HasDerivAt S (-(Real.pi / 2 : ℂ)) 2 := by
    have hlin : HasDerivAt (fun u : ℂ ↦ Real.pi * u / 2) (Real.pi / 2) 2 :=
      (((hasDerivAt_id (2 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2).congr_deriv (by ring)
    have hsin := hlin.csin
    have hcos : Complex.cos (Real.pi * (2 : ℂ) / 2) = -1 := by
      rw [show (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) by ring, ← Complex.ofReal_cos, Real.cos_pi,
        Complex.ofReal_neg, Complex.ofReal_one]
    rw [hcos] at hsin; exact hsin.congr_deriv (by ring)
  have hS2 : S 2 = 0 := by
    dsimp only [S]
    rw [show (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) by ring, ← Complex.ofReal_sin, Real.sin_pi,
      Complex.ofReal_zero]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
  have hR_diff : DifferentiableAt ℂ R 2 := by
    refine (((differentiableAt_id.neg.const_cpow (Or.inl h2pi_ne)).const_mul 2).mul
      (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_)).mul (differentiableAt_sinZeta a 2)
    have hm' : (2 : ℝ) = -(m : ℝ) := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hR2 : R 2 = (Real.catalanConstant : ℂ) / (2 * (Real.pi : ℂ) ^ 2) := by
    dsimp only [R]
    have hgam2 : Complex.Gamma 2 = 1 := by simp
    rw [sinZeta_one_fourth_two, hgam2, mul_one,
      show -(2 : ℂ) = (-2 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two]
    field_simp [Real.pi_ne_zero]
  have hprod := (hS_deriv.mul hR_diff.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  rw [hS2, zero_mul, add_zero, hR2] at hprod
  have heq := (hcomp.congr_of_eventuallyEq hev.symm).unique hprod
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsimp : -(Real.pi / 2 : ℂ) * ((Real.catalanConstant : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) =
      -((Real.catalanConstant / (4 * Real.pi) : ℝ) : ℂ) := by
    push_cast; field_simp [hpi_ne]; ring
  rw [hsimp] at heq
  exact neg_inj.mp heq

private lemma neg_one_fourth_unitAddCircle :
    -((1 / 4 : ℝ) : UnitAddCircle) = ((3 / 4 : ℝ) : UnitAddCircle) := by
  refine neg_eq_iff_add_eq_zero.mpr ?_
  rw [← AddCircle.coe_add, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, AddCircle.coe_period]

private lemma hurwitzZetaOdd_one_fourth_eq_sub (s : ℂ) :
    hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) s =
      (hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
        hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s) / 2 := by
  rw [hurwitzZetaOdd_eq, neg_one_fourth_unitAddCircle]

/-- Evaluation of $\zeta_{\mathrm{odd}}(s, 1/4)$ at $s = 0$:
$\zeta_{\mathrm{odd}}(0, 1/4) = \frac{1}{4}$. -/
theorem hurwitzZetaOdd_one_fourth_zero :
    hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) 0 = 1 / 4 := by
  rw [hurwitzZetaOdd_apply_zero_of_mem_Ioo (by norm_num)]
  push_cast; norm_num

/-- Evaluation of $\zeta_{\mathrm{odd}}(s, 1/4)$ at $s = 1$:
$\zeta_{\mathrm{odd}}(1, 1/4) = \frac{\pi}{2}$. -/
theorem hurwitzZetaOdd_one_fourth_one :
    hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) 1 = (Real.pi / 2 : ℝ) := by
  have h := sinZeta_one_fourth_eq_hurwitzZetaOdd 1
  rw [sinZeta_one_of_mem_Ioo (by norm_num), show (1 : ℂ) - 2 * 1 = -1 by norm_num,
    Complex.cpow_neg_one] at h
  push_cast at h ⊢; linear_combination -2 * h

/-- Leibniz series evaluation via `HurwitzZeta.sinZeta`:
$\zeta_{\sin}(1, 1/4) = \frac{\pi}{4}$. -/
theorem sinZeta_one_fourth_one :
    sinZeta ((1 / 4 : ℝ) : UnitAddCircle) 1 = (Real.pi / 4 : ℝ) := by
  rw [sinZeta_one_of_mem_Ioo (by norm_num)]
  push_cast; ring

/-- Derivative of $\zeta_{\mathrm{odd}}(s, 1/4)$ at $s = 0$:
$\zeta_{\mathrm{odd}}'(0, 1/4) = \frac{1}{2}\bigl(\log \Gamma(1/4) - \log \Gamma(3/4)\bigr)$. -/
theorem deriv_hurwitzZetaOdd_one_fourth_zero :
    deriv (hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma (1 / 4)) - Real.log (Real.Gamma (3 / 4))) / 2 : ℝ) := by
  have hd : HasDerivAt (fun s ↦ hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
      hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s)
      (((Real.log (Real.Gamma (1 / 4)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) -
        ((Real.log (Real.Gamma (3 / 4)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) 0 :=
    (hasDerivAt_hurwitzZeta_zero_of_mem_Ioc (by norm_num)).sub
      (hasDerivAt_hurwitzZeta_zero_of_mem_Ioc (by norm_num))
  rw [funext hurwitzZetaOdd_one_fourth_eq_sub, deriv_div_const, hd.deriv]
  push_cast; ring

private lemma hasDerivAt_two_cpow_one_sub_two_mul :
    HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (1 - 2 * s)) (-(Real.log 2 : ℂ)) 1 := by
  have hlin : HasDerivAt (fun s : ℂ ↦ 1 - 2 * s) (-2) 1 :=
    ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (1 : ℂ)).const_mul 2)
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by norm_num)
  have h := hlin.const_cpow (Or.inl two_ne_zero)
  have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]
  rw [show (1 : ℂ) - 2 * 1 = -1 by norm_num, Complex.cpow_neg_one, hlog2] at h
  exact h.congr_deriv (by field_simp [two_ne_zero])

private lemma log_Gamma_one_fourth_eq :
    Real.log (Real.Gamma (1 / 4)) = 2 * Real.log 2 + Real.log (Real.Gamma (5 / 4)) := by
  have hg54_pos : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h := Real.Gamma_add_one (s := 1 / 4) (by norm_num)
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h
  have h4 : Real.Gamma (1 / 4) = 4 * Real.Gamma (5 / 4) := by linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4, Real.log_mul (by norm_num) hg54_pos.ne', hlog4]

/-- Expanded **Malmsten--Berger evaluation** of $\zeta_{\mathrm{odd}}'(1, 1/4)$ in terms of
$\Gamma(1/4)$:
$\zeta_{\mathrm{odd}}'(1, 1/4) =
\frac{\pi}{2}\bigl(\gamma + 4\log 2 + 3\log \pi - 4\log \Gamma(1/4)\bigr)$. -/
theorem deriv_hurwitzZetaOdd_one_fourth_one_eq_log_Gamma_one_fourth :
    deriv (hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle)) 1 =
      ((Real.pi / 2) *
        (Real.eulerMascheroniConstant + 4 * Real.log 2 + 3 * Real.log Real.pi -
          4 * Real.log (Real.Gamma (1 / 4))) : ℝ) := by
  let a : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have hlhs : HasDerivAt (fun s : ℂ ↦ hurwitzZetaOdd a (1 - s))
      (-deriv (hurwitzZetaOdd a) 0) 1 := by
    have h := ((differentiable_hurwitzZetaOdd a (1 - (1 : ℂ))).hasDerivAt.comp (1 : ℂ)
      ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rw [sub_self] at h
    exact h.congr_deriv (by ring)
  let Φ : ℂ → ℂ := fun s ↦
    2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * Complex.sin (Real.pi * s / 2) *
      (2 : ℂ) ^ (1 - 2 * s)
  have hev : (fun s : ℂ ↦ hurwitzZetaOdd a (1 - s)) =ᶠ[𝓝 (1 : ℂ)]
      fun s ↦ Φ s * hurwitzZetaOdd a s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (1 : ℂ).re)] with s hs
    have hns : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
      have hre := congr_arg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, (hs : 0 < s.re)]
    rw [hurwitzZetaOdd_one_sub a hns, sinZeta_one_fourth_eq_hurwitzZetaOdd s]
    dsimp only [Φ]; ring
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := mod_cast h2pi_pos.ne'
  have hd_2pi : HasDerivAt (fun s : ℂ ↦ (2 * Real.pi : ℂ) ^ (-s))
      (-(2 * Real.pi : ℂ)⁻¹ * (Real.log (2 * Real.pi) : ℂ)) 1 := by
    have h := (hasDerivAt_neg' (x := (1 : ℂ))).const_cpow (Or.inl h2pi_ne)
    have hlog : Complex.log (2 * Real.pi : ℂ) = (Real.log (2 * Real.pi) : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_log h2pi_pos.le]
    rw [Complex.cpow_neg_one, hlog] at h
    exact h.congr_deriv (by ring)
  have hd_sin : HasDerivAt (fun s : ℂ ↦ Complex.sin (Real.pi * s / 2)) 0 1 := by
    have hlin : HasDerivAt (fun s : ℂ ↦ Real.pi * s / 2) (Real.pi / 2) 1 :=
      (((hasDerivAt_id (1 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2).congr_deriv (by ring)
    have hsin := hlin.csin
    have hcos : Complex.cos (Real.pi * (1 : ℂ) / 2) = 0 := by
      rw [mul_one, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    rw [hcos, zero_mul] at hsin; exact hsin
  have hsin1 : Complex.sin (Real.pi * (1 : ℂ) / 2) = 1 := by
    rw [mul_one, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_Φ : HasDerivAt Φ
      (-(2 * Real.pi : ℂ)⁻¹ *
        ((Real.eulerMascheroniConstant + 3 * Real.log 2 + Real.log Real.pi : ℝ) : ℂ)) 1 := by
    have hprod := ((((hd_2pi.const_mul 2).mul Complex.hasDerivAt_Gamma_one).mul hd_sin).mul
      hasDerivAt_two_cpow_one_sub_two_mul).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    refine hprod.congr_deriv ?_
    dsimp only [Pi.mul_apply]
    rw [Complex.cpow_neg_one, Complex.Gamma_one, hsin1,
      show (1 : ℂ) - 2 * 1 = -1 by norm_num, Complex.cpow_neg_one,
      Real.log_mul two_ne_zero Real.pi_pos.ne']
    push_cast; field_simp [hpi_ne]; ring
  have hΦ1 : Φ 1 = (2 * Real.pi : ℂ)⁻¹ := by
    dsimp only [Φ]
    rw [Complex.cpow_neg_one, Complex.Gamma_one, hsin1,
      show (1 : ℂ) - 2 * 1 = -1 by norm_num, Complex.cpow_neg_one]
    field_simp [hpi_ne]
  have hrhs := (hd_Φ.mul (differentiable_hurwitzZetaOdd a 1).hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  rw [deriv_hurwitzZetaOdd_one_fourth_zero, hurwitzZetaOdd_one_fourth_one, hΦ1] at heq
  have hlin : deriv (hurwitzZetaOdd a) 1 =
      (((Real.pi / 2) *
        (Real.eulerMascheroniConstant + 3 * Real.log 2 + Real.log Real.pi -
          2 * (Real.log (Real.Gamma (1 / 4)) - Real.log (Real.Gamma (3 / 4)))) : ℝ) : ℂ) := by
    have heq' := congr_arg ((2 * Real.pi : ℂ) * ·) heq
    push_cast at heq' ⊢; field_simp [hpi_ne] at heq' ⊢; linear_combination -heq'
  have hg14_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hrefl : Real.log (Real.Gamma (1 / 4)) + Real.log (Real.Gamma (3 / 4)) =
      Real.log 2 / 2 + Real.log Real.pi := by
    have hm := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hm
    have hmul : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.sqrt 2 * Real.pi := by
      rw [hm]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; nlinarith
    rw [← Real.log_mul hg14_pos.ne' hg34_pos.ne', hmul,
      Real.log_mul (Real.sqrt_pos.mpr zero_lt_two).ne' Real.pi_pos.ne', Real.log_sqrt zero_le_two]
  have hlin_eq :
      Real.eulerMascheroniConstant + 3 * Real.log 2 + Real.log Real.pi -
        2 * (Real.log (Real.Gamma (1 / 4)) - Real.log (Real.Gamma (3 / 4))) =
      Real.eulerMascheroniConstant + 4 * Real.log 2 + 3 * Real.log Real.pi -
        4 * Real.log (Real.Gamma (1 / 4)) := by
    linarith [hrefl]
  rw [hlin, hlin_eq]

/-- **Malmsten--Berger evaluation** of $\zeta_{\mathrm{odd}}'(1, 1/4)$:
$\zeta_{\mathrm{odd}}'(1, 1/4) =
\frac{\pi}{2}\log\!\left(\frac{e^{\gamma}\pi^3}{16\,\Gamma(5/4)^4}\right)$. -/
theorem deriv_hurwitzZetaOdd_one_fourth_one :
    deriv (hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle)) 1 =
      ((Real.pi / 2) *
        Real.log (Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 /
          (16 * Real.Gamma (5 / 4) ^ 4)) : ℝ) := by
  rw [deriv_hurwitzZetaOdd_one_fourth_one_eq_log_Gamma_one_fourth]
  have hg54_pos : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog : Real.log (Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 /
      (16 * Real.Gamma (5 / 4) ^ 4)) =
      Real.eulerMascheroniConstant + 4 * Real.log 2 + 3 * Real.log Real.pi -
        4 * Real.log (Real.Gamma (1 / 4)) := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 3 Real.pi_pos.ne'),
      Real.log_exp, Real.log_pow, Real.log_mul (by norm_num) (pow_ne_zero 4 hg54_pos.ne'),
      h16, Real.log_pow]
    norm_num; linarith [log_Gamma_one_fourth_eq]
  rw [hlog]

/-- **Malmsten--Berger evaluation** of the Dirichlet beta derivative $\zeta_{\sin}'(1, 1/4)$:
$\zeta_{\sin}'(1, 1/4) =
\frac{\pi}{4}\bigl(\gamma + 2\log 2 + 3\log \pi - 4\log \Gamma(1/4)\bigr)$. -/
theorem deriv_sinZeta_one_fourth_one :
    deriv (sinZeta ((1 / 4 : ℝ) : UnitAddCircle)) 1 =
      ((Real.pi / 4) *
        (Real.eulerMascheroniConstant + 2 * Real.log 2 + 3 * Real.log Real.pi -
          4 * Real.log (Real.Gamma (1 / 4))) : ℝ) := by
  let a : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have hfun : sinZeta a = fun s ↦ (2 : ℂ) ^ (1 - 2 * s) * hurwitzZetaOdd a s :=
    funext sinZeta_one_fourth_eq_hurwitzZetaOdd
  have hprod : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (1 - 2 * s) * hurwitzZetaOdd a s)
      (-(Real.log 2 : ℂ) * hurwitzZetaOdd a 1 +
        (2 : ℂ) ^ (1 - 2 * (1 : ℂ)) * deriv (hurwitzZetaOdd a) 1) 1 :=
    (hasDerivAt_two_cpow_one_sub_two_mul.mul
      (differentiable_hurwitzZetaOdd a 1).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hfun, hprod.deriv, hurwitzZetaOdd_one_fourth_one,
    deriv_hurwitzZetaOdd_one_fourth_one_eq_log_Gamma_one_fourth,
    show (1 : ℂ) - 2 * 1 = -1 by norm_num, Complex.cpow_neg_one]
  push_cast; ring

end HurwitzZeta
