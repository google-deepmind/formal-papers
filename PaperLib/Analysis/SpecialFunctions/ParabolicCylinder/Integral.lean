module

public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder.Basic

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Parabolic Cylinder Functions: Laplace--Gaussian Integral and Rotated Contour Invariance

This module establishes the Laplace--Gaussian integral representation and contour-rotated ray
invariance for Weber's parabolic cylinder function `Complex.parabolicCylinderU`
($U_{\mathrm{p}}(a, z)$):

1. **Half-line integrability**: `Complex.parabolicCylinderUIntegrable` and unconditional half-line
   integrability `Complex.parabolicCylinderUIntegrable_of_re_pos` for $\mathrm{Re}(a + 1 / 2) > 0$
   and all $z \in \mathbb{C}$.
2. **Exact Laplace--Gaussian integral representation**: `Complex.parabolicCylinderU_eq_integral`
   matching the global Kummer series definition of $U_{\mathrm{p}}(a, z)$ with
   $$\frac{\mathrm{e}^{-z^2/4}}{\Gamma(a + \frac{1}{2})}
     \int_0^\infty t^{a - 1/2}\,\mathrm{e}^{-t^2/2 - zt}\,\mathrm{d}t$$
   via dominated convergence, parity splitting, and Legendre's Gamma duplication formula.
3. **Rotated-ray contour invariance**: `Complex.parabolicCylinderU_rotatedIntegral_eq` and
   `Complex.parabolicCylinderU_eq_rotatedIntegral` for $|\varphi| < \pi / 4$, proved by
   differentiating under the integral sign with respect to $\varphi$ and applying the fundamental
   theorem of calculus on $(0, \infty)$ to the exact radial primitive.

## Main declarations

* `Complex.parabolicCylinderUIntegrable`, `Complex.parabolicCylinderUIntegrable_def`,
  `Complex.parabolicCylinderUIntegrable_iff`, `Complex.parabolicCylinderUIntegrable_of_re_pos`.
* `Complex.parabolicCylinderU_eq_integral`.
* `Complex.parabolicCylinderU_rotatedIntegral_eq`, `Complex.parabolicCylinderU_eq_rotatedIntegral`.

## References

* Christopher J. Lustri, Ines Aniceto, Daniel J. VandenHeuvel, Scott W. McCue, *Locating complex
  singularities of Burgers' equation using exponential asymptotics and transseries*,
  arXiv:2307.10508 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Nat Real Topology

namespace Complex

section Helpers

private lemma half_add_nat_ne_zero' (c : ℝ) (hc : 0 < c) : ∀ n : ℕ, (c : ℂ) + n ≠ 0 :=
  fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma neg_quad_le_linear {c b t : ℝ} (hc : 0 < c) :
    -c * t ^ 2 + b * t ≤ (b + 1) ^ 2 / (4 * c) - t := by
  have hsq : 0 ≤ c * (t - (b + 1) / (2 * c)) ^ 2 := by positivity
  have hpow : c * (t - (b + 1) / (2 * c)) ^ 2 =
      c * t ^ 2 - (b + 1) * t + (b + 1) ^ 2 / (4 * c) := by field_simp [hc.ne']; ring
  linarith

private lemma integrableOn_rpow_mul_exp_neg_quad {p c b : ℝ} (hp : -1 < p) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-c * t ^ 2 + b * t)) (Ioi 0) := by
  have hG : IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-t)) (Ioi 0) :=
    (Real.GammaIntegral_convergent (by linarith : 0 < p + 1)).congr_fun
      (fun _ _ ↦ by ring_nf) measurableSet_Ioi
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p * Real.exp (-c * t ^ 2 + b * t)) (Ioi 0) :=
    fun t ht ↦ ((Real.continuousAt_rpow_const t p (Or.inl ht.ne')).mul
      (by fun_prop)).continuousWithinAt
  refine (hG.const_mul (Real.exp ((b + 1) ^ 2 / (4 * c)))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mem_Ioi] at ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_quad_le_linear hc))
    (Real.rpow_nonneg ht.le _)).trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; ring)

private lemma integral_Ioi_cpow_mul_exp_neg_half_sq {c : ℂ} (hc : 0 < c.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (c - 1) * exp (-(t : ℂ) ^ 2 / 2) =
      (2 : ℂ) ^ (c / 2 - 1) * Gamma (c / 2) := by
  have hG := Complex.integral_Ioi_cpow_mul_exp_neg_mul (z := c / 2) (c := (1 / 2 : ℂ))
    (by simp [hc]) (by norm_num)
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ (u : ℂ) ^ (c / 2 - 1) * exp (-(1 / 2 : ℂ) * (u : ℂ)))
    (p := 2) (by norm_num)
  have hlhs : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (c - 1) * exp (-(t : ℂ) ^ 2 / 2) =
      (1 / 2 : ℂ) * ∫ t : ℝ in Ioi 0, ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
        (((t ^ (2 : ℝ) : ℝ) : ℂ) ^ (c / 2 - 1) *
          exp (-(1 / 2 : ℂ) * ((t ^ (2 : ℝ) : ℝ) : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mem_Ioi] at ht
    have hcpow : ((t ^ (2 : ℝ) : ℝ) : ℂ) ^ (c / 2 - 1) = (t : ℂ) ^ (c - 2) := by
      rw [Real.rpow_two, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero 2 ht.ne')),
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← ofReal_log (sq_nonneg t),
        ← ofReal_log ht.le, Real.log_pow]
      push_cast; congr 1; ring
    have ht1 : (t : ℂ) ^ (c - 1) = (t : ℂ) * (t : ℂ) ^ (c - 2) := by
      rw [show c - 1 = 1 + (c - 2) by ring, cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), cpow_one]
    rw [hcpow, ht1, Real.rpow_two, show ((t ^ 2 : ℝ) : ℂ) = (t : ℂ) ^ 2 by push_cast; ring]
    simp only [Complex.real_smul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    push_cast; ring_nf
  rw [hlhs, hcomp, hG, show (1 / 2 : ℂ) ^ (-(c / 2)) = (2 : ℂ) ^ (c / 2) by
      rw [one_div, inv_cpow _ _ (by simp [Real.pi_ne_zero.symm]), cpow_neg, inv_inv],
    ← mul_assoc]
  congr 1
  rw [show (c / 2 : ℂ) = 1 + (c / 2 - 1) by ring, cpow_add _ _ two_ne_zero, cpow_one,
    add_sub_cancel_left]
  ring

private lemma factorial_two_mul_eq_ascPochhammer (n : ℕ) :
    ((2 * n)! : ℂ) = (4 : ℂ) ^ n * (ascPochhammer ℂ n).eval (1 / 2 : ℂ) * (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (2 * k), Nat.factorial_succ k, pow_succ, ascPochhammer_succ_eval]
    push_cast; linear_combination (2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 1) * ih

private lemma factorial_two_mul_add_one_eq_ascPochhammer (n : ℕ) :
    ((2 * n + 1)! : ℂ) = (4 : ℂ) ^ n * (ascPochhammer ℂ n).eval (3 / 2 : ℂ) * (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k, pow_succ, ascPochhammer_succ_eval]
    push_cast; linear_combination (2 * (k : ℂ) + 3) * (2 * (k : ℂ) + 2) * ih

private lemma cpow_ofReal_mul_exp_I_eq {r psi : ℝ} (hr : 0 < r) (h1 : -Real.pi < psi)
    (h2 : psi ≤ Real.pi) (α : ℂ) :
    ((r : ℂ) * exp (I * (psi : ℂ))) ^ α = (r : ℂ) ^ α * exp (I * α * (psi : ℂ)) := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hexp_eq : exp ((Real.log r : ℂ) + (psi : ℂ) * I) = (r : ℂ) * exp (I * (psi : ℂ)) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hr, mul_comm (psi : ℂ) I]
  have hlog : log ((r : ℂ) * exp (I * (psi : ℂ))) = (Real.log r : ℂ) + (psi : ℂ) * I := by
    rw [← hexp_eq]; refine log_exp ?_ ?_ <;>
      simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]
  rw [cpow_def_of_ne_zero (mul_ne_zero hr_ne (exp_ne_zero _)), cpow_def_of_ne_zero hr_ne,
    hlog, ← ofReal_log hr.le, add_mul, exp_add]
  congr 2; ring

end Helpers

section IntegralRepresentation

/-- Integrability predicate for the Laplace--Gaussian integrand
`t ↦ (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ))` on `Set.Ioi 0`. -/
def parabolicCylinderUIntegrable (a z : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ)))
    (Ioi 0)

/-- Defining formula for `Complex.parabolicCylinderUIntegrable`. -/
theorem parabolicCylinderUIntegrable_def (a z : ℂ) :
    parabolicCylinderUIntegrable a z =
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ)))
        (Ioi 0) :=
  rfl

/-- Characterization of `Complex.parabolicCylinderUIntegrable` as half-line integrability. -/
@[simp, grind =]
theorem parabolicCylinderUIntegrable_iff (a z : ℂ) :
    parabolicCylinderUIntegrable a z ↔
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ)))
        (Ioi 0) :=
  Iff.rfl

private def pcRotIntegrand (a z : ℂ) (psi r : ℝ) : ℂ :=
  ((r : ℂ) * exp (I * (psi : ℂ))) ^ (a - 1 / 2) *
    exp (-((r : ℂ) * exp (I * (psi : ℂ))) ^ 2 / 2 - z * ((r : ℂ) * exp (I * (psi : ℂ)))) *
    exp (I * (psi : ℂ))

private def pcRotIntegrandAlt (a z : ℂ) (psi r : ℝ) : ℂ :=
  (r : ℂ) ^ (a - 1 / 2) *
    exp (I * (psi : ℂ) * (a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (psi : ℂ)) / 2 -
      z * (r : ℂ) * exp (I * (psi : ℂ)))

private lemma pcRotIntegrand_eq_alt (a z : ℂ) {psi r : ℝ} (hr : 0 < r)
    (hpsi : |psi| < Real.pi / 4) :
    pcRotIntegrand a z psi r = pcRotIntegrandAlt a z psi r := by
  have hπ : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hpsi_abs := abs_lt.mp hpsi
  dsimp only [pcRotIntegrand, pcRotIntegrandAlt]
  rw [cpow_ofReal_mul_exp_I_eq hr (by linarith) (by linarith) (a -
      1 / 2), mul_pow, ← exp_natCast_mul,
    show (r : ℂ) ^ (a - 1 / 2) * exp (I * (a - 1 / 2) * (psi : ℂ)) *
        exp (-((r : ℂ) ^ 2 * exp (↑(2 : ℕ) * (I * (psi : ℂ)))) / 2 -
          z * ((r : ℂ) * exp (I * (psi : ℂ)))) * exp (I * (psi : ℂ)) =
      (r : ℂ) ^ (a - 1 / 2) * ((exp (I * (a - 1 / 2) * (psi : ℂ)) * exp (I * (psi : ℂ))) *
        exp (-((r : ℂ) ^ 2 * exp (↑(2 : ℕ) * (I * (psi : ℂ)))) / 2 -
          z * ((r : ℂ) * exp (I * (psi : ℂ))))) by ring,
    ← exp_add, ← exp_add]
  rw [Nat.cast_ofNat, show (2 : ℂ) * I * (psi : ℂ) = 2 * (I * (psi : ℂ)) by ring]
  congr 1; congr 1; ring

private lemma pcRotIntegrandAlt_norm_le (a z : ℂ) {psi r : ℝ} (hr : 0 < r)
    (hpsi : |psi| < Real.pi / 4) :
    ‖pcRotIntegrandAlt a z psi r‖ ≤
      Real.exp ((Real.pi / 4) * |a.im|) *
        (r ^ (a.re - 1 / 2) * Real.exp (-(Real.cos (2 * psi) / 2) * r ^ 2 + ‖z‖ * r)) := by
  dsimp only [pcRotIntegrandAlt]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp]
  have h1 : (I * (psi : ℂ) * (a + 1 / 2)).re = -psi * a.im := by simp [Complex.mul_re]
  have h2 : ((r : ℂ) ^ 2 * exp (2 * I * (psi : ℂ)) / 2).re =
      (Real.cos (2 * psi) / 2) * r ^ 2 := by
    have hexp_re : (exp (2 * I * (psi : ℂ))).re = Real.cos (2 * psi) := by
      rw [show 2 * I * (psi : ℂ) = ((2 * psi : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_re]
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      show (r : ℂ) ^ 2 / 2 = ((r ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hexp_re]; ring
  have h3 : (z * (r : ℂ) * exp (I * (psi : ℂ))).re = (z * exp (I * (psi : ℂ))).re * r := by
    rw [mul_right_comm, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [show (a - 1 / 2).re = a.re - 1 / 2 by simp, sub_re, sub_re, h1, h2, h3]
  have h1_le : -psi * a.im ≤ (Real.pi / 4) * |a.im| := (le_abs_self _).trans (by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hpsi.le (abs_nonneg _))
  have h2_le : -(z * exp (I * (psi : ℂ))).re * r ≤ ‖z‖ * r := mul_le_mul_of_nonneg_right
    ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (by
      rw [norm_mul, show I * (psi : ℂ) = (psi : ℂ) * I by ring, norm_exp_ofReal_mul_I, mul_one])))
    hr.le
  have hexp_le : Real.exp (-psi * a.im - (Real.cos (2 * psi) / 2) * r ^ 2 -
      (z * exp (I * (psi : ℂ))).re * r) ≤
      Real.exp ((Real.pi / 4) * |a.im|) *
        Real.exp (-(Real.cos (2 * psi) / 2) * r ^ 2 + ‖z‖ * r) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hr.le _)).trans_eq (by ring)

private lemma cos_two_mul_pos_of_abs_lt {psi : ℝ} (hpsi : |psi| < Real.pi / 4) :
    0 < Real.cos (2 * psi) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hpsi).1], by linarith [(abs_lt.mp hpsi).2]⟩

private lemma integrableOn_pcRotIntegrandAlt {a : ℂ} (ha : 0 < (a + 1 / 2).re) (z : ℂ)
    {psi : ℝ} (hpsi : |psi| < Real.pi / 4) :
    IntegrableOn (pcRotIntegrandAlt a z psi) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (pcRotIntegrandAlt a z psi) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun r hr ↦
      ((continuousAt_ofReal_cpow_const r _ (Or.inr (ne_of_gt hr))).mul
        (by fun_prop)).continuousWithinAt) measurableSet_Ioi
  have ha' : (a + 1 / 2).re = a.re + 1 / 2 := by simp
  refine ((integrableOn_rpow_mul_exp_neg_quad (by linarith : -1 < a.re - 1 / 2)
    (half_pos (cos_two_mul_pos_of_abs_lt hpsi)) (b := ‖z‖)).const_mul
    (Real.exp ((Real.pi / 4) * |a.im|))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact pcRotIntegrandAlt_norm_le a z hr hpsi

/-- For every `a, z : ℂ` with `0 < (a + 1 / 2).re`, the Laplace--Gaussian integrand is
integrable on `Set.Ioi 0`. -/
theorem parabolicCylinderUIntegrable_of_re_pos {a : ℂ} (ha : 0 < (a + 1 / 2).re) (z : ℂ) :
    parabolicCylinderUIntegrable a z := by
  rw [parabolicCylinderUIntegrable_iff]
  have hrot := (integrableOn_pcRotIntegrandAlt ha z (psi := 0)
    (by simpa using Real.pi_pos)).congr_fun
    (fun _ hr ↦ (pcRotIntegrand_eq_alt a z hr (by simpa using Real.pi_pos)).symm) measurableSet_Ioi
  exact hrot.congr_fun (fun t _ ↦ by simp [pcRotIntegrand]) measurableSet_Ioi

private lemma pc_integral_gamma_duplication {a : ℂ} (ha : 0 < (a + 1 / 2).re) :
    let s : ℂ := a / 2 + 1 / 4
    Gamma s =
        (Real.sqrt π : ℂ) * (2 : ℂ) ^ (1 / 2 - a) / Gamma (3 / 4 + a / 2) * Gamma (a + 1 / 2) ∧
      Gamma (s + 1 / 2) =
        (Real.sqrt π : ℂ) * (2 : ℂ) ^ (1 / 2 - a) / Gamma (1 / 4 + a / 2) * Gamma (a + 1 / 2) := by
  intro s
  have ha' : 0 < a.re + 1 / 2 := by simpa using ha
  have hG_s : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [s]; linarith)
  have hG_s1 : Gamma (s + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [s]; linarith)
  have hdup := Gamma_mul_Gamma_add_half s
  rw [show 2 * s = a + 1 / 2 by dsimp [s]; ring, show 1 - (a + 1 / 2) = 1 / 2 - a by ring] at hdup
  have h1 : Gamma s * Gamma (3 / 4 + a / 2) =
      (Real.sqrt π : ℂ) * (2 : ℂ) ^ (1 / 2 - a) * Gamma (a + 1 / 2) := by
    rw [show 3 / 4 + a / 2 = s + 1 / 2 by dsimp [s]; ring]; linear_combination hdup
  have h2 : Gamma (s + 1 / 2) * Gamma (1 / 4 + a / 2) =
      (Real.sqrt π : ℂ) * (2 : ℂ) ^ (1 / 2 - a) * Gamma (a + 1 / 2) := by
    rw [show 1 / 4 + a / 2 = s by dsimp [s]; ring]; linear_combination hdup
  have hG_s1' : Gamma (3 / 4 + a / 2) ≠ 0 := by
    rwa [show 3 / 4 + a / 2 = s + 1 / 2 by dsimp [s]; ring]
  have hG_s' : Gamma (1 / 4 + a / 2) ≠ 0 := by rwa [show 1 / 4 + a / 2 = s by dsimp [s]; ring]
  exact ⟨(eq_div_of_mul_eq hG_s1' h1).trans (by ring),
    (eq_div_of_mul_eq hG_s' h2).trans (by ring)⟩

private lemma pc_integral_half_term {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (2 * b + (2 * n : ℂ) - 1) * exp (-(t : ℂ) ^ 2 / 2) =
      (2 : ℂ) ^ (b + n - 1) * (ascPochhammer ℂ n).eval b * Gamma b := by
  have hb_ne : ∀ k : ℕ, b ≠ -k := fun k hk ↦ by
    have hre' := congrArg Complex.re hk; simp only [neg_re, natCast_re] at hre'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGn := Gamma_add_nat_div_Gamma_eq (n := n) b hb_ne
  have hG_b : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have hGn' : Gamma (b + n) = (ascPochhammer ℂ n).eval b * Gamma b := by
    field_simp [hG_b] at hGn ⊢; exact hGn
  rw [integral_Ioi_cpow_mul_exp_neg_half_sq (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]),
    show (2 * b + (2 * n : ℂ)) / 2 = b + n by ring, hGn', mul_assoc]

private lemma pc_term_alg {E G_a G_c P_s P_c nf Z N2 N4 P2_a P2_s P2_as S_pi : ℂ}
    (hG_a : G_a ≠ 0) (hN4 : N4 ≠ 0) (hP_c : P_c ≠ 0) (hnf : nf ≠ 0)
    (hP2 : P2_a * P2_s = P2_as) :
    E / G_a * (Z / (N4 * P_c * nf) * (P2_s * N2 * P_s * (S_pi * P2_a / G_c * G_a))) =
      S_pi * E * (P2_as / G_c) * (P_s / (P_c * nf) * (Z * N2 / N4)) := by
  field_simp [hG_a, hN4, hP_c, hnf]; rw [← hP2]; ring

/-- **Laplace--Gaussian integral representation** for `Complex.parabolicCylinderU`:
for all `a, z : ℂ` with `0 < (a + 1 / 2).re`,
`U_p(a, z) = exp (-z^2/4) / Gamma (a + 1/2) * ∫ t in Ioi 0, t^(a - 1/2) * exp (-t^2/2 - z*t)`. -/
theorem parabolicCylinderU_eq_integral {a : ℂ} (ha : 0 < (a + 1 / 2).re) (z : ℂ) :
    parabolicCylinderU a z =
      exp (-z ^ 2 / 4) / Gamma (a + 1 / 2) *
        ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ)) := by
  let F : ℕ → ℝ → ℂ := fun m t ↦
    ((-z) ^ m / (m ! : ℂ)) * ((t : ℂ) ^ (a + (m : ℂ) - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2))
  let bound : ℕ → ℝ → ℝ := fun m t ↦
    (‖z‖ ^ m / (m ! : ℝ)) * (t ^ (a.re + (m : ℝ) - 1 / 2) * Real.exp (-t ^ 2 / 2))
  have ha' : 0 < a.re + 1 / 2 := by simpa using ha
  have hF_meas (m : ℕ) : AEStronglyMeasurable (F m) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦ (continuousAt_const.mul
      ((continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt ht))).mul
        (by fun_prop))).continuousWithinAt) measurableSet_Ioi
  have hF_le (m : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F m t‖ ≤ bound m t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht; dsimp only [F, bound]
    have hre_sq : (-(t : ℂ) ^ 2 / 2).re = -t ^ 2 / 2 := by
      simp [Complex.div_ofNat_re, ← ofReal_pow]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_natCast, norm_mul,
      norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp,
      show (a + (m : ℂ) - 1 / 2).re = a.re + (m : ℝ) - 1 / 2 by simp, hre_sq]
  have hbound_rew : ∀ t : ℝ, 0 < t → (fun m : ℕ ↦ bound m t) = fun m ↦
      ((‖z‖ * t) ^ m / (m ! : ℝ)) * (t ^ (a.re - 1 / 2) * Real.exp (-t ^ 2 / 2)) := fun t ht ↦ by
    ext m; dsimp only [bound]; rw [mul_pow, show a.re + (m : ℝ) - 1 / 2 =
      (a.re - 1 / 2) + (m : ℝ) by ring, Real.rpow_add ht, Real.rpow_natCast]; ring
  have hbound_sum : ∀ᵐ t ∂volume.restrict (Ioi 0), Summable (fun m ↦ bound m t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hbound_rew t ht]; exact (Real.summable_pow_div_factorial (‖z‖ * t)).mul_right _
  have hbound_int : Integrable (fun t ↦ ∑' m, bound m t) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_rpow_mul_exp_neg_quad (by linarith : -1 < a.re - 1 / 2) (c := 1 / 2)
      (b := ‖z‖) (by norm_num)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hexp : (∑' m : ℕ, (‖z‖ * t) ^ m / (m ! : ℝ)) = Real.exp (‖z‖ * t) := by
      simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * t)).tsum_eq
    dsimp only; rw [hbound_rew t ht, tsum_mul_right, hexp,
      show Real.exp (‖z‖ * t) * (t ^ (a.re - 1 / 2) * Real.exp (-t ^ 2 / 2)) =
        t ^ (a.re - 1 / 2) * (Real.exp (‖z‖ * t) * Real.exp (-t ^ 2 / 2)) by ring, ← Real.exp_add]
    congr 1; rw [show -(1 / 2 : ℝ) * t ^ 2 + ‖z‖ * t = ‖z‖ * t + -t ^ 2 / 2 by ring]
  have hlim : ∀ᵐ t ∂volume.restrict (Ioi 0),
      HasSum (fun m ↦ F m t) ((t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    have hexp : HasSum (fun m : ℕ ↦ (-z * (t : ℂ)) ^ m / (m ! : ℂ)) (exp (-z * (t : ℂ))) := by
      simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-z * (t : ℂ))
    rw [show (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ)) =
        exp (-z * (t : ℂ)) * ((t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2)) by
      rw [mul_left_comm, ← exp_add]; congr 2; ring]
    refine (hexp.mul_right _).congr_fun fun m ↦ ?_; dsimp only [F]
    rw [show (t : ℂ) ^ (a + (m : ℂ) - 1 / 2) = (t : ℂ) ^ (a - 1 / 2) * (t : ℂ) ^ m by
      rw [show a + (m : ℂ) - 1 / 2 = (a - 1 / 2) + (m : ℂ) by ring,
        cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), cpow_natCast], mul_pow]; ring
  let g : ℕ → ℂ := fun m ↦ exp (-z ^ 2 / 4) / Gamma (a + 1 / 2) * ∫ t : ℝ in Ioi 0, F m t
  have hdom : HasSum g (exp (-z ^ 2 / 4) / Gamma (a + 1 / 2) *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ))) :=
    (hasSum_integral_of_dominated_convergence bound hF_meas hF_le hbound_sum hbound_int
      hlim).mul_left (exp (-z ^ 2 / 4) / Gamma (a + 1 / 2))
  let s : ℂ := a / 2 + 1 / 4
  have hG_a : Gamma (a + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hdup := pc_integral_gamma_duplication ha
  have hpoch_ne : ∀ {c : ℝ}, 0 < c → ∀ n : ℕ, (ascPochhammer ℂ n).eval (c : ℂ) ≠ 0 :=
    fun {c} hc n ↦ by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk'⟩
      exact half_add_nat_ne_zero' c hc k (by linear_combination hk')
  have heven : HasSum (fun n : ℕ ↦ g (2 * n))
      ((Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) * ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) /
        Gamma (3 / 4 + a / 2)) * kummerM s (1 / 2 : ℂ) (z ^ 2 / 2)) := by
    refine ((hasSum_kummerM s (b := (1 / 2 : ℂ)) (fun n ↦ by
        simpa using half_add_nat_ne_zero' (1 / 2) (by norm_num) n) (z ^ 2 / 2)).mul_left
      ((Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) * ((2 : ℂ) ^ (-(a / 2 + 1 / 4)) /
        Gamma (3 / 4 + a / 2)))).congr_fun fun n ↦ ?_
    have hcongr : ∫ t : ℝ in Ioi 0, F (2 * n) t = ((-z) ^ (2 * n) / ((2 * n)! : ℂ)) *
        ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (2 * s + (2 * n : ℂ) - 1) * exp (-(t : ℂ) ^ 2 / 2) := by
      dsimp only [F]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        congr 2; rw [show a + ↑(2 * n) - 1 / 2 = 2 * s + ↑(2 * n) - 1 by
          dsimp only [s]; push_cast; ring, Nat.cast_mul, Nat.cast_ofNat]
    have hp2 : (2 : ℂ) ^ (1 / 2 - a) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ (-(a / 2 + 1 / 4)) := by
      rw [← cpow_add _ _ two_ne_zero]; congr 1; dsimp [s]; ring
    have h12 : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) ≠ 0 := by
      have h := hpoch_ne (c := 1 / 2) (by norm_num) n
      rwa [ofReal_div, ofReal_one, ofReal_ofNat] at h
    dsimp only [g]
    rw [hcongr, pc_integral_half_term (by simp [s]; linarith) n, hdup.1,
      factorial_two_mul_eq_ascPochhammer, show (-z) ^ (2 * n) = (z ^ 2) ^ n by rw [pow_mul, neg_sq],
      show (2 : ℂ) ^ (s + n - 1) = (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ n by
        rw [show s + (n : ℂ) - 1 = (s - 1) + n by ring, cpow_add _ _ two_ne_zero, cpow_natCast],
      show (z ^ 2 / 2) ^ n = (z ^ 2) ^ n * (2 : ℂ) ^ n / (4 : ℂ) ^ n by
        rw [← mul_pow, ← div_pow]; congr 1; ring]
    exact pc_term_alg (E := exp (-z ^ 2 / 4)) (S_pi := (Real.sqrt π : ℂ))
      (G_c := Gamma (3 / 4 + a / 2)) (P_s := (ascPochhammer ℂ n).eval s)
      (Z := (z ^ 2) ^ n) (N2 := (2 : ℂ) ^ n) hG_a (pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0))
      h12 (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hp2
  have hodd : HasSum (fun n : ℕ ↦ g (2 * n + 1))
      (-((Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) * ((2 : ℂ) ^ (-(a / 2 - 1 / 4)) * z /
        Gamma (1 / 4 + a / 2)) * kummerM (s + 1 / 2) (3 / 2 : ℂ) (z ^ 2 / 2))) := by
    have hk := (hasSum_kummerM (s + 1 / 2) (b := (3 / 2 : ℂ)) (fun n ↦ by
        simpa using half_add_nat_ne_zero' (3 / 2) (by norm_num) n) (z ^ 2 / 2)).mul_left
      (-((Real.sqrt π : ℂ) * exp (-z ^ 2 / 4) * ((2 : ℂ) ^ (-(a / 2 - 1 / 4)) * z /
        Gamma (1 / 4 + a / 2))))
    rw [neg_mul] at hk; refine hk.congr_fun fun n ↦ ?_
    have hcongr : ∫ t : ℝ in Ioi 0, F (2 * n + 1) t = ((-z) ^ (2 * n + 1) / ((2 * n + 1)! : ℂ)) *
        ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (2 * (s + 1 / 2) + (2 * n : ℂ) - 1) *
          exp (-(t : ℂ) ^ 2 / 2) := by
      dsimp only [F]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        congr 2; rw [show a + ↑(2 * n + 1) - 1 / 2 = 2 * (s + 1 / 2) + ↑(2 * n) - 1 by
          dsimp only [s]; push_cast; ring, Nat.cast_mul, Nat.cast_ofNat]
    have hp2 : (2 : ℂ) ^ (1 / 2 - a) * (2 : ℂ) ^ (s + 1 / 2 - 1) =
        (2 : ℂ) ^ (-(a / 2 - 1 / 4)) := by
      rw [← cpow_add _ _ two_ne_zero]; congr 1; dsimp [s]; ring
    have h32 : (ascPochhammer ℂ n).eval (3 / 2 : ℂ) ≠ 0 := by
      have h := hpoch_ne (c := 3 / 2) (by norm_num) n
      rwa [ofReal_div, ofReal_ofNat, ofReal_ofNat] at h
    dsimp only [g]
    rw [hcongr, pc_integral_half_term (by simp [s]; linarith) n, hdup.2,
      factorial_two_mul_add_one_eq_ascPochhammer,
      show (-z) ^ (2 * n + 1) = -z * (z ^ 2) ^ n by rw [pow_succ, pow_mul, neg_sq]; ring,
      show (2 : ℂ) ^ (s + 1 / 2 + n - 1) = (2 : ℂ) ^ (s + 1 / 2 - 1) * (2 : ℂ) ^ n by
        rw [show s + 1 / 2 + (n : ℂ) - 1 = (s + 1 / 2 - 1) + n by ring,
          cpow_add _ _ two_ne_zero, cpow_natCast],
      show (z ^ 2 / 2) ^ n = (z ^ 2) ^ n * (2 : ℂ) ^ n / (4 : ℂ) ^ n by
        rw [← mul_pow, ← div_pow]; congr 1; ring]
    have halg := pc_term_alg (E := exp (-z ^ 2 / 4)) (S_pi := (Real.sqrt π : ℂ))
      (G_c := Gamma (1 / 4 + a / 2)) (P_s := (ascPochhammer ℂ n).eval (s + 1 / 2))
      (Z := (z ^ 2) ^ n) (N2 := (2 : ℂ) ^ n) hG_a (pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0))
      h32 (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hp2
    linear_combination -z * halg
  have hpar := (heven.even_add_odd hodd).unique hdom
  rw [parabolicCylinderU_def, show a / 2 + 3 / 4 = s + 1 / 2 by dsimp [s]; ring, ← hpar]
  dsimp only [s]; ring

private lemma pcRot_hasDerivAt_psi (a z : ℂ) (ψ r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ pcRotIntegrandAlt a z u r)
      (pcRotIntegrandAlt a z ψ r * I *
        ((a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (ψ : ℂ)) - z * (r : ℂ) * exp (I * (ψ : ℂ))))
      ψ := by
  have hψ : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 ψ := Complex.ofRealCLM.hasDerivAt
  have hE1 : HasDerivAt (fun u : ℝ ↦ I * (u : ℂ) * (a + 1 / 2)) (I * (a + 1 / 2)) ψ :=
    ((hψ.const_mul I).mul_const (a + 1 / 2)).congr_deriv (by ring)
  have hE2 : HasDerivAt (fun u : ℝ ↦ (r : ℂ) ^ 2 * exp (2 * I * (u : ℂ)) / 2)
      (I * (r : ℂ) ^ 2 * exp (2 * I * (ψ : ℂ))) ψ :=
    ((((Complex.hasDerivAt_exp _).comp ψ (by simpa using hψ.const_mul (2 * I))).const_mul
      ((r : ℂ) ^ 2)).div_const 2).congr_deriv (by ring)
  have hE3 : HasDerivAt (fun u : ℝ ↦ z * (r : ℂ) * exp (I * (u : ℂ)))
      (I * z * (r : ℂ) * exp (I * (ψ : ℂ))) ψ :=
    (((Complex.hasDerivAt_exp _).comp ψ (by simpa using hψ.const_mul I)).const_mul
      (z * (r : ℂ))).congr_deriv (by ring)
  exact (((Complex.hasDerivAt_exp _).comp ψ ((hE1.fun_sub hE2).fun_sub hE3)).const_mul
    ((r : ℂ) ^ (a - 1 / 2))).congr_deriv (by dsimp only [pcRotIntegrandAlt]; ring)

private lemma pcRot_deriv_norm_le (a z : ℂ) {psi_max : ℝ} (hmax : psi_max < Real.pi / 4)
    {ψ r : ℝ} (hr : 0 < r) (hψ : |ψ| ≤ psi_max) :
    ‖pcRotIntegrandAlt a z ψ r * I *
        ((a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (ψ : ℂ)) -
          z * (r : ℂ) * exp (I * (ψ : ℂ)))‖ ≤
      Real.exp ((Real.pi / 4) * |a.im|) *
        (‖a + 1 / 2‖ * r ^ (a.re - 1 / 2) + ‖z‖ * r ^ (a.re + 1 / 2) + r ^ (a.re + 3 / 2)) *
        Real.exp (-(Real.cos (2 * psi_max) / 2) * r ^ 2 + ‖z‖ * r) := by
  let c : ℝ := Real.cos (2 * psi_max) / 2
  have hcos_le : c ≤ Real.cos (2 * ψ) / 2 := by
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (x := |2 * ψ|) (y := 2 * psi_max)
      (abs_nonneg _) (by linarith [Real.pi_pos]) (by rw [abs_mul, abs_of_pos two_pos]; linarith)
    rw [Real.cos_abs] at hcos; dsimp only [c]; linarith
  have hG_le : ‖pcRotIntegrandAlt a z ψ r‖ ≤
      Real.exp ((Real.pi / 4) * |a.im|) * (r ^ (a.re - 1 / 2) * Real.exp (-c * r ^ 2 + ‖z‖ * r)) :=
    (pcRotIntegrandAlt_norm_le a z hr (hψ.trans_lt hmax)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r]))
        (Real.rpow_nonneg hr.le _)) (Real.exp_pos _).le)
  have hfac_le : ‖I * ((a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (ψ : ℂ)) -
      z * (r : ℂ) * exp (I * (ψ : ℂ)))‖ ≤ ‖a + 1 / 2‖ + r ^ 2 + ‖z‖ * r := by
    rw [norm_mul, norm_I, one_mul]
    have h1 : ‖(a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (ψ : ℂ))‖ ≤ ‖a + 1 / 2‖ + r ^ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr.le, show 2 * I * (ψ : ℂ) = ((2 * ψ : ℝ) : ℂ) * I by
          push_cast; ring, norm_exp_ofReal_mul_I, mul_one])
    have h2 : ‖z * (r : ℂ) * exp (I * (ψ : ℂ))‖ = ‖z‖ * r := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        show I * (ψ : ℂ) = (ψ : ℂ) * I by ring, norm_exp_ofReal_mul_I, mul_one]
    linarith [norm_sub_le ((a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (ψ : ℂ)))
      (z * (r : ℂ) * exp (I * (ψ : ℂ)))]
  have hr1 : r ^ (a.re - 1 / 2) * r = r ^ (a.re + 1 / 2) := by
    nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr]; ring_nf
  have hr2 : r ^ (a.re - 1 / 2) * r ^ 2 = r ^ (a.re + 3 / 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; ring_nf
  rw [mul_assoc, norm_mul]
  exact (mul_le_mul hG_le hfac_le (norm_nonneg _) (by positivity)).trans_eq
    (by dsimp only [c]; linear_combination Real.exp ((Real.pi / 4) * |a.im|) *
      Real.exp (-(Real.cos (2 * psi_max) / 2) * r ^ 2 + ‖z‖ * r) * (‖z‖ * hr1 + hr2))

private lemma pcRot_bound_integrable {a : ℂ} (ha : 0 < (a + 1 / 2).re) (z : ℂ) {c : ℝ}
    (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ Real.exp ((Real.pi / 4) * |a.im|) *
      (‖a + 1 / 2‖ * r ^ (a.re - 1 / 2) + ‖z‖ * r ^ (a.re + 1 / 2) + r ^ (a.re + 3 / 2)) *
      Real.exp (-c * r ^ 2 + ‖z‖ * r)) (Ioi 0) := by
  have ha' : (a + 1 / 2).re = a.re + 1 / 2 := by simp
  let E0 := Real.exp ((Real.pi / 4) * |a.im|)
  have hsum : IntegrableOn (fun r : ℝ ↦
      E0 * ‖a + 1 / 2‖ * (r ^ (a.re - 1 / 2) * Real.exp (-c * r ^ 2 + ‖z‖ * r)) +
      E0 * ‖z‖ * (r ^ (a.re + 1 / 2) * Real.exp (-c * r ^ 2 + ‖z‖ * r)) +
      E0 * (r ^ (a.re + 3 / 2) * Real.exp (-c * r ^ 2 + ‖z‖ * r))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_quad (by linarith) hc (b := ‖z‖)).const_mul
      (E0 * ‖a + 1 / 2‖)).add
      ((integrableOn_rpow_mul_exp_neg_quad (by linarith) hc (b := ‖z‖)).const_mul
        (E0 * ‖z‖)) |>.add
      ((integrableOn_rpow_mul_exp_neg_quad (by linarith) hc (b := ‖z‖)).const_mul E0)
  exact hsum.congr_fun (fun r _ ↦ by dsimp only [E0]; ring) measurableSet_Ioi

private lemma pcRot_deriv_aestronglyMeasurable (a z : ℂ) (psi : ℝ) :
    AEStronglyMeasurable (fun r : ℝ ↦ pcRotIntegrandAlt a z psi r * I *
      ((a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (psi : ℂ)) -
        z * (r : ℂ) * exp (I * (psi : ℂ)))) (volume.restrict (Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable (fun r hr ↦ by
    dsimp only [pcRotIntegrandAlt]
    exact ((((continuousAt_ofReal_cpow_const r _ (Or.inr (ne_of_gt hr))).mul
      (by fun_prop)).mul continuousAt_const).mul (by fun_prop)).continuousWithinAt)
    measurableSet_Ioi

private lemma pcRot_integral_deriv_eq_zero {a : ℂ} (ha : 0 < (a + 1 / 2).re) (z : ℂ)
    {psi0 : ℝ} (hpsi0 : |psi0| < Real.pi / 4) :
    ∫ r : ℝ in Ioi 0, pcRotIntegrandAlt a z psi0 r * I *
      ((a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (psi0 : ℂ)) -
        z * (r : ℂ) * exp (I * (psi0 : ℂ))) = 0 := by
  let G' : ℝ → ℂ := fun r ↦ pcRotIntegrandAlt a z psi0 r * I *
    ((a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (psi0 : ℂ)) - z * (r : ℂ) * exp (I * (psi0 : ℂ)))
  let H : ℝ → ℂ := fun r ↦ I * (r : ℂ) ^ (a + 1 / 2) *
    exp (I * (psi0 : ℂ) * (a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (psi0 : ℂ)) / 2 -
      z * (r : ℂ) * exp (I * (psi0 : ℂ)))
  have ha_ne : a + 1 / 2 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [zero_re] at hre; linarith
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [ofReal_zero, zero_cpow ha_ne, mul_zero, zero_mul]
  let c₀ : ℝ := Real.cos (2 * psi0) / 2
  have hc0 : 0 < c₀ := half_pos (cos_two_mul_pos_of_abs_lt hpsi0)
  have hH_norm_le : ∀ r : ℝ, 0 < r → ‖H r‖ ≤ Real.exp ((Real.pi / 4) * |a.im|) *
      (r ^ (a.re + 1 / 2) * Real.exp (-c₀ * r ^ 2 + ‖z‖ * r)) := fun r hr ↦ by
    have hrew : H r = I * (r : ℂ) * pcRotIntegrandAlt a z psi0 r := by
      dsimp only [H, pcRotIntegrandAlt]
      rw [show (r : ℂ) ^ (a + 1 / 2) = (r : ℂ) * (r : ℂ) ^ (a - 1 / 2) by
        rw [show a + 1 / 2 = 1 + (a - 1 / 2) by ring, cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'),
          cpow_one]]; ring
    rw [hrew, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hr_pow : r * r ^ (a.re - 1 / 2) = r ^ (a.re + 1 / 2) := by
      nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr]; ring_nf
    exact (mul_le_mul_of_nonneg_left (pcRotIntegrandAlt_norm_le a z hr hpsi0) hr.le).trans_eq
      (by dsimp [c₀]; rw [← hr_pow]; ring)
  have ha_re' : (a + 1 / 2).re = a.re + 1 / 2 := by simp
  have hapos : 0 < a.re + 1 / 2 := by linarith
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    let M : ℝ := Real.exp ((Real.pi / 4) * |a.im|) * Real.exp ‖z‖
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ M * r ^ (a.re + 1 / 2)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      refine (hH_norm_le r hr.1).trans ?_
      have hexp : Real.exp (-c₀ * r ^ 2 + ‖z‖ * r) ≤ Real.exp ‖z‖ :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r, hr.1, hr.2, norm_nonneg z, hc0.le])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
        (Real.rpow_nonneg hr.1.le _)) (Real.exp_pos _).le).trans_eq (by dsimp [M]; ring)
    · have hr0 := (Real.continuousAt_rpow_const 0 (a.re + 1 / 2) (Or.inr hapos.le)).tendsto
      rw [Real.zero_rpow hapos.ne'] at hr0
      simpa using (hr0.mono_left nhdsWithin_le_nhds).const_mul M
  have hH_cont : ContinuousWithinAt H (Ici 0) 0 := by
    change Tendsto H (𝓝[Ici 0] 0) (𝓝 (H 0))
    rw [hH0, show Ici (0 : ℝ) = {0} ∪ Ioi 0 by
        ext x; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
        exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl),
      nhdsWithin_union, nhdsWithin_singleton]
    exact Filter.Tendsto.sup (by rw [← hH0]; exact tendsto_pure_nhds H 0) hH_zero
  have hH_top : Tendsto H atTop (𝓝 0) := by
    let K₀ : ℝ := Real.exp ((Real.pi / 4) * |a.im|) * Real.exp ((‖z‖ + 1) ^ 2 / (4 * c₀))
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ K₀ * (r ^ (a.re + 1 / 2) * Real.exp (-r))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine (hH_norm_le r hr).trans ?_
      have hexp : Real.exp (-c₀ * r ^ 2 + ‖z‖ * r) ≤
          Real.exp ((‖z‖ + 1) ^ 2 / (4 * c₀)) * Real.exp (-r) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [neg_quad_le_linear (b := ‖z‖) (t := r) hc0])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
        (Real.rpow_nonneg hr.le _)) (Real.exp_pos _).le).trans_eq (by dsimp [K₀]; ring)
    · simpa [Real.exp_neg, div_eq_mul_inv] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a.re + 1 / 2) 1 zero_lt_one).const_mul K₀
  have hH_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt H (G' r) r := fun r hr ↦ by
    rw [mem_Ioi] at hr
    have hcp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (a + 1 / 2))
        ((a + 1 / 2) * (r : ℂ) ^ (a - 1 / 2)) r :=
      (((hasDerivAt_id (r : ℂ)).cpow_const (c := a + 1 / 2)
        (Or.inl (by simpa using hr))).comp_ofReal).congr_deriv (by
          rw [id_eq, mul_one, show a + 1 / 2 - 1 = a - 1 / 2 by ring])
    have hr_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    have hE : HasDerivAt (fun t : ℝ ↦ I * (psi0 : ℂ) * (a + 1 / 2) -
          (t : ℂ) ^ 2 * exp (2 * I * (psi0 : ℂ)) / 2 - z * (t : ℂ) * exp (I * (psi0 : ℂ)))
        (-(r : ℂ) * exp (2 * I * (psi0 : ℂ)) - z * exp (I * (psi0 : ℂ))) r :=
      (((hasDerivAt_const r _).fun_sub (((hr_d.fun_pow 2).mul_const _).div_const 2)).fun_sub
        ((hr_d.const_mul z).mul_const _)).congr_deriv (by ring)
    have hEexp : HasDerivAt (fun t : ℝ ↦ exp (I * (psi0 : ℂ) * (a + 1 / 2) -
          (t : ℂ) ^ 2 * exp (2 * I * (psi0 : ℂ)) / 2 - z * (t : ℂ) * exp (I * (psi0 : ℂ))))
        (exp (I * (psi0 : ℂ) * (a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (psi0 : ℂ)) / 2 -
          z * (r : ℂ) * exp (I * (psi0 : ℂ))) *
          (-(r : ℂ) * exp (2 * I * (psi0 : ℂ)) - z * exp (I * (psi0 : ℂ)))) r :=
      (Complex.hasDerivAt_exp _).comp r hE
    refine ((hcp.const_mul I).fun_mul hEexp).congr_deriv ?_; dsimp only [G', pcRotIntegrandAlt]
    rw [mul_assoc I, show (r : ℂ) ^ (a + 1 / 2) = (r : ℂ) * (r : ℂ) ^ (a - 1 / 2) by
      rw [show a + 1 / 2 = 1 + (a - 1 / 2) by ring, cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'),
        cpow_one]]; ring
  have hG'_int : IntegrableOn G' (Ioi 0) := by
    refine (pcRot_bound_integrable ha z hc0).mono' (pcRot_deriv_aestronglyMeasurable a z psi0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    refine (pcRot_deriv_norm_le a z hpsi0 hr le_rfl).trans_eq ?_; dsimp only [c₀]
    rw [show 2 * |psi0| = |2 * psi0| by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)],
      Real.cos_abs]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv hG'_int hH_top
  rwa [hH0, sub_self] at hftc

/-- **Rotated-ray integral invariance** for the Laplace--Gaussian integral:
for `0 < (a + 1 / 2).re` and `|psi| < π / 4`, rotating the integration ray to `r * exp (I * psi)`
leaves the integral unchanged. -/
theorem parabolicCylinderU_rotatedIntegral_eq {a : ℂ} (ha : 0 < (a + 1 / 2).re) (z : ℂ)
    {psi : ℝ} (hpsi : |psi| < Real.pi / 4) :
    ∫ r : ℝ in Ioi 0,
        ((r : ℂ) * exp (I * (psi : ℂ))) ^ (a - 1 / 2) *
          exp (-((r : ℂ) * exp (I * (psi : ℂ))) ^ 2 / 2 - z * ((r : ℂ) * exp (I * (psi : ℂ)))) *
          exp (I * (psi : ℂ)) =
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ)) := by
  let G : ℝ → ℝ → ℂ := pcRotIntegrandAlt a z
  let G' : ℝ → ℝ → ℂ := fun ψ r ↦ G ψ r * I *
    ((a + 1 / 2) - (r : ℂ) ^ 2 * exp (2 * I * (ψ : ℂ)) - z * (r : ℂ) * exp (I * (ψ : ℂ)))
  let F : ℝ → ℂ := fun ψ ↦ ∫ r : ℝ in Ioi 0, G ψ r
  have hF_deriv : ∀ psi0 ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4), HasDerivAt F 0 psi0 := by
    intro psi0 hpsi0; have hpsi0_abs : |psi0| < Real.pi / 4 := abs_lt.mpr hpsi0
    let δ : ℝ := (Real.pi / 4 - |psi0|) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hpsi0_abs)
    let psi_max : ℝ := (|psi0| + Real.pi / 4) / 2
    have hpsi_max_lt : psi_max < Real.pi / 4 := by dsimp [psi_max]; linarith
    have hc : 0 < Real.cos (2 * psi_max) / 2 := by
      rw [← abs_of_nonneg (by dsimp [psi_max]; positivity : 0 ≤ psi_max)] at hpsi_max_lt
      exact half_pos (cos_two_mul_pos_of_abs_lt hpsi_max_lt)
    have hball_abs : ∀ ψ ∈ Metric.ball psi0 δ, |ψ| ≤ psi_max := fun ψ hψ ↦ by
      have hdist : |ψ - psi0| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hψ
      have htri : |ψ| ≤ |ψ - psi0| + |psi0| := by
        simpa [sub_add_cancel] using abs_add_le (ψ - psi0) psi0
      dsimp [psi_max, δ] at hdist ⊢; linarith
    have hG_meas : ∀ᶠ ψ in 𝓝 psi0, AEStronglyMeasurable (G ψ) (volume.restrict (Ioi 0)) := by
      filter_upwards [Metric.ball_mem_nhds psi0 hδ] with ψ hψ
      exact (integrableOn_pcRotIntegrandAlt ha z ((hball_abs ψ hψ).trans_lt hpsi_max_lt)).1
    have hG'_bound : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), ∀ ψ ∈ Metric.ball psi0 δ,
        ‖G' ψ r‖ ≤ Real.exp ((Real.pi / 4) * |a.im|) *
          (‖a + 1 / 2‖ * r ^ (a.re - 1 / 2) + ‖z‖ * r ^ (a.re + 1 / 2) + r ^ (a.re + 3 / 2)) *
          Real.exp (-(Real.cos (2 * psi_max) / 2) * r ^ 2 + ‖z‖ * r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr ψ hψ
      exact pcRot_deriv_norm_le a z hpsi_max_lt hr (hball_abs ψ hψ)
    have hMain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds psi0 hδ)
      hG_meas (integrableOn_pcRotIntegrandAlt ha z hpsi0_abs)
      (pcRot_deriv_aestronglyMeasurable a z psi0) hG'_bound (pcRot_bound_integrable ha z hc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _ ψ _
          exact pcRot_hasDerivAt_psi a z ψ r)).2
    have hzero : ∫ r : ℝ in Ioi 0, G' psi0 r = 0 := pcRot_integral_deriv_eq_zero ha z hpsi0_abs
    change HasDerivAt F (∫ r : ℝ in Ioi 0, G' psi0 r) psi0 at hMain
    rwa [hzero] at hMain
  have hF_const : F psi = F 0 := by
    have hIoo : Convex ℝ (Ioo (-(Real.pi / 4)) (Real.pi / 4)) := convex_Ioo _ _
    have hnorm := hIoo.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := fun _ ↦ (0 : ℂ))
      (C := 0) (fun x hx ↦ (hF_deriv x hx).hasDerivWithinAt) (fun _ _ ↦ by simp)
      (x := (0 : ℝ)) (y := psi) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (abs_lt.mp hpsi)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    exact hnorm
  have hL : ∫ r : ℝ in Ioi 0, pcRotIntegrand a z psi r = F psi :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hr ↦ pcRotIntegrand_eq_alt a z hr hpsi
  have hR : ∫ r : ℝ in Ioi 0, pcRotIntegrand a z 0 r = F 0 :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hr ↦
      pcRotIntegrand_eq_alt a z hr (by simpa using Real.pi_pos)
  have hR0 : ∫ r : ℝ in Ioi 0, pcRotIntegrand a z 0 r =
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * (t : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [pcRotIntegrand]
  rw [← hR0, hR, ← hF_const, ← hL]; rfl

/-- **Rotated Laplace--Gaussian integral representation** for `Complex.parabolicCylinderU`:
for `0 < (a + 1 / 2).re` and `|psi| < π / 4`, `U_p(a, z)` equals `exp (-z^2/4) / Gamma (a + 1/2)`
times the integral along `r * exp (I * psi)`. -/
theorem parabolicCylinderU_eq_rotatedIntegral {a : ℂ} (ha : 0 < (a + 1 / 2).re) (z : ℂ)
    {psi : ℝ} (hpsi : |psi| < Real.pi / 4) :
    parabolicCylinderU a z =
      exp (-z ^ 2 / 4) / Gamma (a + 1 / 2) *
        ∫ r : ℝ in Ioi 0,
          ((r : ℂ) * exp (I * (psi : ℂ))) ^ (a - 1 / 2) *
            exp (-((r : ℂ) * exp (I * (psi : ℂ))) ^ 2 / 2 -
              z * ((r : ℂ) * exp (I * (psi : ℂ)))) *
            exp (I * (psi : ℂ)) := by
  rw [parabolicCylinderU_eq_integral ha z, parabolicCylinderU_rotatedIntegral_eq ha z hpsi]

end IntegralRepresentation

end Complex

end
