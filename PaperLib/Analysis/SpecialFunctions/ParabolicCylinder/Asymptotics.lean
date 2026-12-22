module

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder.Basic

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder.Integral

/-!
# Parabolic Cylinder Functions: Sectorial and Stokes-Switched Asymptotics

This module develops the all-orders large-argument asymptotic expansions of Weber's parabolic
cylinder function `Complex.parabolicCylinderU` ($U_{\mathrm{p}}(a, z)$) across all sectors of the
complex plane:

1. **Primary sectorial asymptotic expansion**: asymptotic coefficients
   `Complex.parabolicCylinderUAsympCoeff` ($P_s(a) = (-1)^s (a + 1 / 2)_{2s} / (s!\, 2^s)$),
   partial sums `Complex.parabolicCylinderUAsympSum`, uniform remainder bound
   `Complex.exists_norm_parabolicCylinderU_sub_asympSum_le`, and `Asymptotics.IsBigO` formulation
   `Complex.parabolicCylinderU_sub_asympSum_isBigO` on every closed sector
   $|\arg z| \le 3\pi / 4 - \delta$ ($0 < \delta < 3\pi / 4$) for all $a \in \mathbb{C}$ and
   $N \in \mathbb{N}$.
2. **Stokes-switched asymptotic expansions**: analytic-continuation power
   `Complex.parabolicCylinderUContPow` and the two-part Stokes-switched expansions
   `Complex.exists_parabolicCylinderU_stokes_upper` and
   `Complex.exists_parabolicCylinderU_stokes_lower` on the upper and lower Stokes sectors
   $\pi / 4 + \delta \le \pm\theta \le 5\pi / 4 - \delta$ ($0 < \delta < \pi / 2$).
3. **Concrete and sharpness witnesses**: exact termination at $a = -1 / 2$
   (`Complex.parabolicCylinderU_neg_half_asympSum_exact`), bridge to
   `TauCeti.Real.erfcAsympCoeff` and `TauCeti.Real.erfcAsympSum` at $a = 1 / 2$ on $(0, \infty)$
   (`Complex.parabolicCylinderU_half_ofReal_asymp_witness`), and negative-real-axis sharpness
   counterexample at $a = 1 / 2$ (`Complex.not_exists_primary_asymp_on_neg_real`).

## Main declarations

* `Complex.parabolicCylinderUAsympCoeff`, `Complex.parabolicCylinderUAsympCoeff_def`,
  `Complex.parabolicCylinderUAsympCoeff_zero`, `Complex.parabolicCylinderUAsympCoeff_succ`.
* `Complex.parabolicCylinderUAsympSum`, `Complex.parabolicCylinderUAsympSum_def`,
  `Complex.parabolicCylinderUAsympSum_zero`, `Complex.parabolicCylinderUAsympSum_succ`,
  `Complex.exists_norm_parabolicCylinderU_sub_asympSum_le`,
  `Complex.parabolicCylinderU_sub_asympSum_isBigO`.
* `Complex.parabolicCylinderUContPow`, `Complex.parabolicCylinderUContPow_def`,
  `Complex.parabolicCylinderUContPow_zero_theta`, `Complex.parabolicCylinderUContPow_zero_alpha`,
  `Complex.parabolicCylinderUContPow_eq_cpow`, `Complex.parabolicCylinderUContPow_add_theta`,
  `Complex.exists_parabolicCylinderU_stokes_upper`,
  `Complex.exists_parabolicCylinderU_stokes_lower`.
* `Complex.parabolicCylinderU_neg_half_asympSum_exact`,
  `Complex.parabolicCylinderUAsympCoeff_half`, `Complex.parabolicCylinderUAsympSum_half_ofReal`,
  `Complex.parabolicCylinderU_half_ofReal_asymp_witness`,
  `Complex.not_exists_primary_asymp_on_neg_real`.

## References

* Christopher J. Lustri, Ines Aniceto, Daniel J. VandenHeuvel, Scott W. McCue, *Locating complex
  singularities of Burgers' equation using exponential asymptotics and transseries*,
  arXiv:2307.10508 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Nat Real Topology

namespace Complex

section Helpers

private lemma integrableOn_rpow_mul_exp_neg_quad' {p c b : ℝ} (hp : -1 < p) (hc : 0 < c) :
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
  have hlin : -c * t ^ 2 + b * t ≤ (b + 1) ^ 2 / (4 * c) - t := by
    have hsq : 0 ≤ c * (t - (b + 1) / (2 * c)) ^ 2 := by positivity
    have hpow : c * (t - (b + 1) / (2 * c)) ^ 2 =
        c * t ^ 2 - (b + 1) * t + (b + 1) ^ 2 / (4 * c) := by field_simp [hc.ne']; ring
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin)
    (Real.rpow_nonneg ht.le _)).trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; ring)

private lemma integrableOn_rpow_mul_exp_neg_mul' {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-r * t)) (Ioi 0) := by
  have hG : IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-u)) (Ioi 0) :=
    (Real.GammaIntegral_convergent (by linarith : 0 < p + 1)).congr_fun
      (fun _ _ ↦ by ring_nf) measurableSet_Ioi
  have hcomp : IntegrableOn (fun t : ℝ ↦ (r * t) ^ p * Real.exp (-(r * t))) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ ↦ u ^ p * Real.exp (-u))
      (c := 0) hr).mpr (by simpa using hG)
  have hmul : IntegrableOn (fun t : ℝ ↦ r ^ (-p) * ((r * t) ^ p * Real.exp (-(r * t))))
      (Ioi 0) := hcomp.const_mul (r ^ (-p))
  refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at ht; dsimp only
  rw [Real.mul_rpow hr.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, one_mul, neg_mul]

private lemma integral_Ioi_rpow_mul_exp_neg_mul {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    ∫ t : ℝ in Ioi 0, t ^ p * Real.exp (-r * t) = r ^ (-(p + 1)) * Real.Gamma (p + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := r) (by linarith) hr
  have hc : ∫ t : ℝ in Ioi 0, t ^ p * Real.exp (-r * t) =
      ∫ t : ℝ in Ioi 0, t ^ (p + 1 - 1) * Real.exp (-(r * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [add_sub_cancel_right, neg_mul]
  rw [hc, h, one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]

private lemma cpow_ofReal_mul_exp_I_eq' {r psi : ℝ} (hr : 0 < r) (h1 : -Real.pi < psi)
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

private lemma cpow_mul_exp_I_eq {z : ℂ} (hz : z ≠ 0) {psi : ℝ}
    (h1 : -Real.pi < z.arg + psi) (h2 : z.arg + psi ≤ Real.pi) (α : ℂ) :
    (z * exp (I * (psi : ℂ))) ^ α = z ^ α * exp (I * α * (psi : ℂ)) := by
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz_polar : z = (‖z‖ : ℂ) * exp (I * (z.arg : ℂ)) := by simp [mul_comm I]
  have hw_polar : z * exp (I * (psi : ℂ)) = (‖z‖ : ℂ) * exp (I * ((z.arg + psi : ℝ) : ℂ)) := by
    conv_lhs => rw [hz_polar]
    rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
  rw [hw_polar, cpow_ofReal_mul_exp_I_eq' hz_norm h1 h2 α]
  conv_rhs => rw [hz_polar]
  rw [cpow_ofReal_mul_exp_I_eq' hz_norm (neg_pi_lt_arg z) (arg_le_pi z) α,
    mul_assoc ((‖z‖ : ℂ) ^ α), ← exp_add]
  congr 2; rw [ofReal_add]; ring

private lemma norm_and_arg_ofReal_mul_exp_I {r psi : ℝ} (hr : 0 < r)
    (hpsi : psi ∈ Ioc (-Real.pi) Real.pi) :
    ‖(r : ℂ) * exp (I * (psi : ℂ))‖ = r ∧ ((r : ℂ) * exp (I * (psi : ℂ))).arg = psi :=
  ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      show I * (psi : ℂ) = (psi : ℂ) * I by ring, norm_exp_ofReal_mul_I, mul_one],
   by rw [show (r : ℂ) * exp (I * (psi : ℂ)) = (r : ℂ) * (cos (psi : ℂ) + sin (psi : ℂ) * I) by
      rw [← exp_mul_I, mul_comm I]]; exact arg_mul_cos_add_sin_mul_I hr hpsi⟩

private lemma norm_exp_I_mul_add_half_le (a : ℂ) {psi : ℝ} (hpsi : |psi| < Real.pi / 4) :
    ‖exp (I * (psi : ℂ) * (a + 1 / 2))‖ ≤ Real.exp ((Real.pi / 4) * |a.im|) := by
  rw [Complex.norm_exp, show (I * (psi : ℂ) * (a + 1 / 2)).re = -psi * a.im by
    simp [Complex.mul_re], Real.exp_le_exp]
  exact (le_abs_self _).trans (by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hpsi.le (abs_nonneg _))

private lemma pc_zeta_norm (r psi : ℝ) :
    ‖((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ))‖ = r ^ 2 / 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show 2 * I * (psi : ℂ) = ((2 * psi : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one]

private lemma pc_zeta_re_nonneg {r psi : ℝ} (hcos : 0 ≤ Real.cos (2 * psi)) :
    0 ≤ (((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ))).re := by
  rw [show 2 * I * (psi : ℂ) = ((2 * psi : ℝ) : ℂ) * I by push_cast; ring,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
  exact mul_nonneg (by positivity) hcos

private lemma norm_exp_neg_sub_sum_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) (N : ℕ) :
    ‖exp (-ζ) - ∑ s ∈ Finset.range N, (-ζ) ^ s / (s ! : ℂ)‖ ≤ ‖ζ‖ ^ N / (N ! : ℝ) := by
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Complex.norm_exp, neg_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hζ)
  | succ m =>
    let u : ℝ → ℂ := fun θ ↦ ((1 - θ : ℝ) : ℂ) * (-ζ)
    let T : ℝ → ℂ := fun θ ↦
      (∑ s ∈ Finset.range (m + 1), u θ ^ s / (s ! : ℂ)) * exp (-(θ : ℂ) * ζ)
    let R : ℝ → ℂ := fun θ ↦
      ((((1 - θ) ^ m / (m ! : ℝ) : ℝ) : ℂ)) * (-ζ) ^ (m + 1) * exp (-(θ : ℂ) * ζ)
    have hu : ∀ θ : ℝ, HasDerivAt u ζ θ := fun θ ↦
      ((by simpa using ((hasDerivAt_id θ).const_sub 1).ofReal_comp :
        HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (-1) θ).mul_const (-ζ)).congr_deriv (by ring)
    have hT : ∀ θ : ℝ, HasDerivAt T (R θ) θ := fun θ ↦ by
      have hs : ∀ s ∈ Finset.range (m + 1), HasDerivAt (fun t : ℝ ↦ u t ^ s / (s ! : ℂ))
          (if s = 0 then 0 else u θ ^ (s - 1) / ((s - 1)! : ℂ) * ζ) θ := fun s _ ↦ by
        cases s with
        | zero => simpa using hasDerivAt_const θ (1 : ℂ)
        | succ k =>
          refine (((hu θ).pow (k + 1)).div_const _).congr_deriv ?_
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
            Nat.cast_ne_zero.mpr k.factorial_ne_zero]
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ s ∈ Finset.range (m + 1), u t ^ s / (s ! : ℂ))
          (∑ k ∈ Finset.range m, u θ ^ k / (k ! : ℂ) * ζ) θ := by
        refine (HasDerivAt.fun_sum hs).congr_deriv ?_; rw [Finset.sum_range_succ']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, add_zero]
      have hexp : HasDerivAt (fun t : ℝ ↦ exp (-(t : ℂ) * ζ)) (-ζ * exp (-(θ : ℂ) * ζ)) θ :=
        ((Complex.hasDerivAt_exp _).comp θ (by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).neg.mul_const ζ)).congr_deriv
          (by ring)
      refine (hsum.fun_mul hexp).congr_deriv ?_
      rw [Finset.sum_range_succ (fun s ↦ u θ ^ s / (s ! : ℂ)) m, ← Finset.sum_mul]
      dsimp only [R, u]; rw [mul_pow, pow_succ (-ζ) m]; push_cast; ring
    have hR : Continuous R := by dsimp only [R]; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun θ _ ↦ hT θ) (hR.intervalIntegrable 0 1)
    have hT1 : T 1 = exp (-ζ) := by
      have h1 : ∑ s ∈ Finset.range (m + 1), u 1 ^ s / (s ! : ℂ) = 1 := by
        rw [Finset.sum_range_succ']; simp [u]
      simp only [T, h1, one_mul, ofReal_one, neg_mul]
    rw [hT1, show T 0 = ∑ s ∈ Finset.range (m + 1), (-ζ) ^ s / (s ! : ℂ) by simp [T, u]] at hftc
    rw [← hftc]
    have hle : ∀ θ ∈ Icc (0 : ℝ) 1, ‖R θ‖ ≤ ((1 - θ) ^ m / (m ! : ℝ)) * ‖ζ‖ ^ (m + 1) := by
      intro θ hθ
      have h1θ : 0 ≤ (1 - θ) ^ m / (m ! : ℝ) := by
        have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2; positivity
      have hexp : ‖exp (-(θ : ℂ) * ζ)‖ ≤ 1 := by
        rw [Complex.norm_exp, show (-(θ : ℂ) * ζ).re = -(θ * ζ.re) by simp, Real.exp_le_one_iff]
        nlinarith [hθ.1, hζ]
      dsimp only [R]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1θ, norm_pow, norm_neg]
      exact mul_le_of_le_one_right (mul_nonneg h1θ (pow_nonneg (norm_nonneg _) _)) hexp
    refine ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hR.norm.intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun θ : ℝ ↦
          ((1 - θ) ^ m / (m ! : ℝ)) * ‖ζ‖ ^ (m + 1)).intervalIntegrable 0 1) hle)).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ m) 1, sub_zero, sub_self,
      integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, one_pow, Nat.factorial_succ,
      Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m),
      Nat.cast_ne_zero.mpr m.factorial_ne_zero]; push_cast; ring

end Helpers

/-! ### Section 1: Primary Sectorial Asymptotic Expansion -/

section SectorialAsymptotics

/-- The `s`-th asymptotic coefficient in the large-argument expansion of
`Complex.parabolicCylinderU`: `P_s(a) = (-1)^s * (a + 1 / 2)_{2s} / (s! * 2^s)`. -/
def parabolicCylinderUAsympCoeff (a : ℂ) (s : ℕ) : ℂ :=
  (-1 : ℂ) ^ s * (ascPochhammer ℂ (2 * s)).eval (a + 1 / 2) / ((s ! : ℂ) * (2 : ℂ) ^ s)

/-- Defining formula for `Complex.parabolicCylinderUAsympCoeff`. -/
theorem parabolicCylinderUAsympCoeff_def (a : ℂ) (s : ℕ) :
    parabolicCylinderUAsympCoeff a s =
      (-1 : ℂ) ^ s * (ascPochhammer ℂ (2 * s)).eval (a + 1 / 2) / ((s ! : ℂ) * (2 : ℂ) ^ s) :=
  rfl

/-- At `s = 0`, `parabolicCylinderUAsympCoeff a 0 = 1`. -/
@[simp, grind =]
theorem parabolicCylinderUAsympCoeff_zero (a : ℂ) : parabolicCylinderUAsympCoeff a 0 = 1 := by
  simp [parabolicCylinderUAsympCoeff_def]

/-- Step recurrence for `Complex.parabolicCylinderUAsympCoeff`. -/
theorem parabolicCylinderUAsympCoeff_succ (a : ℂ) (s : ℕ) :
    parabolicCylinderUAsympCoeff a (s + 1) =
      -((a + 2 * (s : ℂ) + 1 / 2) * (a + 2 * (s : ℂ) + 3 / 2) / (2 * ((s : ℂ) + 1))) *
        parabolicCylinderUAsympCoeff a s := by
  rw [parabolicCylinderUAsympCoeff_def, parabolicCylinderUAsympCoeff_def,
    show 2 * (s + 1) = (2 * s + 1) + 1 by omega, ascPochhammer_succ_eval,
    ascPochhammer_succ_eval, pow_succ (-1 : ℂ) s, pow_succ (2 : ℂ) s, Nat.factorial_succ,
    Nat.cast_mul]
  set P := (ascPochhammer ℂ (2 * s)).eval (a + 1 / 2)
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s), Nat.cast_ne_zero.mpr s.factorial_ne_zero,
    pow_ne_zero s (two_ne_zero : (2 : ℂ) ≠ 0)]
  ring

private lemma parabolicCylinderUAsympCoeff_recurrence (b : ℂ) (s : ℕ) :
    parabolicCylinderUAsympCoeff b (s + 1) +
      (b + 1 / 2) * parabolicCylinderUAsympCoeff (b + 1) s =
      parabolicCylinderUAsympCoeff (b - 1) (s + 1) := by
  rw [parabolicCylinderUAsympCoeff_def b, parabolicCylinderUAsympCoeff_def (b + 1),
    parabolicCylinderUAsympCoeff_def (b - 1)]
  set A := (ascPochhammer ℂ (2 * s + 1)).eval (b + 1 / 2)
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  have hL : (ascPochhammer ℂ (2 * (s + 1))).eval (b + 1 / 2) = A * (b + 2 * (s : ℂ) + 3 / 2) := by
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, ascPochhammer_succ_eval]
    dsimp only [A]; push_cast; ring_nf
  have hM : (ascPochhammer ℂ (2 * s)).eval (b + 1 + 1 / 2) * (b + 1 / 2) = A := by
    have hev := congrArg (eval (b + 1 / 2)) (ascPochhammer_succ_left ℂ (2 * s))
    rw [eval_mul, eval_X, h1, ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_one,
      show b + 1 / 2 + 1 = b + 1 + 1 / 2 by ring] at hev
    dsimp only [A]; linear_combination -hev
  have hR : (ascPochhammer ℂ (2 * (s + 1))).eval (b - 1 + 1 / 2) = (b - 1 / 2) * A := by
    have hev := congrArg (eval (b - 1 + 1 / 2)) (ascPochhammer_succ_left ℂ (2 * s + 1))
    rw [eval_mul, eval_X, h1, ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_one,
      show b - 1 + 1 / 2 + 1 = b + 1 / 2 by ring,
      show b - 1 + 1 / 2 = b - 1 / 2 by ring] at hev
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, show b - 1 + 1 / 2 = b - 1 / 2 by ring]
    exact hev
  rw [hL, hR, show (b + 1 / 2) * ((-1 : ℂ) ^ s * (ascPochhammer ℂ (2 * s)).eval (b + 1 + 1 / 2) /
      ((s ! : ℂ) * (2 : ℂ) ^ s)) = (-1 : ℂ) ^ s * A / ((s ! : ℂ) * (2 : ℂ) ^ s) by
      rw [← hM]; ring, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℂ) s, pow_succ (2 : ℂ) s]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s), Nat.cast_ne_zero.mpr s.factorial_ne_zero,
    pow_ne_zero s (two_ne_zero : (2 : ℂ) ≠ 0)]
  ring

/-- The `N`-term primary asymptotic partial sum for `Complex.parabolicCylinderU`:
`exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2) * ∑ s ∈ range N, P_s(a) / z ^ (2 * s)`. -/
def parabolicCylinderUAsympSum (a z : ℂ) (N : ℕ) : ℂ :=
  exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2) *
    ∑ s ∈ Finset.range N, parabolicCylinderUAsympCoeff a s / z ^ (2 * s)

/-- Defining formula for `Complex.parabolicCylinderUAsympSum`. -/
theorem parabolicCylinderUAsympSum_def (a z : ℂ) (N : ℕ) :
    parabolicCylinderUAsympSum a z N =
      exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2) *
        ∑ s ∈ Finset.range N, parabolicCylinderUAsympCoeff a s / z ^ (2 * s) :=
  rfl

/-- The zero-term asymptotic partial sum vanishes identically. -/
@[simp, grind =]
theorem parabolicCylinderUAsympSum_zero (a z : ℂ) : parabolicCylinderUAsympSum a z 0 = 0 := by
  simp [parabolicCylinderUAsympSum_def]

/-- Step recurrence for `Complex.parabolicCylinderUAsympSum`. -/
theorem parabolicCylinderUAsympSum_succ (a z : ℂ) (N : ℕ) :
    parabolicCylinderUAsympSum a z (N + 1) =
      parabolicCylinderUAsympSum a z N +
        exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2) *
          (parabolicCylinderUAsympCoeff a N / z ^ (2 * N)) := by
  simp only [parabolicCylinderUAsympSum_def, Finset.sum_range_succ, mul_add]

private lemma parabolicCylinderUAsympSum_sub_one_eq (b : ℂ) {z : ℂ} (hz : z ≠ 0) (M : ℕ) :
    z * parabolicCylinderUAsympSum b z (M + 1) +
      (b + 1 / 2) * parabolicCylinderUAsympSum (b + 1) z M =
      parabolicCylinderUAsympSum (b - 1) z (M + 1) := by
  rw [parabolicCylinderUAsympSum_def, parabolicCylinderUAsympSum_def,
    parabolicCylinderUAsympSum_def]
  have hz_b : z * z ^ (-b - 1 / 2) = z ^ (-(b - 1) - 1 / 2) := by
    nth_rw 1 [← cpow_one z]; rw [← cpow_add _ _ hz]; congr 1; ring
  have hz_b1 : z ^ (-(b + 1) - 1 / 2) = z ^ (-(b - 1) - 1 / 2) / z ^ 2 := by
    rw [show -(b + 1) - 1 / 2 = (-(b - 1) - 1 / 2) - 2 by ring, cpow_sub _ _ hz, cpow_two]
  rw [show z * (exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2) *
        ∑ s ∈ Finset.range (M + 1), parabolicCylinderUAsympCoeff b s / z ^ (2 * s)) =
      exp (-z ^ 2 / 4) * z ^ (-(b - 1) - 1 / 2) *
        ∑ s ∈ Finset.range (M + 1), parabolicCylinderUAsympCoeff b s / z ^ (2 * s) by
      rw [← hz_b]; ring,
    show (b + 1 / 2) * (exp (-z ^ 2 / 4) * z ^ (-(b + 1) - 1 / 2) *
        ∑ s ∈ Finset.range M, parabolicCylinderUAsympCoeff (b + 1) s / z ^ (2 * s)) =
      exp (-z ^ 2 / 4) * z ^ (-(b - 1) - 1 / 2) *
        ∑ s ∈ Finset.range M,
          ((b + 1 / 2) * parabolicCylinderUAsympCoeff (b + 1) s / z ^ (2 * (s + 1))) by
      rw [hz_b1, show (b + 1 / 2) * (exp (-z ^ 2 / 4) * (z ^ (-(b - 1) - 1 / 2) / z ^ 2) *
          ∑ s ∈ Finset.range M, parabolicCylinderUAsympCoeff (b + 1) s / z ^ (2 * s)) =
          exp (-z ^ 2 / 4) * z ^ (-(b - 1) - 1 / 2) * ((b + 1 / 2) / z ^ 2 *
            ∑ s ∈ Finset.range M, parabolicCylinderUAsympCoeff (b + 1) s / z ^ (2 * s)) by ring,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; ring, ← mul_add]
  congr 1
  rw [Finset.sum_range_succ' (fun s ↦ parabolicCylinderUAsympCoeff b s / z ^ (2 * s)) M,
    Finset.sum_range_succ' (fun s ↦ parabolicCylinderUAsympCoeff (b - 1) s / z ^ (2 * s)) M,
    parabolicCylinderUAsympCoeff_zero, parabolicCylinderUAsympCoeff_zero, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
    rw [← add_div, parabolicCylinderUAsympCoeff_recurrence]

private def pcRotRayIntegrand (a z : ℂ) (psi r : ℝ) : ℂ :=
  ((r : ℂ) * exp (I * (psi : ℂ))) ^ (a - 1 / 2) *
    exp (-((r : ℂ) * exp (I * (psi : ℂ))) ^ 2 / 2 - z * ((r : ℂ) * exp (I * (psi : ℂ)))) *
    exp (I * (psi : ℂ))

private lemma pcRotRayIntegrand_eq_split (a z : ℂ) {psi r : ℝ} (hr : 0 < r)
    (hpsi : |psi| < Real.pi / 4) :
    pcRotRayIntegrand a z psi r =
      (r : ℂ) ^ (a - 1 / 2) * exp (I * (psi : ℂ) * (a + 1 / 2)) *
        exp (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))) *
        exp (-(z * exp (I * (psi : ℂ))) * (r : ℂ)) := by
  have hπ : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hpsi_abs := abs_lt.mp hpsi
  dsimp only [pcRotRayIntegrand]
  rw [cpow_ofReal_mul_exp_I_eq' hr (by linarith) (by linarith) (a - 1 / 2), mul_pow,
    ← exp_natCast_mul,
    show (r : ℂ) ^ (a - 1 / 2) * exp (I * (a - 1 / 2) * (psi : ℂ)) *
        exp (-((r : ℂ) ^ 2 * exp (↑(2 : ℕ) * (I * (psi : ℂ)))) / 2 -
          z * ((r : ℂ) * exp (I * (psi : ℂ)))) * exp (I * (psi : ℂ)) =
      (r : ℂ) ^ (a - 1 / 2) * ((exp (I * (a - 1 / 2) * (psi : ℂ)) * exp (I * (psi : ℂ))) *
        exp (-((r : ℂ) ^ 2 * exp (↑(2 : ℕ) * (I * (psi : ℂ)))) / 2 -
          z * ((r : ℂ) * exp (I * (psi : ℂ))))) by ring,
    mul_assoc ((r : ℂ) ^ (a - 1 / 2)), mul_assoc ((r : ℂ) ^ (a - 1 / 2)),
    ← exp_add, ← exp_add, ← exp_add, ← exp_add]
  rw [Nat.cast_ofNat, ofReal_div, ofReal_pow, ofReal_ofNat,
    show (2 : ℂ) * I * (psi : ℂ) = 2 * (I * (psi : ℂ)) by ring]
  congr 1; congr 1; ring

private lemma integrableOn_pcRotRayIntegrand {a : ℂ} (ha : 0 < (a + 1 / 2).re) (z : ℂ)
    {psi : ℝ} (hpsi : |psi| < Real.pi / 4) :
    IntegrableOn (pcRotRayIntegrand a z psi) (Ioi 0) := by
  let split : ℝ → ℂ := fun r ↦ (r : ℂ) ^ (a - 1 / 2) * exp (I * (psi : ℂ) * (a + 1 / 2)) *
    exp (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))) *
    exp (-(z * exp (I * (psi : ℂ))) * (r : ℂ))
  have hmeas : AEStronglyMeasurable (pcRotRayIntegrand a z psi) (volume.restrict (Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable (f := split) (fun r hr ↦
      ((((continuousAt_ofReal_cpow_const r _ (Or.inr (ne_of_gt hr))).mul continuousAt_const).mul
        (by fun_prop)).mul (by fun_prop)).continuousWithinAt) measurableSet_Ioi).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          exact (pcRotRayIntegrand_eq_split a z hr hpsi).symm)
  have ha' : (a + 1 / 2).re = a.re + 1 / 2 := by simp
  have hc_pos : 0 < Real.cos (2 * psi) / 2 := half_pos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp hpsi).1], by linarith [(abs_lt.mp hpsi).2]⟩)
  refine ((integrableOn_rpow_mul_exp_neg_quad' (by linarith : -1 < a.re - 1 / 2) hc_pos
    (b := ‖z‖)).const_mul (Real.exp ((Real.pi / 4) * |a.im|))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [mem_Ioi] at hr; rw [pcRotRayIntegrand_eq_split a z hr hpsi]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
    show (a - 1 / 2).re = a.re - 1 / 2 by simp,
    Complex.norm_exp (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))),
    Complex.norm_exp (-(z * exp (I * (psi : ℂ))) * (r : ℂ))]
  have h1 := norm_exp_I_mul_add_half_le a hpsi
  have h2 : (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))).re =
      -(Real.cos (2 * psi) / 2) * r ^ 2 := by
    rw [neg_re, show 2 * I * (psi : ℂ) = ((2 * psi : ℝ) : ℂ) * I by push_cast; ring,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]; ring
  have h3 : (-(z * exp (I * (psi : ℂ))) * (r : ℂ)).re ≤ ‖z‖ * r := by
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, show I * (psi : ℂ) = (psi : ℂ) * I by ring,
        norm_exp_ofReal_mul_I, mul_one]))) hr.le
  rw [h2]
  calc r ^ (a.re - 1 / 2) * ‖exp (I * (psi : ℂ) * (a + 1 / 2))‖ *
          Real.exp (-(Real.cos (2 * psi) / 2) * r ^ 2) *
          Real.exp ((-(z * exp (I * (psi : ℂ))) * (r : ℂ)).re)
      ≤ r ^ (a.re - 1 / 2) * Real.exp ((Real.pi / 4) * |a.im|) *
          Real.exp (-(Real.cos (2 * psi) / 2) * r ^ 2) * Real.exp (‖z‖ * r) := by
        gcongr
    _ = Real.exp ((Real.pi / 4) * |a.im|) * (r ^ (a.re - 1 / 2) *
          (Real.exp (-(Real.cos (2 * psi) / 2) * r ^ 2) * Real.exp (‖z‖ * r))) := by ring
    _ = Real.exp ((Real.pi / 4) * |a.im|) * (r ^ (a.re - 1 / 2) *
          Real.exp (-(Real.cos (2 * psi) / 2) * r ^ 2 + ‖z‖ * r)) := by rw [← Real.exp_add]

private lemma pcRot_term_integrable_and_val {a z w : ℂ} (ha : 0 < (a + 1 / 2).re)
    (hz : z ≠ 0) {psi : ℝ} (hpsi : |psi| < Real.pi / 4) (hzpsi : |z.arg + psi| < Real.pi / 2)
    (hw_pos : 0 < w.re) (s : ℕ) :
    let ζ : ℝ → ℂ := fun r ↦ ((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ))
    let term : ℝ → ℂ := fun r ↦ (r : ℂ) ^ (a - 1 / 2) * exp (I * (psi : ℂ) * (a + 1 / 2)) *
      ((-ζ r) ^ s / (s ! : ℂ)) * exp (-w * (r : ℂ))
    IntegrableOn term (Ioi 0) ∧
      (w = z * exp (I * (psi : ℂ)) →
        exp (-z ^ 2 / 4) / Gamma (a + 1 / 2) * ∫ r : ℝ in Ioi 0, term r =
          exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2) *
            (parabolicCylinderUAsympCoeff a s / z ^ (2 * s))) := by
  intro ζ term
  have ha_re' : (a + 1 / 2).re = a.re + 1 / 2 := by simp
  have ha_nat : ∀ k : ℕ, a + 1 / 2 ≠ -k := fun k hk ↦ by
    have hre := congrArg Complex.re hk; simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint : IntegrableOn term (Ioi 0) := by
    have hmeas : AEStronglyMeasurable term (volume.restrict (Ioi 0)) :=
      ContinuousOn.aestronglyMeasurable (fun r hr ↦
        ((((continuousAt_ofReal_cpow_const r _ (Or.inr (ne_of_gt hr))).mul
          continuousAt_const).mul (by fun_prop)).mul (by fun_prop)).continuousWithinAt)
        measurableSet_Ioi
    let K : ℝ := Real.exp ((Real.pi / 4) * |a.im|) / ((2 : ℝ) ^ s * (s ! : ℝ))
    refine ((integrableOn_rpow_mul_exp_neg_mul'
      (by linarith [Nat.cast_nonneg (α := ℝ) s] : -1 < a.re + 2 * (s : ℝ) - 1 / 2)
      hw_pos).const_mul K).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    have hζ_norm : ‖(-ζ r) ^ s / (s ! : ℂ)‖ = r ^ (2 * s) / ((2 : ℝ) ^ s * (s ! : ℝ)) := by
      dsimp only [ζ]; rw [norm_div, norm_pow, norm_neg, pc_zeta_norm, norm_natCast, div_pow,
        ← pow_mul]; ring
    have hr_pow : r ^ (a.re - 1 / 2) * r ^ (2 * s) = r ^ (a.re + 2 * (s : ℝ) - 1 / 2) := by
      rw [← Real.rpow_natCast r (2 * s), ← Real.rpow_add hr]; congr 1; push_cast; ring
    have hexp_w : ‖exp (-w * (r : ℂ))‖ = Real.exp (-w.re * r) := by rw [Complex.norm_exp]; simp
    dsimp only [term, K]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
      show (a - 1 / 2).re = a.re - 1 / 2 by simp, hζ_norm, hexp_w]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_exp_I_mul_add_half_le a hpsi) (Real.rpow_nonneg hr.le _))
      (by positivity : 0 ≤ r ^ (2 * s) / ((2 : ℝ) ^ s * (s ! : ℝ)))) (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc (r ^ (a.re - 1 / 2)), mul_comm (Real.exp ((Real.pi / 4) * |a.im|)),
        ← mul_assoc (r ^ (a.re - 1 / 2)), mul_div_assoc', hr_pow]; ring)
  refine ⟨hint, fun hw ↦ ?_⟩
  have hL := Complex.integral_Ioi_cpow_mul_exp_neg_mul
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) s] : 0 < (a + 2 * (s : ℂ) + 1 / 2).re) hw_pos
  have hcongr : ∫ r : ℝ in Ioi 0, term r = ((-1 : ℂ) ^ s / ((s ! : ℂ) * (2 : ℂ) ^ s) *
      exp (I * (psi : ℂ) * (a + 2 * (s : ℂ) + 1 / 2))) *
      ∫ r : ℝ in Ioi 0, (r : ℂ) ^ (a + 2 * (s : ℂ) + 1 / 2 - 1) * exp (-w * (r : ℂ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr; dsimp only [term, ζ]
    rw [show (r : ℂ) ^ (a + 2 * (s : ℂ) + 1 / 2 - 1) = (r : ℂ) ^ (a - 1 / 2) * (r : ℂ) ^ (2 * s)
        by rw [show a + 2 * (s : ℂ) + 1 / 2 - 1 = (a - 1 / 2) + ((2 * s : ℕ) : ℂ) by
          push_cast; ring, cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'), cpow_natCast],
      show (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))) ^ s =
        (-1 : ℂ) ^ s * ((r : ℂ) ^ (2 * s) / (2 : ℂ) ^ s) * exp (2 * I * (psi : ℂ)) ^ s by
        rw [show -(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ))) =
          (-1 : ℂ) * ((r : ℂ) ^ 2 / (2 : ℂ)) * exp (2 * I * (psi : ℂ)) by push_cast; ring,
          mul_pow, mul_pow, div_pow, ← pow_mul],
      show exp (I * (psi : ℂ) * (a + 2 * (s : ℂ) + 1 / 2)) =
        exp (I * (psi : ℂ) * (a + 1 / 2)) * exp (2 * I * (psi : ℂ)) ^ s by
        rw [← exp_natCast_mul, ← exp_add]; congr 1; ring]; ring
  have hw_pow : w ^ (-(a + 2 * (s : ℂ) + 1 / 2)) =
      z ^ (-(a + 2 * (s : ℂ) + 1 / 2)) * exp (-I * (psi : ℂ) * (a + 2 * (s : ℂ) + 1 / 2)) := by
    have hzpsi_abs := abs_lt.mp hzpsi
    rw [hw, cpow_mul_exp_I_eq hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (-(a + 2 * (s : ℂ) + 1 / 2))]; congr 2; ring
  have hexp_cancel : exp (I * (psi : ℂ) * (a + 2 * (s : ℂ) + 1 / 2)) *
      exp (-I * (psi : ℂ) * (a + 2 * (s : ℂ) + 1 / 2)) = 1 := by rw [← exp_add]; simp
  have hz_pow : z ^ (-(a + 2 * (s : ℂ) + 1 / 2)) = z ^ (-a - 1 / 2) / z ^ (2 * s) := by
    rw [show -(a + 2 * (s : ℂ) + 1 / 2) = (-a - 1 / 2) - ((2 * s : ℕ) : ℂ) by
      push_cast; ring, cpow_sub _ _ hz, cpow_natCast]
  have hpoch := Gamma_add_nat_div_Gamma_eq (n := 2 * s) (a + 1 / 2) ha_nat
  rw [Nat.cast_mul, Nat.cast_ofNat, show a + 1 / 2 + 2 * (s : ℂ) = a + 2 * (s : ℂ) + 1 / 2 by
    ring] at hpoch
  rw [hcongr, hL, hw_pow, hz_pow, parabolicCylinderUAsympCoeff_def, ← hpoch]
  calc _ = exp (-z ^ 2 / 4) * (z ^ (-a - 1 / 2) / z ^ (2 * s)) *
          (exp (I * (psi : ℂ) * (a + 2 * (s : ℂ) + 1 / 2)) *
            exp (-I * (psi : ℂ) * (a + 2 * (s : ℂ) + 1 / 2))) *
          ((-1 : ℂ) ^ s * (Gamma (a + 2 * (s : ℂ) + 1 / 2) / Gamma (a + 1 / 2)) /
            ((s ! : ℂ) * (2 : ℂ) ^ s)) := by ring
    _ = _ := by rw [hexp_cancel, mul_one]; ring

private lemma pcRot_rem_norm_le {a z w : ℂ} (ha : 0 < (a + 1 / 2).re) (hz : z ≠ 0) (N : ℕ)
    {psi c : ℝ} (hc_pos : 0 < c) (hpsi : |psi| < Real.pi / 4) (hcos : c ≤ Real.cos (2 * psi))
    (hw_re : c * ‖z‖ ≤ w.re) (hrem_int : IntegrableOn (fun r : ℝ ↦
      (r : ℂ) ^ (a - 1 / 2) * exp (I * (psi : ℂ) * (a + 1 / 2)) *
        (exp (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))) -
          ∑ s ∈ Finset.range N, (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))) ^ s /
            (s ! : ℂ)) * exp (-w * (r : ℂ))) (Ioi 0)) :
    ‖∫ r : ℝ in Ioi 0, (r : ℂ) ^ (a - 1 / 2) * exp (I * (psi : ℂ) * (a + 1 / 2)) *
        (exp (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))) -
          ∑ s ∈ Finset.range N, (-(((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ)))) ^ s /
            (s ! : ℂ)) * exp (-w * (r : ℂ))‖ ≤
      (Real.exp ((Real.pi / 4) * |a.im|) / ((2 : ℝ) ^ N * (N ! : ℝ))) *
        (c ^ (-(a.re + 2 * (N : ℝ) + 1 / 2)) * Real.Gamma (a.re + 2 * (N : ℝ) + 1 / 2)) *
        ‖z‖ ^ (-(a.re + 2 * (N : ℝ) + 1 / 2)) := by
  have ha' : (a + 1 / 2).re = a.re + 1 / 2 := by simp
  have hp_rem : -1 < a.re + 2 * (N : ℝ) - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  let K_rem : ℝ := Real.exp ((Real.pi / 4) * |a.im|) / ((2 : ℝ) ^ N * (N ! : ℝ))
  have hdom : IntegrableOn (fun r : ℝ ↦
      K_rem * (r ^ (a.re + 2 * (N : ℝ) - 1 / 2) * Real.exp (-(c * ‖z‖) * r))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul' hp_rem (mul_pos hc_pos (norm_pos_iff.mpr hz))).const_mul _
  refine ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae hrem_int.norm hdom ?_)).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; rw [mem_Ioi] at hr
    have htay := (norm_exp_neg_sub_sum_le (pc_zeta_re_nonneg (r := r) (le_trans hc_pos.le hcos))
      N).trans_eq (by rw [pc_zeta_norm, div_pow, ← pow_mul, div_div])
    have hexp_w : ‖exp (-w * (r : ℂ))‖ ≤ Real.exp (-(c * ‖z‖) * r) := by
      rw [Complex.norm_exp, show (-w * (r : ℂ)).re = -w.re * r by simp, Real.exp_le_exp]
      nlinarith [hr.le, hw_re]
    have hr_pow : r ^ (a.re - 1 / 2) * (r ^ (2 * N) / ((2 : ℝ) ^ N * (N ! : ℝ))) =
        (r ^ (a.re + 2 * (N : ℝ) - 1 / 2)) / ((2 : ℝ) ^ N * (N ! : ℝ)) := by
      rw [mul_div_assoc', ← Real.rpow_natCast r (2 * N), ← Real.rpow_add hr]
      congr 2; push_cast; ring
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
      show (a - 1 / 2).re = a.re - 1 / 2 by simp]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (norm_exp_I_mul_add_half_le a hpsi)
      (Real.rpow_nonneg hr.le _)) htay (norm_nonneg _) (by positivity))
      hexp_w (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [K_rem]
    rw [mul_assoc (r ^ (a.re - 1 / 2)), mul_comm (Real.exp ((Real.pi / 4) * |a.im|)),
      ← mul_assoc (r ^ (a.re - 1 / 2)), hr_pow]; ring
  · rw [integral_const_mul, integral_Ioi_rpow_mul_exp_neg_mul hp_rem
      (mul_pos hc_pos (norm_pos_iff.mpr hz)),
      show a.re + 2 * (N : ℝ) - 1 / 2 + 1 = a.re + 2 * (N : ℝ) + 1 / 2 by ring,
      Real.mul_rpow hc_pos.le (norm_nonneg z)]; dsimp only [K_rem]; ring

private lemma exists_norm_parabolicCylinderU_sub_asympSum_le_of_re_pos {a : ℂ}
    (ha : 0 < (a + 1 / 2).re) (N : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 3 * Real.pi / 4) :
    ∃ C ≥ 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ 3 * Real.pi / 4 - δ →
      ‖parabolicCylinderU a z - parabolicCylinderUAsympSum a z N‖ ≤
        C * ‖exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2)‖ * ‖z‖ ^ (-(2 * (N : ℝ))) := by
  let c : ℝ := Real.sin (2 * δ / 3)
  have hc_pos : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have ha' : (a + 1 / 2).re = a.re + 1 / 2 := by simp
  have hG_pos : 0 < Real.Gamma (a.re + 2 * (N : ℝ) + 1 / 2) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])
  let K_rem : ℝ := Real.exp ((Real.pi / 4) * |a.im|) / ((2 : ℝ) ^ N * (N ! : ℝ))
  let C : ℝ := ‖Gamma (a + 1 / 2)‖⁻¹ *
    (K_rem * (c ^ (-(a.re + 2 * (N : ℝ) + 1 / 2)) * Real.Gamma (a.re + 2 * (N : ℝ) + 1 / 2))) *
    Real.exp ((3 * Real.pi / 4) * |a.im|)
  refine ⟨C, by positivity, fun z hz hz_arg ↦ ?_⟩
  let psi : ℝ := -z.arg / 3
  have hpsi_abs : |psi| < Real.pi / 4 := by
    rw [show |psi| = |z.arg| / 3 by
      dsimp [psi]; rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]]; linarith
  have h2psi_le : |2 * psi| ≤ Real.pi / 2 - 2 * δ / 3 := by
    rw [show |2 * psi| = 2 / 3 * |z.arg| by dsimp [psi]; rw [abs_mul, abs_div, abs_neg,
      abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring]; linarith
  have hzpsi_le : |z.arg + psi| ≤ Real.pi / 2 - 2 * δ / 3 := by
    rw [show z.arg + psi = 2 / 3 * z.arg by dsimp [psi]; ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; linarith
  have hcos_2psi : c ≤ Real.cos (2 * psi) := by
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h2psi_le
    rwa [Real.cos_abs, Real.cos_pi_div_two_sub] at hcos
  have hcos_zpsi : c ≤ Real.cos (z.arg + psi) := by
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hzpsi_le
    rwa [Real.cos_abs, Real.cos_pi_div_two_sub] at hcos
  let w : ℂ := z * exp (I * (psi : ℂ))
  have hw_re : c * ‖z‖ ≤ w.re := by
    have hz_polar : z = (‖z‖ : ℂ) * exp (I * (z.arg : ℂ)) := by simp [mul_comm I]
    have hw_eq : w = (‖z‖ : ℂ) * exp (((z.arg + psi : ℝ) : ℂ) * I) := by
      dsimp only [w]; conv_lhs => rw [hz_polar]
      rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
    rw [hw_eq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re, mul_comm]
    exact mul_le_mul_of_nonneg_left hcos_zpsi (norm_nonneg z)
  have hw_pos : 0 < w.re := lt_of_lt_of_le (mul_pos hc_pos (norm_pos_iff.mpr hz)) hw_re
  let ζ : ℝ → ℂ := fun r ↦ ((r ^ 2 / 2 : ℝ) : ℂ) * exp (2 * I * (psi : ℂ))
  let term : ℕ → ℝ → ℂ := fun s r ↦ (r : ℂ) ^ (a - 1 / 2) * exp (I * (psi : ℂ) * (a + 1 / 2)) *
    ((-ζ r) ^ s / (s ! : ℂ)) * exp (-w * (r : ℂ))
  have hterm_all := fun s ↦ pcRot_term_integrable_and_val (w := w) ha hz hpsi_abs
    (lt_of_le_of_lt hzpsi_le (by linarith)) hw_pos s
  have hsum_int : IntegrableOn (fun r : ℝ ↦ ∑ s ∈ Finset.range N, term s r) (Ioi 0) :=
    integrable_finsetSum _ fun s _ ↦ (hterm_all s).1
  have hrot_int : IntegrableOn (pcRotRayIntegrand a z psi) (Ioi 0) :=
    integrableOn_pcRotRayIntegrand ha z hpsi_abs
  have hsum_eq : exp (-z ^ 2 / 4) / Gamma (a + 1 / 2) *
        ∫ r : ℝ in Ioi 0, ∑ s ∈ Finset.range N, term s r = parabolicCylinderUAsympSum a z N := by
    rw [integral_finsetSum (Finset.range N) (fun s _ ↦ (hterm_all s).1), Finset.mul_sum,
      parabolicCylinderUAsympSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ (hterm_all s).2 rfl
  let rem_int : ℝ → ℂ := fun r ↦ (r : ℂ) ^ (a - 1 / 2) * exp (I * (psi : ℂ) * (a + 1 / 2)) *
    (exp (-ζ r) - ∑ s ∈ Finset.range N, (-ζ r) ^ s / (s ! : ℂ)) * exp (-w * (r : ℂ))
  have hrem_eq : ∀ r ∈ Ioi (0 : ℝ),
      pcRotRayIntegrand a z psi r - ∑ s ∈ Finset.range N, term s r = rem_int r := fun r hr ↦ by
    rw [pcRotRayIntegrand_eq_split a z hr hpsi_abs]; dsimp only [rem_int, term, ζ, w]
    rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  rw [parabolicCylinderU_eq_rotatedIntegral ha z hpsi_abs, ← hsum_eq, ← mul_sub]
  change ‖exp (-z ^ 2 / 4) / Gamma (a + 1 / 2) *
      ((∫ r in Ioi 0, pcRotRayIntegrand a z psi r) -
        ∫ r in Ioi 0, ∑ s ∈ Finset.range N, term s r)‖ ≤ _
  rw [← integral_sub hrot_int hsum_int, setIntegral_congr_fun measurableSet_Ioi hrem_eq]
  have hrem_norm_le := pcRot_rem_norm_le ha hz N hc_pos hpsi_abs hcos_2psi hw_re
    ((hrot_int.sub hsum_int).congr_fun hrem_eq measurableSet_Ioi)
  have hnorm_cpow : ‖z‖ ^ (-(a.re + 1 / 2)) ≤
      Real.exp ((3 * Real.pi / 4) * |a.im|) * ‖z ^ (-a - 1 / 2)‖ := by
    rw [norm_cpow_of_ne_zero hz, show (-a - 1 / 2).re = -(a.re + 1 / 2) by simp; ring,
      show (-a - 1 / 2).im = -a.im by simp, div_eq_mul_inv (‖z‖ ^ _), ← Real.exp_neg,
      show -(z.arg * -a.im) = z.arg * a.im by ring]
    have hexp_le : 1 ≤ Real.exp ((3 * Real.pi / 4) * |a.im|) * Real.exp (z.arg * a.im) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have harg_le : -(z.arg * a.im) ≤ (3 * Real.pi / 4) * |a.im| := (neg_le_abs _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      linarith
    exact ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hexp_le
      (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by ring)
  have hpow_split : ‖z‖ ^ (-(a.re + 2 * (N : ℝ) + 1 / 2)) =
      ‖z‖ ^ (-(a.re + 1 / 2)) * ‖z‖ ^ (-(2 * (N : ℝ))) := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hz)]; congr 1; ring
  rw [norm_mul, norm_div, norm_mul]
  calc (‖exp (-z ^ 2 / 4)‖ / ‖Gamma (a + 1 / 2)‖) * ‖∫ r : ℝ in Ioi 0, rem_int r‖
      ≤ (‖exp (-z ^ 2 / 4)‖ * ‖Gamma (a + 1 / 2)‖⁻¹) * (K_rem * (c ^ (-(a.re + 2 * (N : ℝ) +
          1 / 2)) * Real.Gamma (a.re + 2 * (N : ℝ) + 1 / 2)) *
          (‖z‖ ^ (-(a.re + 1 / 2)) * ‖z‖ ^ (-(2 * (N : ℝ))))) := by
        rw [div_eq_mul_inv, ← hpow_split]
        exact mul_le_mul_of_nonneg_left hrem_norm_le (by positivity)
    _ = (‖exp (-z ^ 2 / 4)‖ * ‖Gamma (a + 1 / 2)‖⁻¹ * (K_rem * (c ^ (-(a.re + 2 * (N : ℝ) +
          1 / 2)) * Real.Gamma (a.re + 2 * (N : ℝ) + 1 / 2))) * ‖z‖ ^ (-(a.re + 1 / 2))) *
          ‖z‖ ^ (-(2 * (N : ℝ))) := by ring
    _ ≤ (‖exp (-z ^ 2 / 4)‖ * ‖Gamma (a + 1 / 2)‖⁻¹ * (K_rem * (c ^ (-(a.re + 2 * (N : ℝ) +
          1 / 2)) * Real.Gamma (a.re + 2 * (N : ℝ) + 1 / 2))) *
          (Real.exp ((3 * Real.pi / 4) * |a.im|) * ‖z ^ (-a - 1 / 2)‖)) *
          ‖z‖ ^ (-(2 * (N : ℝ))) := by gcongr
    _ = C * (‖exp (-z ^ 2 / 4)‖ * ‖z ^ (-a - 1 / 2)‖) * ‖z‖ ^ (-(2 * (N : ℝ))) := by
        dsimp only [C]; ring

private lemma pc_asymp_down_step (b : ℂ) {δ : ℝ} {M : ℕ} {C₁ C₂ : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hC₁ : ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ 3 * Real.pi / 4 - δ → 1 ≤ ‖z‖ →
      ‖parabolicCylinderU (b + 1) z - parabolicCylinderUAsympSum (b + 1) z M‖ ≤
        C₁ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 1) - 1 / 2)‖ * ‖z‖ ^ (-(2 * (M : ℝ))))
    (hC₂ : ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ 3 * Real.pi / 4 - δ → 1 ≤ ‖z‖ →
      ‖parabolicCylinderU (b + 2) z - parabolicCylinderUAsympSum (b + 2) z (M - 1)‖ ≤
        C₂ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 2) - 1 / 2)‖ * ‖z‖ ^ (-(2 * ((M - 1 : ℕ) : ℝ)))) :
    ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ 3 * Real.pi / 4 - δ → 1 ≤ ‖z‖ →
      ‖parabolicCylinderU b z - parabolicCylinderUAsympSum b z M‖ ≤
        (C₁ + ‖b + 3 / 2‖ * C₂) * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ *
          ‖z‖ ^ (-(2 * (M : ℝ))) := by
  intro z hz hz_arg hz1
  have hrec := parabolicCylinderU_sub_one_eq (b + 1) z
  rw [add_sub_cancel_right, show (b + 1) + 1 / 2 = b + 3 / 2 by ring,
    show (b + 1) + 1 = b + 2 by ring] at hrec
  have h1 := hC₁ z hz hz_arg hz1; have h2 := hC₂ z hz hz_arg hz1
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpow1 : ‖z‖ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 1) - 1 / 2)‖ =
      ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ := by
    have hcp : z * z ^ (-(b + 1) - 1 / 2) = z ^ (-b - 1 / 2) := by
      nth_rw 1 [← cpow_one z]; rw [← cpow_add _ _ hz]; congr 1; ring
    rw [← norm_mul, show z * (exp (-z ^ 2 / 4) * z ^ (-(b + 1) - 1 / 2)) =
      exp (-z ^ 2 / 4) * (z * z ^ (-(b + 1) - 1 / 2)) by ring, hcp]
  have hpow2 : ‖exp (-z ^ 2 / 4) * z ^ (-(b + 2) - 1 / 2)‖ =
      ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ * ‖z‖ ^ (-2 : ℝ) := by
    have hcp : z ^ (-(b + 2) - 1 / 2) = z ^ (-b - 1 / 2) * z ^ (-2 : ℂ) := by
      rw [← cpow_add _ _ hz]; congr 1; ring
    rw [hcp, ← mul_assoc, norm_mul, norm_cpow_of_ne_zero hz]; simp
  cases M with
  | zero =>
    simp only [parabolicCylinderUAsympSum_zero, sub_zero, Nat.cast_zero, mul_zero, neg_zero,
      Real.rpow_zero, mul_one, Nat.zero_sub] at h1 h2 ⊢
    have hz_neg2 : ‖z‖ ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num)
    calc ‖parabolicCylinderU b z‖
        ≤ ‖z‖ * ‖parabolicCylinderU (b + 1) z‖ + ‖b + 3 / 2‖ * ‖parabolicCylinderU (b + 2) z‖ := by
          rw [hrec]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ ‖z‖ * (C₁ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 1) - 1 / 2)‖) +
            ‖b + 3 / 2‖ * (C₂ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 2) - 1 / 2)‖) := by gcongr
      _ = C₁ * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ +
            ‖b + 3 / 2‖ * C₂ * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ * ‖z‖ ^ (-2 : ℝ) := by
          rw [← mul_assoc ‖z‖ C₁, mul_comm ‖z‖ C₁, mul_assoc C₁, hpow1, hpow2]; ring
      _ ≤ C₁ * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ +
            ‖b + 3 / 2‖ * C₂ * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ * 1 := by gcongr
      _ = (C₁ + ‖b + 3 / 2‖ * C₂) * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ := by ring
  | succ m =>
    simp only [Nat.add_sub_cancel] at h2
    have hsum_rec := parabolicCylinderUAsympSum_sub_one_eq (b + 1) hz m
    rw [add_sub_cancel_right, show (b + 1) + 1 / 2 = b + 3 / 2 by ring,
      show (b + 1) + 1 = b + 2 by ring] at hsum_rec
    have hdiff : parabolicCylinderU b z - parabolicCylinderUAsympSum b z (m + 1) =
        z * (parabolicCylinderU (b + 1) z - parabolicCylinderUAsympSum (b + 1) z (m + 1)) +
          (b + 3 / 2) *
            (parabolicCylinderU (b + 2) z - parabolicCylinderUAsympSum (b + 2) z m) := by
      rw [hrec, ← hsum_rec]; ring
    have hrpow_add : ‖z‖ ^ (-2 : ℝ) * ‖z‖ ^ (-(2 * (m : ℝ))) =
        ‖z‖ ^ (-(2 * ((m + 1 : ℕ) : ℝ))) := by
      rw [← Real.rpow_add hz_pos]; congr 1; push_cast; ring
    calc ‖parabolicCylinderU b z - parabolicCylinderUAsympSum b z (m + 1)‖
        ≤ ‖z‖ * ‖parabolicCylinderU (b + 1) z - parabolicCylinderUAsympSum (b + 1) z (m + 1)‖ +
            ‖b + 3 / 2‖ *
              ‖parabolicCylinderU (b + 2) z - parabolicCylinderUAsympSum (b + 2) z m‖ := by
          rw [hdiff]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ ‖z‖ * (C₁ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 1) - 1 / 2)‖ *
              ‖z‖ ^ (-(2 * ((m + 1 : ℕ) : ℝ)))) +
            ‖b + 3 / 2‖ * (C₂ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 2) - 1 / 2)‖ *
              ‖z‖ ^ (-(2 * (m : ℝ)))) := by gcongr
      _ = (C₁ + ‖b + 3 / 2‖ * C₂) * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ *
            ‖z‖ ^ (-(2 * ((m + 1 : ℕ) : ℝ))) := by
          rw [show ‖z‖ * (C₁ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 1) - 1 / 2)‖ *
                ‖z‖ ^ (-(2 * ((m + 1 : ℕ) : ℝ)))) =
              C₁ * (‖z‖ * ‖exp (-z ^ 2 / 4) * z ^ (-(b + 1) - 1 / 2)‖) *
                ‖z‖ ^ (-(2 * ((m + 1 : ℕ) : ℝ))) by ring, hpow1, hpow2,
            show ‖b + 3 / 2‖ * (C₂ * (‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ * ‖z‖ ^ (-2 : ℝ)) *
                ‖z‖ ^ (-(2 * (m : ℝ)))) =
              ‖b + 3 / 2‖ * C₂ * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ *
                (‖z‖ ^ (-2 : ℝ) * ‖z‖ ^ (-(2 * (m : ℝ)))) by ring, hrpow_add]; ring

/-- **Primary sectorial asymptotic expansion** for `Complex.parabolicCylinderU`:
for every `a : ℂ`, `N : ℕ`, and `0 < δ < 3 * π / 4`, there exists `C ≥ 0` such that for all
`z ≠ 0` with `|z.arg| ≤ 3 * π / 4 - δ` and `1 ≤ ‖z‖`,
`‖U_p(a, z) - parabolicCylinderUAsympSum a z N‖ ≤ C * ‖exp (-z^2/4) * z^(-a-1/2)‖ * ‖z‖^(-2*N)`. -/
theorem exists_norm_parabolicCylinderU_sub_asympSum_le (a : ℂ) (N : ℕ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 3 * Real.pi / 4) :
    ∃ C ≥ 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ 3 * Real.pi / 4 - δ → 1 ≤ ‖z‖ →
      ‖parabolicCylinderU a z - parabolicCylinderUAsympSum a z N‖ ≤
        C * ‖exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2)‖ * ‖z‖ ^ (-(2 * (N : ℝ))) := by
  have hind : ∀ k : ℕ, ∀ b : ℂ, 0 < (b + (k : ℂ) + 1 / 2).re → ∀ M : ℕ,
      ∃ C ≥ 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ 3 * Real.pi / 4 - δ → 1 ≤ ‖z‖ →
        ‖parabolicCylinderU b z - parabolicCylinderUAsympSum b z M‖ ≤
          C * ‖exp (-z ^ 2 / 4) * z ^ (-b - 1 / 2)‖ * ‖z‖ ^ (-(2 * (M : ℝ))) := by
    intro k; induction k with
    | zero =>
      intro b hb M; rw [Nat.cast_zero, add_zero] at hb
      obtain ⟨C, hC_nn, hC⟩ := exists_norm_parabolicCylinderU_sub_asympSum_le_of_re_pos hb M hδ₀ hδ₁
      exact ⟨C, hC_nn, fun z hz hz_arg _ ↦ hC z hz hz_arg⟩
    | succ k ih =>
      intro b hb M
      have hb1 : 0 < ((b + 1) + (k : ℂ) + 1 / 2).re := by
        simp only [Nat.cast_add, Nat.cast_one, add_re, one_re, natCast_re, div_ofNat_re] at hb ⊢
        linarith
      have hb2 : 0 < ((b + 2) + (k : ℂ) + 1 / 2).re := by
        have h : ((b + 2) + (k : ℂ) + 1 / 2).re = (b + ↑(k + 1) + 1 / 2).re + 1 := by simp; ring
        linarith
      obtain ⟨C₁, _, hC₁⟩ := ih (b + 1) hb1 M
      obtain ⟨C₂, hC₂_nn, hC₂⟩ := ih (b + 2) hb2 (M - 1)
      exact ⟨C₁ + ‖b + 3 / 2‖ * C₂, by positivity, pc_asymp_down_step b hC₂_nn hC₁ hC₂⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (-(a + 1 / 2).re)
  exact hind k a (by
    have h1 : (a + (k : ℂ) + 1 / 2).re = (a + 1 / 2).re + (k : ℝ) := by simp; ring
    linarith) N

/-- Filter `Asymptotics.IsBigO` form of the primary sectorial asymptotic expansion on
`comap norm atTop ⊓ 𝓟 {z : ℂ | z ≠ 0 ∧ |z.arg| ≤ 3 * Real.pi / 4 - δ}`. -/
theorem parabolicCylinderU_sub_asympSum_isBigO (a : ℂ) (N : ℕ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 3 * Real.pi / 4) :
    (fun z : ℂ ↦ parabolicCylinderU a z - parabolicCylinderUAsympSum a z N)
      =O[comap norm atTop ⊓ 𝓟 {z : ℂ | z ≠ 0 ∧ |z.arg| ≤ 3 * Real.pi / 4 - δ}]
      (fun z : ℂ ↦ ‖exp (-z ^ 2 / 4) * z ^ (-a - 1 / 2)‖ * ‖z‖ ^ (-(2 * (N : ℝ)))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_parabolicCylinderU_sub_asympSum_le a N hδ₀ hδ₁
  refine IsBigO.of_bound C ?_; rw [eventually_inf_principal]
  filter_upwards [(tendsto_comap : Tendsto norm (comap norm atTop) atTop).eventually_ge_atTop 1]
    with z hz1 hz
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
    ← mul_assoc]
  exact hC z hz.1 hz.2 hz1

end SectorialAsymptotics

/-! ### Section 2: Stokes-Switched Asymptotic Expansions -/

section StokesAsymptotics

/-- Analytic continuation of `z ^ α` for `z = r * exp (I * θ)` (`r ≥ 0`, `θ : ℝ`):
`parabolicCylinderUContPow α r θ = (r : ℂ) ^ α * exp (I * α * (θ : ℂ))`. -/
def parabolicCylinderUContPow (α : ℂ) (r θ : ℝ) : ℂ :=
  (r : ℂ) ^ α * exp (I * α * (θ : ℂ))

/-- Defining formula for `Complex.parabolicCylinderUContPow`. -/
theorem parabolicCylinderUContPow_def (α : ℂ) (r θ : ℝ) :
    parabolicCylinderUContPow α r θ = (r : ℂ) ^ α * exp (I * α * (θ : ℂ)) :=
  rfl

/-- At `θ = 0`, `parabolicCylinderUContPow α r 0 = (r : ℂ) ^ α`. -/
@[simp, grind =]
theorem parabolicCylinderUContPow_zero_theta (α : ℂ) (r : ℝ) :
    parabolicCylinderUContPow α r 0 = (r : ℂ) ^ α := by
  simp [parabolicCylinderUContPow_def]

/-- At `α = 0`, `parabolicCylinderUContPow 0 r θ = 1`. -/
@[simp, grind =]
theorem parabolicCylinderUContPow_zero_alpha (r θ : ℝ) :
    parabolicCylinderUContPow 0 r θ = 1 := by
  simp [parabolicCylinderUContPow_def]

/-- On the principal branch range `0 < r` and `-π < θ ≤ π`, `Complex.parabolicCylinderUContPow`
agrees with the principal complex power `((r : ℂ) * exp (I * (θ : ℂ))) ^ α`. -/
theorem parabolicCylinderUContPow_eq_cpow {α : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ₁ : -Real.pi < θ)
    (hθ₂ : θ ≤ Real.pi) :
    parabolicCylinderUContPow α r θ = ((r : ℂ) * exp (I * (θ : ℂ))) ^ α := by
  rw [parabolicCylinderUContPow_def, cpow_ofReal_mul_exp_I_eq' hr hθ₁ hθ₂ α]

/-- Angle-addition law for `Complex.parabolicCylinderUContPow`. -/
theorem parabolicCylinderUContPow_add_theta (α : ℂ) (r θ psi : ℝ) :
    parabolicCylinderUContPow α r (θ + psi) =
      parabolicCylinderUContPow α r θ * exp (I * α * (psi : ℂ)) := by
  rw [parabolicCylinderUContPow_def, parabolicCylinderUContPow_def, ofReal_add, mul_add, exp_add]
  ring

private lemma stokes_sector_aux (a : ℂ) (N : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi / 2)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → ∀ θ : ℝ,
      |θ + ε * Real.pi| ≤ 3 * Real.pi / 4 - δ →
      |θ + ε * (Real.pi / 2)| ≤ 3 * Real.pi / 4 - δ →
      let z : ℂ := (r : ℂ) * exp (I * (θ : ℂ))
      ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E₂‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
        parabolicCylinderU a z =
          exp (-z ^ 2 / 4) * parabolicCylinderUContPow (-a - 1 / 2) r θ *
              (∑ s ∈ Finset.range N, parabolicCylinderUAsympCoeff a s / z ^ (2 * s) + E₁) -
            (ε : ℂ) * (I * Complex.sqrt (2 * Real.pi) / Gamma (a + 1 / 2)) *
              exp ((ε : ℂ) * I * Real.pi * a) * exp (z ^ 2 / 4) *
              parabolicCylinderUContPow (a - 1 / 2) r θ *
              (∑ s ∈ Finset.range N,
                (-1 : ℂ) ^ s * parabolicCylinderUAsympCoeff (-a) s / z ^ (2 * s) + E₂) := by
  have hδ₁' : δ < 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_norm_parabolicCylinderU_sub_asympSum_le a N hδ₀ hδ₁'
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_norm_parabolicCylinderU_sub_asympSum_le (-a) N hδ₀ hδ₁'
  refine ⟨max C₁ C₂, le_trans hC₁_nn (le_max_left _ _), fun r hr θ hφ₁ hφ₂ ↦ ?_⟩
  intro z
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hz_ne : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr_pos.ne') (exp_ne_zero _)
  let φ₁ : ℝ := θ + ε * Real.pi; let φ₂ : ℝ := θ + ε * (Real.pi / 2)
  have hφ₁_Ioc : φ₁ ∈ Ioc (-Real.pi) Real.pi := by
    have h := abs_le.mp hφ₁; dsimp only [φ₁]
    exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  have hφ₂_Ioc : φ₂ ∈ Ioc (-Real.pi) Real.pi := by
    have h := abs_le.mp hφ₂; dsimp only [φ₂]
    exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  have hneg_z_eq : -z = (r : ℂ) * exp (I * (φ₁ : ℂ)) := by
    have hexp_pi : exp (((ε * Real.pi : ℝ) : ℂ) * I) = -1 := by
      rcases hε with rfl | rfl <;> simp [exp_pi_mul_I]
    dsimp only [z, φ₁]; rw [ofReal_add, ofReal_mul, mul_add, exp_add,
      show I * ((ε : ℂ) * (Real.pi : ℂ)) = ((ε * Real.pi : ℝ) : ℂ) * I by push_cast; ring,
      hexp_pi]; ring
  have hrot_z_eq : (ε : ℂ) * I * z = (r : ℂ) * exp (I * (φ₂ : ℂ)) := by
    have hexp_pi2 : exp ((ε : ℂ) * ((Real.pi / 2 : ℂ) * I)) = (ε : ℂ) * I := by
      rcases hε with rfl | rfl <;> simp [exp_neg, exp_pi_div_two_mul_I]
    dsimp only [z, φ₂]; rw [ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat, mul_add, exp_add,
      show I * ((ε : ℂ) * ((Real.pi : ℂ) / 2)) = (ε : ℂ) * ((Real.pi / 2 : ℂ) * I) by ring,
      hexp_pi2]; ring
  have ⟨hneg_z_norm, hneg_z_arg⟩ := norm_and_arg_ofReal_mul_exp_I hr_pos hφ₁_Ioc
  have ⟨hrot_z_norm, hrot_z_arg⟩ := norm_and_arg_ofReal_mul_exp_I hr_pos hφ₂_Ioc
  rw [← hneg_z_eq] at hneg_z_norm hneg_z_arg; rw [← hrot_z_eq] at hrot_z_norm hrot_z_arg
  have hneg_z_ne : -z ≠ 0 := neg_ne_zero.mpr hz_ne
  have hrot_z_ne : (ε : ℂ) * I * z ≠ 0 := by
    rw [hrot_z_eq]; exact mul_ne_zero (ofReal_ne_zero.mpr hr_pos.ne') (exp_ne_zero _)
  have hb1 := hC₁ (-z) hneg_z_ne (by rwa [hneg_z_arg]) (by rwa [hneg_z_norm])
  have hb2 := hC₂ ((ε : ℂ) * I * z) hrot_z_ne (by rwa [hrot_z_arg]) (by rwa [hrot_z_norm])
  let P₁ : ℂ := exp (-(-z) ^ 2 / 4) * (-z) ^ (-a - 1 / 2)
  let P₂ : ℂ := exp (-((ε : ℂ) * I * z) ^ 2 / 4) * ((ε : ℂ) * I * z) ^ (a - 1 / 2)
  have hP₁_ne : P₁ ≠ 0 := mul_ne_zero (exp_ne_zero _) (cpow_ne_zero_iff.mpr (Or.inl hneg_z_ne))
  have hP₂_ne : P₂ ≠ 0 := mul_ne_zero (exp_ne_zero _) (cpow_ne_zero_iff.mpr (Or.inl hrot_z_ne))
  let E₁ : ℂ := (parabolicCylinderU a (-z) - parabolicCylinderUAsympSum a (-z) N) / P₁
  let E₂ : ℂ := (parabolicCylinderU (-a) ((ε : ℂ) * I * z) -
    parabolicCylinderUAsympSum (-a) ((ε : ℂ) * I * z) N) / P₂
  refine ⟨E₁, E₂, ?_, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hP₁_ne)]
    refine hb1.trans ?_; rw [hneg_z_norm, mul_right_comm]; gcongr; exact le_max_left _ _
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hP₂_ne)]
    rw [show -(-a) - 1 / 2 = a - 1 / 2 by ring] at hb2
    refine hb2.trans ?_; rw [hrot_z_norm, mul_right_comm]; gcongr; exact le_max_right _ _
  · have hε2 : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> simp
    set S₁ := ∑ s ∈ Finset.range N, parabolicCylinderUAsympCoeff a s / z ^ (2 * s)
    set S₂ := ∑ s ∈ Finset.range N,
      (-1 : ℂ) ^ s * parabolicCylinderUAsympCoeff (-a) s / z ^ (2 * s)
    have hU1 : parabolicCylinderU a (-z) = P₁ * (S₁ + E₁) := by
      have hsum : ∑ s ∈ Finset.range N, parabolicCylinderUAsympCoeff a s / (-z) ^ (2 * s) = S₁ :=
        Finset.sum_congr rfl fun s _ ↦ by rw [pow_mul, neg_sq, ← pow_mul]
      dsimp only [E₁]; rw [← hsum, parabolicCylinderUAsympSum_def]
      change parabolicCylinderU a (-z) = P₁ * (_ + (parabolicCylinderU a (-z) - P₁ * _) / P₁)
      field_simp [hP₁_ne]; ring
    have hU2 : parabolicCylinderU (-a) ((ε : ℂ) * I * z) = P₂ * (S₂ + E₂) := by
      have hsum : ∑ s ∈ Finset.range N,
            parabolicCylinderUAsympCoeff (-a) s / ((ε : ℂ) * I * z) ^ (2 * s) = S₂ :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [show ((ε : ℂ) * I * z) ^ (2 * s) = (-1 : ℂ) ^ s * z ^ (2 * s) by
              rw [pow_mul, mul_pow, mul_pow (ε : ℂ) I 2, hε2, I_sq, one_mul, mul_pow (-1) (z ^ 2) s,
                ← pow_mul],
            div_mul_eq_div_div, div_eq_mul_inv _ ((-1 : ℂ) ^ s), ← inv_pow, inv_neg, inv_one]; ring
      dsimp only [E₂]; rw [← hsum, parabolicCylinderUAsympSum_def,
        show -(-a) - 1 / 2 = a - 1 / 2 by ring]
      change parabolicCylinderU (-a) ((ε : ℂ) * I * z) =
        P₂ * (_ + (parabolicCylinderU (-a) ((ε : ℂ) * I * z) - P₂ * _) / P₂)
      field_simp [hP₂_ne]; ring
    have hP₁_simp : exp ((ε : ℂ) * I * Real.pi * (a + 1 / 2)) * P₁ =
        exp (-z ^ 2 / 4) * parabolicCylinderUContPow (-a - 1 / 2) r θ := by
      have hcp : (-z) ^ (-a - 1 / 2) = parabolicCylinderUContPow (-a - 1 / 2) r θ *
          exp (-(ε : ℂ) * I * Real.pi * (a + 1 / 2)) := by
        rw [hneg_z_eq, ← parabolicCylinderUContPow_eq_cpow hr_pos hφ₁_Ioc.1 hφ₁_Ioc.2]
        dsimp only [φ₁]; rw [parabolicCylinderUContPow_add_theta]; congr 2; push_cast; ring
      dsimp only [P₁]; rw [neg_sq, hcp,
        show exp ((ε : ℂ) * I * Real.pi * (a + 1 / 2)) * (exp (-z ^ 2 / 4) *
            (parabolicCylinderUContPow (-a - 1 / 2) r θ *
              exp (-(ε : ℂ) * I * Real.pi * (a + 1 / 2)))) =
          exp (-z ^ 2 / 4) * parabolicCylinderUContPow (-a - 1 / 2) r θ *
            (exp ((ε : ℂ) * I * Real.pi * (a + 1 / 2)) *
              exp (-(ε : ℂ) * I * Real.pi * (a + 1 / 2))) by ring,
        ← exp_add, show (ε : ℂ) * I * Real.pi * (a + 1 / 2) +
          -(ε : ℂ) * I * Real.pi * (a + 1 / 2) = 0 by ring, exp_zero, mul_one]
    have hP₂_simp : exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2) * P₂ =
        -(ε : ℂ) * I * exp ((ε : ℂ) * I * Real.pi * a) * exp (z ^ 2 / 4) *
          parabolicCylinderUContPow (a - 1 / 2) r θ := by
      have hIz2 : -((ε : ℂ) * I * z) ^ 2 / 4 = z ^ 2 / 4 := by
        rw [mul_pow, mul_pow, hε2, I_sq]; ring
      have hcp : ((ε : ℂ) * I * z) ^ (a - 1 / 2) = parabolicCylinderUContPow (a - 1 / 2) r θ *
          exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2) := by
        rw [hrot_z_eq, ← parabolicCylinderUContPow_eq_cpow hr_pos hφ₂_Ioc.1 hφ₂_Ioc.2]
        dsimp only [φ₂]; rw [parabolicCylinderUContPow_add_theta]; congr 2; push_cast; ring
      have hexp_prod : exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2) *
          exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2) =
          -(ε : ℂ) * I * exp ((ε : ℂ) * I * Real.pi * a) := by
        rw [← exp_add, show (ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2 +
            (ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2 =
            (ε : ℂ) * I * Real.pi * a + (-(ε : ℂ) * ((Real.pi / 2 : ℂ) * I)) by ring, exp_add]
        rcases hε with rfl | rfl <;> [simp [exp_neg, exp_pi_div_two_mul_I];
          simp [exp_pi_div_two_mul_I]] <;> ring
      dsimp only [P₂]; rw [hIz2, hcp,
        show exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2) *
            (exp (z ^ 2 / 4) * (parabolicCylinderUContPow (a - 1 / 2) r θ *
              exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2))) =
          (exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2) *
            exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2)) *
            exp (z ^ 2 / 4) * parabolicCylinderUContPow (a - 1 / 2) r θ by ring, hexp_prod]
    have hconn : parabolicCylinderU a z =
        exp ((ε : ℂ) * I * Real.pi * (a + 1 / 2)) * parabolicCylinderU a (-z) +
          (Complex.sqrt (2 * Real.pi) / Gamma (a + 1 / 2)) *
            exp ((ε : ℂ) * I * Real.pi * (a - 1 / 2) / 2) *
            parabolicCylinderU (-a) ((ε : ℂ) * I * z) := by
      rcases hε with rfl | rfl
      · simpa using parabolicCylinderU_eq_neg_add_pos_mul_I a z
      · simpa [neg_mul] using parabolicCylinderU_eq_neg_add_neg_mul_I a z
    rw [hconn, hU1, hU2, ← mul_assoc _ P₁, hP₁_simp, mul_assoc (Complex.sqrt (2 * Real.pi) / _),
      ← mul_assoc _ P₂, hP₂_simp]; ring

/-- **Stokes-switched asymptotic expansion (upper sector)**:
for all `a : ℂ`, `N : ℕ`, and `0 < δ < π / 2`, there exists `C ≥ 0` such that uniformly for
`r ≥ 1` and `θ ∈ [π / 4 + δ, 5 * π / 4 - δ]` with `z = r * exp (I * θ)`, `U_p(a, z)` admits the
two-part Stokes-switched expansion with remainders `‖E₁‖, ‖E₂‖ ≤ C * r ^ (-2 * N)`. -/
theorem exists_parabolicCylinderU_stokes_upper (a : ℂ) (N : ℕ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi / 2) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → ∀ θ ∈ Icc (Real.pi / 4 + δ) (5 * Real.pi / 4 - δ),
      let z : ℂ := (r : ℂ) * exp (I * (θ : ℂ))
      ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E₂‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
        parabolicCylinderU a z =
          exp (-z ^ 2 / 4) * parabolicCylinderUContPow (-a - 1 / 2) r θ *
              (∑ s ∈ Finset.range N, parabolicCylinderUAsympCoeff a s / z ^ (2 * s) + E₁) +
            (I * Complex.sqrt (2 * Real.pi) / Gamma (a + 1 / 2)) *
              exp (-I * Real.pi * a) * exp (z ^ 2 / 4) *
              parabolicCylinderUContPow (a - 1 / 2) r θ *
              (∑ s ∈ Finset.range N,
                (-1 : ℂ) ^ s * parabolicCylinderUAsympCoeff (-a) s / z ^ (2 * s) + E₂) := by
  obtain ⟨C, hC_nn, hC⟩ := stokes_sector_aux a N hδ₀ hδ₁ (-1) (Or.inr rfl)
  refine ⟨C, hC_nn, fun r hr θ hθ ↦ ?_⟩
  obtain ⟨E₁, E₂, hE₁, hE₂, heq⟩ := hC r hr θ
    (abs_le.mpr ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩)
    (abs_le.mpr ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩)
  exact ⟨E₁, E₂, hE₁, hE₂, by simpa [sub_eq_add_neg, neg_mul] using heq⟩

/-- **Stokes-switched asymptotic expansion (lower sector)**:
for all `a : ℂ`, `N : ℕ`, and `0 < δ < π / 2`, there exists `C ≥ 0` such that uniformly for
`r ≥ 1` and `θ ∈ [-(5 * π / 4) + δ, -(π / 4) - δ]` with `z = r * exp (I * θ)`, `U_p(a, z)` admits
the two-part Stokes-switched expansion with remainders `‖E₁‖, ‖E₂‖ ≤ C * r ^ (-2 * N)`. -/
theorem exists_parabolicCylinderU_stokes_lower (a : ℂ) (N : ℕ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi / 2) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → ∀ θ ∈ Icc (-(5 * Real.pi / 4) + δ) (-(Real.pi / 4) - δ),
      let z : ℂ := (r : ℂ) * exp (I * (θ : ℂ))
      ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧ ‖E₂‖ ≤ C * r ^ (-(2 * (N : ℝ))) ∧
        parabolicCylinderU a z =
          exp (-z ^ 2 / 4) * parabolicCylinderUContPow (-a - 1 / 2) r θ *
              (∑ s ∈ Finset.range N, parabolicCylinderUAsympCoeff a s / z ^ (2 * s) + E₁) -
            (I * Complex.sqrt (2 * Real.pi) / Gamma (a + 1 / 2)) *
              exp (I * Real.pi * a) * exp (z ^ 2 / 4) *
              parabolicCylinderUContPow (a - 1 / 2) r θ *
              (∑ s ∈ Finset.range N,
                (-1 : ℂ) ^ s * parabolicCylinderUAsympCoeff (-a) s / z ^ (2 * s) + E₂) := by
  obtain ⟨C, hC_nn, hC⟩ := stokes_sector_aux a N hδ₀ hδ₁ 1 (Or.inl rfl)
  refine ⟨C, hC_nn, fun r hr θ hθ ↦ ?_⟩
  obtain ⟨E₁, E₂, hE₁, hE₂, heq⟩ := hC r hr θ
    (abs_le.mpr ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩)
    (abs_le.mpr ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩)
  exact ⟨E₁, E₂, hE₁, hE₂, by simpa using heq⟩

end StokesAsymptotics

/-! ### Section 3: Concrete and Sharpness Witnesses -/

section Witnesses

/-- Exact termination witness at `a = -1 / 2`: for every `N : ℕ` and `z ≠ 0`,
`parabolicCylinderUAsympSum (-1 / 2) z (N + 1) = parabolicCylinderU (-1 / 2) z`. -/
theorem parabolicCylinderU_neg_half_asympSum_exact (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    parabolicCylinderUAsympSum (-1 / 2) z (N + 1) = parabolicCylinderU (-1 / 2) z := by
  rw [parabolicCylinderUAsympSum_def, parabolicCylinderU_neg_half,
    show -(-1 / 2 : ℂ) - 1 / 2 = 0 by norm_num, cpow_zero, mul_one,
    Finset.sum_range_succ', parabolicCylinderUAsympCoeff_zero]
  have hzero : ∑ k ∈ Finset.range N,
      parabolicCylinderUAsympCoeff (-1 / 2) (k + 1) / z ^ (2 * (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [parabolicCylinderUAsympCoeff_def, show (-1 / 2 : ℂ) + 1 / 2 = 0 by norm_num,
        ascPochhammer_ne_zero_eval_zero ℂ (by omega : 2 * (k + 1) ≠ 0), mul_zero, zero_div,
        zero_div]
  have hz0 : z ^ (2 * 0) / z ^ (2 * 0) = 1 := div_self (pow_ne_zero 0 hz)
  simp [hzero]

private lemma two_mul_factorial_eq_doubleFactorial :
    ∀ s : ℕ, (2 * s)! = (2 * s - 1)‼ * 2 ^ s * s !
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have hsub : 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 := by omega
    have hmul : (2 * (k + 2))! = (2 * k + 4) * (2 * k + 3) * (2 * (k + 1))! := by
      rw [show 2 * (k + 2) = (2 * k + 3) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 3 = 2 * (k + 1) + 1 by omega, Nat.factorial_succ]; ring
    rw [hsub, Nat.doubleFactorial_add_two, hmul, two_mul_factorial_eq_doubleFactorial (k + 1),
      Nat.factorial_succ (k + 1), pow_succ (2 : ℕ) (k + 1),
      show 2 * (k + 1) - 1 + 2 = 2 * k + 3 by omega]; ring

/-- Exact coefficient bridge at `a = 1 / 2` matching `Complex.parabolicCylinderUAsympCoeff (1 / 2)`
with `TauCeti.Real.erfcAsympCoeff`. -/
theorem parabolicCylinderUAsympCoeff_half (s : ℕ) :
    parabolicCylinderUAsympCoeff (1 / 2) s =
      (-1 : ℂ) ^ s * (2 : ℂ) ^ s * (TauCeti.Real.erfcAsympCoeff s : ℂ) := by
  rw [parabolicCylinderUAsympCoeff_def, TauCeti.Real.erfcAsympCoeff_def,
    show (1 / 2 : ℂ) + 1 / 2 = (1 : ℂ) by norm_num, ascPochhammer_eval_one,
    two_mul_factorial_eq_doubleFactorial s]; push_cast
  field_simp [Nat.cast_ne_zero.mpr s.factorial_ne_zero, pow_ne_zero s (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- Partial-sum bridge at `a = 1 / 2` along `(0, ∞)` matching `parabolicCylinderUAsympSum` with
`TauCeti.Real.erfcAsympSum`. -/
theorem parabolicCylinderUAsympSum_half_ofReal (N : ℕ) {x : ℝ} (hx : 0 < x) :
    parabolicCylinderUAsympSum (1 / 2) (x : ℂ) N =
      exp ((x : ℂ) ^ 2 / 4) * (Real.sqrt (π / 2) : ℂ) *
        (TauCeti.Real.erfcAsympSum N (x / Real.sqrt 2) : ℂ) := by
  rw [parabolicCylinderUAsympSum_def, TauCeti.Real.erfcAsympSum_def]
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcpow : (x : ℂ) ^ (-(1 / 2 : ℂ) - 1 / 2) = (x : ℂ)⁻¹ := by
    rw [show -(1 / 2 : ℂ) - 1 / 2 = -1 by norm_num, cpow_neg_one]
  have hpre : exp (-(x : ℂ) ^ 2 / 4) * (x : ℂ)⁻¹ =
      exp ((x : ℂ) ^ 2 / 4) * (Real.sqrt (π / 2) : ℂ) *
        (exp (-((x / Real.sqrt 2 : ℝ) : ℂ) ^ 2) /
          ((Real.sqrt π : ℂ) * ((x / Real.sqrt 2 : ℝ) : ℂ))) := by
    rw [Real.sqrt_div Real.pi_nonneg, ofReal_div, ofReal_div,
      show exp (-(x : ℂ) ^ 2 / 4) =
        exp ((x : ℂ) ^ 2 / 4) * exp (-((x : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2) by
        rw [← exp_add]; congr 1; rw [div_pow, hsq2]; ring]
    field_simp [hx_ne, ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0),
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hsum : ∑ s ∈ Finset.range N, parabolicCylinderUAsympCoeff (1 / 2) s / (x : ℂ) ^ (2 * s) =
      ∑ s ∈ Finset.range N,
        (((-1 : ℝ) ^ s * TauCeti.Real.erfcAsympCoeff s / (x / Real.sqrt 2) ^ (2 * s) : ℝ) :
          ℂ) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [parabolicCylinderUAsympCoeff_half]; push_cast
    rw [div_pow, pow_mul (Real.sqrt 2 : ℂ), hsq2]; field_simp [pow_ne_zero (2 * s) hx_ne]
  rw [hcpow, hpre, hsum, mul_assoc]; push_cast; rfl

/-- Concrete bridge witness at `a = 1 / 2` and `x > 0` relating `parabolicCylinderU (1 / 2) x`
directly to `TauCeti.Real.erfcAsympCoeff` with the alternating enveloping bound. -/
theorem parabolicCylinderU_half_ofReal_asymp_witness (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖parabolicCylinderU (1 / 2) (x : ℂ) -
        exp (-(x : ℂ) ^ 2 / 4) * (x : ℂ) ^ (-(1 / 2 : ℂ) - 1 / 2) *
          ∑ s ∈ Finset.range N,
            (-1 : ℂ) ^ s * (2 : ℂ) ^ s * (TauCeti.Real.erfcAsympCoeff s : ℂ) /
              (x : ℂ) ^ (2 * s)‖ <
      ‖exp (-(x : ℂ) ^ 2 / 4) * (x : ℂ) ^ (-(1 / 2 : ℂ) - 1 / 2)‖ *
        ((2 : ℝ) ^ N * TauCeti.Real.erfcAsympCoeff N / x ^ (2 * N)) := by
  have hsum_eq : exp (-(x : ℂ) ^ 2 / 4) * (x : ℂ) ^ (-(1 / 2 : ℂ) - 1 / 2) *
        ∑ s ∈ Finset.range N,
          (-1 : ℂ) ^ s * (2 : ℂ) ^ s * (TauCeti.Real.erfcAsympCoeff s : ℂ) /
            (x : ℂ) ^ (2 * s) =
      parabolicCylinderUAsympSum (1 / 2) (x : ℂ) N := by
    rw [parabolicCylinderUAsympSum_def]; congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by rw [parabolicCylinderUAsympCoeff_half]
  have hre_pos : ((x : ℂ) ^ 2 / 4).re = x ^ 2 / 4 := by
    rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
  have hre_neg : (-(x : ℂ) ^ 2 / 4).re = -x ^ 2 / 4 := by
    rw [← ofReal_pow, ← ofReal_neg, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
  rw [hsum_eq, parabolicCylinderU_half_ofReal, parabolicCylinderUAsympSum_half_ofReal N hx,
    ← mul_sub, ← ofReal_sub, norm_mul, norm_mul, Complex.norm_exp, hre_pos,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real,
    Real.norm_eq_abs]
  have hlt := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt N (div_pos hx (Real.sqrt_pos.mpr two_pos))
  refine (mul_lt_mul_of_pos_left hlt
    (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (div_pos Real.pi_pos two_pos)))).trans_eq ?_
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow2 : (x / Real.sqrt 2) ^ (2 * N) = x ^ (2 * N) / 2 ^ N := by
    rw [div_pow, pow_mul (Real.sqrt 2), hsq2]
  have hy2 : (x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := by rw [div_pow, hsq2]
  have hexp_eq : Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnorm_pre : ‖exp (-(x : ℂ) ^ 2 / 4) * (x : ℂ) ^ (-(1 / 2 : ℂ) - 1 / 2)‖ =
      Real.exp (-x ^ 2 / 4) * x⁻¹ := by
    rw [norm_mul, Complex.norm_exp, hre_neg, show -(1 / 2 : ℂ) - 1 / 2 = -1 by norm_num,
      cpow_neg_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
  rw [hy2, hpow2, Real.sqrt_div Real.pi_nonneg 2, hnorm_pre]
  have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  calc Real.exp (x ^ 2 / 4) * (Real.sqrt π / Real.sqrt 2) *
        (Real.exp (-(x ^ 2 / 2)) / (Real.sqrt π * (x / Real.sqrt 2)) *
          (TauCeti.Real.erfcAsympCoeff N / (x ^ (2 * N) / 2 ^ N)))
      = (Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 2))) *
          ((Real.sqrt π / Real.sqrt 2) / (Real.sqrt π * (x / Real.sqrt 2))) *
          (2 ^ N * TauCeti.Real.erfcAsympCoeff N / x ^ (2 * N)) := by field_simp [hpi, h2, hx.ne']
    _ = _ := by rw [hexp_eq]; field_simp [hpi, h2, hx.ne']

/-- **Sharpness counterexample on the negative real ray**: for `a = 1 / 2`, the primary asymptotic
formula fails along `z = -x` (`x → +∞`) because the Stokes-switched exponentially growing term
`exp (x ^ 2 / 4)` dominates `exp (-x ^ 2 / 4) * x⁻¹`. -/
theorem not_exists_primary_asymp_on_neg_real :
    ¬ ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ‖parabolicCylinderU (1 / 2) (-(x : ℂ)) -
          exp (-(x : ℂ) ^ 2 / 4) * (-(x : ℂ)) ^ (-1 : ℂ)‖ ≤
        C * ‖exp (-(x : ℂ) ^ 2 / 4) * (-(x : ℂ)) ^ (-1 : ℂ)‖ := by
  rintro ⟨C, hC⟩; obtain ⟨X, hX⟩ := eventually_atTop.mp hC
  let M : ℝ := (|C| + 1) / Real.sqrt (π / 2)
  have hpi2 : 0 < Real.sqrt (π / 2) := Real.sqrt_pos.mpr (div_pos Real.pi_pos two_pos)
  have hexp_top : Tendsto (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (n := 2) two_ne_zero).atTop_div_const
      (by norm_num))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hexp_top.eventually_gt_atTop M)
  let x : ℝ := max (max X 1) x₀
  have hx1 : 1 ≤ x := (le_max_right X 1).trans (le_max_left _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hbound := hX x ((le_max_left X 1).trans (le_max_left _ _))
  have hU_eq : parabolicCylinderU (1 / 2) (-(x : ℂ)) =
      exp ((x : ℂ) ^ 2 / 4) * (Real.sqrt (π / 2) : ℂ) *
        (TauCeti.Real.erfc (-x / Real.sqrt 2) : ℂ) := by
    simpa only [ofReal_neg, neg_sq] using parabolicCylinderU_half_ofReal (-x)
  have herfc_ge : 1 ≤ TauCeti.Real.erfc (-x / Real.sqrt 2) := by
    rw [neg_div, TauCeti.Real.erfc_neg]
    have hle : TauCeti.Real.erfc (x / Real.sqrt 2) ≤ 1 := by
      rw [← TauCeti.Real.erfc_zero]
      exact TauCeti.Real.strictAnti_erfc.antitone (div_nonneg hx_pos.le (Real.sqrt_nonneg 2))
    linarith
  have hre_pos : ((x : ℂ) ^ 2 / 4).re = x ^ 2 / 4 := by
    rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
  have hre_neg : (-(x : ℂ) ^ 2 / 4).re = -x ^ 2 / 4 := by
    rw [← ofReal_pow, ← ofReal_neg, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
  have hU_norm : Real.exp (x ^ 2 / 4) * Real.sqrt (π / 2) ≤
      ‖parabolicCylinderU (1 / 2) (-(x : ℂ))‖ := by
    rw [hU_eq, norm_mul, norm_mul, Complex.norm_exp, hre_pos, Complex.norm_real,
      Real.norm_of_nonneg hpi2.le, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left herfc_ge (by positivity))
  have hrem_norm : ‖exp (-(x : ℂ) ^ 2 / 4) * (-(x : ℂ)) ^ (-1 : ℂ)‖ ≤ 1 := by
    rw [cpow_neg_one, norm_mul, Complex.norm_exp, hre_neg, norm_inv, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hx_pos.le]
    have hexp_le : Real.exp (-x ^ 2 / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
    have hinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    nlinarith [Real.exp_pos (-x ^ 2 / 4)]
  have hU_upper : ‖parabolicCylinderU (1 / 2) (-(x : ℂ))‖ ≤ |C| + 1 := by
    have htri := norm_add_le
      (parabolicCylinderU (1 / 2) (-(x : ℂ)) - exp (-(x : ℂ) ^ 2 / 4) * (-(x : ℂ)) ^ (-1 : ℂ))
      (exp (-(x : ℂ) ^ 2 / 4) * (-(x : ℂ)) ^ (-1 : ℂ))
    rw [sub_add_cancel] at htri
    have hC_le : C * ‖exp (-(x : ℂ) ^ 2 / 4) * (-(x : ℂ)) ^ (-1 : ℂ)‖ ≤ |C| :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hrem_norm (abs_nonneg C)).trans_eq (mul_one _))
    linarith
  have hM_le : Real.exp (x ^ 2 / 4) ≤ M := (le_div_iff₀ hpi2).mpr (hU_norm.trans hU_upper)
  have hM_lt : M < Real.exp (x ^ 2 / 4) := hx₀ x (le_max_right _ _)
  linarith

end Witnesses

end Complex

end
