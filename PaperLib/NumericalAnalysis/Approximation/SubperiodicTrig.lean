module

public import PaperLib.NumericalAnalysis.Approximation.Dubiner

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Videnskii's Inequality and Subperiodic Trigonometric Ehlich--Zeller Inequalities

This module proves Videnskii's sharp weighted Bernstein-type inequality on subperiodic intervals
$[-\alpha, \alpha]$ ($0 < \alpha < \pi$) via a Blaschke conformal pull-back to the unit disk,
together with Vianello's real subperiodic trigonometric Ehlich--Zeller inequalities for Chebyshev
zero and Chebyshev--Lobatto extrema meshes transported via
`Polynomial.Chebyshev.trigChebyshevMap` on any compact interval $[a, b]$ with $b - a \le 2\pi$,
and concrete sharpness and failure witnesses.

## Main declarations

* `Polynomial.Chebyshev.videnskii_trig_Ioo`: open-interval quadratic Videnskii inequality
  $(\nu\, w_\alpha(\tau))^2 T(\tau)^2 + (T'(\tau))^2 \le (\nu\, w_\alpha(\tau))^2 M^2$ on
  $(-\alpha, \alpha)$.
* `Polynomial.Chebyshev.abs_deriv_le_videnskii_Ioo`: derivative bound
  $\lvert T'(\tau) \rvert \le \nu\, w_\alpha(\tau) \sqrt{M^2 - T(\tau)^2}$ on $(-\alpha, \alpha)$.
* `Polynomial.Chebyshev.videnskii_trig_Icc`: cleared-denominator Videnskii inequality valid on all
  of $[-\alpha, \alpha]$.
* `Polynomial.Chebyshev.sSup_abs_Icc_le_image_subperiodic_trig_chebyshevZeroPoints`,
  `Polynomial.Chebyshev.sSup_abs_Icc_le_image_subperiodic_trig_chebyshevExtremaPoints` (and
  `_nat` specializations): Vianello's subperiodic trigonometric Ehlich--Zeller inequalities for
  real trigonometric polynomials on $[a, b]$ ($a \le b$, $b - a \le 2\pi$).
* `Polynomial.Chebyshev.videnskii_trig_sharp_degree_one`,
  `Polynomial.Chebyshev.not_exists_const_subperiodic_trig_chebyshevZeroPoints_self`: degree-$1$
  equality witness for Videnskii's inequality and $m = 1$ mesh failure witness on
  $[-\pi / 2, \pi / 2]$.

## References

* Leokadia Bialas-Ciez, Dimitri Jordan Kenne, Alvise Sommariva, Marco Vianello, *Chebyshev
  admissible meshes and Lebesgue constants of complex polynomial projections*, arXiv:2311.06511
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Topology

namespace Polynomial.Chebyshev

/-! ### Blaschke conformal pull-back helpers for Videnskii's inequality -/

private lemma differentiable_of_isTrigPolyDegLE {ν : ℕ} {f : ℝ → ℂ}
    (hf : Complex.IsTrigPolyDegLE ν f) : Differentiable ℝ f := by
  rcases Complex.isTrigPolyDegLE_iff.mp hf with ⟨a, b, hfab⟩
  have hsum : Differentiable ℝ (fun θ : ℝ ↦ ∑ k ∈ Finset.range (ν + 1),
      (a k * Complex.cos ((k : ℂ) * θ) + b k * Complex.sin ((k : ℂ) * θ))) := by
    refine Differentiable.fun_sum fun k _ ↦ ?_
    have harg : Differentiable ℝ (fun θ : ℝ ↦ (k : ℂ) * (θ : ℂ)) :=
      Complex.ofRealCLM.differentiable.const_mul (k : ℂ)
    exact (((Complex.differentiable_cos.restrictScalars ℝ).comp harg).const_mul (a k)).add
      (((Complex.differentiable_sin.restrictScalars ℝ).comp harg).const_mul (b k))
  exact fun θ ↦ (hsum θ).congr_of_eventuallyEq (Filter.Eventually.of_forall hfab)

private lemma differentiable_real_of_isTrigPolyDegLE {ν : ℕ} {f : ℝ → ℝ}
    (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) : Differentiable ℝ f := fun θ ↦
  ((Complex.reCLM.differentiable.comp (differentiable_of_isTrigPolyDegLE hf))
    θ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)

private lemma videnskii_q_bounds {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    let q := Real.tan (α / 4)
    0 < q ∧ q < 1 ∧ Real.tan (α / 2) = 2 * q / (1 - q ^ 2) ∧
      Real.sin (α / 2) = 2 * q / (1 + q ^ 2) := by
  intro q
  have hq0 : 0 < q := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hq1 : q < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have htan2 : Real.tan (α / 2) = 2 * q / (1 - q ^ 2) := by
    simpa [q, show 2 * (α / 4) = α / 2 by ring] using (Real.tan_two_mul (x := α / 4))
  have hcos_pos : 0 < Real.cos (α / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin2 : Real.sin (α / 2) = 2 * q / (1 + q ^ 2) := by
    rw [show α / 2 = 2 * (α / 4) by ring, Real.sin_two_mul]
    have hq_def : q = Real.sin (α / 4) / Real.cos (α / 4) := Real.tan_eq_sin_div_cos _
    have h1 : 1 + q ^ 2 = (Real.cos (α / 4))⁻¹ ^ 2 := by
      rw [hq_def, div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
        add_comm, Real.sin_sq_add_cos_sq, one_div, inv_pow]
    rw [h1, hq_def]; field_simp [hcos_pos.ne']
  exact ⟨hq0, hq1, htan2, hsin2⟩

private lemma exp_two_mul_arctan_mul_I (t : ℝ) :
    Complex.exp (Complex.I * (2 * Real.arctan t : ℝ)) =
      (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) := by
  have hexp : Complex.exp (Complex.I * (Real.arctan t : ℝ)) =
      (1 + Complex.I * (t : ℂ)) / (Real.sqrt (1 + t ^ 2) : ℂ) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_arctan, Real.sin_arctan]; push_cast; ring
  have hsq : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hdenom : (1 - Complex.I * (t : ℂ)) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul] at hre
    norm_num at hre
  rw [show Complex.I * ((2 * Real.arctan t : ℝ) : ℂ) =
      (2 : ℕ) * (Complex.I * (Real.arctan t : ℝ)) by push_cast; ring,
    Complex.exp_natCast_mul, hexp, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hsq.le]
  have hid : (1 - Complex.I * (t : ℂ)) * (1 + Complex.I * (t : ℂ)) = ((1 + t ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -t ^ 2 * Complex.I_sq
  rw [← hid]; field_simp [hdenom]

private lemma one_add_mul_eq_mul_conj {c : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    1 + (c : ℂ) * z = z * starRingEnd ℂ (z + (c : ℂ)) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; norm_num at hz
  have hconj : starRingEnd ℂ z = z⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num)
  rw [map_add, Complex.conj_ofReal, hconj, mul_add, mul_inv_cancel₀ hz0]; ring

private lemma blaschke_circle_norm {q : ℝ} (hq1 : q < 1) (hq0 : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) :
    (1 + (q : ℂ) * z ≠ 0) ∧ (1 - (q : ℂ) * z ≠ 0) ∧ (z + (q : ℂ) ≠ 0) ∧ (z - (q : ℂ) ≠ 0) ∧
      ‖(z + (q : ℂ)) / (1 + (q : ℂ) * z)‖ = 1 ∧ ‖(z - (q : ℂ)) / (1 - (q : ℂ) * z)‖ = 1 := by
  have hqz : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have h1p : 1 + (q : ℂ) * z ≠ 0 := fun h ↦ by
    have : ‖(q : ℂ) * z‖ = 1 := by
      rw [show (q : ℂ) * z = -1 from eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    linarith
  have h1m : 1 - (q : ℂ) * z ≠ 0 := fun h ↦ by
    have : ‖(q : ℂ) * z‖ = 1 := by rw [show (q : ℂ) * z = 1 from (sub_eq_zero.mp h).symm, norm_one]
    linarith
  have hzp : z + (q : ℂ) ≠ 0 := fun h ↦ by
    have : ‖z‖ = q := by
      rw [show z = -(q : ℂ) from eq_neg_of_add_eq_zero_left h, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hq0.le]
    linarith
  have hzm : z - (q : ℂ) ≠ 0 := fun h ↦ by
    have : ‖z‖ = q := by
      rw [show z = (q : ℂ) from sub_eq_zero.mp h, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    linarith
  have hnorm_pm : ∀ c : ℝ, z + (c : ℂ) ≠ 0 → ‖(z + (c : ℂ)) / (1 + (c : ℂ) * z)‖ = 1 :=
    fun c hzc ↦ by
      rw [norm_div, one_add_mul_eq_mul_conj hz, norm_mul, hz, one_mul, Complex.norm_conj,
        div_self (norm_ne_zero_iff.mpr hzc)]
  refine ⟨h1p, h1m, hzp, hzm, hnorm_pm q hzp, ?_⟩
  simpa [sub_eq_add_neg, neg_mul] using hnorm_pm (-q) (by simpa [sub_eq_add_neg] using hzm)

private lemma blaschke_zeta_eq_exp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ψ : ℝ) :
    let z := Complex.exp (Complex.I * (ψ : ℂ))
    let τ := 2 * Real.arctan (2 * q / (1 - q ^ 2) * Real.sin ψ)
    ((z - (q : ℂ)) * (1 + (q : ℂ) * z)) / ((z + (q : ℂ)) * (1 - (q : ℂ) * z)) =
      Complex.exp (Complex.I * (τ : ℝ)) := by
  intro z τ
  have hz : ‖z‖ = 1 := by simp [z]
  have hcirc := blaschke_circle_norm hq1 hq0 hz
  have h1mq2 : (1 - (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (show 1 - q ^ 2 ≠ 0 by nlinarith)
  have hsin_eq : z - z⁻¹ = 2 * Complex.I * (Real.sin ψ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, show -(ψ : ℂ) * Complex.I = -(Complex.I * ψ) by ring,
      show (ψ : ℂ) * Complex.I = Complex.I * ψ by ring, Complex.exp_neg]
    simp only [z]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hz2 : z ^ 2 - 1 = z * (z - z⁻¹) := by
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _; field_simp [hz0]
  have hnum : (z - (q : ℂ)) * (1 + (q : ℂ) * z) =
      z * ((1 - (q : ℂ) ^ 2) + 2 * Complex.I * (q : ℂ) * (Real.sin ψ : ℂ)) := by
    linear_combination (q : ℂ) * hz2 + (q : ℂ) * z * hsin_eq
  have hden : (z + (q : ℂ)) * (1 - (q : ℂ) * z) =
      z * ((1 - (q : ℂ) ^ 2) - 2 * Complex.I * (q : ℂ) * (Real.sin ψ : ℂ)) := by
    linear_combination -(q : ℂ) * hz2 - (q : ℂ) * z * hsin_eq
  have hdiv_ne : 1 - Complex.I * ((2 * q / (1 - q ^ 2) * Real.sin ψ : ℝ) : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul] at hre
    norm_num at hre
  have hratio : ((z - (q : ℂ)) * (1 + (q : ℂ) * z)) / ((z + (q : ℂ)) * (1 - (q : ℂ) * z)) =
      (1 + Complex.I * ((2 * q / (1 - q ^ 2) * Real.sin ψ : ℝ) : ℂ)) /
        (1 - Complex.I * ((2 * q / (1 - q ^ 2) * Real.sin ψ : ℝ) : ℂ)) := by
    rw [hnum, hden]
    have hd_ne : (z + (q : ℂ)) * (1 - (q : ℂ) * z) ≠ 0 := mul_ne_zero hcirc.2.2.1 hcirc.2.1
    rw [hden] at hd_ne
    rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    apply (div_eq_div_iff (right_ne_zero_of_mul hd_ne) hdiv_ne).mpr
    push_cast; field_simp [h1mq2]
  rw [hratio, ← exp_two_mul_arctan_mul_I]

private lemma eval_div_derivative_prod_X_sub_C (s : Multiset ℂ) {z : ℂ}
    (hz : ∀ α ∈ s, z ≠ α) :
    ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).derivative.eval z /
        ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval z =
      (s.map fun α ↦ (z - α)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    have hzα : z - α ≠ 0 := sub_ne_zero.mpr (hz α (Multiset.mem_cons_self α s))
    have hzs : ∀ β ∈ s, z ≠ β := fun β hβ ↦ hz β (Multiset.mem_cons_of_mem hβ)
    have hPz : ((s.map fun β ↦ Polynomial.X - Polynomial.C β).prod).eval z ≠ 0 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      refine Multiset.prod_ne_zero fun hq ↦ ?_
      simp only [Multiset.mem_map, Function.comp_apply, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hq
      rcases hq with ⟨β, hβ, h0⟩; exact hzs β hβ (sub_eq_zero.mp h0)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← ih hzs]
    field_simp [hzα, hPz]

private lemma re_div_sub_le_half {z α : ℂ} (hz : ‖z‖ = 1) (hα : 1 < ‖α‖) :
    (z / (z - α)).re ≤ 1 / 2 := by
  have hns : 0 < Complex.normSq (z - α) :=
    Complex.normSq_pos.mpr fun h ↦ by rw [sub_eq_zero.mp h] at hz; linarith
  have hid : (2 * (z / (z - α)).re - 1) * Complex.normSq (z - α) = ‖z‖ ^ 2 - ‖α‖ ^ 2 := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hne := hns.ne'; field_simp [hne]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [hz] at hid; nlinarith [norm_nonneg α]

private lemma re_log_deriv_poly_outside_le {P : ℂ[X]} {d : ℕ} (hP0 : P ≠ 0)
    (hdeg : P.natDegree ≤ d) (hroots : ∀ α ∈ P.roots, 1 < ‖α‖) {z : ℂ} (hz : ‖z‖ = 1) :
    (z * P.derivative.eval z / P.eval z).re ≤ (d : ℝ) / 2 := by
  let Q : ℂ[X] := (P.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod
  have hPQ : P = Polynomial.C P.leadingCoeff * Q := (IsAlgClosed.splits P).eq_prod_roots
  have hdiv : P.derivative.eval z / P.eval z = Q.derivative.eval z / Q.eval z := by
    rw [hPQ, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C]
    exact mul_div_mul_left _ _ (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  have hmul_sum : ∀ s : Multiset ℂ, z * s.sum = (s.map (z * ·)).sum := fun s ↦
    Multiset.induction_on s (by simp) fun _ _ ih ↦ by simp [mul_add, ih]
  have hlog : z * P.derivative.eval z / P.eval z = (P.roots.map fun α ↦ z / (z - α)).sum := by
    rw [mul_div_assoc, hdiv, eval_div_derivative_prod_X_sub_C P.roots
      (fun α hα heq ↦ lt_irrefl _ (heq ▸ hz ▸ hroots α hα)), hmul_sum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ by dsimp; ring)
  have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s ↦
    Multiset.induction_on s (by simp) fun _ _ ih ↦ by simp [ih]
  rw [hlog, hre_sum, Multiset.map_map]
  refine (Multiset.sum_map_le_sum_map _ (fun _ ↦ (1 / 2 : ℝ)) fun α hα ↦
    re_div_sub_le_half hz (hroots α hα)).trans ?_
  have hcard : (P.roots.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.card_roots'.trans hdeg
  simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]; linarith

private lemma normSq_exp_I_mul_add_real (ψ c : ℝ) :
    ‖Complex.exp (Complex.I * (ψ : ℂ)) + (c : ℂ)‖ ^ 2 = 1 + c ^ 2 + 2 * c * Real.cos ψ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  rw [mul_comm Complex.I (ψ : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq ψ

private lemma re_div_one_add_mul_eq {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ((c : ℂ) * z / (1 + (c : ℂ) * z)).re = 1 / 2 - (1 - c ^ 2) / (2 * ‖z + (c : ℂ)‖ ^ 2) := by
  have hnorm_ne : ‖z + (c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ by
    have : ‖z‖ = |c| := by
      rw [show z = -(c : ℂ) from eq_neg_of_add_eq_zero_left h, norm_neg,
        Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hden_normSq : Complex.normSq (1 + (c : ℂ) * z) = ‖z + (c : ℂ)‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, one_add_mul_eq_mul_conj hz, norm_mul, hz, one_mul,
      Complex.norm_conj]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at this; linarith
  have hns_add : ‖z + (c : ℂ)‖ ^ 2 = 1 + 2 * c * z.re + c ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    linarith
  rw [Complex.div_re, hden_normSq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero]
  field_simp; rw [hns_add]; linear_combination 2 * c ^ 2 * hz_sq

private lemma re_log_deriv_D0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ν : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    let D₀ : ℂ[X] := (1 + Polynomial.C (q : ℂ) * Polynomial.X) ^ (2 * ν) *
      (1 - Polynomial.C (q : ℂ) * Polynomial.X) ^ (2 * ν)
    let S : ℝ := (1 - q ^ 2) / ‖z + (q : ℂ)‖ ^ 2 + (1 - q ^ 2) / ‖z - (q : ℂ)‖ ^ 2
    (z * D₀.derivative.eval z / D₀.eval z).re = 2 * (ν : ℝ) - (ν : ℝ) * S := by
  intro D₀ S
  have hcirc := blaschke_circle_norm hq1 hq0 hz
  have hp1_ne : (1 + (q : ℂ) * z) ^ (2 * ν) ≠ 0 := pow_ne_zero _ hcirc.1
  have hm1_ne : (1 - (q : ℂ) * z) ^ (2 * ν) ≠ 0 := pow_ne_zero _ hcirc.2.1
  have hderiv : D₀.derivative.eval z =
      (2 * (ν : ℂ)) * (q : ℂ) * (1 + (q : ℂ) * z) ^ (2 * ν - 1) * (1 - (q : ℂ) * z) ^ (2 * ν) -
      (2 * (ν : ℂ)) * (q : ℂ) * (1 + (q : ℂ) * z) ^ (2 * ν) *
        (1 - (q : ℂ) * z) ^ (2 * ν - 1) := by
    simp only [D₀, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one, zero_sub, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simp [D₀]
  have hexp : 1 ≤ 2 * ν := by omega
  have hp_pow : (1 + (q : ℂ) * z) ^ (2 * ν - 1) * (1 + (q : ℂ) * z) =
      (1 + (q : ℂ) * z) ^ (2 * ν) := by rw [← pow_succ, Nat.sub_add_cancel hexp]
  have hm_pow : (1 - (q : ℂ) * z) ^ (2 * ν - 1) * (1 - (q : ℂ) * z) =
      (1 - (q : ℂ) * z) ^ (2 * ν) := by rw [← pow_succ, Nat.sub_add_cancel hexp]
  have hquot : z * D₀.derivative.eval z / D₀.eval z =
      (2 * (ν : ℂ)) * ((q : ℂ) * z / (1 + (q : ℂ) * z) +
        ((-q : ℝ) : ℂ) * z / (1 + ((-q : ℝ) : ℂ) * z)) := by
    have hD₀z : D₀.eval z = (1 + (q : ℂ) * z) ^ (2 * ν) * (1 - (q : ℂ) * z) ^ (2 * ν) := by
      simp [D₀]
    rw [hD₀z, hderiv]
    apply (div_eq_iff (mul_ne_zero hp1_ne hm1_ne)).mpr
    calc z * ((2 * (ν : ℂ)) * (q : ℂ) * (1 + (q : ℂ) * z) ^ (2 * ν - 1) *
            (1 - (q : ℂ) * z) ^ (2 * ν) -
          (2 * (ν : ℂ)) * (q : ℂ) * (1 + (q : ℂ) * z) ^ (2 * ν) *
            (1 - (q : ℂ) * z) ^ (2 * ν - 1))
        = (2 * (ν : ℂ)) * ((q : ℂ) * z * (1 + (q : ℂ) * z) ^ (2 * ν - 1) *
              (1 - (q : ℂ) * z) ^ (2 * ν) -
            (q : ℂ) * z * (1 + (q : ℂ) * z) ^ (2 * ν) * (1 - (q : ℂ) * z) ^ (2 * ν - 1)) := by
            ring
      _ = (2 * (ν : ℂ)) * ((q : ℂ) * z / (1 + (q : ℂ) * z) +
              ((-q : ℝ) : ℂ) * z / (1 + ((-q : ℝ) : ℂ) * z)) *
            ((1 + (q : ℂ) * z) ^ (2 * ν) * (1 - (q : ℂ) * z) ^ (2 * ν)) := by
          push_cast
          rw [show (1 + -(q : ℂ) * z) = 1 - (q : ℂ) * z by ring]
          field_simp [hcirc.1, hcirc.2.1]; rw [← hp_pow, ← hm_pow]; ring
  rw [hquot]
  have h2ν : (2 * (ν : ℂ)) = ((2 * (ν : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h2ν, Complex.re_ofReal_mul, Complex.add_re,
    re_div_one_add_mul_eq (by rw [abs_of_pos hq0]; exact hq1) hz,
    re_div_one_add_mul_eq (by rw [abs_neg, abs_of_pos hq0]; exact hq1) hz]
  simp only [Complex.ofReal_neg, neg_sq, ← sub_eq_add_neg]; dsimp [S]; ring

private lemma blaschke_pow_mul_eq_div {w q : ℂ} (h1p : 1 + q * w ≠ 0) (h1m : 1 - q * w ≠ 0)
    {ν m₁ m₂ : ℕ} (hm : m₁ + m₂ = 2 * ν) :
    ((w - q) / (1 - q * w)) ^ m₁ * ((w + q) / (1 + q * w)) ^ m₂ =
      ((w - q) ^ m₁ * (1 - q * w) ^ m₂ * (w + q) ^ m₂ * (1 + q * w) ^ m₁) /
        ((1 + q * w) ^ (2 * ν) * (1 - q * w) ^ (2 * ν)) := by
  rw [div_pow, div_pow, div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ h1m) (pow_ne_zero _ h1p))
    (mul_ne_zero (pow_ne_zero _ h1p) (pow_ne_zero _ h1m))).mpr
  have hp : (1 + q * w) ^ m₁ * (1 + q * w) ^ m₂ = (1 + q * w) ^ (2 * ν) := by rw [← pow_add, hm]
  have hq : (1 - q * w) ^ m₁ * (1 - q * w) ^ m₂ = (1 - q * w) ^ (2 * ν) := by rw [← pow_add, hm]
  calc (w - q) ^ m₁ * (w + q) ^ m₂ * ((1 + q * w) ^ (2 * ν) * (1 - q * w) ^ (2 * ν))
      = (w - q) ^ m₁ * (w + q) ^ m₂ *
          (((1 + q * w) ^ m₁ * (1 + q * w) ^ m₂) * ((1 - q * w) ^ m₁ * (1 - q * w) ^ m₂)) := by
        rw [hp, hq]
    _ = (w - q) ^ m₁ * (1 - q * w) ^ m₂ * (w + q) ^ m₂ * (1 + q * w) ^ m₁ *
          ((1 - q * w) ^ m₁ * (1 + q * w) ^ m₂) := by ring

private lemma natDegree_blaschke_term_le {q : ℂ} {ν m₁ m₂ : ℕ} (hm : m₁ + m₂ = 2 * ν) (c : ℂ) :
    (Polynomial.C c * (Polynomial.X - Polynomial.C q) ^ m₁ *
      (1 - Polynomial.C q * Polynomial.X) ^ m₂ *
      (Polynomial.X + Polynomial.C q) ^ m₂ *
      (1 + Polynomial.C q * Polynomial.X) ^ m₁).natDegree ≤ 4 * ν := by
  have h1m : (1 - Polynomial.C q * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  have h1p : (1 + Polynomial.C q * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  have hp1 : ((Polynomial.X - Polynomial.C q) ^ m₁).natDegree ≤ m₁ :=
    Polynomial.natDegree_pow_le.trans (by simp)
  have hp2 : ((1 - Polynomial.C q * Polynomial.X) ^ m₂).natDegree ≤ m₂ :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m₂ h1m)
  have hp3 : ((Polynomial.X + Polynomial.C q) ^ m₂).natDegree ≤ m₂ :=
    Polynomial.natDegree_pow_le.trans (by simp)
  have hp4 : ((1 + Polynomial.C q * Polynomial.X) ^ m₁).natDegree ≤ m₁ :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m₁ h1p)
  have hC : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
  have hd1 := Polynomial.natDegree_mul_le
    (p := Polynomial.C c * (Polynomial.X - Polynomial.C q) ^ m₁ *
      (1 - Polynomial.C q * Polynomial.X) ^ m₂ * (Polynomial.X + Polynomial.C q) ^ m₂)
    (q := (1 + Polynomial.C q * Polynomial.X) ^ m₁)
  have hd2 := Polynomial.natDegree_mul_le
    (p := Polynomial.C c * (Polynomial.X - Polynomial.C q) ^ m₁ *
      (1 - Polynomial.C q * Polynomial.X) ^ m₂)
    (q := (Polynomial.X + Polynomial.C q) ^ m₂)
  have hd3 := Polynomial.natDegree_mul_le
    (p := Polynomial.C c * (Polynomial.X - Polynomial.C q) ^ m₁)
    (q := (1 - Polynomial.C q * Polynomial.X) ^ m₂)
  have hd4 := Polynomial.natDegree_mul_le
    (p := Polynomial.C c) (q := (Polynomial.X - Polynomial.C q) ^ m₁)
  omega

private lemma videnskii_blaschke_psi {α M : ℝ} {ν : ℕ} {T : ℝ → ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hν : 1 ≤ ν) (hM0 : 0 < M)
    (hT : Complex.IsTrigPolyDegLE ν (fun τ ↦ (T τ : ℂ)))
    (hM : ∀ τ ∈ Set.Icc (-α) α, |T τ| ≤ M) (ψ : ℝ) :
    let q := Real.tan (α / 4)
    let z := Complex.exp (Complex.I * (ψ : ℂ))
    let S := (1 - q ^ 2) / ‖z + (q : ℂ)‖ ^ 2 + (1 - q ^ 2) / ‖z - (q : ℂ)‖ ^ 2
    let τ : ℝ → ℝ := fun φ ↦ 2 * Real.arctan (Real.tan (α / 2) * Real.sin φ)
    ((ν : ℝ) * S) ^ 2 * T (τ ψ) ^ 2 + (deriv T (τ ψ) * deriv τ ψ) ^ 2 ≤
      ((ν : ℝ) * S) ^ 2 * M ^ 2 := by
  intro q z S τ
  have hqb := videnskii_q_bounds hα0 hαπ
  change 0 < q ∧ q < 1 ∧ Real.tan (α / 2) = 2 * q / (1 - q ^ 2) ∧
    Real.sin (α / 2) = 2 * q / (1 + q ^ 2) at hqb
  rcases hqb with ⟨hq0, hq1, htan2, _⟩
  rcases Complex.isTrigPolyDegLE_iff.mp hT with ⟨a, b, hTab⟩
  let D₀ : ℂ[X] := (1 + Polynomial.C (q : ℂ) * Polynomial.X) ^ (2 * ν) *
    (1 - Polynomial.C (q : ℂ) * Polynomial.X) ^ (2 * ν)
  let Qtilde : ℂ[X] := ∑ k ∈ Finset.range (ν + 1),
    (Polynomial.C ((a k - Complex.I * b k) / 2) *
        (Polynomial.X - Polynomial.C (q : ℂ)) ^ (ν + k) *
        (1 - Polynomial.C (q : ℂ) * Polynomial.X) ^ (ν - k) *
        (Polynomial.X + Polynomial.C (q : ℂ)) ^ (ν - k) *
        (1 + Polynomial.C (q : ℂ) * Polynomial.X) ^ (ν + k) +
      Polynomial.C ((a k + Complex.I * b k) / 2) *
        (Polynomial.X - Polynomial.C (q : ℂ)) ^ (ν - k) *
        (1 - Polynomial.C (q : ℂ) * Polynomial.X) ^ (ν + k) *
        (Polynomial.X + Polynomial.C (q : ℂ)) ^ (ν + k) *
        (1 + Polynomial.C (q : ℂ) * Polynomial.X) ^ (ν - k))
  let Q : ℂ → ℂ := fun w ↦ Qtilde.eval w / D₀.eval w
  let W₀ : ℂ → ℂ := fun w ↦
    ((w + (q : ℂ)) / (1 + (q : ℂ) * w)) ^ ν * ((w - (q : ℂ)) / (1 - (q : ℂ) * w)) ^ ν
  have hQtilde_deg : Qtilde.natDegree ≤ 4 * ν := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkν : k ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (natDegree_blaschke_term_le (by omega) _) (natDegree_blaschke_term_le (by omega) _))
  have hD₀_deg : D₀.natDegree ≤ 4 * ν := by
    have h1 : (1 + Polynomial.C (q : ℂ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
    have h2 : (1 - Polynomial.C (q : ℂ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
    calc D₀.natDegree ≤ ((1 + Polynomial.C (q : ℂ) * Polynomial.X) ^ (2 * ν)).natDegree +
          ((1 - Polynomial.C (q : ℂ) * Polynomial.X) ^ (2 * ν)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (2 * ν) * 1 + (2 * ν) * 1 := by
          gcongr <;> exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ ‹_›)
      _ = 4 * ν := by ring
  have hD₀_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, D₀.eval w ≠ 0 := fun w hw ↦ by
    have hw1 : ‖w‖ ≤ 1 := by simpa using hw
    have hqz : ‖(q : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]; nlinarith
    have hp : 1 + (q : ℂ) * w ≠ 0 := fun h ↦ by
      have : ‖(q : ℂ) * w‖ = 1 := by
        rw [show (q : ℂ) * w = -1 from eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
      linarith
    have hm : 1 - (q : ℂ) * w ≠ 0 := fun h ↦ by
      have : ‖(q : ℂ) * w‖ = 1 := by
        rw [show (q : ℂ) * w = 1 from (sub_eq_zero.mp h).symm, norm_one]
      linarith
    simp only [D₀, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hm)
  have hQ_diff : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ Q w := fun w hw ↦
    Qtilde.differentiableAt.div D₀.differentiableAt (hD₀_ne w hw)
  have hQ_eq_circle : ∀ φ : ℝ, Q (Complex.exp (Complex.I * (φ : ℂ))) =
      W₀ (Complex.exp (Complex.I * (φ : ℂ))) * (T (τ φ) : ℂ) := fun φ ↦ by
    let w := Complex.exp (Complex.I * (φ : ℂ))
    have hw : ‖w‖ = 1 := by simp [w]
    have hcirc := blaschke_circle_norm hq1 hq0 hw
    have hζ : ((w - (q : ℂ)) * (1 + (q : ℂ) * w)) /
        ((w + (q : ℂ)) * (1 - (q : ℂ) * w)) = Complex.exp (Complex.I * (τ φ : ℝ)) := by
      simpa [τ, htan2, w] using blaschke_zeta_eq_exp hq0 hq1 φ
    have hτ_eq : (T (τ φ) : ℂ) = ∑ k ∈ Finset.range (ν + 1),
        (((a k - Complex.I * b k) / 2) * Complex.exp (Complex.I * (τ φ : ℝ)) ^ k +
         ((a k + Complex.I * b k) / 2) * Complex.exp (Complex.I * (τ φ : ℝ)) ^ (-k : ℤ)) := by
      rw [hTab (τ φ)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_natCast_mul, ← Complex.exp_intCast_mul, Complex.cos, Complex.sin]
      push_cast
      rw [show (k : ℂ) * (Complex.I * (τ φ : ℂ)) = (k : ℂ) * (τ φ : ℂ) * Complex.I by ring,
        show -(k : ℂ) * (Complex.I * (τ φ : ℂ)) = -((k : ℂ) * (τ φ : ℂ)) * Complex.I by ring]
      ring
    let Bp : ℂ := (w + (q : ℂ)) / (1 + (q : ℂ) * w)
    let Bm : ℂ := (w - (q : ℂ)) / (1 - (q : ℂ) * w)
    have hBp0 : Bp ≠ 0 := div_ne_zero hcirc.2.2.1 hcirc.1
    have hBm0 : Bm ≠ 0 := div_ne_zero hcirc.2.2.2.1 hcirc.2.1
    have hζB : Complex.exp (Complex.I * (τ φ : ℝ)) = Bm / Bp := by
      rw [← hζ]; dsimp only [Bp, Bm]; field_simp [hcirc.1, hcirc.2.1, hcirc.2.2.1]
    rw [hτ_eq, Finset.mul_sum]
    simp only [Q, Qtilde, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkν : k ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hν_eq : ν - k + k = ν := Nat.sub_add_cancel hkν
    have hW0_pos : Bp ^ ν * Bm ^ ν * (Bm / Bp) ^ k = Bm ^ (ν + k) * Bp ^ (ν - k) := by
      have h1 : Bp ^ ν = Bp ^ (ν - k) * Bp ^ k := by rw [← pow_add, hν_eq]
      calc Bp ^ ν * Bm ^ ν * (Bm / Bp) ^ k
          = (Bp ^ (ν - k) * Bp ^ k) * Bm ^ ν * (Bm ^ k / Bp ^ k) := by rw [h1, div_pow Bm Bp k]
        _ = (Bm ^ ν * Bm ^ k) * Bp ^ (ν - k) * (Bp ^ k / Bp ^ k) := by ring
        _ = Bm ^ (ν + k) * Bp ^ (ν - k) := by rw [div_self (pow_ne_zero _ hBp0), mul_one, pow_add]
    have hW0_neg : Bp ^ ν * Bm ^ ν * (Bm / Bp) ^ (-k : ℤ) = Bm ^ (ν - k) * Bp ^ (ν + k) := by
      have h1 : Bm ^ ν = Bm ^ (ν - k) * Bm ^ k := by rw [← pow_add, hν_eq]
      calc Bp ^ ν * Bm ^ ν * (Bm / Bp) ^ (-k : ℤ)
          = Bp ^ ν * (Bm ^ (ν - k) * Bm ^ k) * (Bp ^ k / Bm ^ k) := by
              rw [h1, zpow_neg, zpow_natCast, div_pow Bm Bp k, inv_div]
        _ = Bm ^ (ν - k) * (Bp ^ ν * Bp ^ k) * (Bm ^ k / Bm ^ k) := by ring
        _ = Bm ^ (ν - k) * Bp ^ (ν + k) := by rw [div_self (pow_ne_zero _ hBm0), mul_one, pow_add]
    have hD₀w : D₀.eval w = (1 + (q : ℂ) * w) ^ (2 * ν) * (1 - (q : ℂ) * w) ^ (2 * ν) := by
      simp [D₀]
    have hWw : W₀ w = Bp ^ ν * Bm ^ ν := rfl
    rw [hWw, hζB, mul_add, mul_left_comm (Bp ^ ν * Bm ^ ν), hW0_pos,
      mul_left_comm (Bp ^ ν * Bm ^ ν), hW0_neg,
      blaschke_pow_mul_eq_div hcirc.1 hcirc.2.1 (by omega : (ν + k) + (ν - k) = 2 * ν),
      blaschke_pow_mul_eq_div hcirc.1 hcirc.2.1 (by omega : (ν - k) + (ν + k) = 2 * ν), ← hD₀w]
    ring
  have hτ_mem : ∀ φ : ℝ, τ φ ∈ Set.Icc (-α) α := fun φ ↦ by
    have htan_pos : 0 < Real.tan (α / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have harctan : Real.arctan (Real.tan (α / 2)) = α / 2 :=
      Real.arctan_tan (by linarith) (by linarith)
    have hlo : -(α / 2) ≤ Real.arctan (Real.tan (α / 2) * Real.sin φ) := by
      calc -(α / 2) = Real.arctan (-Real.tan (α / 2)) := by rw [Real.arctan_neg, harctan]
        _ ≤ Real.arctan (Real.tan (α / 2) * Real.sin φ) :=
            Real.arctan_mono (by nlinarith [Real.neg_one_le_sin φ])
    have hhi : Real.arctan (Real.tan (α / 2) * Real.sin φ) ≤ α / 2 :=
      (Real.arctan_mono (by nlinarith [Real.sin_le_one φ])).trans_eq harctan
    exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
  have hW₀_norm : ∀ {w : ℂ}, ‖w‖ = 1 → ‖W₀ w‖ = 1 := fun {w} hw ↦ by
    have hcirc := blaschke_circle_norm hq1 hq0 hw
    simp only [W₀, norm_mul, norm_pow, hcirc.2.2.2.2.1, hcirc.2.2.2.2.2, one_pow, mul_one]
  have hQ_closed : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖Q w‖ ≤ M := fun w hw ↦ by
    have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
      closure_ball (0 : ℂ) one_ne_zero
    have hdiffCont : DiffContOnCl ℂ Q (Metric.ball 0 1) :=
      ⟨fun u hu ↦ (hQ_diff u (Metric.ball_subset_closedBall hu)).differentiableWithinAt,
       fun u hu ↦ (hQ_diff u (hcl ▸ hu)).continuousAt.continuousWithinAt⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiffCont
      (fun ζ hζ ↦ ?_) (hcl.symm ▸ hw)
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hζ
    have hζ_exp : Complex.exp (Complex.I * (ζ.arg : ℂ)) = ζ := by
      rw [mul_comm]; simpa [hζ] using Complex.norm_mul_exp_arg_mul_I ζ
    rw [← hζ_exp, hQ_eq_circle ζ.arg, norm_mul,
      hW₀_norm (by simp : ‖Complex.exp (Complex.I * (ζ.arg : ℂ))‖ = 1), one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact hM (τ ζ.arg) (hτ_mem ζ.arg)
  have hz : ‖z‖ = 1 := by simp [z]
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hz]
  have hW₀z_norm : ‖W₀ z‖ = 1 := hW₀_norm hz
  have hW₀z_ne : W₀ z ≠ 0 := norm_ne_zero_iff.mp (by rw [hW₀z_norm]; exact one_ne_zero)
  have hlog_bound : ∀ lam : ℂ, M < ‖lam‖ →
      (-(z * deriv Q z / (lam - Q z))).re ≤ (ν : ℝ) * S := fun lam hlam ↦ by
    let Gtilde : ℂ[X] := Polynomial.C lam * D₀ - Qtilde
    have hGt_deg : Gtilde.natDegree ≤ 4 * ν := (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le.trans (by simp)).trans hD₀_deg) hQtilde_deg)
    have hGt_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Gtilde.eval w ≠ 0 := fun w hw h0 ↦ by
      have hQ_eq : Q w = lam := by
        have : lam * D₀.eval w - Qtilde.eval w = 0 := by simpa [Gtilde] using h0
        dsimp [Q]; rw [(sub_eq_zero.mp this).symm, mul_div_cancel_right₀ _ (hD₀_ne w hw)]
      have := hQ_closed w hw; rw [hQ_eq] at this; linarith
    have hGt0 : Gtilde ≠ 0 := fun h ↦ hGt_ne 0 (by simp) (by simp [h])
    have hGt_roots : ∀ α ∈ Gtilde.roots, 1 < ‖α‖ := fun α hα ↦ by
      by_contra! hle
      exact hGt_ne α (by simpa using hle) ((Polynomial.mem_roots hGt0).mp hα)
    have h1 := re_log_deriv_poly_outside_le hGt0 hGt_deg hGt_roots hz
    have h2 : (z * D₀.derivative.eval z / D₀.eval z).re = 2 * (ν : ℝ) - (ν : ℝ) * S := by
      simpa [D₀, S] using re_log_deriv_D0 hq0 hq1 ν hz
    have hQ_deriv : deriv Q z =
        (Qtilde.derivative.eval z * D₀.eval z - Qtilde.eval z * D₀.derivative.eval z) /
          D₀.eval z ^ 2 := ((Qtilde.hasDerivAt z).div (D₀.hasDerivAt z) (hD₀_ne z hz_mem)).deriv
    have hGt_deriv : Gtilde.derivative.eval z =
        lam * D₀.derivative.eval z - Qtilde.derivative.eval z := by simp [Gtilde]
    have hGt_eval : Gtilde.eval z = lam * D₀.eval z - Qtilde.eval z := by simp [Gtilde]
    have hGt_z : Gtilde.eval z ≠ 0 := hGt_ne z hz_mem
    have hD₀_z : D₀.eval z ≠ 0 := hD₀_ne z hz_mem
    have hlamQ_eq : lam - Q z = Gtilde.eval z / D₀.eval z := by
      dsimp [Q]; rw [hGt_eval, sub_div, mul_div_cancel_right₀ _ hD₀_z]
    have hid : -(z * deriv Q z / (lam - Q z)) =
        z * Gtilde.derivative.eval z / Gtilde.eval z - z * D₀.derivative.eval z / D₀.eval z := by
      rw [hQ_deriv, hlamQ_eq, hGt_deriv]
      field_simp [hGt_z, hD₀_z]
      rw [hGt_eval]; ring
    rw [hid, Complex.sub_re]
    have h4 : ((4 * ν : ℕ) : ℝ) / 2 = 2 * (ν : ℝ) := by push_cast; ring
    rw [h4] at h1; linarith
  have hcirc := blaschke_circle_norm hq1 hq0 hz
  have hQ_z_deriv : z * deriv Q z = W₀ z *
      (((ν : ℝ) * S * T (τ ψ) : ℝ) - Complex.I * ((deriv T (τ ψ) * deriv τ ψ : ℝ) : ℂ)) := by
    let bp : ℂ → ℂ := fun w ↦ (w + (q : ℂ)) / (1 + (q : ℂ) * w)
    let bm : ℂ → ℂ := fun w ↦ (w - (q : ℂ)) / (1 - (q : ℂ) * w)
    have hbp_d : HasDerivAt bp ((1 - (q : ℂ) ^ 2) / (1 + (q : ℂ) * z) ^ 2) z := by
      have h := ((hasDerivAt_id z).add_const (q : ℂ)).div
        ((hasDerivAt_const z (1 : ℂ)).add ((hasDerivAt_id z).const_mul (q : ℂ))) hcirc.1
      exact h.congr_deriv (by simp only [Pi.add_apply, id_eq]; ring)
    have hbm_d : HasDerivAt bm ((1 - (q : ℂ) ^ 2) / (1 - (q : ℂ) * z) ^ 2) z := by
      have h := ((hasDerivAt_id z).sub_const (q : ℂ)).div
        ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (q : ℂ))) hcirc.2.1
      exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    have hW₀_d : HasDerivAt W₀ (W₀ z * (((ν : ℝ) * S : ℝ) : ℂ) / z) z := by
      refine (hbp_d.pow ν).mul (hbm_d.pow ν) |>.congr_deriv ?_
      have hz0 : z ≠ 0 := Complex.exp_ne_zero _
      have hbpz : bp z ≠ 0 := div_ne_zero hcirc.2.2.1 hcirc.1
      have hbmz : bm z ≠ 0 := div_ne_zero hcirc.2.2.2.1 hcirc.2.1
      have h1p_fac : (z + (q : ℂ)) * (1 + (q : ℂ) * z) = z * (‖z + (q : ℂ)‖ : ℂ) ^ 2 := by
        rw [one_add_mul_eq_mul_conj hz, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have h1m_fac : (z - (q : ℂ)) * (1 - (q : ℂ) * z) = z * (‖z - (q : ℂ)‖ : ℂ) ^ 2 := by
        have h := one_add_mul_eq_mul_conj (c := -q) hz
        simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h
        rw [h, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hpow_p : bp z ^ (ν - 1) * bp z = bp z ^ ν := by rw [← pow_succ, Nat.sub_add_cancel hν]
      have hpow_m : bm z ^ (ν - 1) * bm z = bm z ^ ν := by rw [← pow_succ, Nat.sub_add_cancel hν]
      have hterm1 : (ν : ℂ) * bp z ^ (ν - 1) * ((1 - (q : ℂ) ^ 2) / (1 + (q : ℂ) * z) ^ 2) *
          bm z ^ ν =
          W₀ z * ((ν : ℂ) * ((1 - (q : ℂ) ^ 2) / (z * (‖z + (q : ℂ)‖ : ℂ) ^ 2))) := by
        change (ν : ℂ) * bp z ^ (ν - 1) * ((1 - (q : ℂ) ^ 2) / (1 + (q : ℂ) * z) ^ 2) *
            bm z ^ ν =
          (bp z ^ ν * bm z ^ ν) *
            ((ν : ℂ) * ((1 - (q : ℂ) ^ 2) / (z * (‖z + (q : ℂ)‖ : ℂ) ^ 2)))
        rw [← hpow_p, ← h1p_fac]; dsimp only [bp]; field_simp [hz0, hcirc.1, hcirc.2.2.1, hbpz]
      have hterm2 : bp z ^ ν * ((ν : ℂ) * bm z ^ (ν - 1) *
          ((1 - (q : ℂ) ^ 2) / (1 - (q : ℂ) * z) ^ 2)) =
          W₀ z * ((ν : ℂ) * ((1 - (q : ℂ) ^ 2) / (z * (‖z - (q : ℂ)‖ : ℂ) ^ 2))) := by
        change bp z ^ ν * ((ν : ℂ) * bm z ^ (ν - 1) *
            ((1 - (q : ℂ) ^ 2) / (1 - (q : ℂ) * z) ^ 2)) =
          (bp z ^ ν * bm z ^ ν) *
            ((ν : ℂ) * ((1 - (q : ℂ) ^ 2) / (z * (‖z - (q : ℂ)‖ : ℂ) ^ 2)))
        rw [← hpow_m, ← h1m_fac]; dsimp only [bm]; field_simp [hz0, hcirc.2.1, hcirc.2.2.2.1, hbmz]
      simp only [Pi.pow_apply]; rw [hterm1, hterm2]; dsimp only [S]; push_cast
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hexp_d : HasDerivAt (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ)))
        (Complex.I * z) ψ := by
      have h := (Complex.hasDerivAt_exp (Complex.I * (ψ : ℂ))).comp ψ
        ((Complex.ofRealCLM.hasDerivAt (x := ψ)).const_mul Complex.I)
      exact h.congr_deriv (by simp [z, mul_comm])
    have hL : HasDerivAt (fun φ : ℝ ↦ Q (Complex.exp (Complex.I * (φ : ℂ))))
        (deriv Q z * (Complex.I * z)) ψ :=
      show HasDerivAt (Q ∘ fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) _ ψ from
        (hQ_diff z hz_mem).hasDerivAt.comp ψ hexp_d
    have hT_diff : Differentiable ℝ T := differentiable_real_of_isTrigPolyDegLE hT
    have hτ_diff : DifferentiableAt ℝ τ ψ :=
      (((Real.differentiableAt_sin).const_mul _).arctan).const_mul 2
    have hTτ_d : HasDerivAt (fun φ : ℝ ↦ (T (τ φ) : ℂ))
        ((deriv T (τ ψ) * deriv τ ψ : ℝ) : ℂ) ψ :=
      ((hT_diff (τ ψ)).hasDerivAt.comp ψ hτ_diff.hasDerivAt).ofReal_comp
    have hW₀_comp : HasDerivAt (fun φ : ℝ ↦ W₀ (Complex.exp (Complex.I * (φ : ℂ))))
        (W₀ z * (((ν : ℝ) * S : ℝ) : ℂ) / z * (Complex.I * z)) ψ :=
      show HasDerivAt (W₀ ∘ fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) _ ψ from
        hW₀_d.comp ψ hexp_d
    have hR : HasDerivAt (fun φ : ℝ ↦ W₀ (Complex.exp (Complex.I * (φ : ℂ))) * (T (τ φ) : ℂ))
        ((W₀ z * (((ν : ℝ) * S : ℝ) : ℂ) / z) * (Complex.I * z) * (T (τ ψ) : ℂ) +
          W₀ z * ((deriv T (τ ψ) * deriv τ ψ : ℝ) : ℂ)) ψ :=
      hW₀_comp.mul hTτ_d
    have huniq := (hL.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun φ ↦ (hQ_eq_circle φ).symm)).unique hR
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    calc Complex.I * (z * deriv Q z) = deriv Q z * (Complex.I * z) := by ring
      _ = W₀ z * (((ν : ℝ) * S : ℝ) : ℂ) / z * (Complex.I * z) * ↑(T (τ ψ)) +
            W₀ z * ↑(deriv T (τ ψ) * deriv τ ψ) := huniq
      _ = Complex.I * (W₀ z * (↑((ν : ℝ) * S * T (τ ψ)) -
            Complex.I * ↑(deriv T (τ ψ) * deriv τ ψ))) := by
          push_cast; field_simp [hz0]; ring_nf; rw [Complex.I_sq]; ring
  let A : ℝ := (ν : ℝ) * S
  let T₀ : ℝ := T (τ ψ)
  let T₁ : ℝ := deriv T (τ ψ) * deriv τ ψ
  let R : ℝ := Real.sqrt ((A * T₀) ^ 2 + T₁ ^ 2)
  have hS_pos : 0 < S := add_pos
    (div_pos (by nlinarith) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcirc.2.2.1)))
    (div_pos (by nlinarith) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcirc.2.2.2.1)))
  have hA_pos : 0 < A := mul_pos (by exact_mod_cast hν) hS_pos
  have hR_le : R ≤ A * M := by
    by_contra! hgt
    have hR_pos : 0 < R := (mul_pos hA_pos hM0).trans hgt
    let r : ℝ := (M + R / A) / 2
    have hr_gt : M < r := by
      have : M < R / A := (lt_div_iff₀ hA_pos).mpr (by linarith); dsimp [r]; linarith
    have hr_pos : 0 < r := hM0.trans hr_gt
    have hAr_lt : A * r < R := by dsimp [r]; field_simp [hA_pos.ne']; linarith
    let c : ℝ := (A * T₀) / R
    let s : ℝ := T₁ / R
    let ω : ℂ := (c : ℂ) + (s : ℂ) * Complex.I
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hR_pos.ne')]
      exact (Real.sq_sqrt (by positivity)).symm
    have hω_norm : ‖ω‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add_mul_I]
      exact hcs_sq
    let lam : ℂ := (r : ℂ) * W₀ z * ω
    have hlam_norm : M < ‖lam‖ := by
      simpa [lam, norm_mul, hW₀z_norm, hω_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        using hr_gt
    have hb := hlog_bound lam hlam_norm
    have hQz : Q z = W₀ z * (T₀ : ℂ) := by simpa [z, T₀] using hQ_eq_circle ψ
    let v : ℂ := (r : ℂ) * ω - (T₀ : ℂ)
    have hv_ne : v ≠ 0 := fun h ↦ by
      have : ‖(r : ℂ) * ω‖ = ‖(T₀ : ℂ)‖ := by rw [sub_eq_zero.mp h]
      rw [norm_mul, hω_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_real, Real.norm_eq_abs] at this
      linarith [hM (τ ψ) (hτ_mem ψ)]
    have hdiv_eq : -(z * deriv Q z / (lam - Q z)) =
        -(((A * T₀ : ℝ) : ℂ) - Complex.I * (T₁ : ℂ)) / v := by
      rw [hQ_z_deriv, hQz]
      have h1 : lam - W₀ z * (T₀ : ℂ) = W₀ z * v := by dsimp [lam, v]; ring
      rw [h1]
      change -(W₀ z * (((A * T₀ : ℝ) : ℂ) - Complex.I * (T₁ : ℂ)) / (W₀ z * v)) = _
      rw [← neg_div, show -(W₀ z * (((A * T₀ : ℝ) : ℂ) - Complex.I * (T₁ : ℂ))) =
          W₀ z * (-(((A * T₀ : ℝ) : ℂ) - Complex.I * (T₁ : ℂ))) by ring,
        mul_div_mul_left _ _ hW₀z_ne]
    rw [hdiv_eq, Complex.div_re] at hb
    have hns_v : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv_ne
    have hmul := (div_le_iff₀ hns_v).mp (by simpa [← add_div] using hb :
      ((-(((A * T₀ : ℝ) : ℂ) - Complex.I * (T₁ : ℂ))).re * v.re +
        (-(((A * T₀ : ℝ) : ℂ) - Complex.I * (T₁ : ℂ))).im * v.im) / Complex.normSq v ≤ A)
    have hcalc : (-(((A * T₀ : ℝ) : ℂ) - Complex.I * (T₁ : ℂ))).re * v.re +
          (-(((A * T₀ : ℝ) : ℂ) - Complex.I * (T₁ : ℂ))).im * v.im =
        -(A * T₀) * (r * c - T₀) + T₁ * (r * s) := by simp [v, ω]
    have hns_calc : Complex.normSq v = r ^ 2 - 2 * r * T₀ * c + T₀ ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [v, ω, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, zero_mul, sub_zero, add_zero, mul_one]
      linear_combination r ^ 2 * hcs_sq
    rw [hcalc, hns_calc] at hmul
    have hr_le : r * (A * T₀ * c + T₁ * s) ≤ r * (A * r) := by linarith
    have hcs_eq : A * T₀ * c + T₁ * s = R := by
      dsimp [c, s]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hR_pos.ne']
      have hR2 : R ^ 2 = (A * T₀) ^ 2 + T₁ ^ 2 := by dsimp [R]; exact Real.sq_sqrt (by positivity)
      linarith [show R * R = R ^ 2 by ring,
        show A * T₀ * (A * T₀) + T₁ * T₁ = (A * T₀) ^ 2 + T₁ ^ 2 by ring]
    have hR_le_Ar : R ≤ A * r := (mul_le_mul_iff_right₀ hr_pos).mp (hcs_eq ▸ hr_le)
    linarith
  have hsq : R ^ 2 ≤ (A * M) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_le 2
  rw [show R ^ 2 = (A * T₀) ^ 2 + T₁ ^ 2 by dsimp [R]; exact Real.sq_sqrt (by positivity),
    mul_pow A T₀, mul_pow A M] at hsq
  exact hsq

private lemma sin_sq_sub_sin_sq_pos {α τ : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hτ : τ ∈ Set.Ioo (-α) α) :
    0 < Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2 := by
  have hid : Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2 = (Real.cos τ - Real.cos α) / 2 := by
    rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub,
      show 2 * (α / 2) = α by ring, show 2 * (τ / 2) = τ by ring]
    linarith
  rw [hid]
  have habs_lt : |τ| < α := abs_lt.mpr hτ
  have hcos : Real.cos α < Real.cos |τ| :=
    Real.strictAntiOn_cos ⟨abs_nonneg τ, habs_lt.le.trans hαπ.le⟩ ⟨hα0.le, hαπ.le⟩ habs_lt
  rw [Real.cos_abs] at hcos; linarith

/-! ### Videnskii's subperiodic Bernstein inequality -/

/-- **Videnskii's subperiodic Bernstein inequality (open interval)**: for $0 < \alpha < \pi$,
a real trigonometric polynomial $T$ of degree at most $\nu$ with $\lvert T \rvert \le M$ on
$[-\alpha, \alpha]$, and $\tau \in (-\alpha, \alpha)$,
$$
  \left(\nu\,\frac{\cos(\tau/2)}{\sqrt{\sin^2(\alpha/2) - \sin^2(\tau/2)}}\right)^2 T(\tau)^2 +
    (T'(\tau))^2 \le
  \left(\nu\,\frac{\cos(\tau/2)}{\sqrt{\sin^2(\alpha/2) - \sin^2(\tau/2)}}\right)^2 M^2.
$$ -/
theorem videnskii_trig_Ioo {α M : ℝ} {ν : ℕ} {T : ℝ → ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hT : Complex.IsTrigPolyDegLE ν (fun τ ↦ (T τ : ℂ)))
    (hM : ∀ τ ∈ Set.Icc (-α) α, |T τ| ≤ M)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-α) α) :
    ((ν : ℝ) * (Real.cos (τ / 2) /
      Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2))) ^ 2 * T τ ^ 2 +
      deriv T τ ^ 2 ≤
    ((ν : ℝ) * (Real.cos (τ / 2) /
      Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2))) ^ 2 * M ^ 2 := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · obtain ⟨c, hc⟩ := Complex.isTrigPolyDegLE_zero_iff.mp hT
    have hTeq : T = fun _ ↦ c.re := _root_.funext fun θ ↦
      (Complex.ofReal_re (T θ)).symm.trans (congrArg Complex.re (hc θ))
    rw [hTeq, deriv_const]; simp
  have hM0 : 0 ≤ M := (abs_nonneg (T 0)).trans (hM 0 ⟨by linarith, hα0.le⟩)
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · have hT0 : T τ = 0 := abs_nonpos_iff.mp (hM τ ⟨hτ.1.le, hτ.2.le⟩)
    have hTev : T =ᶠ[𝓝 τ] fun _ ↦ 0 := Filter.Eventually.mono (Ioo_mem_nhds hτ.1 hτ.2)
      fun x hx ↦ abs_nonpos_iff.mp (hM x ⟨hx.1.le, hx.2.le⟩)
    rw [hT0, hTev.deriv_eq, deriv_const]; simp
  obtain ⟨hq0, hq1, htan2, hsin2⟩ := videnskii_q_bounds hα0 hαπ
  let q : ℝ := Real.tan (α / 4)
  have htanα_pos : 0 < Real.tan (α / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hu_lt : |Real.tan (τ / 2) / Real.tan (α / 2)| < 1 := by
    rw [abs_div, abs_of_pos htanα_pos, div_lt_one htanα_pos, abs_lt]
    constructor
    · rw [← Real.tan_neg]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hαπ])
        (by linarith [hτ.2, hαπ]) (by linarith [hτ.1])
    · exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hτ.1, hαπ])
        (by linarith [hαπ]) (by linarith [hτ.2])
  let u : ℝ := Real.tan (τ / 2) / Real.tan (α / 2)
  let ψ : ℝ := Real.arcsin u
  have hψ_mem : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hu_lt).1,
     Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hu_lt).2⟩
  have hsinψ : Real.sin ψ = u := Real.sin_arcsin (abs_lt.mp hu_lt).1.le (abs_lt.mp hu_lt).2.le
  let τmap : ℝ → ℝ := fun φ ↦ 2 * Real.arctan (Real.tan (α / 2) * Real.sin φ)
  have hτmap_ψ : τmap ψ = τ := by
    dsimp only [τmap]
    rw [hsinψ, show Real.tan (α / 2) * u = Real.tan (τ / 2) by
        dsimp [u]; exact mul_div_cancel₀ _ htanα_pos.ne',
      Real.arctan_tan (by linarith [hτ.1, hαπ]) (by linarith [hτ.2, hαπ])]
    ring
  have hcosψ_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ_mem
  have hcosτ_pos : 0 < Real.cos (τ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, hαπ], by linarith [hτ.2, hαπ]⟩
  have hτmap_deriv : deriv τmap ψ =
      2 * Real.tan (α / 2) * Real.cos ψ * Real.cos (τ / 2) ^ 2 := by
    have hinner : HasDerivAt (fun φ : ℝ ↦ Real.tan (α / 2) * Real.sin φ)
        (Real.tan (α / 2) * Real.cos ψ) ψ :=
      (Real.hasDerivAt_sin ψ).const_mul (Real.tan (α / 2))
    have hd : HasDerivAt τmap
        (2 * (1 / (1 + (Real.tan (α / 2) * Real.sin ψ) ^ 2) * (Real.tan (α / 2) * Real.cos ψ)))
        ψ := hinner.arctan.const_mul 2
    rw [hd.deriv, hsinψ, show Real.tan (α / 2) * u = Real.tan (τ / 2) by
      dsimp [u]; exact mul_div_cancel₀ _ htanα_pos.ne']
    have hcos_sq : 1 + Real.tan (τ / 2) ^ 2 = (Real.cos (τ / 2))⁻¹ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcosτ_pos.ne'),
        add_comm, Real.sin_sq_add_cos_sq, one_div, inv_pow]
    rw [hcos_sq]; field_simp [hcosτ_pos.ne']
  have hτ'_pos : 0 < deriv τmap ψ := by rw [hτmap_deriv]; positivity
  let z : ℂ := Complex.exp (Complex.I * (ψ : ℂ))
  let S : ℝ := (1 - q ^ 2) / ‖z + (q : ℂ)‖ ^ 2 + (1 - q ^ 2) / ‖z - (q : ℂ)‖ ^ 2
  have hA_sq : ‖z + (q : ℂ)‖ ^ 2 = 1 + q ^ 2 + 2 * q * Real.cos ψ :=
    normSq_exp_I_mul_add_real ψ q
  have hB_sq : ‖z - (q : ℂ)‖ ^ 2 = 1 + q ^ 2 - 2 * q * Real.cos ψ := by
    simpa [sub_eq_add_neg] using normSq_exp_I_mul_add_real ψ (-q)
  have h1mq_pos : 0 < 1 - q ^ 2 := by nlinarith
  have hAB_eq : ‖z + (q : ℂ)‖ ^ 2 * ‖z - (q : ℂ)‖ ^ 2 =
      (1 - q ^ 2) ^ 2 / Real.cos (τ / 2) ^ 2 := by
    rw [hA_sq, hB_sq]
    have h1 : (1 + q ^ 2 + 2 * q * Real.cos ψ) * (1 + q ^ 2 - 2 * q * Real.cos ψ) =
        (1 - q ^ 2) ^ 2 + 4 * q ^ 2 * Real.sin ψ ^ 2 := by
      linear_combination -4 * q ^ 2 * (Real.sin_sq_add_cos_sq ψ)
    have h2 : 4 * q ^ 2 * Real.sin ψ ^ 2 = (1 - q ^ 2) ^ 2 * Real.tan (τ / 2) ^ 2 := by
      rw [hsinψ]; dsimp only [u]; rw [htan2]; field_simp [hq0.ne', h1mq_pos.ne']; ring
    rw [h1, h2, Real.tan_eq_sin_div_cos, div_pow]
    have hcos2 : Real.cos (τ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hcosτ_pos.ne'
    rw [eq_div_iff hcos2, add_mul, mul_assoc ((1 - q ^ 2) ^ 2), div_mul_cancel₀ _ hcos2,
      ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hS_eq : S = 2 * (1 + q ^ 2) / (1 - q ^ 2) * Real.cos (τ / 2) ^ 2 := by
    dsimp only [S]
    have hA_pos : 0 < ‖z + (q : ℂ)‖ ^ 2 := by rw [hA_sq]; nlinarith [Real.neg_one_le_cos ψ]
    have hB_pos : 0 < ‖z - (q : ℂ)‖ ^ 2 := by rw [hB_sq]; nlinarith [Real.cos_le_one ψ]
    rw [div_add_div _ _ hA_pos.ne' hB_pos.ne', hAB_eq, hA_sq, hB_sq]
    field_simp [h1mq_pos.ne', hcosτ_pos.ne']; ring
  have hsin_diff_pos : 0 < Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2 :=
    sin_sq_sub_sin_sq_pos hα0 hαπ hτ
  have hsinα_pos : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcosα_pos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hprod_eq : Real.sin (α / 2) * Real.cos ψ =
      Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2) / Real.cos (τ / 2) := by
    have hsq_eq : (Real.sin (α / 2) * Real.cos ψ * Real.cos (τ / 2)) ^ 2 =
        Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.cos_sq' ψ, hsinψ]
      have hu_eq : u = (Real.sin (τ / 2) / Real.cos (τ / 2)) /
          (Real.sin (α / 2) / Real.cos (α / 2)) := by
        dsimp [u]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      rw [hu_eq]
      field_simp [hcosτ_pos.ne', hcosα_pos.ne', hsinα_pos.ne']
      rw [Real.cos_sq' (α / 2), Real.cos_sq' (τ / 2)]; ring
    rw [eq_div_iff hcosτ_pos.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sin (α / 2) * Real.cos ψ * Real.cos (τ / 2)),
      hsq_eq]
  have hw_conv : S / deriv τmap ψ =
      Real.cos (τ / 2) / Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2) := by
    rw [hS_eq, hτmap_deriv, htan2]
    have hdiv_step : (2 * (1 + q ^ 2) / (1 - q ^ 2) * Real.cos (τ / 2) ^ 2) /
        (2 * (2 * q / (1 - q ^ 2)) * Real.cos ψ * Real.cos (τ / 2) ^ 2) =
        1 / ((2 * q / (1 + q ^ 2)) * Real.cos ψ) := by
      field_simp [hq0.ne', h1mq_pos.ne', hcosψ_pos.ne', hcosτ_pos.ne']
    rw [hdiv_step, ← hsin2, hprod_eq, one_div_div]
  have hS_conv : S = (Real.cos (τ / 2) /
      Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2)) * deriv τmap ψ := by
    rw [← hw_conv, div_mul_cancel₀ _ hτ'_pos.ne']
  have hblaschke := videnskii_blaschke_psi hα0 hαπ hν hM_pos hT hM ψ
  change ((ν : ℝ) * S) ^ 2 * T (τmap ψ) ^ 2 + (deriv T (τmap ψ) * deriv τmap ψ) ^ 2 ≤
    ((ν : ℝ) * S) ^ 2 * M ^ 2 at hblaschke
  rw [hτmap_ψ, hS_conv] at hblaschke
  have hfac : ∀ X : ℝ,
      ((ν : ℝ) * (Real.cos (τ / 2) /
        Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2) * deriv τmap ψ)) ^ 2 * X =
      ((ν : ℝ) * (Real.cos (τ / 2) /
        Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2))) ^ 2 * X *
          deriv τmap ψ ^ 2 := fun X ↦ by ring
  have hmul_p : (deriv T τ * deriv τmap ψ) ^ 2 = deriv T τ ^ 2 * deriv τmap ψ ^ 2 :=
    mul_pow _ _ 2
  rw [hfac (T τ ^ 2), hfac (M ^ 2), hmul_p, ← add_mul] at hblaschke
  exact le_of_mul_le_mul_right hblaschke (sq_pos_of_pos hτ'_pos)

/-- **Videnskii's subperiodic Bernstein derivative bound (open interval)**: for $0 < \alpha < \pi$,
a real trigonometric polynomial $T$ of degree at most $\nu$ with $\lvert T \rvert \le M$ on
$[-\alpha, \alpha]$, and $\tau \in (-\alpha, \alpha)$,
$$
  \lvert T'(\tau) \rvert \le
  \nu\,\frac{\cos(\tau/2)}{\sqrt{\sin^2(\alpha/2) - \sin^2(\tau/2)}}\,\sqrt{M^2 - T(\tau)^2}.
$$ -/
theorem abs_deriv_le_videnskii_Ioo {α M : ℝ} {ν : ℕ} {T : ℝ → ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hT : Complex.IsTrigPolyDegLE ν (fun τ ↦ (T τ : ℂ)))
    (hM : ∀ τ ∈ Set.Icc (-α) α, |T τ| ≤ M)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (-α) α) :
    |deriv T τ| ≤ (ν : ℝ) * (Real.cos (τ / 2) /
      Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2)) *
      Real.sqrt (M ^ 2 - T τ ^ 2) := by
  have hvid := videnskii_trig_Ioo hα0 hαπ hT hM hτ
  have hsin_pos : 0 < Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2 :=
    sin_sq_sub_sin_sq_pos hα0 hαπ hτ
  have hcos_pos : 0 < Real.cos (τ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, hαπ], by linarith [hτ.2, hαπ]⟩
  have hT_le : T τ ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp (hM τ ⟨hτ.1.le, hτ.2.le⟩)]
  have hsq : deriv T τ ^ 2 ≤ ((ν : ℝ) * (Real.cos (τ / 2) /
      Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2)) *
      Real.sqrt (M ^ 2 - T τ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hT_le)]; linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ (ν : ℝ) * (Real.cos (τ / 2) /
    Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2)) * Real.sqrt (M ^ 2 - T τ ^ 2))]
  exact Real.sqrt_le_sqrt hsq

/-- **Videnskii's subperiodic Bernstein inequality (closed interval, cleared denominators)**: for
$0 < \alpha < \pi$, a real trigonometric polynomial $T$ of degree at most $\nu$ with
$\lvert T \rvert \le M$ on $[-\alpha, \alpha]$, and every $\tau \in [-\alpha, \alpha]$,
$$
  \bigl(\sin^2(\alpha/2) - \sin^2(\tau/2)\bigr)\, (T'(\tau))^2 +
    \nu^2 \cos^2(\tau/2)\, T(\tau)^2 \le
  \nu^2 \cos^2(\tau/2)\, M^2.
$$ -/
theorem videnskii_trig_Icc {α M : ℝ} {ν : ℕ} {T : ℝ → ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hT : Complex.IsTrigPolyDegLE ν (fun τ ↦ (T τ : ℂ)))
    (hM : ∀ τ ∈ Set.Icc (-α) α, |T τ| ≤ M)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-α) α) :
    (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2) * deriv T τ ^ 2 +
      (ν : ℝ) ^ 2 * Real.cos (τ / 2) ^ 2 * T τ ^ 2 ≤
    (ν : ℝ) ^ 2 * Real.cos (τ / 2) ^ 2 * M ^ 2 := by
  rcases eq_or_lt_of_le hτ.1 with hτ_lo | hlo
  · have hT_le : T τ ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp (hM τ hτ)]
    rw [← hτ_lo]; simp only [neg_div, Real.sin_neg, neg_sq, sub_self, zero_mul, zero_add]
    rw [hτ_lo]; exact mul_le_mul_of_nonneg_left hT_le (by positivity)
  rcases eq_or_lt_of_le hτ.2 with hτ_hi | hhi
  · have hT_le : T τ ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp (hM τ hτ)]
    rw [hτ_hi, sub_self, zero_mul, zero_add, ← hτ_hi]
    exact mul_le_mul_of_nonneg_left hT_le (by positivity)
  have hvid := videnskii_trig_Ioo hα0 hαπ hT hM ⟨hlo, hhi⟩
  have hsin_pos : 0 < Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2 :=
    sin_sq_sub_sin_sq_pos hα0 hαπ ⟨hlo, hhi⟩
  have hmul := mul_le_mul_of_nonneg_left hvid hsin_pos.le
  have hsimp : ∀ X : ℝ,
      (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2) *
        (((ν : ℝ) * (Real.cos (τ / 2) /
          Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2))) ^ 2 * X) =
      (ν : ℝ) ^ 2 * Real.cos (τ / 2) ^ 2 * X := fun X ↦ by
    rw [mul_pow, div_pow, Real.sq_sqrt hsin_pos.le]; field_simp [hsin_pos.ne']
  rw [mul_add, hsimp (T τ ^ 2), hsimp (M ^ 2)] at hmul; linarith

/-! ### Vianello's subperiodic trigonometric Ehlich--Zeller inequalities -/

private lemma chebyshevZeroPoints_angle_cover {N : ℕ} (hN : 1 ≤ N) :
    ∀ θ ∈ Set.Icc 0 Real.pi, ∃ θ' ∈ Set.Icc 0 Real.pi,
      Real.cos θ' ∈ chebyshevZeroPoints N ∧ |θ - θ'| ≤ Real.pi / (2 * (N : ℝ)) := by
  intro θ hθ; obtain ⟨j, hj, hdist⟩ := exists_mem_Icc_abs_sub_chebyshevZeroAngle_le hN hθ
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hj_ge : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj_le : (j : ℝ) ≤ N := by exact_mod_cast hjN
  refine ⟨(2 * (j : ℝ) - 1) * Real.pi / (2 * (N : ℝ)),
    ⟨div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩,
    (mem_chebyshevZeroPoints_iff N _).mpr ⟨j, hj, rfl⟩, hdist⟩

private lemma chebyshevExtremaPoints_angle_cover {N : ℕ} (hN : 1 ≤ N) :
    ∀ θ ∈ Set.Icc 0 Real.pi, ∃ θ' ∈ Set.Icc 0 Real.pi,
      Real.cos θ' ∈ chebyshevExtremaPoints N ∧ |θ - θ'| ≤ Real.pi / (2 * (N : ℝ)) := by
  intro θ hθ; obtain ⟨j, hj, hdist⟩ := exists_mem_range_abs_sub_chebyshevExtremaAngle_le hN hθ
  have hj_le : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨(j : ℝ) * Real.pi / (N : ℝ), ⟨by positivity, (div_le_iff₀ hN_pos).mpr
    (by linarith [mul_le_mul_of_nonneg_right hj_le Real.pi_pos.le])⟩,
    (mem_chebyshevExtremaPoints_iff N _).mpr ⟨j, hj, rfl⟩, hdist⟩

private lemma sSup_le_const_mul_sSup_of_exists_mem {α : Type*} {S : Finset α}
    (K : Set α) (hK : K.Nonempty) {c : ℝ} (hc : 0 ≤ c) {φ : α → ℝ}
    (hex : ∃ y ∈ S, ∀ x ∈ K, φ x ≤ c * φ y) :
    sSup (φ '' K) ≤ c * sSup (φ '' (S : Set α)) := by
  obtain ⟨y, hyS, hy_bound⟩ := hex
  refine csSup_le (hK.image φ) fun _ ⟨x, hx, he⟩ ↦ ?_
  exact he ▸ (hy_bound x hx).trans (mul_le_mul_of_nonneg_left
    (le_csSup (S.finite_toSet.image φ).bddAbove ⟨y, hyS, rfl⟩) hc)

private lemma nat_le_of_two_mul_le {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m)
    (hN : 2 * m * (ν : ℝ) ≤ N) : 1 ≤ N := by
  have h1ν : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have h1 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by nlinarith) hN
  exact_mod_cast h1.le

private lemma abs_le_chebyshevMeshConst_mul_of_deriv {α β M t₁ t₂ : ℝ} {L : ℕ} {m : ℝ}
    {g : ℝ → ℝ} (hm : 1 < m) (hM_pos : 0 < M)
    (hg_cont : ContinuousOn g (Set.Icc α β))
    (hg_diff : ∀ t ∈ Set.Ioo α β, DifferentiableAt ℝ g t)
    (hg_bdd : ∀ t ∈ Set.Icc α β, |g t| ≤ M)
    (hg_deriv : ∀ t ∈ Set.Ioo α β, |deriv g t| ≤ (L : ℝ) * Real.sqrt (M ^ 2 - g t ^ 2))
    (ht₁ : t₁ ∈ Set.Icc α β) (ht₂ : t₂ ∈ Set.Icc α β) (hgt₁ : |g t₁| = M)
    (hdist : (L : ℝ) * |t₁ - t₂| ≤ Real.pi / (2 * m)) :
    M ≤ chebyshevMeshConst m * |g t₂| := by
  have hdub := mul_cos_le_abs_of_abs_deriv_le_sqrt hg_cont hg_diff hM_pos hg_bdd
    (Nat.cast_nonneg L) hg_deriv ht₁ ht₂ hgt₁
    (hdist.trans (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)))
  have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)).trans
      (div_le_self Real.pi_pos.le one_le_two)) hdist
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * m)) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show 0 < Real.pi / (2 * m) by positivity],
     div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)⟩
  rw [chebyshevMeshConst_def, inv_mul_eq_div, le_div_iff₀ hcos_pos]
  exact (mul_le_mul_of_nonneg_left hcos_le hM_pos.le).trans hdub

private lemma subperiodic_real_trig_exists_mem {a b : ℝ} (hab : a < b)
    (hlen : b - a < 2 * Real.pi) {ν N : ℕ} {m : ℝ} {S : Finset ℝ}
    (hν : 1 ≤ ν) (hm : 1 < m) (hN : 2 * m * (ν : ℝ) ≤ N) (hS_ne : S.Nonempty)
    (hcover : ∀ θ ∈ Set.Icc 0 Real.pi, ∃ θ' ∈ Set.Icc 0 Real.pi,
      Real.cos θ' ∈ S ∧ |θ - θ'| ≤ Real.pi / (2 * (N : ℝ)))
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    ∃ y ∈ S.image (trigChebyshevMap a b), ∀ t ∈ Set.Icc a b,
      |f t| ≤ chebyshevMeshConst m * |f y| := by
  let α : ℝ := (b - a) / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hαπ : α < Real.pi := by dsimp [α]; linarith
  let T : ℝ → ℝ := fun τ ↦ f ((a + b) / 2 + τ)
  have hT : Complex.IsTrigPolyDegLE ν (fun τ ↦ (T τ : ℂ)) := hf.comp_add ((a + b) / 2)
  have hT_diff : Differentiable ℝ T := differentiable_real_of_isTrigPolyDegLE hT
  obtain ⟨τ₁, hτ₁_mem, hτ₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by linarith, hα0.le⟩ : (Set.Icc (-α) α).Nonempty)
    hT_diff.continuous.abs.continuousOn
  let M : ℝ := |T τ₁|
  have hτ_le_M : ∀ τ ∈ Set.Icc (-α) α, |T τ| ≤ M := fun τ hτ ↦ hτ₁_max hτ
  have hf_le_M : ∀ t ∈ Set.Icc a b, |f t| ≤ M := fun t ht ↦ by
    have ht' : t - (a + b) / 2 ∈ Set.Icc (-α) α := ⟨by dsimp [α]; linarith [ht.1],
      by dsimp [α]; linarith [ht.2]⟩
    simpa [T, add_sub_cancel] using hτ_le_M (t - (a + b) / 2) ht'
  rcases eq_or_lt_of_le (abs_nonneg (T τ₁)) with hM0 | hM_pos
  · obtain ⟨u₀, hu₀⟩ := hS_ne
    refine ⟨trigChebyshevMap a b u₀, Finset.mem_image_of_mem _ hu₀, fun t ht ↦ ?_⟩
    rw [le_antisymm ((hf_le_M t ht).trans hM0.symm.le) (abs_nonneg _)]
    exact mul_nonneg (chebyshevMeshConst_pos hm).le (abs_nonneg _)
  have hsinα_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsinα_lt : Real.sin (α / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  let τmap : ℝ → ℝ := fun θ ↦ 2 * Real.arcsin (Real.sin (α / 2) * Real.cos θ)
  let g : ℝ → ℝ := fun θ ↦ T (τmap θ)
  have harg_lt : ∀ θ : ℝ, |Real.sin (α / 2) * Real.cos θ| < 1 := fun θ ↦ by
    rw [abs_mul, abs_of_pos hsinα_pos]
    exact (mul_le_of_le_one_right hsinα_pos.le (Real.abs_cos_le_one θ)).trans_lt hsinα_lt
  have hτmap_mem : ∀ θ : ℝ, τmap θ ∈ Set.Icc (-α) α := fun θ ↦ by
    have harc_α : Real.arcsin (Real.sin (α / 2)) = α / 2 :=
      Real.arcsin_sin (by linarith) (by linarith)
    have h1 : -(α / 2) ≤ Real.arcsin (Real.sin (α / 2) * Real.cos θ) := by
      nth_rw 1 [← harc_α]; rw [← Real.arcsin_neg]
      exact Real.arcsin_le_arcsin (by nlinarith [Real.neg_one_le_cos θ])
    have h2 : Real.arcsin (Real.sin (α / 2) * Real.cos θ) ≤ α / 2 := by
      nth_rw 2 [← harc_α]; exact Real.arcsin_le_arcsin (by nlinarith [Real.cos_le_one θ])
    exact ⟨by dsimp [τmap]; linarith, by dsimp [τmap]; linarith⟩
  have hτmap_diff : ∀ θ : ℝ, HasDerivAt τmap
      (2 * (1 / Real.sqrt (1 - (Real.sin (α / 2) * Real.cos θ) ^ 2) *
        (Real.sin (α / 2) * (-Real.sin θ)))) θ := fun θ ↦ by
    have hlt := abs_lt.mp (harg_lt θ)
    have h1 := (Real.hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp θ
      ((Real.hasDerivAt_cos θ).const_mul (Real.sin (α / 2)))
    simpa [τmap, Function.comp_def] using h1.const_mul 2
  have hg_diff : Differentiable ℝ g := fun θ ↦
    (hT_diff (τmap θ)).comp θ (hτmap_diff θ).differentiableAt
  have hg_bdd : ∀ θ ∈ Set.Icc 0 Real.pi, |g θ| ≤ M := fun θ _ ↦ hτ_le_M (τmap θ) (hτmap_mem θ)
  have hg_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      |deriv g θ| ≤ ((2 * ν : ℕ) : ℝ) * Real.sqrt (M ^ 2 - g θ ^ 2) := fun θ hθ ↦ by
    have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcosθ_lt : |Real.cos θ| < 1 := by
      rw [← Real.sqrt_sq_eq_abs, Real.cos_sq']
      exact (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; nlinarith [sq_pos_of_pos hsinθ_pos])
    have harg_oo : |Real.sin (α / 2) * Real.cos θ| < Real.sin (α / 2) := by
      rw [abs_mul, abs_of_pos hsinα_pos]; exact mul_lt_of_lt_one_right hsinα_pos hcosθ_lt
    have hτ_oo : τmap θ ∈ Set.Ioo (-α) α := by
      have harc_α : Real.arcsin (Real.sin (α / 2)) = α / 2 :=
        Real.arcsin_sin (by linarith) (by linarith)
      have hlo : -(α / 2) < Real.arcsin (Real.sin (α / 2) * Real.cos θ) := by
        nth_rw 1 [← harc_α]; rw [← Real.arcsin_neg]
        exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
          ⟨(abs_lt.mp (harg_lt θ)).1.le, (abs_lt.mp (harg_lt θ)).2.le⟩ (abs_lt.mp harg_oo).1
      have hhi : Real.arcsin (Real.sin (α / 2) * Real.cos θ) < α / 2 := by
        nth_rw 2 [← harc_α]
        exact Real.strictMonoOn_arcsin
          ⟨(abs_lt.mp (harg_lt θ)).1.le, (abs_lt.mp (harg_lt θ)).2.le⟩
          ⟨by linarith, by linarith⟩ (abs_lt.mp harg_oo).2
      exact ⟨by dsimp [τmap]; linarith, by dsimp [τmap]; linarith⟩
    have hvid := abs_deriv_le_videnskii_Ioo hα0 hαπ hT hτ_le_M hτ_oo
    have hcos_τ_eq : Real.cos (τmap θ / 2) =
        Real.sqrt (1 - (Real.sin (α / 2) * Real.cos θ) ^ 2) := by
      rw [show τmap θ / 2 = Real.arcsin (Real.sin (α / 2) * Real.cos θ) by dsimp [τmap]; ring,
        Real.cos_arcsin]
    have hsin_τ_eq : Real.sin (τmap θ / 2) = Real.sin (α / 2) * Real.cos θ := by
      rw [show τmap θ / 2 = Real.arcsin (Real.sin (α / 2) * Real.cos θ) by dsimp [τmap]; ring]
      exact Real.sin_arcsin (abs_lt.mp (harg_lt θ)).1.le (abs_lt.mp (harg_lt θ)).2.le
    have hden_eq : Real.sqrt (Real.sin (α / 2) ^ 2 - Real.sin (τmap θ / 2) ^ 2) =
        Real.sin (α / 2) * Real.sin θ := by
      have hid : Real.sin (α / 2) ^ 2 - (Real.sin (α / 2) * Real.cos θ) ^ 2 =
          (Real.sin (α / 2) * Real.sin θ) ^ 2 := by rw [mul_pow, mul_pow, Real.sin_sq θ]; ring
      rw [hsin_τ_eq, hid, Real.sqrt_sq (mul_pos hsinα_pos hsinθ_pos).le]
    have hderiv_g : deriv g θ = deriv T (τmap θ) * deriv τmap θ :=
      ((hT_diff (τmap θ)).hasDerivAt.comp θ (hτmap_diff θ).differentiableAt.hasDerivAt).deriv
    have hsqrt_pos : 0 < Real.sqrt (1 - (Real.sin (α / 2) * Real.cos θ) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [(abs_lt.mp (harg_lt θ)).1, (abs_lt.mp (harg_lt θ)).2])
    have hderiv_τ : |deriv τmap θ| =
        2 * Real.sin (α / 2) * Real.sin θ / Real.cos (τmap θ / 2) := by
      rw [(hτmap_diff θ).deriv, hcos_τ_eq,
        show 2 * (1 / Real.sqrt (1 - (Real.sin (α / 2) * Real.cos θ) ^ 2) *
          (Real.sin (α / 2) * -Real.sin θ)) = -(2 * Real.sin (α / 2) * Real.sin θ /
          Real.sqrt (1 - (Real.sin (α / 2) * Real.cos θ) ^ 2)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    rw [hderiv_g, abs_mul, hderiv_τ]; rw [hden_eq] at hvid
    have hcos_τ_pos : 0 < Real.cos (τmap θ / 2) := hcos_τ_eq ▸ hsqrt_pos
    calc |deriv T (τmap θ)| * (2 * Real.sin (α / 2) * Real.sin θ / Real.cos (τmap θ / 2))
        ≤ ((ν : ℝ) * (Real.cos (τmap θ / 2) / (Real.sin (α / 2) * Real.sin θ)) *
            Real.sqrt (M ^ 2 - T (τmap θ) ^ 2)) *
            (2 * Real.sin (α / 2) * Real.sin θ / Real.cos (τmap θ / 2)) :=
          mul_le_mul_of_nonneg_right hvid (by positivity)
      _ = ((2 * ν : ℕ) : ℝ) * Real.sqrt (M ^ 2 - g θ ^ 2) := by
          dsimp [g]; push_cast; field_simp [hsinα_pos.ne', hsinθ_pos.ne', hcos_τ_pos.ne']
  let u₁ : ℝ := Real.sin (τ₁ / 2) / Real.sin (α / 2)
  have hu₁_abs : |u₁| ≤ 1 := by
    rw [abs_div, abs_of_pos hsinα_pos, div_le_one hsinα_pos, abs_le]
    constructor
    · rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hαπ]) (by linarith [hτ₁_mem.2, hαπ]) (by linarith [hτ₁_mem.1])
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hτ₁_mem.1, hαπ]) (by linarith [hαπ]) (by linarith [hτ₁_mem.2])
  let θ₁ : ℝ := Real.arccos u₁
  have hθ₁_mem : θ₁ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg u₁, Real.arccos_le_pi u₁⟩
  have hτmap_θ₁ : τmap θ₁ = τ₁ := by
    dsimp only [τmap, θ₁]
    rw [Real.cos_arccos (abs_le.mp hu₁_abs).1 (abs_le.mp hu₁_abs).2]
    dsimp only [u₁]
    rw [mul_div_cancel₀ _ hsinα_pos.ne',
      Real.arcsin_sin (by linarith [hτ₁_mem.1]) (by linarith [hτ₁_mem.2])]
    ring
  obtain ⟨θ₂, hθ₂_mem, hu₂_mem, hdist⟩ := hcover θ₁ hθ₁_mem
  let t₂ : ℝ := trigChebyshevMap a b (Real.cos θ₂)
  have ht₂_eq : g θ₂ = f t₂ := by
    dsimp only [g, T, τmap, t₂]; rw [trigChebyshevMap_def]
    have hlen_eq : (b - a) / 4 = α / 2 := by dsimp [α]; ring
    rw [hlen_eq, mul_comm (Real.cos θ₂) (Real.sin (α / 2)), add_comm ((a + b) / 2)]
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hangle_le : ((2 * ν : ℕ) : ℝ) * |θ₁ - θ₂| ≤ Real.pi / (2 * m) := calc
    ((2 * ν : ℕ) : ℝ) * |θ₁ - θ₂|
        ≤ (2 * (ν : ℝ)) * (Real.pi / (2 * (N : ℝ))) := by
          push_cast; exact mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = Real.pi * ((ν : ℝ) / (N : ℝ)) := by ring
    _ ≤ Real.pi * ((ν : ℝ) / (2 * m * (ν : ℝ))) := by gcongr
    _ = Real.pi / (2 * m) := by field_simp [hν_pos.ne', hm_pos.ne']
  have hM_le := abs_le_chebyshevMeshConst_mul_of_deriv hm hM_pos
    hg_diff.continuous.continuousOn (fun θ _ ↦ hg_diff θ) hg_bdd hg_deriv
    hθ₁_mem hθ₂_mem (by dsimp [g]; rw [hτmap_θ₁]) hangle_le
  rw [ht₂_eq] at hM_le
  exact ⟨t₂, Finset.mem_image_of_mem _ hu₂_mem, fun t ht ↦ (hf_le_M t ht).trans hM_le⟩

private lemma subperiodic_real_trig_sSup_of_angle_cover {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi) {ν N : ℕ} {m : ℝ} {S : Finset ℝ}
    (hν : 1 ≤ ν) (hm : 1 < m) (hN : 2 * m * (ν : ℝ) ≤ N) (hS_ne : S.Nonempty)
    (hcover : ∀ θ ∈ Set.Icc 0 Real.pi, ∃ θ' ∈ Set.Icc 0 Real.pi,
      Real.cos θ' ∈ S ∧ |θ - θ'| ≤ Real.pi / (2 * (N : ℝ)))
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ)))
    (hfull : b - a = 2 * Real.pi →
      sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst m *
        sSup ((fun y : ℝ ↦ |f y|) '' ((S.image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun y : ℝ ↦ |f y|) '' ((S.image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · obtain ⟨u₀, hu₀⟩ := hS_ne
    refine sSup_le_const_mul_sSup_of_exists_mem (Set.Icc a a) ⟨a, le_rfl, le_rfl⟩
      (chebyshevMeshConst_pos hm).le ⟨trigChebyshevMap a a u₀,
        Finset.mem_image_of_mem _ hu₀, fun t ht ↦ ?_⟩
    rw [le_antisymm ht.2 ht.1, trigChebyshevMap_self]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_lt_chebyshevMeshConst hm).le
  · rcases hlen.eq_or_lt with hba_eq | hlen_lt
    · exact hfull hba_eq
    · exact sSup_le_const_mul_sSup_of_exists_mem (Set.Icc a b) ⟨a, le_rfl, hab⟩
        (chebyshevMeshConst_pos hm).le
        (subperiodic_real_trig_exists_mem hlt hlen_lt hν hm hN hS_ne hcover hf)

/-- **Vianello's subperiodic real trigonometric Ehlich--Zeller inequality (Chebyshev zeros)** on
$[a, b]$ with $a \le b$, $b - a \le 2\pi$, $\nu \ge 1$, $m > 1$, and $2m\nu \le N$. -/
theorem sSup_abs_Icc_le_image_subperiodic_trig_chebyshevZeroPoints {a b : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi)
    {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m) (hN : 2 * m * (ν : ℝ) ≤ N)
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun y : ℝ ↦ |f y|) ''
        (((chebyshevZeroPoints N).image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  have hN1 := nat_le_of_two_mul_le hν hm hN
  subperiodic_real_trig_sSup_of_angle_cover hab hlen hν hm hN
    (chebyshevZeroPoints_nonempty hN1) (chebyshevZeroPoints_angle_cover hN1) hf
    (fun hba ↦ sSup_abs_Icc_le_image_trig_chebyshevZeroPoints hba hν hm hN hf)

/-- **Vianello's subperiodic real trigonometric Ehlich--Zeller inequality (Chebyshev extrema)** on
$[a, b]$ with $a \le b$, $b - a \le 2\pi$, $\nu \ge 1$, $m > 1$, and $2m\nu \le N$. -/
theorem sSup_abs_Icc_le_image_subperiodic_trig_chebyshevExtremaPoints {a b : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi)
    {ν N : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m) (hN : 2 * m * (ν : ℝ) ≤ N)
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun y : ℝ ↦ |f y|) ''
        (((chebyshevExtremaPoints N).image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  have hN1 := nat_le_of_two_mul_le hν hm hN
  subperiodic_real_trig_sSup_of_angle_cover hab hlen hν hm hN
    (chebyshevExtremaPoints_nonempty N) (chebyshevExtremaPoints_angle_cover hN1) hf
    (fun hba ↦ sSup_abs_Icc_le_image_trig_chebyshevExtremaPoints hba hν hm hN hf)

/-- Integer specialization ($m \in \mathbb{N}$, $m > 1$, $N = 2m\nu$) of Vianello's subperiodic
real trigonometric Ehlich--Zeller inequality (Chebyshev zeros). -/
theorem sSup_abs_Icc_le_image_subperiodic_trig_chebyshevZeroPoints_nat {a b : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m)
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst (m : ℝ) *
      sSup ((fun y : ℝ ↦ |f y|) ''
        (((chebyshevZeroPoints (2 * m * ν)).image (trigChebyshevMap a b) : Finset ℝ) : Set ℝ)) :=
  sSup_abs_Icc_le_image_subperiodic_trig_chebyshevZeroPoints hab hlen hν
    (Nat.one_lt_cast.mpr hm) (by push_cast; rfl) hf

/-- Integer specialization ($m \in \mathbb{N}$, $m > 1$, $N = 2m\nu$) of Vianello's subperiodic
real trigonometric Ehlich--Zeller inequality (Chebyshev extrema). -/
theorem sSup_abs_Icc_le_image_subperiodic_trig_chebyshevExtremaPoints_nat {a b : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m)
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE ν (fun θ ↦ (f θ : ℂ))) :
    sSup ((fun t : ℝ ↦ |f t|) '' Set.Icc a b) ≤ chebyshevMeshConst (m : ℝ) *
      sSup ((fun y : ℝ ↦ |f y|) ''
        (((chebyshevExtremaPoints (2 * m * ν)).image (trigChebyshevMap a b) : Finset ℝ) :
          Set ℝ)) :=
  sSup_abs_Icc_le_image_subperiodic_trig_chebyshevExtremaPoints hab hlen hν
    (Nat.one_lt_cast.mpr hm) (by push_cast; rfl) hf

/-! ### Sharpness and failure witnesses -/

private lemma sSup_image_finset_eq_const {S : Finset ℝ} (hS : S.Nonempty) (φ : ℝ → ℝ)
    (c : ℝ) (hφ : ∀ y ∈ S, φ y = c) : sSup (φ '' (S : Set ℝ)) = c := by
  obtain ⟨y₀, hy₀⟩ := hS
  exact le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨y₀, hy₀⟩) fun _ ⟨y, hy, he⟩ ↦ he ▸ (hφ y hy).le)
    (le_csSup (S.finite_toSet.image φ).bddAbove ⟨y₀, hy₀, hφ y₀ hy₀⟩)

/-- **Sharpness witness for Videnskii's inequality**: at degree $\nu = 1$ and $0 < \alpha < \pi$,
the trigonometric polynomial $T(\tau) = 2\sin^2(\tau / 2) / \sin^2(\alpha / 2) - 1 =
2(1 - \cos\tau)/(1 - \cos\alpha) - 1$ belongs to `Complex.IsTrigPolyDegLE 1`, satisfies
$\lvert T(\tau) \rvert \le 1$ on $[-\alpha, \alpha]$, and attains exact equality in
`Polynomial.Chebyshev.videnskii_trig_Icc` for every $\tau \in [-\alpha, \alpha]$. -/
theorem videnskii_trig_sharp_degree_one {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    let T : ℝ → ℝ := fun τ ↦ 2 * Real.sin (τ / 2) ^ 2 / Real.sin (α / 2) ^ 2 - 1
    Complex.IsTrigPolyDegLE 1 (fun τ ↦ (T τ : ℂ)) ∧
    (∀ τ ∈ Set.Icc (-α) α, |T τ| ≤ 1) ∧
    (∀ τ ∈ Set.Icc (-α) α,
      (Real.sin (α / 2) ^ 2 - Real.sin (τ / 2) ^ 2) * deriv T τ ^ 2 +
        ((1 : ℕ) : ℝ) ^ 2 * Real.cos (τ / 2) ^ 2 * T τ ^ 2 =
      ((1 : ℕ) : ℝ) ^ 2 * Real.cos (τ / 2) ^ 2 * (1 : ℝ) ^ 2) := by
  intro T
  have hsinα_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_pos : 0 < Real.sin (α / 2) ^ 2 := sq_pos_of_pos hsinα_pos
  have hT_cos : ∀ τ : ℝ, T τ =
      (1 / Real.sin (α / 2) ^ 2 - 1) + (-(1 / Real.sin (α / 2) ^ 2)) * Real.cos τ := fun τ ↦ by
    dsimp [T]
    have hcos := Real.cos_two_mul (τ / 2)
    rw [show 2 * (τ / 2) = τ by ring, Real.cos_sq'] at hcos
    have : 2 * Real.sin (τ / 2) ^ 2 = 1 - Real.cos τ := by linarith
    rw [this]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hconst := Complex.isTrigPolyDegLE_const ((1 / Real.sin (α / 2) ^ 2 - 1 : ℝ) : ℂ) 1
    have hcos := Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl
      ((-(1 / Real.sin (α / 2) ^ 2) : ℝ) : ℂ) 0
    refine (hconst.add hcos).congr fun τ ↦ ?_
    simp only [Pi.add_apply, Nat.cast_one, one_mul, zero_mul, add_zero, hT_cos]
    push_cast; rfl
  · intro τ hτ
    have hsin_le : Real.sin (τ / 2) ^ 2 ≤ Real.sin (α / 2) ^ 2 := by
      have h1 : |Real.sin (τ / 2)| ≤ Real.sin (α / 2) := by
        rw [abs_le]
        constructor
        · rw [← Real.sin_neg]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [hαπ]) (by linarith [hτ.2, hαπ]) (by linarith [hτ.1])
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [hτ.1, hαπ]) (by linarith [hαπ]) (by linarith [hτ.2])
      nlinarith [abs_le.mp h1]
    have hdiv_le : 2 * Real.sin (τ / 2) ^ 2 / Real.sin (α / 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ hs_pos]; linarith
    have hdiv_nn : 0 ≤ 2 * Real.sin (τ / 2) ^ 2 / Real.sin (α / 2) ^ 2 := by positivity
    rw [abs_le]; exact ⟨by dsimp [T]; linarith, by dsimp [T]; linarith⟩
  · intro τ _
    have hderiv_eq : deriv T τ = Real.sin τ / Real.sin (α / 2) ^ 2 := by
      have heq : T = fun t ↦ (1 / Real.sin (α / 2) ^ 2 - 1) -
          (1 / Real.sin (α / 2) ^ 2) * Real.cos t := _root_.funext fun t ↦ by
        rw [hT_cos t]; ring
      have hd : HasDerivAt (fun t : ℝ ↦ (1 / Real.sin (α / 2) ^ 2 - 1) -
          (1 / Real.sin (α / 2) ^ 2) * Real.cos t)
          (0 - (1 / Real.sin (α / 2) ^ 2) * (-Real.sin τ)) τ :=
        (hasDerivAt_const τ _).sub ((Real.hasDerivAt_cos τ).const_mul _)
      rw [heq, hd.deriv]; ring
    have hsinτ : Real.sin τ = 2 * Real.sin (τ / 2) * Real.cos (τ / 2) := by
      simpa [show 2 * (τ / 2) = τ by ring] using (Real.sin_two_mul (τ / 2))
    rw [hderiv_eq, hsinτ]; dsimp [T]; field_simp [hsinα_pos.ne']; ring

/-- **Failure witness at $m = 1$ for subperiodic trigonometric Chebyshev zero meshes**: on
$[-\pi / 2, \pi / 2]$ at $\nu = 1$, $m = 1$, $N = 2m\nu = 2$, the degree-$1$ trigonometric
polynomial $\tau \mapsto \cos\tau - 1 / 2$ vanishes identically on
`((chebyshevZeroPoints 2).image (trigChebyshevMap (-(Real.pi / 2)) (Real.pi / 2)))`
($\{-\pi / 3, \pi / 3\}$) while $\lvert \cos 0 - 1 / 2 \rvert = 1 / 2 > 0$. -/
theorem not_exists_const_subperiodic_trig_chebyshevZeroPoints_self :
    Complex.IsTrigPolyDegLE 1 (fun τ ↦ ((Real.cos τ - 1 / 2 : ℝ) : ℂ)) ∧
    ¬ ∃ C : ℝ, ∀ t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      |Real.cos t - 1 / 2| ≤ C * sSup ((fun y : ℝ ↦ |Real.cos y - 1 / 2|) ''
        (((chebyshevZeroPoints 2).image
          (trigChebyshevMap (-(Real.pi / 2)) (Real.pi / 2)) : Finset ℝ) : Set ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hcos := Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl 1 0
    have hconst := Complex.isTrigPolyDegLE_const (-(1 / 2 : ℂ)) 1
    refine (hcos.add hconst).congr fun τ ↦ ?_
    simp [Complex.ofReal_cos]; ring
  · rintro ⟨C, hC⟩
    let a : ℝ := -(Real.pi / 2)
    let b : ℝ := Real.pi / 2
    let S : Finset ℝ := (chebyshevZeroPoints 2).image (trigChebyshevMap a b)
    have hzero := sSup_image_finset_eq_const
      ((chebyshevZeroPoints_nonempty (N := 2) (by norm_num)).image (trigChebyshevMap a b))
      (fun y ↦ |Real.cos y - 1 / 2|) 0 fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        rcases (mem_chebyshevZeroPoints_iff 2 u).mp hu with ⟨j, hj, rfl⟩
        have hj' : j = 1 ∨ j = 2 := by have := Finset.mem_Icc.mp hj; omega
        rw [trigChebyshevMap_def, show (b - a) / 4 = Real.pi / 4 by dsimp [a, b]; ring,
          show (a + b) / 2 = 0 by dsimp [a, b]; ring, add_zero, Real.sin_pi_div_four]
        rcases hj' with rfl | rfl
        · rw [show (2 * ((1 : ℕ) : ℝ) - 1) * Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by
              norm_num, Real.cos_pi_div_four]
          have hsq2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
            linarith [Real.mul_self_sqrt zero_le_two]
          rw [hsq2, Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
            show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three,
            sub_self, abs_zero]
        · rw [show (2 * ((2 : ℕ) : ℝ) - 1) * Real.pi / (2 * ((2 : ℕ) : ℝ)) =
              Real.pi - Real.pi / 4 by norm_num; ring,
            Real.cos_pi_sub, Real.cos_pi_div_four]
          have hsq2 : -(Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = -(1 / 2) := by
            linarith [Real.mul_self_sqrt zero_le_two]
          rw [hsq2, Real.arcsin_eq_of_sin_eq (by rw [Real.sin_neg, Real.sin_pi_div_six])
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
            show 2 * (-(Real.pi / 6)) = -(Real.pi / 3) by ring, Real.cos_neg,
            Real.cos_pi_div_three, sub_self, abs_zero]
    have h0 := hC 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    change |Real.cos 0 - 1 / 2| ≤
      C * sSup ((fun y : ℝ ↦ |Real.cos y - 1 / 2|) '' (S : Set ℝ)) at h0
    rw [hzero, mul_zero, Real.cos_zero] at h0; norm_num at h0

end Polynomial.Chebyshev
end
