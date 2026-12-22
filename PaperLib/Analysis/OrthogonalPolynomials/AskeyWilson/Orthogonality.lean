module

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.DifferenceOperator
public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Weight
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Askey--Wilson Orthogonality, Norm-Ratio Formula, and Spectral Bernstein Conjecture

This module proves the integral orthogonality and squared-norm formulas for the four-parameter
Askey--Wilson polynomials in the absolutely continuous regime `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1`, `0 < q < 1`
(Askey and Wilson, *Some basic hypergeometric orthogonal polynomials that generalize Jacobi
polynomials*, Mem. Amer. Math. Soc. 54 (1985), no. 319; Koekoek, Lesky, and Swarttouw,
*Hypergeometric Orthogonal Polynomials and Their q-Analogues*, Springer, 2010, §14.1), together
with the open affine spectral Bernstein connection conjecture:

1. **Sturm--Liouville Green identity, self-adjointness, and orthogonality**
   (`Polynomial.askeyWilsonPairing_askeyWilsonOp_eq_forwardShift`,
   `Polynomial.askeyWilsonPairing_askeyWilsonOp_symm`,
   `Polynomial.askeyWilsonPairing_askeyWilsonPoly_eq_zero_of_ne`): Cauchy--Goursat contour shift on
   `[±L] ×ℂ [0, 2π]` (`L = -1/2 log q`) expressing `⟨L P, Q⟩_{a,b,c,d; q}` symmetrically through
   `⟨D_q P, D_q Q⟩_{q^{1/2}(a,b,c,d); q}`.
2. **Shifted moment ratio, KLS Eq. (14.1.2) norm ratio, and nonvanishing norms**
   (`Polynomial.askeyWilsonPairing_one_shift_a`, `Polynomial.askeyWilsonPairing_one_eq_mul_zero`,
   `Polynomial.askeyWilsonPairing_one_ne_zero`, `Polynomial.askeyWilsonNormSq_succ`,
   `Polynomial.askeyWilsonNormSq_eq_mul_one`, `Polynomial.askeyWilsonNormSq_ne_zero`): exact
   infinite-product parameter dependence of `⟨1, 1⟩_{a,b,c,d; q}`, the KLS Eq. (14.1.2) finite
   `q`-Pochhammer norm-ratio formula
   `h_m = ((q; q)_m (abcd q^{m-1}; q)_m (ab, ac, ad, bc, bd, cd; q)_m / (abcd; q)_{2m}) ⟨1, 1⟩`,
   and strict nonvanishing `h_m ≠ 0`.
3. **Affine spectral Bernstein connection conjecture and degree-`1` sharpness**
   (`Polynomial.AskeyWilsonSpectralConnectionConjecture`,
   `Polynomial.exists_askeyWilson_affineBernstein_orthogonal_eval_one`).

All declarations are proved under standard Lean axioms.

## References

* Iván Area, *Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson / $q$-Racah
  connection coefficients*, arXiv:2608.04802 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace Polynomial

/-! ### 1. Contour Shift, Sturm--Liouville Green Identity, and Orthogonality -/

private noncomputable def askeyWilsonSymmetricKernel (a b c d q s z : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (q * z ^ 2) q * TauCeti.qPochhammerInf (q * (z⁻¹) ^ 2) q) /
    (TauCeti.qPochhammerInf (s * a * z) q * TauCeti.qPochhammerInf (s * a * z⁻¹) q *
      TauCeti.qPochhammerInf (s * b * z) q * TauCeti.qPochhammerInf (s * b * z⁻¹) q *
      TauCeti.qPochhammerInf (s * c * z) q * TauCeti.qPochhammerInf (s * c * z⁻¹) q *
      TauCeti.qPochhammerInf (s * d * z) q * TauCeti.qPochhammerInf (s * d * z⁻¹) q)

private lemma askeyWilsonSymmetricKernel_inv (a b c d q s z : ℂ) :
    askeyWilsonSymmetricKernel a b c d q s z⁻¹ = askeyWilsonSymmetricKernel a b c d q s z := by
  rw [askeyWilsonSymmetricKernel, askeyWilsonSymmetricKernel, inv_inv]
  congr 1 <;> ring

private lemma symmetricKernel_shift_pos {a b c d q s z : ℂ} (hq : ‖q‖ < 1) (hs : s ≠ 0)
    (hsq : s ^ 2 = q) (hz : z ≠ 0)
    (hqz2 : 1 - q * z ^ 2 ≠ 0)
    (hU : (1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) ≠ 0) :
    askeyWilsonSymmetricKernel a b c d q s (s * z) =
      askeyWilsonPotential a b c d q z * askeyWilsonLaurentWeight a b c d q z := by
  by_cases hz2 : z ^ 2 = 1
  · have h2 : q * ((s * z)⁻¹) ^ 2 = 1 := by
      rw [mul_inv, mul_pow, ← hsq]
      field_simp [hs, hz]
      exact hz2.symm
    rw [askeyWilsonSymmetricKernel, h2, TauCeti.qPochhammerInf_one_left, mul_zero, zero_div,
      askeyWilsonLaurentWeight_def, hz2, TauCeti.qPochhammerInf_one_left, zero_mul, zero_div,
      mul_zero]
  · have h1z2 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz2)
    have hn1 : TauCeti.qPochhammerInf (z ^ 2) q =
        (1 - z ^ 2) * (1 - q * z ^ 2) * TauCeti.qPochhammerInf (q * (s * z) ^ 2) q := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq (z ^ 2),
        TauCeti.qPochhammerInf_eq_mul_shift hq (z ^ 2 * q),
        show z ^ 2 * q = q * z ^ 2 by ring,
        show q * z ^ 2 * q = q * (s * z) ^ 2 by rw [mul_pow, hsq]; ring]
      ring
    have hn2 : TauCeti.qPochhammerInf (q * ((s * z)⁻¹) ^ 2) q =
        TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q := by
      congr 1
      rw [mul_inv, mul_pow, ← hsq, zpow_neg, zpow_ofNat, inv_pow]
      field_simp [hs, hz]
    have hd_u (u : ℂ) :
        TauCeti.qPochhammerInf (u * z) q * TauCeti.qPochhammerInf (u * z⁻¹) q =
          (1 - u * z) *
            (TauCeti.qPochhammerInf (s * u * (s * z)) q *
              TauCeti.qPochhammerInf (s * u * (s * z)⁻¹) q) := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq (u * z),
        show u * z * q = s * u * (s * z) by rw [← hsq]; ring,
        show s * u * (s * z)⁻¹ = u * z⁻¹ by rw [mul_inv]; field_simp [hs]]
      ring
    have hden_group :
        TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (a * z⁻¹) q *
          TauCeti.qPochhammerInf (b * z) q * TauCeti.qPochhammerInf (b * z⁻¹) q *
          TauCeti.qPochhammerInf (c * z) q * TauCeti.qPochhammerInf (c * z⁻¹) q *
          TauCeti.qPochhammerInf (d * z) q * TauCeti.qPochhammerInf (d * z⁻¹) q =
        (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (a * z⁻¹) q) *
          (TauCeti.qPochhammerInf (b * z) q * TauCeti.qPochhammerInf (b * z⁻¹) q) *
          (TauCeti.qPochhammerInf (c * z) q * TauCeti.qPochhammerInf (c * z⁻¹) q) *
          (TauCeti.qPochhammerInf (d * z) q * TauCeti.qPochhammerInf (d * z⁻¹) q) := by
      ring
    rw [askeyWilsonPotential_def, askeyWilsonLaurentWeight_def, hn1, hden_group,
      hd_u a, hd_u b, hd_u c, hd_u d, askeyWilsonSymmetricKernel, hn2]
    set U := (1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z)
    set V := (1 - z ^ 2) * (1 - q * z ^ 2)
    have hV : V ≠ 0 := mul_ne_zero h1z2 hqz2
    set KN := TauCeti.qPochhammerInf (q * (s * z) ^ 2) q * TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q
    set KD := TauCeti.qPochhammerInf (s * a * (s * z)) q *
      TauCeti.qPochhammerInf (s * a * (s * z)⁻¹) q *
      TauCeti.qPochhammerInf (s * b * (s * z)) q *
      TauCeti.qPochhammerInf (s * b * (s * z)⁻¹) q *
      TauCeti.qPochhammerInf (s * c * (s * z)) q *
      TauCeti.qPochhammerInf (s * c * (s * z)⁻¹) q *
      TauCeti.qPochhammerInf (s * d * (s * z)) q *
      TauCeti.qPochhammerInf (s * d * (s * z)⁻¹) q
    have hden_eq :
        (1 - a * z) *
            (TauCeti.qPochhammerInf (s * a * (s * z)) q *
              TauCeti.qPochhammerInf (s * a * (s * z)⁻¹) q) *
          ((1 - b * z) *
            (TauCeti.qPochhammerInf (s * b * (s * z)) q *
              TauCeti.qPochhammerInf (s * b * (s * z)⁻¹) q)) *
          ((1 - c * z) *
            (TauCeti.qPochhammerInf (s * c * (s * z)) q *
              TauCeti.qPochhammerInf (s * c * (s * z)⁻¹) q)) *
          ((1 - d * z) *
            (TauCeti.qPochhammerInf (s * d * (s * z)) q *
              TauCeti.qPochhammerInf (s * d * (s * z)⁻¹) q)) = U * KD := by
      dsimp only [U, KD]; ring
    rw [hden_eq, div_mul_div_comm,
      show U * (V * TauCeti.qPochhammerInf (q * (s * z) ^ 2) q *
          TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q) = (U * V) * KN by dsimp only [KN]; ring,
      show V * (U * KD) = (U * V) * KD by ring,
      mul_div_mul_left KN KD (mul_ne_zero hU hV)]

private lemma symmetricKernel_mul_diff_sq {a b c d q s z : ℂ} (hq : ‖q‖ < 1) (hs : s ≠ 0)
    (hz : z ≠ 0) :
    -askeyWilsonSymmetricKernel a b c d q s z *
        (((s * z + (s * z)⁻¹) / 2) - ((z / s + (z / s)⁻¹) / 2)) ^ 2 =
      ((s - s⁻¹) ^ 2 / 4) * askeyWilsonLaurentWeight (s * a) (s * b) (s * c) (s * d) q z := by
  have hdx : (((s * z + (s * z)⁻¹) / 2) - ((z / s + (z / s)⁻¹) / 2)) ^ 2 =
      -((s - s⁻¹) ^ 2 / 4) * (1 - z ^ 2) * (1 - (z⁻¹) ^ 2) := by
    field_simp [hs, hz]; ring
  have hn1 : (1 - z ^ 2) * TauCeti.qPochhammerInf (q * z ^ 2) q =
      TauCeti.qPochhammerInf (z ^ 2) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq (z ^ 2), mul_comm (z ^ 2) q]
  have hn2 : (1 - (z⁻¹) ^ 2) * TauCeti.qPochhammerInf (q * (z⁻¹) ^ 2) q =
      TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, TauCeti.qPochhammerInf_eq_mul_shift hq ((z⁻¹) ^ 2),
      mul_comm ((z⁻¹) ^ 2) q]
  rw [hdx, askeyWilsonSymmetricKernel, askeyWilsonLaurentWeight_def]
  set KD := TauCeti.qPochhammerInf (s * a * z) q * TauCeti.qPochhammerInf (s * a * z⁻¹) q *
    TauCeti.qPochhammerInf (s * b * z) q * TauCeti.qPochhammerInf (s * b * z⁻¹) q *
    TauCeti.qPochhammerInf (s * c * z) q * TauCeti.qPochhammerInf (s * c * z⁻¹) q *
    TauCeti.qPochhammerInf (s * d * z) q * TauCeti.qPochhammerInf (s * d * z⁻¹) q
  rw [show -(TauCeti.qPochhammerInf (q * z ^ 2) q * TauCeti.qPochhammerInf (q * (z⁻¹) ^ 2) q / KD) *
        (-((s - s⁻¹) ^ 2 / 4) * (1 - z ^ 2) * (1 - (z⁻¹) ^ 2)) =
      ((s - s⁻¹) ^ 2 / 4) *
        (((1 - z ^ 2) * TauCeti.qPochhammerInf (q * z ^ 2) q) *
          ((1 - (z⁻¹) ^ 2) * TauCeti.qPochhammerInf (q * (z⁻¹) ^ 2) q) / KD) by ring,
    hn1, hn2]

private lemma integral_zero_two_pi_eq_two_mul_integral_zero_pi {g : ℝ → ℂ} (hg : Continuous g)
    (hsym : ∀ θ : ℝ, g (2 * Real.pi - θ) = g θ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (0 : ℝ) Real.pi)
    (hg.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have h2 : (∫ θ in Real.pi..(2 * Real.pi), g θ) = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := g) (a := Real.pi)
      (b := 2 * Real.pi) (2 * Real.pi)
    have hcongr : (∫ θ in Real.pi..(2 * Real.pi), g (2 * Real.pi - θ)) =
        ∫ θ in Real.pi..(2 * Real.pi), g θ :=
      intervalIntegral.integral_congr fun θ _ ↦ hsym θ
    rw [← hcongr, hcomp, sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring]
  rw [← hsplit, h2, two_mul]

private lemma periodic_contour_shift {u₁ u₂ : ℝ} {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ F (Complex.exp w))
      (Set.uIcc u₁ u₂ ×ℂ Set.uIcc (0 : ℝ) (2 * Real.pi))) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), F (Complex.exp ((u₂ : ℂ) + (θ : ℂ) * Complex.I))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Complex.exp ((u₁ : ℂ) + (θ : ℂ) * Complex.I)) := by
  let h : ℂ → ℂ := fun w ↦ F (Complex.exp w)
  let z₀ : ℂ := (u₁ : ℂ) + (0 : ℝ) * Complex.I
  let w₀ : ℂ := (u₂ : ℂ) + (2 * Real.pi : ℝ) * Complex.I
  have hzre : z₀.re = u₁ := by simp [z₀]
  have hwre : w₀.re = u₂ := by simp [w₀]
  have hzim : z₀.im = 0 := by simp [z₀]
  have hwim : w₀.im = 2 * Real.pi := by simp [w₀]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z₀ w₀
    (by rwa [hzre, hwre, hzim, hwim])
  rw [hzre, hwre, hzim, hwim] at hcauchy
  have hper : ∀ x : ℝ, h ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      h ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := fun x ↦ by
    dsimp only [h]
    rw [Complex.ofReal_zero, zero_mul, add_zero,
      show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hhoriz : (∫ x in u₁..u₂, h ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
      (∫ x in u₁..u₂, h ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 0 := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hper x, sub_self]
  rw [hhoriz, zero_add, smul_eq_mul, smul_eq_mul, ← mul_sub] at hcauchy
  have hsub0 : (∫ y in (0 : ℝ)..(2 * Real.pi), h ((u₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in (0 : ℝ)..(2 * Real.pi), h ((u₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
    (mul_eq_zero.mp hcauchy).resolve_left Complex.I_ne_zero
  exact sub_eq_zero.mp hsub0

private lemma differentiableOn_symmetricKernel_exp {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let s : ℝ := Real.sqrt q
    let L : ℝ := -Real.log s
    DifferentiableOn ℂ
      (fun w : ℂ ↦ askeyWilsonSymmetricKernel a b c d (q : ℂ) (s : ℂ) (Complex.exp w))
      {w : ℂ | w.re ∈ Set.Icc (-L) L} := by
  intro s L
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hqp := TauCeti.differentiable_qPochhammerInf_left hqc
  have hexp_p : Differentiable ℂ Complex.exp := Complex.differentiable_exp
  have hexp_m : Differentiable ℂ (fun w : ℂ ↦ (Complex.exp w)⁻¹) :=
    hexp_p.inv fun w ↦ Complex.exp_ne_zero w
  have hnum : Differentiable ℂ (fun w : ℂ ↦
      TauCeti.qPochhammerInf ((q : ℂ) * (Complex.exp w) ^ 2) (q : ℂ) *
        TauCeti.qPochhammerInf ((q : ℂ) * ((Complex.exp w)⁻¹) ^ 2) (q : ℂ)) :=
    (hqp.comp ((differentiable_const _).mul (hexp_p.pow 2))).mul
      (hqp.comp ((differentiable_const _).mul (hexp_m.pow 2)))
  have hfac (u : ℂ) : Differentiable ℂ (fun w : ℂ ↦
      TauCeti.qPochhammerInf ((s : ℂ) * u * Complex.exp w) (q : ℂ) *
        TauCeti.qPochhammerInf ((s : ℂ) * u * (Complex.exp w)⁻¹) (q : ℂ)) :=
    (hqp.comp ((differentiable_const _).mul hexp_p)).mul
      (hqp.comp ((differentiable_const _).mul hexp_m))
  have hden : DifferentiableOn ℂ (fun w : ℂ ↦
      TauCeti.qPochhammerInf ((s : ℂ) * a * Complex.exp w) (q : ℂ) *
        TauCeti.qPochhammerInf ((s : ℂ) * a * (Complex.exp w)⁻¹) (q : ℂ) *
        TauCeti.qPochhammerInf ((s : ℂ) * b * Complex.exp w) (q : ℂ) *
        TauCeti.qPochhammerInf ((s : ℂ) * b * (Complex.exp w)⁻¹) (q : ℂ) *
        TauCeti.qPochhammerInf ((s : ℂ) * c * Complex.exp w) (q : ℂ) *
        TauCeti.qPochhammerInf ((s : ℂ) * c * (Complex.exp w)⁻¹) (q : ℂ) *
        TauCeti.qPochhammerInf ((s : ℂ) * d * Complex.exp w) (q : ℂ) *
        TauCeti.qPochhammerInf ((s : ℂ) * d * (Complex.exp w)⁻¹) (q : ℂ))
      {w : ℂ | w.re ∈ Set.Icc (-L) L} :=
    ((((hfac a).mul (hfac b)).mul (hfac c)).mul (hfac d)).differentiableOn.congr fun w _ ↦ by
      simp only [Pi.mul_apply]; ring
  refine hnum.differentiableOn.div hden fun w hwre ↦ ?_
  have hnorm_p : s * Real.exp w.re ≤ 1 := by
    have hle : Real.exp w.re ≤ s⁻¹ := by
      calc Real.exp w.re ≤ Real.exp L := Real.exp_le_exp.mpr hwre.2
        _ = (Real.exp (Real.log s))⁻¹ := by dsimp only [L]; rw [Real.exp_neg]
        _ = s⁻¹ := by rw [Real.exp_log hs0]
    exact (mul_le_mul_of_nonneg_left hle hs0.le).trans_eq (mul_inv_cancel₀ hs0.ne')
  have hnorm_m : s * (Real.exp w.re)⁻¹ ≤ 1 := by
    have hge : s ≤ Real.exp w.re := by
      calc s = Real.exp (Real.log s) := (Real.exp_log hs0).symm
        _ = Real.exp (-L) := by dsimp only [L]; rw [neg_neg]
        _ ≤ Real.exp w.re := Real.exp_le_exp.mpr hwre.1
    calc s * (Real.exp w.re)⁻¹ ≤ Real.exp w.re * (Real.exp w.re)⁻¹ :=
          mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hne_u : ∀ {u : ℂ}, ‖u‖ < 1 →
      TauCeti.qPochhammerInf ((s : ℂ) * u * Complex.exp w) (q : ℂ) ≠ 0 ∧
        TauCeti.qPochhammerInf ((s : ℂ) * u * (Complex.exp w)⁻¹) (q : ℂ) ≠ 0 := by
    intro u hu
    have h1 : ‖(s : ℂ) * u * Complex.exp w‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, Complex.norm_exp,
        mul_right_comm]
      exact (mul_le_of_le_one_left (norm_nonneg u) hnorm_p).trans_lt hu
    have h2 : ‖(s : ℂ) * u * (Complex.exp w)⁻¹‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, norm_inv,
        Complex.norm_exp, mul_right_comm]
      exact (mul_le_of_le_one_left (norm_nonneg u) hnorm_m).trans_lt hu
    exact ⟨TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc h1,
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc h2⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (hne_u ha).1 (hne_u ha).2) (hne_u hb).1) (hne_u hb).2) (hne_u hc).1)
    (hne_u hc).2) (hne_u hd).1) (hne_u hd).2

/-- **Sturm--Liouville Green identity for `askeyWilsonOp`**: for `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1` and
`0 < q < 1` (`s = √q`),
`⟨L_{a,b,c,d;q} P, Q⟩_{a,b,c,d;q} = ((s - s⁻¹)^2 / 4) ⟨D_q P, D_q Q⟩_{sa, sb, sc, sd; q}`. -/
theorem askeyWilsonPairing_askeyWilsonOp_eq_forwardShift {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (P Q : ℂ[X]) :
    let s : ℂ := (Real.sqrt q : ℂ)
    askeyWilsonPairing a b c d (q : ℂ) (askeyWilsonOp a b c d (q : ℂ) P) Q =
      ((s - s⁻¹) ^ 2 / 4) *
        askeyWilsonPairing (s * a) (s * b) (s * c) (s * d) (q : ℂ)
          (askeyWilsonForwardShift s P) (askeyWilsonForwardShift s Q) := by
  intro s
  set sr : ℝ := Real.sqrt q
  have hsr0 : 0 < sr := Real.sqrt_pos.mpr hq0
  have hsr1 : sr < 1 := by nlinarith [Real.sq_sqrt hq0.le, hsr0]
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsr0.ne'
  have hsq : s ^ 2 = (q : ℂ) := by
    dsimp only [s, sr]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq0.le]
  have hs2_ne : s ^ 2 ≠ 1 := by
    rw [hsq]
    exact fun h ↦ hq1.ne (Complex.ofReal_injective h)
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  set L : ℝ := -Real.log sr
  have hL0 : 0 < L := neg_pos.mpr (Real.log_neg hsr0 hsr1)
  have hnorm_s : ∀ {u : ℂ}, ‖u‖ < 1 → ‖s * u‖ < 1 := fun {u} hu ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsr0.le]
    exact (mul_le_of_le_one_left (norm_nonneg u) hsr1.le).trans_lt hu
  let xJ : ℂ → ℂ := fun w ↦ (w + w⁻¹) / 2
  let Gp : ℂ → ℂ := fun z ↦
    askeyWilsonSymmetricKernel a b c d (q : ℂ) s z *
      (P.eval (xJ (s * z)) - P.eval (xJ (z / s))) * Q.eval (xJ (z / s))
  let Gm : ℂ → ℂ := fun z ↦
    askeyWilsonSymmetricKernel a b c d (q : ℂ) s z *
      (P.eval (xJ (z / s)) - P.eval (xJ (s * z))) * Q.eval (xJ (s * z))
  have hdiffK := differentiableOn_symmetricKernel_exp ha hb hc hd hq0 hq1
  have hdiff_poly : ∀ (R : ℂ[X]) (c : ℂ), c ≠ 0 →
      Differentiable ℂ (fun w : ℂ ↦ R.eval (xJ (c * Complex.exp w))) := fun R c hc0 ↦ by
    have harg : Differentiable ℂ (fun w : ℂ ↦ xJ (c * Complex.exp w)) := by
      have hcexp : Differentiable ℂ (fun w : ℂ ↦ c * Complex.exp w) :=
        (differentiable_const c).mul Complex.differentiable_exp
      exact (hcexp.add (hcexp.inv fun w ↦ mul_ne_zero hc0 (Complex.exp_ne_zero w))).div_const 2
    exact R.differentiable.comp harg
  have hdiv_s : ∀ z : ℂ, z / s = s⁻¹ * z := fun z ↦ by rw [div_eq_inv_mul]
  have hdiff_Gp_strip : DifferentiableOn ℂ (fun w : ℂ ↦ Gp (Complex.exp w))
      {w : ℂ | w.re ∈ Set.Icc (-L) L} := by
    refine ((hdiffK.mul
      (((hdiff_poly P s hs_ne).sub
        (hdiff_poly P s⁻¹ (inv_ne_zero hs_ne))).differentiableOn)).mul
      (hdiff_poly Q s⁻¹ (inv_ne_zero hs_ne)).differentiableOn).congr fun w _ ↦ ?_
    simp only [Gp, s, Pi.mul_apply, Pi.sub_apply, hdiv_s]
  have hdiff_Gm_strip : DifferentiableOn ℂ (fun w : ℂ ↦ Gm (Complex.exp w))
      {w : ℂ | w.re ∈ Set.Icc (-L) L} := by
    refine ((hdiffK.mul
      (((hdiff_poly P s⁻¹ (inv_ne_zero hs_ne)).sub
        (hdiff_poly P s hs_ne)).differentiableOn)).mul
      (hdiff_poly Q s hs_ne).differentiableOn).congr fun w _ ↦ ?_
    simp only [Gm, s, Pi.mul_apply, Pi.sub_apply, hdiv_s]
  have hsub_neg : Set.uIcc (-L) 0 ×ℂ Set.uIcc (0 : ℝ) (2 * Real.pi) ⊆
      {w : ℂ | w.re ∈ Set.Icc (-L) L} := by
    rintro w ⟨h1, -⟩
    rw [Set.uIcc_of_le (by linarith)] at h1
    exact ⟨h1.1, h1.2.trans hL0.le⟩
  have hsub_pos : Set.uIcc 0 L ×ℂ Set.uIcc (0 : ℝ) (2 * Real.pi) ⊆
      {w : ℂ | w.re ∈ Set.Icc (-L) L} := by
    rintro w ⟨h1, -⟩
    rw [Set.uIcc_of_le hL0.le] at h1
    exact ⟨(neg_nonpos.mpr hL0.le).trans h1.1, h1.2⟩
  have hexp_negL : ∀ θ : ℝ, Complex.exp (((-L : ℝ) : ℂ) + (θ : ℂ) * Complex.I) =
      s * Complex.exp ((θ : ℂ) * Complex.I) := fun θ ↦ by
    rw [Complex.exp_add, ← Complex.ofReal_exp,
      show -L = Real.log sr by dsimp only [L]; ring, Real.exp_log hsr0]
  have hexp_posL : ∀ θ : ℝ, Complex.exp ((L : ℂ) + (θ : ℂ) * Complex.I) =
      s⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := fun θ ↦ by
    rw [Complex.exp_add, ← Complex.ofReal_exp,
      show L = -Real.log sr from rfl, Real.exp_neg, Real.exp_log hsr0, Complex.ofReal_inv]
  have hshift_p :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Gp (Complex.exp ((θ : ℂ) * Complex.I))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Gp (s * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hp := periodic_contour_shift (u₁ := -L) (u₂ := 0) (hdiff_Gp_strip.mono hsub_neg)
    simp only [Complex.ofReal_zero, zero_add] at hp
    rw [hp]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hexp_negL θ]
  have hshift_m :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Gm (s⁻¹ * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Gm (Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hm := periodic_contour_shift (u₁ := 0) (u₂ := L) (hdiff_Gm_strip.mono hsub_pos)
    simp only [Complex.ofReal_zero, zero_add] at hm
    rw [← hm]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hexp_posL θ]
  have hpoint_lhs : ∀ θ : ℝ,
      Gp (s * Complex.exp ((θ : ℂ) * Complex.I)) +
          Gm (s⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) =
        (askeyWilsonOp a b c d (q : ℂ) P).eval (Real.cos θ : ℂ) *
          Q.eval (Real.cos θ : ℂ) * askeyWilsonTrigWeight a b c d (q : ℂ) θ := by
    intro θ
    set z := Complex.exp ((θ : ℂ) * Complex.I)
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hzi_norm : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz_norm, inv_one]
    have hcos : (Real.cos θ : ℂ) = xJ z := by
      rw [Complex.ofReal_cos, Complex.cos,
        show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring, Complex.exp_neg]
    have hqz2 : 1 - (q : ℂ) * z ^ 2 ≠ 0 := by
      intro h0
      have hn : ‖(q : ℂ) * z ^ 2‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one] at hn
      exact hqc.ne hn
    have hqzi2 : 1 - (q : ℂ) * (z⁻¹) ^ 2 ≠ 0 := by
      intro h0
      have hn : ‖(q : ℂ) * (z⁻¹) ^ 2‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, norm_pow, hzi_norm, one_pow, mul_one] at hn
      exact hqc.ne hn
    have hz2q : z ^ 2 ≠ (q : ℂ) := by
      intro h0
      have hn := congrArg norm h0
      rw [norm_pow, hz_norm, one_pow] at hn
      exact hqc.ne hn.symm
    have hU_ne : ∀ {w : ℂ}, ‖w‖ = 1 →
        (1 - a * w) * (1 - b * w) * (1 - c * w) * (1 - d * w) ≠ 0 := by
      intro w hw
      have h1 : ∀ {u : ℂ}, ‖u‖ < 1 → 1 - u * w ≠ 0 := fun {u} hu h0 ↦ by
        have hn := congrArg norm (sub_eq_zero.mp h0).symm
        rw [norm_mul, hw, mul_one, norm_one] at hn
        exact hu.ne hn
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h1 ha) (h1 hb)) (h1 hc)) (h1 hd)
    have hKp := symmetricKernel_shift_pos hqc hs_ne hsq hz hqz2 (hU_ne hz_norm)
    have hKm : askeyWilsonSymmetricKernel a b c d (q : ℂ) s (s⁻¹ * z) =
        askeyWilsonPotential a b c d (q : ℂ) z⁻¹ *
          askeyWilsonLaurentWeight a b c d (q : ℂ) z := by
      have h1 := symmetricKernel_shift_pos hqc hs_ne hsq (inv_ne_zero hz) hqzi2 (hU_ne hzi_norm)
      have hinv : (s * z⁻¹)⁻¹ = s⁻¹ * z := by rw [mul_inv, inv_inv]
      rw [← hinv, askeyWilsonSymmetricKernel_inv, h1, askeyWilsonLaurentWeight_inv]
    by_cases hz2 : z ^ 2 = 1
    · have hw0 : askeyWilsonLaurentWeight a b c d (q : ℂ) z = 0 := by
        rw [askeyWilsonLaurentWeight_def, hz2, TauCeti.qPochhammerInf_one_left, zero_mul, zero_div]
      dsimp only [Gp, Gm]
      rw [hKp, hKm, askeyWilsonTrigWeight_def, hw0]
      ring
    · rw [hcos, askeyWilsonTrigWeight_def,
        eval_askeyWilsonOp_joukowsky a b c d hqn0 P hz hz2
          (fun h ↦ hqz2 (sub_eq_zero.mpr h.symm)) hz2q]
      dsimp only [Gp, Gm, xJ]
      rw [hKp, hKm, show s * (s * z) = (q : ℂ) * z by rw [← mul_assoc, ← sq, hsq],
        show s * z / s = z by field_simp [hs_ne],
        show s⁻¹ * z / s = z / (q : ℂ) by rw [← hsq]; field_simp [hs_ne],
        show s * (s⁻¹ * z) = z by field_simp [hs_ne]]
      ring
  have hpoint_rhs : ∀ θ : ℝ,
      Gp (Complex.exp ((θ : ℂ) * Complex.I)) + Gm (Complex.exp ((θ : ℂ) * Complex.I)) =
        ((s - s⁻¹) ^ 2 / 4) *
          ((askeyWilsonForwardShift s P).eval (Real.cos θ : ℂ) *
            (askeyWilsonForwardShift s Q).eval (Real.cos θ : ℂ) *
            askeyWilsonTrigWeight (s * a) (s * b) (s * c) (s * d) (q : ℂ) θ) := by
    intro θ
    set z := Complex.exp ((θ : ℂ) * Complex.I)
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have hcos : (Real.cos θ : ℂ) = xJ z := by
      rw [Complex.ofReal_cos, Complex.cos,
        show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring, Complex.exp_neg]
    have hsumG : Gp z + Gm z =
        -askeyWilsonSymmetricKernel a b c d (q : ℂ) s z *
          (P.eval (xJ (s * z)) - P.eval (xJ (z / s))) *
          (Q.eval (xJ (s * z)) - Q.eval (xJ (z / s))) := by
      dsimp only [Gp, Gm]; ring
    rw [hsumG, hcos, askeyWilsonTrigWeight_def]
    by_cases hz2 : z ^ 2 = 1
    · have hw0 : askeyWilsonLaurentWeight (s * a) (s * b) (s * c) (s * d) (q : ℂ) z = 0 := by
        rw [askeyWilsonLaurentWeight_def, hz2, TauCeti.qPochhammerInf_one_left, zero_mul, zero_div]
      have hx_eq : xJ (s * z) = xJ (z / s) := by
        dsimp only [xJ]
        field_simp [hs_ne, hz]
        linear_combination (s ^ 2 - 1) * hz2
      rw [hx_eq, sub_self, mul_zero, zero_mul, hw0, mul_zero, mul_zero]
    · have hdx_ne : xJ (s * z) - xJ (z / s) ≠ 0 := by
        have hss : s - s⁻¹ ≠ 0 := fun h0 ↦ hs2_ne (by
          have hm : s * (s - s⁻¹) = 0 := by rw [h0, mul_zero]
          rw [mul_sub, ← sq, mul_inv_cancel₀ hs_ne] at hm; exact sub_eq_zero.mp hm)
        have hzz : z - z⁻¹ ≠ 0 := fun h0 ↦ hz2 (by
          have hm : z * (z - z⁻¹) = 0 := by rw [h0, mul_zero]
          rw [mul_sub, ← sq, mul_inv_cancel₀ hz] at hm; exact sub_eq_zero.mp hm)
        have hdx : xJ (s * z) - xJ (z / s) = (s - s⁻¹) * (z - z⁻¹) / 2 := by
          dsimp only [xJ]; field_simp [hs_ne, hz]; ring
        rw [hdx]
        exact div_ne_zero (mul_ne_zero hss hzz) two_ne_zero
      have hDP := eval_askeyWilsonForwardShift_joukowsky hs_ne hs2_ne P hz hz2
      have hDQ := eval_askeyWilsonForwardShift_joukowsky hs_ne hs2_ne Q hz hz2
      change _ = ((s - s⁻¹) ^ 2 / 4) *
        ((askeyWilsonForwardShift s P).eval ((z + z⁻¹) / 2) *
          (askeyWilsonForwardShift s Q).eval ((z + z⁻¹) / 2) * _)
      rw [hDP, hDQ]
      change -askeyWilsonSymmetricKernel a b c d (q : ℂ) s z *
          (P.eval (xJ (s * z)) - P.eval (xJ (z / s))) *
          (Q.eval (xJ (s * z)) - Q.eval (xJ (z / s))) =
        ((s - s⁻¹) ^ 2 / 4) *
          (((P.eval (xJ (s * z)) - P.eval (xJ (z / s))) / (xJ (s * z) - xJ (z / s))) *
            ((Q.eval (xJ (s * z)) - Q.eval (xJ (z / s))) / (xJ (s * z) - xJ (z / s))) *
            askeyWilsonLaurentWeight (s * a) (s * b) (s * c) (s * d) (q : ℂ) z)
      have hker := symmetricKernel_mul_diff_sq (a := a) (b := b) (c := c) (d := d) hqc hs_ne hz
      change -askeyWilsonSymmetricKernel a b c d (q : ℂ) s z * (xJ (s * z) - xJ (z / s)) ^ 2 = _
        at hker
      calc
        -askeyWilsonSymmetricKernel a b c d (q : ℂ) s z *
            (P.eval (xJ (s * z)) - P.eval (xJ (z / s))) *
            (Q.eval (xJ (s * z)) - Q.eval (xJ (z / s)))
          = (-askeyWilsonSymmetricKernel a b c d (q : ℂ) s z * (xJ (s * z) - xJ (z / s)) ^ 2) *
              (((P.eval (xJ (s * z)) - P.eval (xJ (z / s))) / (xJ (s * z) - xJ (z / s))) *
                ((Q.eval (xJ (s * z)) - Q.eval (xJ (z / s))) / (xJ (s * z) - xJ (z / s)))) := by
              field_simp [hdx_ne]
        _ = ((s - s⁻¹) ^ 2 / 4) *
              (((P.eval (xJ (s * z)) - P.eval (xJ (z / s))) / (xJ (s * z) - xJ (z / s))) *
                ((Q.eval (xJ (s * z)) - Q.eval (xJ (z / s))) / (xJ (s * z) - xJ (z / s))) *
                askeyWilsonLaurentWeight (s * a) (s * b) (s * c) (s * d) (q : ℂ) z) := by
              rw [hker]; ring
  have hline_cont : ∀ {F : ℂ → ℂ},
      DifferentiableOn ℂ (fun w : ℂ ↦ F (Complex.exp w)) {w : ℂ | w.re ∈ Set.Icc (-L) L} →
      ∀ u ∈ Set.Icc (-L) L,
        Continuous (fun θ : ℝ ↦ F (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) := by
    intro F hF u hu
    refine hF.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun θ ↦ ?_
    simpa using hu
  have hcont_Gp0 : Continuous (fun θ : ℝ ↦ Gp (Complex.exp ((θ : ℂ) * Complex.I))) := by
    simpa using hline_cont hdiff_Gp_strip 0 ⟨by linarith, hL0.le⟩
  have hcont_Gm0 : Continuous (fun θ : ℝ ↦ Gm (Complex.exp ((θ : ℂ) * Complex.I))) := by
    simpa using hline_cont hdiff_Gm_strip 0 ⟨by linarith, hL0.le⟩
  have hcont_Gps : Continuous (fun θ : ℝ ↦ Gp (s * Complex.exp ((θ : ℂ) * Complex.I))) := by
    refine (hline_cont hdiff_Gp_strip (-L) ⟨le_rfl, by linarith⟩).congr fun θ ↦ ?_
    rw [hexp_negL θ]
  have hcont_Gms : Continuous (fun θ : ℝ ↦ Gm (s⁻¹ * Complex.exp ((θ : ℂ) * Complex.I))) := by
    refine (hline_cont hdiff_Gm_strip L ⟨by linarith, le_rfl⟩).congr fun θ ↦ ?_
    rw [hexp_posL θ]
  let lhsFun : ℝ → ℂ := fun θ ↦
    (askeyWilsonOp a b c d (q : ℂ) P).eval (Real.cos θ : ℂ) *
      Q.eval (Real.cos θ : ℂ) * askeyWilsonTrigWeight a b c d (q : ℂ) θ
  let rhsFun : ℝ → ℂ := fun θ ↦
    (askeyWilsonForwardShift s P).eval (Real.cos θ : ℂ) *
      (askeyWilsonForwardShift s Q).eval (Real.cos θ : ℂ) *
      askeyWilsonTrigWeight (s * a) (s * b) (s * c) (s * d) (q : ℂ) θ
  have hcont_lhs : Continuous lhsFun :=
    (((askeyWilsonOp a b c d (q : ℂ) P).differentiable.continuous.comp
      (Complex.continuous_ofReal.comp Real.continuous_cos)).mul
      (Q.differentiable.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_cos))).mul
      (continuous_askeyWilsonTrigWeight ha hb hc hd hqc)
  have hcont_rhs : Continuous rhsFun :=
    (((askeyWilsonForwardShift s P).differentiable.continuous.comp
      (Complex.continuous_ofReal.comp Real.continuous_cos)).mul
      ((askeyWilsonForwardShift s Q).differentiable.continuous.comp
        (Complex.continuous_ofReal.comp Real.continuous_cos))).mul
      (continuous_askeyWilsonTrigWeight (hnorm_s ha) (hnorm_s hb) (hnorm_s hc) (hnorm_s hd) hqc)
  have hsym_lhs : ∀ θ : ℝ, lhsFun (2 * Real.pi - θ) = lhsFun θ := fun θ ↦ by
    dsimp only [lhsFun]
    rw [Real.cos_two_pi_sub, askeyWilsonTrigWeight_two_pi_sub]
  have hsym_rhs : ∀ θ : ℝ, rhsFun (2 * Real.pi - θ) = rhsFun θ := fun θ ↦ by
    dsimp only [rhsFun]
    rw [Real.cos_two_pi_sub, askeyWilsonTrigWeight_two_pi_sub]
  have hint_2pi : (∫ θ in (0 : ℝ)..(2 * Real.pi), lhsFun θ) =
      ((s - s⁻¹) ^ 2 / 4) * ∫ θ in (0 : ℝ)..(2 * Real.pi), rhsFun θ := by
    have hL_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), lhsFun θ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Gp (s * Complex.exp ((θ : ℂ) * Complex.I))) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Gm (s⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_add (hcont_Gps.intervalIntegrable (μ := volume) _ _)
        (hcont_Gms.intervalIntegrable (μ := volume) _ _)]
      exact intervalIntegral.integral_congr fun θ _ ↦ (hpoint_lhs θ).symm
    have hR_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), Gp (Complex.exp ((θ : ℂ) * Complex.I))) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi), Gm (Complex.exp ((θ : ℂ) * Complex.I))) =
        ((s - s⁻¹) ^ 2 / 4) * ∫ θ in (0 : ℝ)..(2 * Real.pi), rhsFun θ := by
      rw [← intervalIntegral.integral_add (hcont_Gp0.intervalIntegrable (μ := volume) _ _)
        (hcont_Gm0.intervalIntegrable (μ := volume) _ _), ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ hpoint_rhs θ
    rw [hL_eq, ← hshift_p, hshift_m, hR_eq]
  rw [integral_zero_two_pi_eq_two_mul_integral_zero_pi hcont_lhs hsym_lhs,
    integral_zero_two_pi_eq_two_mul_integral_zero_pi hcont_rhs hsym_rhs] at hint_2pi
  have hint_pi : (∫ θ in (0 : ℝ)..Real.pi, lhsFun θ) =
      ((s - s⁻¹) ^ 2 / 4) * ∫ θ in (0 : ℝ)..Real.pi, rhsFun θ := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination hint_2pi
  rw [askeyWilsonPairing_def, askeyWilsonPairing_def]
  change (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, lhsFun θ =
    ((s - s⁻¹) ^ 2 / 4) * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, rhsFun θ)
  rw [hint_pi]
  ring

/-- **Self-adjointness of `askeyWilsonOp`** with respect to `askeyWilsonPairing`:
for `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1` and `0 < q < 1`,
`⟨L_{a,b,c,d;q} P, Q⟩_{a,b,c,d;q} = ⟨P, L_{a,b,c,d;q} Q⟩_{a,b,c,d;q}`. -/
theorem askeyWilsonPairing_askeyWilsonOp_symm {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (P Q : ℂ[X]) :
    askeyWilsonPairing a b c d (q : ℂ) (askeyWilsonOp a b c d (q : ℂ) P) Q =
      askeyWilsonPairing a b c d (q : ℂ) P (askeyWilsonOp a b c d (q : ℂ) Q) := by
  rw [askeyWilsonPairing_askeyWilsonOp_eq_forwardShift ha hb hc hd hq0 hq1 P Q,
    askeyWilsonPairing_comm a b c d (q : ℂ) P,
    askeyWilsonPairing_askeyWilsonOp_eq_forwardShift ha hb hc hd hq0 hq1 Q P,
    askeyWilsonPairing_comm _ _ _ _ (q : ℂ) (askeyWilsonForwardShift _ Q)]

private lemma qPochhammer_q_ne_zero_of_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    TauCeti.qPochhammer (q : ℂ) (q : ℂ) k ≠ 0 := by
  have hpos : 0 < TauCeti.qPochhammer q q k :=
    TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k
  have hcast : ((TauCeti.qPochhammer q q k : ℝ) : ℂ) = TauCeti.qPochhammer (q : ℂ) (q : ℂ) k :=
    TauCeti.map_qPochhammer Complex.ofRealHom q q k
  rw [← hcast]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma askeyWilsonEigenvalue_sub_eq {a b c d q : ℂ} (hq : q ≠ 0) (m m' : ℕ) :
    askeyWilsonEigenvalue a b c d q m - askeyWilsonEigenvalue a b c d q m' =
      (q ^ (-(m : ℤ)) - q ^ (-(m' : ℤ))) *
        (1 - a * b * c * d * q ^ ((m : ℤ) + (m' : ℤ) - 1)) := by
  have hqm : q ^ (-(m : ℤ)) * q ^ ((m : ℤ) - 1) = q⁻¹ := by
    rw [← zpow_add₀ hq, show -(m : ℤ) + ((m : ℤ) - 1) = -1 by ring, zpow_neg_one]
  have hqm' : q ^ (-(m' : ℤ)) * q ^ ((m' : ℤ) - 1) = q⁻¹ := by
    rw [← zpow_add₀ hq, show -(m' : ℤ) + ((m' : ℤ) - 1) = -1 by ring, zpow_neg_one]
  have h1 : q ^ (-(m : ℤ)) * q ^ ((m : ℤ) + (m' : ℤ) - 1) = q ^ ((m' : ℤ) - 1) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have h2 : q ^ (-(m' : ℤ)) * q ^ ((m : ℤ) + (m' : ℤ) - 1) = q ^ ((m : ℤ) - 1) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  rw [askeyWilsonEigenvalue_def, askeyWilsonEigenvalue_def]
  linear_combination -a * b * c * d * hqm + a * b * c * d * hqm' +
    a * b * c * d * h1 - a * b * c * d * h2

/-- **Orthogonality of Askey--Wilson polynomials** (KLS Eq. (14.1.2)):
for `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1`, `0 < q < 1`, and `m ≠ m'`,
`⟨p_m(·; a, b, c, d | q), p_{m'}(·; a, b, c, d | q)⟩_{a,b,c,d; q} = 0`. -/
theorem askeyWilsonPairing_askeyWilsonPoly_eq_zero_of_ne {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) {m m' : ℕ} (hne : m ≠ m') :
    askeyWilsonPairing a b c d (q : ℂ)
      (askeyWilsonPoly a b c d (q : ℂ) m) (askeyWilsonPoly a b c d (q : ℂ) m') = 0 := by
  have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have heig_m := askeyWilsonOp_askeyWilsonPoly a b c d hqn0 m
    (fun k _ ↦ qPochhammer_q_ne_zero_of_Ioo hq0 hq1 k)
  have heig_m' := askeyWilsonOp_askeyWilsonPoly a b c d hqn0 m'
    (fun k _ ↦ qPochhammer_q_ne_zero_of_Ioo hq0 hq1 k)
  have hsym := askeyWilsonPairing_askeyWilsonOp_symm ha hb hc hd hq0 hq1
    (askeyWilsonPoly a b c d (q : ℂ) m) (askeyWilsonPoly a b c d (q : ℂ) m')
  rw [heig_m, heig_m', askeyWilsonPairing_smul_left,
    askeyWilsonPairing_comm a b c d (q : ℂ) (askeyWilsonPoly a b c d (q : ℂ) m) (_ • _),
    askeyWilsonPairing_smul_left,
    askeyWilsonPairing_comm a b c d (q : ℂ) (askeyWilsonPoly a b c d (q : ℂ) m')] at hsym
  have hdiff : (askeyWilsonEigenvalue a b c d (q : ℂ) m -
      askeyWilsonEigenvalue a b c d (q : ℂ) m') *
        askeyWilsonPairing a b c d (q : ℂ)
          (askeyWilsonPoly a b c d (q : ℂ) m) (askeyWilsonPoly a b c d (q : ℂ) m') = 0 := by
    linear_combination hsym
  have heig_ne : askeyWilsonEigenvalue a b c d (q : ℂ) m -
      askeyWilsonEigenvalue a b c d (q : ℂ) m' ≠ 0 := by
    rw [askeyWilsonEigenvalue_sub_eq hqn0 m m']
    refine mul_ne_zero ?_ ?_
    · intro h0
      have hqm_eq : q ^ (-(m : ℤ)) = q ^ (-(m' : ℤ)) := by
        have hc_eq := sub_eq_zero.mp h0
        rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow] at hc_eq
        exact Complex.ofReal_injective hc_eq
      have hinj := zpow_right_injective₀ hq0 hq1.ne hqm_eq
      omega
    · have hk_ge : 1 ≤ m + m' := by omega
      obtain ⟨r, hr⟩ : ∃ r : ℕ, (m : ℤ) + (m' : ℤ) - 1 = (r : ℤ) :=
        ⟨m + m' - 1, by omega⟩
      rw [hr, zpow_natCast]
      intro h0
      have hn1 : ‖a * b * c * d * (q : ℂ) ^ r‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      have habcd_lt : ‖a * b * c * d‖ < 1 := by
        rw [norm_mul, norm_mul, norm_mul]
        have hab : ‖a‖ * ‖b‖ < 1 :=
          (mul_le_of_le_one_right (norm_nonneg a) hb.le).trans_lt ha
        have habc : ‖a‖ * ‖b‖ * ‖c‖ < 1 :=
          (mul_le_of_le_one_right (mul_nonneg (norm_nonneg a) (norm_nonneg b)) hc.le).trans_lt hab
        exact (mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg c))
          hd.le).trans_lt habc
      have hqr_le : ‖(q : ℂ) ^ r‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact pow_le_one₀ hq0.le hq1.le
      have hlt : ‖a * b * c * d * (q : ℂ) ^ r‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hqr_le).trans_lt habcd_lt
      exact hlt.ne hn1
  exact (mul_eq_zero.mp hdiff).resolve_left heig_ne

/-! ### 2. Parameter-Shifted Moments, KLS Eq. (14.1.2) Norm Ratio, and Nonvanishing -/

private lemma norm_prod_four_lt_one {a b c d : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    ‖a * b * c * d‖ < 1 := by
  rw [norm_mul, norm_mul, norm_mul]
  have hab : ‖a‖ * ‖b‖ < 1 := (mul_le_of_le_one_right (norm_nonneg a) hb.le).trans_lt ha
  have habc : ‖a‖ * ‖b‖ * ‖c‖ < 1 :=
    (mul_le_of_le_one_right (mul_nonneg (norm_nonneg a) (norm_nonneg b)) hc.le).trans_lt hab
  exact (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg c)) hd.le).trans_lt habc

/-- One-step parameter-shift recurrence for the Askey--Wilson zeroth moment:
`(1 - abcd) ⟨1, 1⟩_{aq, b, c, d; q} = (1 - ab)(1 - ac)(1 - ad) ⟨1, 1⟩_{a, b, c, d; q}`
for `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1` and `0 < q < 1`. -/
theorem askeyWilsonPairing_one_shift_a {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - a * b * c * d) * askeyWilsonPairing (a * (q : ℂ)) b c d (q : ℂ) 1 1 =
      (1 - a * b) * (1 - a * c) * (1 - a * d) * askeyWilsonPairing a b c d (q : ℂ) 1 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
    have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hq1.ne (Complex.ofReal_injective h.symm)
    have horth := askeyWilsonPairing_askeyWilsonPoly_eq_zero_of_ne ha hb hc hd hq0 hq1 one_ne_zero
    rw [askeyWilsonPoly_zero] at horth
    have hp1 := askeyWilsonPoly_one_monomial a b c d hqn0 h1q
    have hsmul : a • askeyWilsonPoly a b c d (q : ℂ) 1 =
        ((1 - a * b) * (1 - a * c) * (1 - a * d)) • (1 : ℂ[X]) +
          (-(1 - a * b * c * d)) • askeyWilsonMonomial a (q : ℂ) 1 := by
      rw [hp1, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, mul_sub, ← mul_assoc, ← C_mul,
        ← C_mul, mul_one, map_neg]
      have hc1 : a * (a⁻¹ * (1 - a * b) * (1 - a * c) * (1 - a * d)) =
          (1 - a * b) * (1 - a * c) * (1 - a * d) := by field_simp [ha0]
      have hc2 : a * (a⁻¹ * (1 - a * b * c * d)) = 1 - a * b * c * d := by field_simp [ha0]
      rw [hc1, hc2]; ring
    have hpair := congrArg (fun P ↦ askeyWilsonPairing a b c d (q : ℂ) P 1) hsmul
    rw [askeyWilsonPairing_smul_left, horth, mul_zero,
      askeyWilsonPairing_add_left ha hb hc hd hqc, askeyWilsonPairing_smul_left,
      askeyWilsonPairing_smul_left] at hpair
    have hshift : askeyWilsonPairing a b c d (q : ℂ) (askeyWilsonMonomial a (q : ℂ) 1) 1 =
        askeyWilsonPairing (a * (q : ℂ)) b c d (q : ℂ) 1 1 := by
      rw [askeyWilsonPairing_def, askeyWilsonPairing_def]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hw := mul_askeyWilsonMonomial_askeyWilsonTrigWeight ha hb c d hqc 1 0 θ
      simp only [askeyWilsonMonomial_zero, eval_one, mul_one, one_mul, pow_one, pow_zero] at hw ⊢
      exact hw
    rw [hshift] at hpair
    linear_combination hpair

private lemma qPochhammerInf_mul_unit_ne_zero' {u q z : ℂ} (hu : ‖u‖ < 1) (hq : ‖q‖ < 1)
    (hz : ‖z‖ ≤ 1) : TauCeti.qPochhammerInf (u * z) q ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg u) hz).trans_lt hu

private lemma askeyWilsonPairing_one_eliminate_first {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    askeyWilsonPairing a b c d (q : ℂ) 1 1 =
      (TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ) /
        (TauCeti.qPochhammerInf (a * b) (q : ℂ) * TauCeti.qPochhammerInf (a * c) (q : ℂ) *
          TauCeti.qPochhammerInf (a * d) (q : ℂ))) *
        askeyWilsonPairing 0 b c d (q : ℂ) 1 1 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hiter : ∀ N : ℕ,
      TauCeti.qPochhammer (a * b * c * d) (q : ℂ) N *
          askeyWilsonPairing (a * (q : ℂ) ^ N) b c d (q : ℂ) 1 1 =
        TauCeti.qPochhammer (a * b) (q : ℂ) N * TauCeti.qPochhammer (a * c) (q : ℂ) N *
          TauCeti.qPochhammer (a * d) (q : ℂ) N * askeyWilsonPairing a b c d (q : ℂ) 1 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have haN : ‖a * (q : ℂ) ^ N‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ hq0.le hq1.le)).trans_lt ha
      have hstep := askeyWilsonPairing_one_shift_a haN hb hc hd hq0 hq1
      rw [show a * (q : ℂ) ^ N * (q : ℂ) = a * (q : ℂ) ^ (N + 1) by rw [pow_succ]; ring,
        show a * (q : ℂ) ^ N * b * c * d = a * b * c * d * (q : ℂ) ^ N by ring,
        show a * (q : ℂ) ^ N * b = a * b * (q : ℂ) ^ N by ring,
        show a * (q : ℂ) ^ N * c = a * c * (q : ℂ) ^ N by ring,
        show a * (q : ℂ) ^ N * d = a * d * (q : ℂ) ^ N by ring] at hstep
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
        TauCeti.qPochhammer_succ,
        show TauCeti.qPochhammer (a * b * c * d) (q : ℂ) N *
            (1 - a * b * c * d * (q : ℂ) ^ N) *
            askeyWilsonPairing (a * (q : ℂ) ^ (N + 1)) b c d (q : ℂ) 1 1 =
          TauCeti.qPochhammer (a * b * c * d) (q : ℂ) N *
            ((1 - a * b * c * d * (q : ℂ) ^ N) *
              askeyWilsonPairing (a * (q : ℂ) ^ (N + 1)) b c d (q : ℂ) 1 1) by ring,
        hstep,
        show TauCeti.qPochhammer (a * b * c * d) (q : ℂ) N *
            ((1 - a * b * (q : ℂ) ^ N) * (1 - a * c * (q : ℂ) ^ N) *
              (1 - a * d * (q : ℂ) ^ N) *
              askeyWilsonPairing (a * (q : ℂ) ^ N) b c d (q : ℂ) 1 1) =
          (1 - a * b * (q : ℂ) ^ N) * (1 - a * c * (q : ℂ) ^ N) *
            (1 - a * d * (q : ℂ) ^ N) *
            (TauCeti.qPochhammer (a * b * c * d) (q : ℂ) N *
              askeyWilsonPairing (a * (q : ℂ) ^ N) b c d (q : ℂ) 1 1) by ring,
        ih]
      ring
  have hlim_pair : Filter.Tendsto
      (fun N : ℕ ↦ askeyWilsonPairing (a * (q : ℂ) ^ N) b c d (q : ℂ) 1 1)
      Filter.atTop (nhds (askeyWilsonPairing 0 b c d (q : ℂ) 1 1)) := by
    let K_set : Set (ℂ × ℝ) := Metric.closedBall (0 : ℂ) ‖a‖ ×ˢ Set.Icc (0 : ℝ) Real.pi
    have hK_comp : IsCompact K_set := isCompact_closedBall (0 : ℂ) ‖a‖ |>.prod isCompact_Icc
    have hΦ_cont : ContinuousOn
        (fun p : ℂ × ℝ ↦ askeyWilsonTrigWeight p.1 b c d (q : ℂ) p.2) K_set := by
      have hqp := TauCeti.continuous_qPochhammerInf_left hqc
      have hexp_p : Continuous (fun p : ℂ × ℝ ↦ Complex.exp ((p.2 : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_snd |>.mul
          continuous_const)
      have hexp_m : Continuous (fun p : ℂ × ℝ ↦ (Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹) :=
        hexp_p.inv₀ fun _ ↦ Complex.exp_ne_zero _
      have hz2 : Continuous (fun p : ℂ × ℝ ↦ (Complex.exp ((p.2 : ℂ) * Complex.I)) ^ (-2 : ℤ)) := by
        have h' : (fun p : ℂ × ℝ ↦ (Complex.exp ((p.2 : ℂ) * Complex.I)) ^ (-2 : ℤ)) =
            fun p : ℂ × ℝ ↦ ((Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹) ^ 2 := by
          ext p; rw [zpow_neg, zpow_ofNat, inv_pow]
        rw [h']; exact hexp_m.pow 2
      have hnum : Continuous (fun p : ℂ × ℝ ↦
          TauCeti.qPochhammerInf ((Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2) (q : ℂ) *
            TauCeti.qPochhammerInf ((Complex.exp ((p.2 : ℂ) * Complex.I)) ^ (-2 : ℤ)) (q : ℂ)) :=
        (hqp.comp (hexp_p.pow 2)).mul (hqp.comp hz2)
      have h1 : Continuous (fun p : ℂ × ℝ ↦
          TauCeti.qPochhammerInf (p.1 * Complex.exp ((p.2 : ℂ) * Complex.I)) (q : ℂ) *
            TauCeti.qPochhammerInf (p.1 * (Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹) (q : ℂ)) :=
        (hqp.comp (continuous_fst.mul hexp_p)).mul (hqp.comp (continuous_fst.mul hexp_m))
      have hfac (u : ℂ) : Continuous (fun p : ℂ × ℝ ↦
          TauCeti.qPochhammerInf (u * Complex.exp ((p.2 : ℂ) * Complex.I)) (q : ℂ) *
            TauCeti.qPochhammerInf (u * (Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹) (q : ℂ)) :=
        (hqp.comp (continuous_const.mul hexp_p)).mul (hqp.comp (continuous_const.mul hexp_m))
      have hden : ContinuousOn (fun p : ℂ × ℝ ↦
          TauCeti.qPochhammerInf (p.1 * Complex.exp ((p.2 : ℂ) * Complex.I)) (q : ℂ) *
            TauCeti.qPochhammerInf (p.1 * (Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹) (q : ℂ) *
            TauCeti.qPochhammerInf (b * Complex.exp ((p.2 : ℂ) * Complex.I)) (q : ℂ) *
            TauCeti.qPochhammerInf (b * (Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹) (q : ℂ) *
            TauCeti.qPochhammerInf (c * Complex.exp ((p.2 : ℂ) * Complex.I)) (q : ℂ) *
            TauCeti.qPochhammerInf (c * (Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹) (q : ℂ) *
            TauCeti.qPochhammerInf (d * Complex.exp ((p.2 : ℂ) * Complex.I)) (q : ℂ) *
            TauCeti.qPochhammerInf (d * (Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹) (q : ℂ)) K_set :=
        ((((h1.mul (hfac b)).mul (hfac c)).mul (hfac d)).continuousOn).congr fun p _ ↦ by
          simp only [Pi.mul_apply]; ring
      refine (hnum.continuousOn.div hden fun p hp ↦ ?_).congr fun p _ ↦ by
        simp only [Pi.div_apply, askeyWilsonTrigWeight_def, askeyWilsonLaurentWeight_def]
      have hp1 : ‖p.1‖ < 1 := by
        have hball : ‖p.1‖ ≤ ‖a‖ := by simpa [Metric.mem_closedBall] using hp.1
        exact hball.trans_lt ha
      have hz1 : ‖Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ 1 :=
        (Complex.norm_exp_ofReal_mul_I p.2).le
      have hzi1 : ‖(Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (qPochhammerInf_mul_unit_ne_zero' hp1 hqc hz1)
          (qPochhammerInf_mul_unit_ne_zero' hp1 hqc hzi1))
        (qPochhammerInf_mul_unit_ne_zero' hb hqc hz1))
        (qPochhammerInf_mul_unit_ne_zero' hb hqc hzi1))
        (qPochhammerInf_mul_unit_ne_zero' hc hqc hz1))
        (qPochhammerInf_mul_unit_ne_zero' hc hqc hzi1))
        (qPochhammerInf_mul_unit_ne_zero' hd hqc hz1))
        (qPochhammerInf_mul_unit_ne_zero' hd hqc hzi1)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hΦ_cont
    have hu_lim : Filter.Tendsto (fun N : ℕ ↦ a * (q : ℂ) ^ N) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqc)
    have hpt_lim : ∀ θ : ℝ, Filter.Tendsto
        (fun N : ℕ ↦ askeyWilsonTrigWeight (a * (q : ℂ) ^ N) b c d (q : ℂ) θ)
        Filter.atTop (nhds (askeyWilsonTrigWeight 0 b c d (q : ℂ) θ)) := fun θ ↦ by
      set z := Complex.exp ((θ : ℂ) * Complex.I)
      have hz1 : ‖z‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I θ).le
      have hzi1 : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]
      have hqp := TauCeti.continuous_qPochhammerInf_left hqc
      have hcont_u : ContinuousAt (fun u : ℂ ↦ askeyWilsonTrigWeight u b c d (q : ℂ) θ) 0 := by
        have hfac_u : Continuous (fun u : ℂ ↦
            TauCeti.qPochhammerInf (u * z) (q : ℂ) *
              TauCeti.qPochhammerInf (u * z⁻¹) (q : ℂ)) :=
          (hqp.comp (continuous_id.mul continuous_const)).mul
            (hqp.comp (continuous_id.mul continuous_const))
        set C_num := TauCeti.qPochhammerInf (z ^ 2) (q : ℂ) *
          TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) (q : ℂ)
        set C_den := TauCeti.qPochhammerInf (b * z) (q : ℂ) *
          TauCeti.qPochhammerInf (b * z⁻¹) (q : ℂ) *
          TauCeti.qPochhammerInf (c * z) (q : ℂ) *
          TauCeti.qPochhammerInf (c * z⁻¹) (q : ℂ) *
          TauCeti.qPochhammerInf (d * z) (q : ℂ) *
          TauCeti.qPochhammerInf (d * z⁻¹) (q : ℂ)
        have hCden_ne : C_den ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (qPochhammerInf_mul_unit_ne_zero' hb hqc hz1)
            (qPochhammerInf_mul_unit_ne_zero' hb hqc hzi1))
          (qPochhammerInf_mul_unit_ne_zero' hc hqc hz1))
          (qPochhammerInf_mul_unit_ne_zero' hc hqc hzi1))
          (qPochhammerInf_mul_unit_ne_zero' hd hqc hz1))
          (qPochhammerInf_mul_unit_ne_zero' hd hqc hzi1)
        have hden0 : TauCeti.qPochhammerInf ((0 : ℂ) * z) (q : ℂ) *
            TauCeti.qPochhammerInf ((0 : ℂ) * z⁻¹) (q : ℂ) * C_den ≠ 0 := by
          simpa using hCden_ne
        have hrew : (fun u : ℂ ↦ askeyWilsonTrigWeight u b c d (q : ℂ) θ) =
            fun u : ℂ ↦ C_num /
              ((TauCeti.qPochhammerInf (u * z) (q : ℂ) *
                  TauCeti.qPochhammerInf (u * z⁻¹) (q : ℂ)) * C_den) := by
          ext u
          rw [askeyWilsonTrigWeight_def, askeyWilsonLaurentWeight_def]
          dsimp only [C_num, C_den, z]
          congr 1; ring
        rw [hrew]
        exact continuousAt_const.div ((hfac_u.mul continuous_const).continuousAt) hden0
      exact hcont_u.tendsto.comp hu_lim
    have hint_lim : Filter.Tendsto
        (fun N : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) Real.pi,
          askeyWilsonTrigWeight (a * (q : ℂ) ^ N) b c d (q : ℂ) θ)
        Filter.atTop
        (nhds (∫ θ in Set.Ioc (0 : ℝ) Real.pi, askeyWilsonTrigWeight 0 b c d (q : ℂ) θ)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun N ↦ ?_
        have haN : ‖a * (q : ℂ) ^ N‖ < 1 := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ hq0.le hq1.le)).trans_lt ha
        exact (continuous_askeyWilsonTrigWeight haN hb hc hd hqc).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun N ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        refine hM (a * (q : ℂ) ^ N, θ) ⟨?_, ⟨hθ.1.le, hθ.2⟩⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hq0.le]
        exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ hq0.le hq1.le)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
        exact hpt_lim θ
    have hconv := hint_lim.const_mul (2 * Real.pi : ℂ)⁻¹
    simp only [askeyWilsonPairing_def, eval_one, one_mul,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    exact hconv
  have hLHS := (TauCeti.tendsto_qPochhammer hqc (a * b * c * d)).mul hlim_pair
  have hRHS := (((TauCeti.tendsto_qPochhammer hqc (a * b)).mul
    (TauCeti.tendsto_qPochhammer hqc (a * c))).mul
    (TauCeti.tendsto_qPochhammer hqc (a * d))).mul
    (tendsto_const_nhds (x := askeyWilsonPairing a b c d (q : ℂ) 1 1))
  have heq := tendsto_nhds_unique (hLHS.congr hiter) hRHS
  set P_num := TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ)
  set P_den := TauCeti.qPochhammerInf (a * b) (q : ℂ) *
    TauCeti.qPochhammerInf (a * c) (q : ℂ) * TauCeti.qPochhammerInf (a * d) (q : ℂ)
  have hPden_ne : P_den ≠ 0 := by
    have h2 : ∀ {u v : ℂ}, ‖u‖ < 1 → ‖v‖ < 1 → TauCeti.qPochhammerInf (u * v) (q : ℂ) ≠ 0 :=
      fun {u v} hu hv ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc
        (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg u) hv.le).trans_lt hu)
    exact mul_ne_zero (mul_ne_zero (h2 ha hb) (h2 ha hc)) (h2 ha hd)
  change P_num * askeyWilsonPairing 0 b c d (q : ℂ) 1 1 =
    P_den * askeyWilsonPairing a b c d (q : ℂ) 1 1 at heq
  apply mul_left_cancel₀ hPden_ne
  rw [heq.symm, ← mul_assoc, mul_div_cancel₀ _ hPden_ne]

/-- Infinite-product parameter dependence of the Askey--Wilson zeroth moment:
for `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1` and `0 < q < 1`,
`⟨1, 1⟩_{a,b,c,d; q} = ((abcd; q)_∞ / (ab, ac, ad, bc, bd, cd; q)_∞) ⟨1, 1⟩_{0,0,0,0; q}`. -/
theorem askeyWilsonPairing_one_eq_mul_zero {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    askeyWilsonPairing a b c d (q : ℂ) 1 1 =
      (TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ) /
        (TauCeti.qPochhammerInf (a * b) (q : ℂ) * TauCeti.qPochhammerInf (a * c) (q : ℂ) *
          TauCeti.qPochhammerInf (a * d) (q : ℂ) * TauCeti.qPochhammerInf (b * c) (q : ℂ) *
          TauCeti.qPochhammerInf (b * d) (q : ℂ) * TauCeti.qPochhammerInf (c * d) (q : ℂ))) *
        askeyWilsonPairing 0 0 0 0 (q : ℂ) 1 1 := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h1 := askeyWilsonPairing_one_eliminate_first ha hb hc hd hq0 hq1
  have h2 : askeyWilsonPairing 0 b c d (q : ℂ) 1 1 =
      (1 / (TauCeti.qPochhammerInf (b * c) (q : ℂ) * TauCeti.qPochhammerInf (b * d) (q : ℂ))) *
        askeyWilsonPairing 0 0 c d (q : ℂ) 1 1 := by
    rw [← askeyWilsonPairing_swap_ab 0 b c d (q : ℂ),
      askeyWilsonPairing_one_eliminate_first hb h0 hc hd hq0 hq1]
    simp
  have h3 : askeyWilsonPairing 0 0 c d (q : ℂ) 1 1 =
      (1 / TauCeti.qPochhammerInf (c * d) (q : ℂ)) *
        askeyWilsonPairing 0 0 0 d (q : ℂ) 1 1 := by
    rw [← askeyWilsonPairing_swap_bc 0 0 c d (q : ℂ), ← askeyWilsonPairing_swap_ab 0 c 0 d (q : ℂ),
      askeyWilsonPairing_one_eliminate_first hc h0 h0 hd hq0 hq1]
    simp
  have h4 : askeyWilsonPairing 0 0 0 d (q : ℂ) 1 1 = askeyWilsonPairing 0 0 0 0 (q : ℂ) 1 1 := by
    rw [← askeyWilsonPairing_swap_cd 0 0 0 d (q : ℂ), ← askeyWilsonPairing_swap_bc 0 0 d 0 (q : ℂ),
      ← askeyWilsonPairing_swap_ab 0 d 0 0 (q : ℂ),
      askeyWilsonPairing_one_eliminate_first hd h0 h0 h0 hq0 hq1]
    simp
  rw [h1, h2, h3, h4]
  ring

/-- Strict nonvanishing of the Askey--Wilson zeroth moment `⟨1, 1⟩_{a,b,c,d; q} ≠ 0`
for `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1` and `0 < q < 1`. -/
theorem askeyWilsonPairing_one_ne_zero {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    askeyWilsonPairing a b c d (q : ℂ) 1 1 ≠ 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have h2 : ∀ {u v : ℂ}, ‖u‖ < 1 → ‖v‖ < 1 → TauCeti.qPochhammerInf (u * v) (q : ℂ) ≠ 0 :=
    fun {u v} hu hv ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc
      (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg u) hv.le).trans_lt hu)
  rw [askeyWilsonPairing_one_eq_mul_zero ha hb hc hd hq0 hq1]
  exact mul_ne_zero
    (div_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc (norm_prod_four_lt_one ha hb hc hd))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (h2 ha hb) (h2 ha hc)) (h2 ha hd)) (h2 hb hc)) (h2 hb hd)) (h2 hc hd)))
    (askeyWilsonPairing_zero_params_ne_zero hq0 hq1)

/-- Half-step parameter-shift recurrence for `askeyWilsonNormSq`:
for `a ≠ 0`, `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1`, and `0 < q < 1` (`s = √q`),
`h_{m+1}(a, b, c, d; q) = (1 - q^{m+1})(1 - abcd q^m) h_m(as, bs, cs, ds; q)`. -/
theorem askeyWilsonNormSq_succ {a b c d : ℂ} (ha0 : a ≠ 0) {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    let s : ℂ := (Real.sqrt q : ℂ)
    askeyWilsonNormSq a b c d (q : ℂ) (m + 1) =
      (1 - (q : ℂ) ^ (m + 1)) * (1 - a * b * c * d * (q : ℂ) ^ m) *
        askeyWilsonNormSq (a * s) (b * s) (c * s) (d * s) (q : ℂ) m := by
  intro s
  have hsr0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsr0.ne'
  have hsq : s ^ 2 = (q : ℂ) := by
    dsimp only [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt hq0.le]
  have hs2_ne : s ^ 2 ≠ 1 := by
    rw [hsq]; exact fun h ↦ hq1.ne (Complex.ofReal_injective h)
  have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hgreen := askeyWilsonPairing_askeyWilsonOp_eq_forwardShift ha hb hc hd hq0 hq1
    (askeyWilsonPoly a b c d (q : ℂ) (m + 1)) (askeyWilsonPoly a b c d (q : ℂ) (m + 1))
  have heig := askeyWilsonOp_askeyWilsonPoly a b c d hqn0 (m + 1)
    (fun k _ ↦ qPochhammer_q_ne_zero_of_Ioo hq0 hq1 k)
  have hfs : askeyWilsonForwardShift s (askeyWilsonPoly a b c d (q : ℂ) (m + 1)) =
      (2 * s ^ (m + 2) * askeyWilsonEigenvalue a b c d (q : ℂ) (m + 1) / (1 - (q : ℂ))) •
        askeyWilsonPoly (a * s) (b * s) (c * s) (d * s) (q : ℂ) m := by
    have h' := askeyWilsonForwardShift_askeyWilsonPoly ha0 b c d hs_ne hs2_ne m
      (fun k _ ↦ by rw [hsq]; exact qPochhammer_q_ne_zero_of_Ioo hq0 hq1 k)
    simpa only [hsq] using h'
  change askeyWilsonPairing _ _ _ _ _ _ _ = ((s - s⁻¹) ^ 2 / 4) *
    askeyWilsonPairing (s * a) (s * b) (s * c) (s * d) (q : ℂ) _ _ at hgreen
  rw [heig, askeyWilsonPairing_smul_left, ← askeyWilsonNormSq_def, hfs,
    askeyWilsonPairing_smul_left, askeyWilsonPairing_comm, askeyWilsonPairing_smul_left,
    show s * a = a * s by ring, show s * b = b * s by ring,
    show s * c = c * s by ring, show s * d = d * s by ring, ← askeyWilsonNormSq_def] at hgreen
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hq1.ne (Complex.ofReal_injective h.symm)
  set lam := askeyWilsonEigenvalue a b c d (q : ℂ) (m + 1)
  have hlam_ne : lam ≠ 0 := by
    dsimp only [lam]
    rw [askeyWilsonEigenvalue_def, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      zpow_natCast]
    refine mul_ne_zero ?_ ?_
    · rw [zpow_neg, zpow_natCast]
      intro h0
      have h1 : ((q : ℂ) ^ (m + 1))⁻¹ = 1 := sub_eq_zero.mp h0
      have h2 : (q : ℂ) ^ (m + 1) = 1 := inv_eq_one.mp h1
      rw [← Complex.ofReal_pow] at h2
      exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)).ne (Complex.ofReal_injective h2)
    · intro h0
      have hn1 : ‖a * b * c * d * (q : ℂ) ^ m‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      have hlt : ‖a * b * c * d * (q : ℂ) ^ m‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hq0.le hq1.le)).trans_lt
          (norm_prod_four_lt_one ha hb hc hd)
      exact hlt.ne hn1
  have hcoef : ((s - s⁻¹) ^ 2 / 4) * ((2 * s ^ (m + 2) * lam / (1 - (q : ℂ))) *
      (2 * s ^ (m + 2) * lam / (1 - (q : ℂ)))) =
      lam * ((q : ℂ) ^ (m + 1) * lam) := by
    rw [← hsq]
    have h1s2 : 1 - s ^ 2 ≠ 0 := by rw [hsq]; exact h1q
    field_simp [hs_ne, h1s2]
    ring
  have hlam_q : (q : ℂ) ^ (m + 1) * lam =
      (1 - (q : ℂ) ^ (m + 1)) * (1 - a * b * c * d * (q : ℂ) ^ m) := by
    dsimp only [lam]
    rw [askeyWilsonEigenvalue_def, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      zpow_natCast, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero (m + 1) hqn0]
  apply mul_left_cancel₀ hlam_ne
  calc
    lam * askeyWilsonNormSq a b c d (q : ℂ) (m + 1)
      = ((s - s⁻¹) ^ 2 / 4) * ((2 * s ^ (m + 2) * lam / (1 - (q : ℂ))) *
          ((2 * s ^ (m + 2) * lam / (1 - (q : ℂ))) *
            askeyWilsonNormSq (a * s) (b * s) (c * s) (d * s) (q : ℂ) m)) := hgreen
    _ = (((s - s⁻¹) ^ 2 / 4) * ((2 * s ^ (m + 2) * lam / (1 - (q : ℂ))) *
          (2 * s ^ (m + 2) * lam / (1 - (q : ℂ))))) *
          askeyWilsonNormSq (a * s) (b * s) (c * s) (d * s) (q : ℂ) m := by ring
    _ = lam * ((1 - (q : ℂ) ^ (m + 1)) * (1 - a * b * c * d * (q : ℂ) ^ m) *
          askeyWilsonNormSq (a * s) (b * s) (c * s) (d * s) (q : ℂ) m) := by
        rw [hcoef, hlam_q]; ring

/-- **KLS Eq. (14.1.2) Askey--Wilson norm-ratio formula**:
for `a ≠ 0`, `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1`, and `0 < q < 1`,
`h_m(a,b,c,d; q) = ((q; q)_m (abcd q^{m-1}; q)_m (ab,ac,ad,bc,bd,cd; q)_m / (abcd; q)_{2m})`
`× ⟨1, 1⟩_{a,b,c,d; q}`. -/
theorem askeyWilsonNormSq_eq_mul_one {a b c d : ℂ} (ha0 : a ≠ 0) {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    askeyWilsonNormSq a b c d (q : ℂ) m =
      ((TauCeti.qPochhammer (q : ℂ) (q : ℂ) m *
          TauCeti.qPochhammer (a * b * c * d * (q : ℂ) ^ ((m : ℤ) - 1)) (q : ℂ) m *
          TauCeti.qPochhammer (a * b) (q : ℂ) m *
          TauCeti.qPochhammer (a * c) (q : ℂ) m *
          TauCeti.qPochhammer (a * d) (q : ℂ) m *
          TauCeti.qPochhammer (b * c) (q : ℂ) m *
          TauCeti.qPochhammer (b * d) (q : ℂ) m *
          TauCeti.qPochhammer (c * d) (q : ℂ) m) /
        TauCeti.qPochhammer (a * b * c * d) (q : ℂ) (2 * m)) *
        askeyWilsonPairing a b c d (q : ℂ) 1 1 := by
  induction m generalizing a b c d with
  | zero =>
    simp [askeyWilsonNormSq_def]
  | succ m ih =>
    set sr : ℝ := Real.sqrt q
    set s : ℂ := (sr : ℂ)
    have hsr0 : 0 < sr := Real.sqrt_pos.mpr hq0
    have hsr1 : sr < 1 := by nlinarith [Real.sq_sqrt hq0.le, hsr0]
    have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsr0.ne'
    have hsq : s ^ 2 = (q : ℂ) := by
      dsimp only [s, sr]; rw [← Complex.ofReal_pow, Real.sq_sqrt hq0.le]
    have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
    have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hnorm_s : ∀ {u : ℂ}, ‖u‖ < 1 → ‖u * s‖ < 1 := fun {u} hu ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsr0.le]
      exact (mul_le_of_le_one_right (norm_nonneg u) hsr1.le).trans_lt hu
    rw [askeyWilsonNormSq_succ ha0 ha hb hc hd hq0 hq1 m]
    change _ = _
    rw [ih (mul_ne_zero ha0 hs_ne) (hnorm_s ha) (hnorm_s hb) (hnorm_s hc) (hnorm_s hd)]
    have hI_s := askeyWilsonPairing_one_eq_mul_zero (hnorm_s ha) (hnorm_s hb) (hnorm_s hc)
      (hnorm_s hd) hq0 hq1
    have hI_0 := askeyWilsonPairing_one_eq_mul_zero ha hb hc hd hq0 hq1
    have hp_pair : ∀ u v : ℂ, (u * s) * (v * s) = u * v * (q : ℂ) := fun u v ↦ by
      rw [← hsq]; ring
    have hp_quad : (a * s) * (b * s) * (c * s) * (d * s) = a * b * c * d * (q : ℂ) ^ 2 := by
      rw [← hsq]; ring
    rw [hp_quad, hp_pair a b, hp_pair a c, hp_pair a d, hp_pair b c, hp_pair b d, hp_pair c d]
      at hI_s ⊢
    have h2_lt : ∀ {u v : ℂ}, ‖u‖ < 1 → ‖v‖ < 1 → ‖u * v‖ < 1 := fun {u v} hu hv ↦ by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg u) hv.le).trans_lt hu
    have h1_ne : ∀ {w : ℂ}, ‖w‖ < 1 → 1 - w ≠ 0 := fun {w} hw h0 ↦ by
      have hn : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      exact hw.ne hn
    have hqinf_ne : ∀ {w : ℂ}, ‖w‖ < 1 → TauCeti.qPochhammerInf w (q : ℂ) ≠ 0 :=
      fun {w} hw ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc hw
    have habcd_lt := norm_prod_four_lt_one ha hb hc hd
    have habcdq_lt : ‖a * b * c * d * (q : ℂ)‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hqc.le).trans_lt habcd_lt
    have habcdq2_lt : ‖a * b * c * d * (q : ℂ) ^ 2‖ < 1 := by
      rw [sq, ← mul_assoc]; exact h2_lt habcdq_lt hqc
    have hI_ratio :
        askeyWilsonPairing (a * s) (b * s) (c * s) (d * s) (q : ℂ) 1 1 =
          (((1 - a * b) * (1 - a * c) * (1 - a * d) * (1 - b * c) * (1 - b * d) * (1 - c * d)) /
            ((1 - a * b * c * d) * (1 - a * b * c * d * (q : ℂ)))) *
            askeyWilsonPairing a b c d (q : ℂ) 1 1 := by
      rw [hI_s, hI_0, ← mul_assoc]
      congr 1
      have hsh1 : TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ) =
          (1 - a * b * c * d) * (1 - a * b * c * d * (q : ℂ)) *
            TauCeti.qPochhammerInf (a * b * c * d * (q : ℂ) ^ 2) (q : ℂ) := by
        rw [TauCeti.qPochhammerInf_eq_mul_shift hqc (a * b * c * d),
          TauCeti.qPochhammerInf_eq_mul_shift hqc (a * b * c * d * (q : ℂ)),
          mul_assoc (a * b * c * d) (q : ℂ) (q : ℂ), ← sq, ← mul_assoc]
      have hsh2 (w : ℂ) : TauCeti.qPochhammerInf w (q : ℂ) =
          (1 - w) * TauCeti.qPochhammerInf (w * (q : ℂ)) (q : ℂ) :=
        TauCeti.qPochhammerInf_eq_mul_shift hqc w
      rw [hsh1, hsh2 (a * b), hsh2 (a * c), hsh2 (a * d), hsh2 (b * c), hsh2 (b * d),
        hsh2 (c * d)]
      set P_num := TauCeti.qPochhammerInf (a * b * c * d * (q : ℂ) ^ 2) (q : ℂ)
      set P_den := TauCeti.qPochhammerInf (a * b * (q : ℂ)) (q : ℂ) *
        TauCeti.qPochhammerInf (a * c * (q : ℂ)) (q : ℂ) *
        TauCeti.qPochhammerInf (a * d * (q : ℂ)) (q : ℂ) *
        TauCeti.qPochhammerInf (b * c * (q : ℂ)) (q : ℂ) *
        TauCeti.qPochhammerInf (b * d * (q : ℂ)) (q : ℂ) *
        TauCeti.qPochhammerInf (c * d * (q : ℂ)) (q : ℂ)
      have hPden_ne : P_den ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hqinf_ne (h2_lt (h2_lt ha hb) hqc)) (hqinf_ne (h2_lt (h2_lt ha hc) hqc)))
        (hqinf_ne (h2_lt (h2_lt ha hd) hqc))) (hqinf_ne (h2_lt (h2_lt hb hc) hqc)))
        (hqinf_ne (h2_lt (h2_lt hb hd) hqc))) (hqinf_ne (h2_lt (h2_lt hc hd) hqc))
      set f_num := (1 - a * b * c * d) * (1 - a * b * c * d * (q : ℂ))
      set f_den := (1 - a * b) * (1 - a * c) * (1 - a * d) *
        (1 - b * c) * (1 - b * d) * (1 - c * d)
      have hf_num_ne : f_num ≠ 0 := mul_ne_zero (h1_ne habcd_lt) (h1_ne habcdq_lt)
      have hf_den_ne : f_den ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (h1_ne (h2_lt ha hb)) (h1_ne (h2_lt ha hc))) (h1_ne (h2_lt ha hd)))
        (h1_ne (h2_lt hb hc))) (h1_ne (h2_lt hb hd))) (h1_ne (h2_lt hc hd))
      rw [show (1 - a * b) * TauCeti.qPochhammerInf (a * b * (q : ℂ)) (q : ℂ) *
          ((1 - a * c) * TauCeti.qPochhammerInf (a * c * (q : ℂ)) (q : ℂ)) *
          ((1 - a * d) * TauCeti.qPochhammerInf (a * d * (q : ℂ)) (q : ℂ)) *
          ((1 - b * c) * TauCeti.qPochhammerInf (b * c * (q : ℂ)) (q : ℂ)) *
          ((1 - b * d) * TauCeti.qPochhammerInf (b * d * (q : ℂ)) (q : ℂ)) *
          ((1 - c * d) * TauCeti.qPochhammerInf (c * d * (q : ℂ)) (q : ℂ)) = f_den * P_den by
        dsimp only [f_den, P_den]; ring]
      field_simp [hPden_ne, hf_num_ne, hf_den_ne]
    rw [hI_ratio]
    have hqq_s : TauCeti.qPochhammer (q : ℂ) (q : ℂ) (m + 1) =
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * (1 - (q : ℂ) ^ (m + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have habcd_u :
        TauCeti.qPochhammer (a * b * c * d * (q : ℂ) ^ (((m + 1 : ℕ) : ℤ) - 1)) (q : ℂ) (m + 1) =
          (1 - a * b * c * d * (q : ℂ) ^ m) *
            TauCeti.qPochhammer
              (a * b * c * d * (q : ℂ) ^ 2 * (q : ℂ) ^ ((m : ℤ) - 1)) (q : ℂ) m := by
      rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring, zpow_natCast,
        TauCeti.qPochhammer_succ']
      congr 2
      rw [zpow_sub_one₀ hqn0, zpow_natCast]
      field_simp [hqn0]
    have habcd_d :
        TauCeti.qPochhammer (a * b * c * d) (q : ℂ) (2 * (m + 1)) =
          (1 - a * b * c * d) * (1 - a * b * c * d * (q : ℂ)) *
            TauCeti.qPochhammer (a * b * c * d * (q : ℂ) ^ 2) (q : ℂ) (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, TauCeti.qPochhammer_succ',
        TauCeti.qPochhammer_succ', mul_assoc (a * b * c * d) (q : ℂ) (q : ℂ), ← sq,
        ← mul_assoc]
    have hp_s (w : ℂ) : TauCeti.qPochhammer w (q : ℂ) (m + 1) =
        (1 - w) * TauCeti.qPochhammer (w * (q : ℂ)) (q : ℂ) m :=
      TauCeti.qPochhammer_succ' w (q : ℂ) m
    rw [hqq_s, habcd_u, habcd_d, hp_s (a * b), hp_s (a * c), hp_s (a * d),
      hp_s (b * c), hp_s (b * d), hp_s (c * d)]
    have hpoch_ne : ∀ {w : ℂ}, ‖w‖ < 1 → ∀ r : ℕ, TauCeti.qPochhammer w (q : ℂ) r ≠ 0 :=
      fun {w} hw r ↦ left_ne_zero_of_mul
        (TauCeti.qPochhammerInf_eq_qPochhammer_mul hqc w r ▸ hqinf_ne hw)
    set Q_num := TauCeti.qPochhammer (q : ℂ) (q : ℂ) m *
      TauCeti.qPochhammer (a * b * c * d * (q : ℂ) ^ 2 * (q : ℂ) ^ ((m : ℤ) - 1)) (q : ℂ) m *
      TauCeti.qPochhammer (a * b * (q : ℂ)) (q : ℂ) m *
      TauCeti.qPochhammer (a * c * (q : ℂ)) (q : ℂ) m *
      TauCeti.qPochhammer (a * d * (q : ℂ)) (q : ℂ) m *
      TauCeti.qPochhammer (b * c * (q : ℂ)) (q : ℂ) m *
      TauCeti.qPochhammer (b * d * (q : ℂ)) (q : ℂ) m *
      TauCeti.qPochhammer (c * d * (q : ℂ)) (q : ℂ) m
    set Q_den := TauCeti.qPochhammer (a * b * c * d * (q : ℂ) ^ 2) (q : ℂ) (2 * m)
    have hQden_ne : Q_den ≠ 0 := hpoch_ne habcdq2_lt (2 * m)
    set f_num := (1 - a * b * c * d) * (1 - a * b * c * d * (q : ℂ))
    set f_den := (1 - a * b) * (1 - a * c) * (1 - a * d) *
      (1 - b * c) * (1 - b * d) * (1 - c * d)
    have hf_num_ne : f_num ≠ 0 := mul_ne_zero (h1_ne habcd_lt) (h1_ne habcdq_lt)
    rw [show TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * (1 - (q : ℂ) ^ (m + 1)) *
          ((1 - a * b * c * d * (q : ℂ) ^ m) *
            TauCeti.qPochhammer
              (a * b * c * d * (q : ℂ) ^ 2 * (q : ℂ) ^ ((m : ℤ) - 1)) (q : ℂ) m) *
          ((1 - a * b) * TauCeti.qPochhammer (a * b * (q : ℂ)) (q : ℂ) m) *
          ((1 - a * c) * TauCeti.qPochhammer (a * c * (q : ℂ)) (q : ℂ) m) *
          ((1 - a * d) * TauCeti.qPochhammer (a * d * (q : ℂ)) (q : ℂ) m) *
          ((1 - b * c) * TauCeti.qPochhammer (b * c * (q : ℂ)) (q : ℂ) m) *
          ((1 - b * d) * TauCeti.qPochhammer (b * d * (q : ℂ)) (q : ℂ) m) *
          ((1 - c * d) * TauCeti.qPochhammer (c * d * (q : ℂ)) (q : ℂ) m) =
        (1 - (q : ℂ) ^ (m + 1)) * (1 - a * b * c * d * (q : ℂ) ^ m) * f_den * Q_num by
      dsimp only [Q_num, f_den]; ring]
    field_simp [hQden_ne, hf_num_ne]

/-- **Strict nonvanishing of the Askey--Wilson orthogonality norms**:
for `a ≠ 0`, `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1`, and `0 < q < 1`, `askeyWilsonNormSq a b c d q m ≠ 0`
for all `m : ℕ`. -/
theorem askeyWilsonNormSq_ne_zero {a b c d : ℂ} (ha0 : a ≠ 0) {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    askeyWilsonNormSq a b c d (q : ℂ) m ≠ 0 := by
  induction m generalizing a b c d with
  | zero =>
    simpa [askeyWilsonNormSq_def] using askeyWilsonPairing_one_ne_zero ha hb hc hd hq0 hq1
  | succ m ih =>
    set sr : ℝ := Real.sqrt q
    set s : ℂ := (sr : ℂ)
    have hsr0 : 0 < sr := Real.sqrt_pos.mpr hq0
    have hsr1 : sr < 1 := by nlinarith [Real.sq_sqrt hq0.le, hsr0]
    have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsr0.ne'
    have hnorm_s : ∀ {u : ℂ}, ‖u‖ < 1 → ‖u * s‖ < 1 := fun {u} hu ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsr0.le]
      exact (mul_le_of_le_one_right (norm_nonneg u) hsr1.le).trans_lt hu
    have h1 : 1 - (q : ℂ) ^ (m + 1) ≠ 0 := by
      intro h0
      have h2 : (q : ℂ) ^ (m + 1) = 1 := (sub_eq_zero.mp h0).symm
      rw [← Complex.ofReal_pow] at h2
      exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)).ne (Complex.ofReal_injective h2)
    have h2 : 1 - a * b * c * d * (q : ℂ) ^ m ≠ 0 := by
      intro h0
      have hn1 : ‖a * b * c * d * (q : ℂ) ^ m‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      have hlt : ‖a * b * c * d * (q : ℂ) ^ m‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hq0.le hq1.le)).trans_lt
          (norm_prod_four_lt_one ha hb hc hd)
      exact hlt.ne hn1
    rw [askeyWilsonNormSq_succ ha0 ha hb hc hd hq0 hq1 m]
    exact mul_ne_zero (mul_ne_zero h1 h2)
      (ih (mul_ne_zero ha0 hs_ne) (hnorm_s ha) (hnorm_s hb) (hnorm_s hc) (hnorm_s hd))

/-! ### 3. Affine Spectral Bernstein Connection Conjecture and Degree-`1` Sharpness -/

/-- **Askey--Wilson Affine Spectral Bernstein Connection Conjecture**
(I. Area, *Bernstein-type bases on q-quadratic lattices and Askey--Wilson/q-Racah connection
coefficients*, 2026):
For every degree `n ≥ 2`, there exists a nonempty Zariski-open subset of parameter space `ℂ^5`
(cut out by `MvPolynomial.eval ![a, b, c, d, q] F ≠ 0` for some nonzero polynomial `F`) on which
the connection coefficients expanding `{p_m(·; a, b, c, d | q)}_{0 ≤ m ≤ n}` in the affine
Bernstein basis `{(bernsteinPolynomial ℂ n k).comp ((X + 1) / 2)}_{0 ≤ k ≤ n}` of `[-1, 1]`
cannot be represented in the discrete orthogonal-polynomial node-evaluation form
`A_k^{\mathrm{sp}}(n, m) = κ_k P_m(ξ_k)` with pairwise distinct nodes `ξ_k`, nonzero scalars
`κ_k`, and a polynomial family `{P_m}_{0 ≤ m ≤ n}` of exact degree `m` orthogonal with respect to
a quasi-definite functional supported on `{ξ_0, ..., ξ_n}`. -/
def AskeyWilsonSpectralConnectionConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ F : MvPolynomial (Fin 5) ℂ, F ≠ 0 ∧
      ∀ a b c d q : ℂ, MvPolynomial.eval ![a, b, c, d, q] F ≠ 0 →
        ¬ ∃ (ξ κ w : Fin (n + 1) → ℂ) (P : ℕ → ℂ[X]),
          Function.Injective ξ ∧
          (∀ k : Fin (n + 1), κ k ≠ 0) ∧
          (∀ m ≤ n, (P m).degree = (m : WithBot ℕ)) ∧
          (∀ m ≤ n, ∀ m' ≤ n, m ≠ m' →
            ∑ k : Fin (n + 1), w k * (P m).eval (ξ k) * (P m').eval (ξ k) = 0) ∧
          (∀ m ≤ n, ∑ k : Fin (n + 1), w k * (P m).eval (ξ k) * (P m).eval (ξ k) ≠ 0) ∧
          (∀ m ≤ n, askeyWilsonPoly a b c d q m =
            ∑ k : Fin (n + 1),
              (κ k * (P m).eval (ξ k)) •
                (bernsteinPolynomial ℂ n k.val).comp (C (2 : ℂ)⁻¹ * (X + 1)))

/-- Definitional expansion of `Polynomial.AskeyWilsonSpectralConnectionConjecture`. -/
theorem askeyWilsonSpectralConnectionConjecture_def :
    AskeyWilsonSpectralConnectionConjecture =
      (∀ n : ℕ, 2 ≤ n →
        ∃ F : MvPolynomial (Fin 5) ℂ, F ≠ 0 ∧
          ∀ a b c d q : ℂ, MvPolynomial.eval ![a, b, c, d, q] F ≠ 0 →
            ¬ ∃ (ξ κ w : Fin (n + 1) → ℂ) (P : ℕ → ℂ[X]),
              Function.Injective ξ ∧
              (∀ k : Fin (n + 1), κ k ≠ 0) ∧
              (∀ m ≤ n, (P m).degree = (m : WithBot ℕ)) ∧
              (∀ m ≤ n, ∀ m' ≤ n, m ≠ m' →
                ∑ k : Fin (n + 1), w k * (P m).eval (ξ k) * (P m').eval (ξ k) = 0) ∧
              (∀ m ≤ n, ∑ k : Fin (n + 1), w k * (P m).eval (ξ k) * (P m).eval (ξ k) ≠ 0) ∧
              (∀ m ≤ n, askeyWilsonPoly a b c d q m =
                ∑ k : Fin (n + 1),
                  (κ k * (P m).eval (ξ k)) •
                    (bernsteinPolynomial ℂ n k.val).comp (C (2 : ℂ)⁻¹ * (X + 1)))) := by
  rfl

/-- Logical characterization of `Polynomial.AskeyWilsonSpectralConnectionConjecture`. -/
@[simp, grind =]
theorem askeyWilsonSpectralConnectionConjecture_iff :
    AskeyWilsonSpectralConnectionConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        ∃ F : MvPolynomial (Fin 5) ℂ, F ≠ 0 ∧
          ∀ a b c d q : ℂ, MvPolynomial.eval ![a, b, c, d, q] F ≠ 0 →
            ¬ ∃ (ξ κ w : Fin (n + 1) → ℂ) (P : ℕ → ℂ[X]),
              Function.Injective ξ ∧
              (∀ k : Fin (n + 1), κ k ≠ 0) ∧
              (∀ m ≤ n, (P m).degree = (m : WithBot ℕ)) ∧
              (∀ m ≤ n, ∀ m' ≤ n, m ≠ m' →
                ∑ k : Fin (n + 1), w k * (P m).eval (ξ k) * (P m').eval (ξ k) = 0) ∧
              (∀ m ≤ n, ∑ k : Fin (n + 1), w k * (P m).eval (ξ k) * (P m).eval (ξ k) ≠ 0) ∧
              (∀ m ≤ n, askeyWilsonPoly a b c d q m =
                ∑ k : Fin (n + 1),
                  (κ k * (P m).eval (ξ k)) •
                    (bernsteinPolynomial ℂ n k.val).comp (C (2 : ℂ)⁻¹ * (X + 1))) :=
  Iff.rfl

/-- **Sharpness of the `n ≥ 2` threshold in `AskeyWilsonSpectralConnectionConjecture`**:
at degree `n = 1`, for every Zariski-generic parameter tuple `(a, b, c, d, q)` satisfying
`a ≠ 0`, `q ≠ 0`, `1 - q ≠ 0`, `1 - abcd ≠ 0`, and `p_1(±1; a, b, c, d | q) ≠ 0`, the affine
Bernstein connection coefficients DO admit a discrete quasi-definite orthogonal-polynomial
node-evaluation factorization `κ_k P_m(ξ_k)` with `ξ_0 = p_1(-1)` and `ξ_1 = p_1(1)`. -/
theorem exists_askeyWilson_affineBernstein_orthogonal_eval_one {a b c d q : ℂ}
    (ha : a ≠ 0) (hq : q ≠ 0) (h1q : 1 - q ≠ 0) (habcd : 1 - a * b * c * d ≠ 0)
    (hm1 : (askeyWilsonPoly a b c d q 1).eval (-1) ≠ 0)
    (hp1 : (askeyWilsonPoly a b c d q 1).eval 1 ≠ 0) :
    ∃ (ξ κ w : Fin 2 → ℂ) (P : ℕ → ℂ[X]),
      Function.Injective ξ ∧
      (∀ k : Fin 2, κ k ≠ 0) ∧
      (∀ m ≤ 1, (P m).degree = (m : WithBot ℕ)) ∧
      (∀ m ≤ 1, ∀ m' ≤ 1, m ≠ m' →
        ∑ k : Fin 2, w k * (P m).eval (ξ k) * (P m').eval (ξ k) = 0) ∧
      (∀ m ≤ 1, ∑ k : Fin 2, w k * (P m).eval (ξ k) * (P m).eval (ξ k) ≠ 0) ∧
      (∀ m ≤ 1, askeyWilsonPoly a b c d q m =
        ∑ k : Fin 2,
          (κ k * (P m).eval (ξ k)) •
            (bernsteinPolynomial ℂ 1 k.val).comp (C (2 : ℂ)⁻¹ * (X + 1))) := by
  let ξ₀ := (askeyWilsonPoly a b c d q 1).eval (-1)
  let ξ₁ := (askeyWilsonPoly a b c d q 1).eval 1
  have hdiff_ξ : ξ₁ - ξ₀ = 4 * (1 - a * b * c * d) := by
    dsimp only [ξ₀, ξ₁]
    rw [askeyWilsonPoly_one ha b c d hq h1q]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    ring
  have hne_ξ : ξ₁ - ξ₀ ≠ 0 := by
    rw [hdiff_ξ]
    exact mul_ne_zero (by norm_num) habcd
  refine ⟨![ξ₀, ξ₁], ![1, 1], ![ξ₁, -ξ₀], fun m ↦ if m = 0 then 1 else X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; exact hne_ξ (sub_eq_zero.mpr hij.symm)
    · exfalso; exact hne_ξ (sub_eq_zero.mpr hij)
    · rfl
  · intro k; fin_cases k <;> simp
  · intro m hm
    interval_cases m <;> simp
  · intro m hm m' hm' hne
    interval_cases m <;> interval_cases m'
    · exact absurd rfl hne
    · simp [Fin.sum_univ_two]; ring
    · simp [Fin.sum_univ_two]; ring
    · exact absurd rfl hne
  · intro m hm
    interval_cases m
    · simp only [↓reduceIte, eval_one, mul_one, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simpa [sub_eq_add_neg] using hne_ξ
    · simp only [one_ne_zero, ↓reduceIte, eval_X, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hfac : ξ₁ * ξ₀ * ξ₀ + -ξ₀ * ξ₁ * ξ₁ = -ξ₀ * ξ₁ * (ξ₁ - ξ₀) := by ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm1) hp1) hne_ξ
  · intro m hm
    have hb0 : (bernsteinPolynomial ℂ 1 0).comp (C (2 : ℂ)⁻¹ * (X + 1)) =
        C (2 : ℂ)⁻¹ * (1 - X) := by
      rw [bernsteinPolynomial]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, pow_one,
        one_mul, sub_comp, one_comp, X_comp]
      ext r; simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_add, coeff_X]
      rcases r with _ | _ | r <;> norm_num
    have hb1 : (bernsteinPolynomial ℂ 1 1).comp (C (2 : ℂ)⁻¹ * (X + 1)) =
        C (2 : ℂ)⁻¹ * (X + 1) := by
      rw [bernsteinPolynomial]
      simp [Nat.choose_self]
    interval_cases m
    · rw [askeyWilsonPoly_zero, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, eval_one, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul, hb0, hb1]
      ext r; simp only [coeff_one, coeff_add, coeff_C_mul, coeff_sub, coeff_X]
      rcases r with _ | _ | r <;> norm_num
    · rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, hb0, hb1, smul_eq_C_mul]
      dsimp only [ξ₀, ξ₁]
      rw [askeyWilsonPoly_one ha b c d hq h1q]
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      ext r
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_one]
      rcases r with _ | _ | r <;> norm_num <;> ring

end Polynomial
