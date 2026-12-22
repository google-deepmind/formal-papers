module

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Askey--Wilson Laurent and Trigonometric Weights and Bilinear Pairing

This module defines the four-parameter Askey--Wilson weight functions in both Laurent and
trigonometric coordinates together with the bilinear orthogonality pairing and squared norm in the
absolutely continuous regime `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1`, `‖q‖ < 1` (Askey and Wilson, *Some basic
hypergeometric orthogonal polynomials that generalize Jacobi polynomials*, Mem. Amer. Math. Soc.
54 (1985), no. 319; Koekoek, Lesky, and Swarttouw, *Hypergeometric Orthogonal Polynomials and
Their q-Analogues*, Springer, 2010, §14.1):

1. **Laurent and trigonometric Askey--Wilson weights** (`Polynomial.askeyWilsonLaurentWeight`,
   `Polynomial.askeyWilsonTrigWeight`): Joukowsky inversion invariance, `S_4` parameter swaps,
   `2π - θ` reflection invariance, and continuity on `ℝ`.
2. **Meromorphic and trigonometric weight-shift identities**
   (`Polynomial.mul_askeyWilsonMonomial_qPochhammerInf_eq`,
   `Polynomial.mul_askeyWilsonMonomial_askeyWilsonLaurentWeight`,
   `Polynomial.mul_askeyWilsonMonomial_askeyWilsonTrigWeight`): multiplying the weight by
   `φ_k(x; a | q) φ_m(x; b | q)` shifts `(a, b) ↦ (a q^k, b q^m)`.
3. **Bilinear pairing, squared norm, and zero-parameter integral**
   (`Polynomial.askeyWilsonPairing`, `Polynomial.askeyWilsonNormSq`,
   `Polynomial.askeyWilsonPairing_zero_params_ne_zero`): symmetry, bilinearity, parameter swaps,
   and strict nonvanishing of the zero-parameter integral `⟨1, 1⟩_{0,0,0,0; q}`.

All declarations are proved under standard Lean axioms.

## References

* Iván Area, *Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson / $q$-Racah
  connection coefficients*, arXiv:2608.04802 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Polynomial

/-! ### 1. Laurent and Trigonometric Askey--Wilson Weights -/

/-- The Askey--Wilson Laurent weight
`w_L(z; a, b, c, d | q) = (z^2, z^{-2}; q)_∞ / (az, az⁻¹, bz, bz⁻¹, cz, cz⁻¹, dz, dz⁻¹; q)_∞`
on `ℂ` (KLS Eq. (14.1.2)). -/
noncomputable def askeyWilsonLaurentWeight (a b c d q z : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (z ^ 2) q * TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q) /
    (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (a * z⁻¹) q *
      TauCeti.qPochhammerInf (b * z) q * TauCeti.qPochhammerInf (b * z⁻¹) q *
      TauCeti.qPochhammerInf (c * z) q * TauCeti.qPochhammerInf (c * z⁻¹) q *
      TauCeti.qPochhammerInf (d * z) q * TauCeti.qPochhammerInf (d * z⁻¹) q)

/-- Definitional expansion of `Polynomial.askeyWilsonLaurentWeight`. -/
theorem askeyWilsonLaurentWeight_def (a b c d q z : ℂ) :
    askeyWilsonLaurentWeight a b c d q z =
      (TauCeti.qPochhammerInf (z ^ 2) q * TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q) /
        (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (a * z⁻¹) q *
          TauCeti.qPochhammerInf (b * z) q * TauCeti.qPochhammerInf (b * z⁻¹) q *
          TauCeti.qPochhammerInf (c * z) q * TauCeti.qPochhammerInf (c * z⁻¹) q *
          TauCeti.qPochhammerInf (d * z) q * TauCeti.qPochhammerInf (d * z⁻¹) q) := by
  rfl

/-- The trigonometric Askey--Wilson weight `w(cos θ; a, b, c, d | q) = w_L(e^{iθ}; a, b, c, d | q)`
for `θ ∈ ℝ` (KLS Eq. (14.1.2)). -/
noncomputable def askeyWilsonTrigWeight (a b c d q : ℂ) (θ : ℝ) : ℂ :=
  askeyWilsonLaurentWeight a b c d q (Complex.exp (θ * Complex.I))

/-- Definitional expansion of `Polynomial.askeyWilsonTrigWeight`. -/
theorem askeyWilsonTrigWeight_def (a b c d q : ℂ) (θ : ℝ) :
    askeyWilsonTrigWeight a b c d q θ =
      askeyWilsonLaurentWeight a b c d q (Complex.exp (θ * Complex.I)) := by
  rfl

/-- Inversion symmetry `w_L(z⁻¹) = w_L(z)` of `askeyWilsonLaurentWeight`. -/
theorem askeyWilsonLaurentWeight_inv (a b c d q z : ℂ) :
    askeyWilsonLaurentWeight a b c d q z⁻¹ = askeyWilsonLaurentWeight a b c d q z := by
  rw [askeyWilsonLaurentWeight_def, askeyWilsonLaurentWeight_def, inv_inv]
  have hz1 : (z⁻¹) ^ 2 = z ^ (-2 : ℤ) := by rw [zpow_neg, zpow_ofNat, inv_pow]
  have hz2 : (z⁻¹) ^ (-2 : ℤ) = z ^ 2 := by rw [inv_zpow, zpow_neg, inv_inv, zpow_ofNat]
  rw [hz1, hz2]
  congr 1
  · ring
  · ring

/-- Parameter symmetry of `askeyWilsonLaurentWeight` swapping `a` and `b`. -/
theorem askeyWilsonLaurentWeight_swap_ab (a b c d q z : ℂ) :
    askeyWilsonLaurentWeight b a c d q z = askeyWilsonLaurentWeight a b c d q z := by
  rw [askeyWilsonLaurentWeight_def, askeyWilsonLaurentWeight_def]
  congr 1; ring

/-- Parameter symmetry of `askeyWilsonLaurentWeight` swapping `b` and `c`. -/
theorem askeyWilsonLaurentWeight_swap_bc (a b c d q z : ℂ) :
    askeyWilsonLaurentWeight a c b d q z = askeyWilsonLaurentWeight a b c d q z := by
  rw [askeyWilsonLaurentWeight_def, askeyWilsonLaurentWeight_def]
  congr 1; ring

/-- Parameter symmetry of `askeyWilsonLaurentWeight` swapping `c` and `d`. -/
theorem askeyWilsonLaurentWeight_swap_cd (a b c d q z : ℂ) :
    askeyWilsonLaurentWeight a b d c q z = askeyWilsonLaurentWeight a b c d q z := by
  rw [askeyWilsonLaurentWeight_def, askeyWilsonLaurentWeight_def]
  congr 1; ring

/-- Reflection symmetry `w(2π - θ) = w(θ)` of `askeyWilsonTrigWeight`. -/
theorem askeyWilsonTrigWeight_two_pi_sub (a b c d q : ℂ) (θ : ℝ) :
    askeyWilsonTrigWeight a b c d q (2 * Real.pi - θ) = askeyWilsonTrigWeight a b c d q θ := by
  rw [askeyWilsonTrigWeight_def, askeyWilsonTrigWeight_def]
  have hexp : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, one_div]
  rw [hexp, askeyWilsonLaurentWeight_inv]

private lemma qPochhammerInf_mul_unit_ne_zero {u q z : ℂ} (hu : ‖u‖ < 1) (hq : ‖q‖ < 1)
    (hz : ‖z‖ ≤ 1) : TauCeti.qPochhammerInf (u * z) q ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg u) hz).trans_lt hu

/-- Continuity of `askeyWilsonTrigWeight a b c d q` on `ℝ` for `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1` and
`‖q‖ < 1`. -/
theorem continuous_askeyWilsonTrigWeight {a b c d q : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (hq : ‖q‖ < 1) :
    Continuous (askeyWilsonTrigWeight a b c d q) := by
  have hqp := TauCeti.continuous_qPochhammerInf_left hq
  have hexp_p : Continuous (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hexp_m : Continuous (fun θ : ℝ ↦ (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) :=
    hexp_p.inv₀ fun _ ↦ Complex.exp_ne_zero _
  have hnum : Continuous (fun θ : ℝ ↦
      TauCeti.qPochhammerInf ((Complex.exp ((θ : ℂ) * Complex.I)) ^ 2) q *
        TauCeti.qPochhammerInf ((Complex.exp ((θ : ℂ) * Complex.I)) ^ (-2 : ℤ)) q) := by
    have hz2 : Continuous (fun θ : ℝ ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-2 : ℤ)) := by
      have h' : (fun θ : ℝ ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-2 : ℤ)) =
          fun θ : ℝ ↦ ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ 2 := by
        ext θ; rw [zpow_neg, zpow_ofNat, inv_pow]
      rw [h']
      exact hexp_m.pow 2
    exact (hqp.comp (hexp_p.pow 2)).mul (hqp.comp hz2)
  have hfac (u : ℂ) : Continuous (fun θ : ℝ ↦
      TauCeti.qPochhammerInf (u * Complex.exp ((θ : ℂ) * Complex.I)) q *
        TauCeti.qPochhammerInf (u * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) q) :=
    (hqp.comp (continuous_const.mul hexp_p)).mul (hqp.comp (continuous_const.mul hexp_m))
  have hden : Continuous (fun θ : ℝ ↦
      TauCeti.qPochhammerInf (a * Complex.exp ((θ : ℂ) * Complex.I)) q *
        TauCeti.qPochhammerInf (a * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) q *
        TauCeti.qPochhammerInf (b * Complex.exp ((θ : ℂ) * Complex.I)) q *
        TauCeti.qPochhammerInf (b * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) q *
        TauCeti.qPochhammerInf (c * Complex.exp ((θ : ℂ) * Complex.I)) q *
        TauCeti.qPochhammerInf (c * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) q *
        TauCeti.qPochhammerInf (d * Complex.exp ((θ : ℂ) * Complex.I)) q *
        TauCeti.qPochhammerInf (d * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) q) :=
    ((((hfac a).mul (hfac b)).mul (hfac c)).mul (hfac d)).congr fun θ ↦ by
      simp only [Pi.mul_apply]; ring
  refine hnum.div hden fun θ ↦ ?_
  have hz1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I θ).le
  have hzi1 : ‖(Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (qPochhammerInf_mul_unit_ne_zero ha hq hz1)
      (qPochhammerInf_mul_unit_ne_zero ha hq hzi1))
    (qPochhammerInf_mul_unit_ne_zero hb hq hz1))
    (qPochhammerInf_mul_unit_ne_zero hb hq hzi1))
    (qPochhammerInf_mul_unit_ne_zero hc hq hz1))
    (qPochhammerInf_mul_unit_ne_zero hc hq hzi1))
    (qPochhammerInf_mul_unit_ne_zero hd hq hz1))
    (qPochhammerInf_mul_unit_ne_zero hd hq hzi1)

/-! ### 2. Meromorphic and Trigonometric Weight-Shift Identities -/

/-- Exact entire-factor telescoping identity on `ℂˣ`: for `‖q‖ < 1` and `z ≠ 0`,
`φ_k((z + z⁻¹)/2; a | q) * (a q^k z; q)_∞ * (a q^k z⁻¹; q)_∞ = (az; q)_∞ * (az⁻¹; q)_∞`
without any restriction on the parameter `a`. -/
theorem mul_askeyWilsonMonomial_qPochhammerInf_eq (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    (askeyWilsonMonomial a q k).eval ((z + z⁻¹) / 2) *
        TauCeti.qPochhammerInf (a * q ^ k * z) q *
        TauCeti.qPochhammerInf (a * q ^ k * z⁻¹) q =
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (a * z⁻¹) q := by
  rw [eval_askeyWilsonMonomial_joukowsky a q k hz,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * z) k,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * z⁻¹) k,
    show a * z * q ^ k = a * q ^ k * z by ring,
    show a * z⁻¹ * q ^ k = a * q ^ k * z⁻¹ by ring]
  ring

/-- Meromorphic Laurent weight-shift identity on `ℂˣ`: away from the removable finite zero set
`(az; q)_k (az⁻¹; q)_k (bz; q)_m (bz⁻¹; q)_m = 0`, multiplying `askeyWilsonLaurentWeight` by
`φ_k(x(z); a | q) φ_m(x(z); b | q)` shifts `(a, b) ↦ (a q^k, b q^m)`. -/
theorem mul_askeyWilsonMonomial_askeyWilsonLaurentWeight (a b c d : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (k m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (haz : TauCeti.qPochhammer (a * z) q k ≠ 0)
    (hazi : TauCeti.qPochhammer (a * z⁻¹) q k ≠ 0)
    (hbz : TauCeti.qPochhammer (b * z) q m ≠ 0)
    (hbzi : TauCeti.qPochhammer (b * z⁻¹) q m ≠ 0) :
    (askeyWilsonMonomial a q k).eval ((z + z⁻¹) / 2) *
        (askeyWilsonMonomial b q m).eval ((z + z⁻¹) / 2) *
        askeyWilsonLaurentWeight a b c d q z =
      askeyWilsonLaurentWeight (a * q ^ k) (b * q ^ m) c d q z := by
  rw [eval_askeyWilsonMonomial_joukowsky a q k hz,
    eval_askeyWilsonMonomial_joukowsky b q m hz,
    askeyWilsonLaurentWeight_def, askeyWilsonLaurentWeight_def,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * z) k,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * z⁻¹) k,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b * z) m,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b * z⁻¹) m,
    show a * z * q ^ k = a * q ^ k * z by ring,
    show a * z⁻¹ * q ^ k = a * q ^ k * z⁻¹ by ring,
    show b * z * q ^ m = b * q ^ m * z by ring,
    show b * z⁻¹ * q ^ m = b * q ^ m * z⁻¹ by ring]
  set F := TauCeti.qPochhammer (a * z) q k * TauCeti.qPochhammer (a * z⁻¹) q k *
    TauCeti.qPochhammer (b * z) q m * TauCeti.qPochhammer (b * z⁻¹) q m
  have hF : F ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero haz hazi) hbz) hbzi
  set N := TauCeti.qPochhammerInf (z ^ 2) q * TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) q
  set D := TauCeti.qPochhammerInf (a * q ^ k * z) q *
    TauCeti.qPochhammerInf (a * q ^ k * z⁻¹) q *
    TauCeti.qPochhammerInf (b * q ^ m * z) q *
    TauCeti.qPochhammerInf (b * q ^ m * z⁻¹) q *
    TauCeti.qPochhammerInf (c * z) q * TauCeti.qPochhammerInf (c * z⁻¹) q *
    TauCeti.qPochhammerInf (d * z) q * TauCeti.qPochhammerInf (d * z⁻¹) q
  have hFD :
      TauCeti.qPochhammer (a * z) q k * TauCeti.qPochhammerInf (a * q ^ k * z) q *
          (TauCeti.qPochhammer (a * z⁻¹) q k * TauCeti.qPochhammerInf (a * q ^ k * z⁻¹) q) *
          (TauCeti.qPochhammer (b * z) q m * TauCeti.qPochhammerInf (b * q ^ m * z) q) *
          (TauCeti.qPochhammer (b * z⁻¹) q m * TauCeti.qPochhammerInf (b * q ^ m * z⁻¹) q) *
          TauCeti.qPochhammerInf (c * z) q * TauCeti.qPochhammerInf (c * z⁻¹) q *
          TauCeti.qPochhammerInf (d * z) q * TauCeti.qPochhammerInf (d * z⁻¹) q = F * D := by
    dsimp only [F, D]; ring
  have hFN :
      TauCeti.qPochhammer (a * z) q k * TauCeti.qPochhammer (a * z⁻¹) q k *
          (TauCeti.qPochhammer (b * z) q m * TauCeti.qPochhammer (b * z⁻¹) q m) = F := by
    dsimp only [F]; ring
  rw [hFD, hFN, mul_div_assoc', mul_div_mul_left N D hF]

/-- Trigonometric weight-shift identity on `ℝ`: for `‖a‖ < 1`, `‖b‖ < 1`, and `‖q‖ < 1`,
`φ_k(cos θ; a | q) φ_m(cos θ; b | q) w(cos θ; a, b, c, d | q) = w(cos θ; a q^k, b q^m, c, d | q)`
for every `θ ∈ ℝ`. -/
theorem mul_askeyWilsonMonomial_askeyWilsonTrigWeight {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (c d : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (k m : ℕ) (θ : ℝ) :
    (askeyWilsonMonomial a q k).eval (Real.cos θ : ℂ) *
        (askeyWilsonMonomial b q m).eval (Real.cos θ : ℂ) *
        askeyWilsonTrigWeight a b c d q θ =
      askeyWilsonTrigWeight (a * q ^ k) (b * q ^ m) c d q θ := by
  set z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : (Real.cos θ : ℂ) = (z + z⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos,
      show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring, Complex.exp_neg]
  have hz1 : ‖z‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I θ).le
  have hzi1 : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]
  have hpoch_ne : ∀ {u w : ℂ}, ‖u‖ < 1 → ‖w‖ ≤ 1 → ∀ r : ℕ, TauCeti.qPochhammer (u * w) q r ≠ 0 :=
    fun {u w} hu hw r ↦ left_ne_zero_of_mul
      (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (u * w) r ▸
        qPochhammerInf_mul_unit_ne_zero hu hq hw)
  rw [hcos, askeyWilsonTrigWeight_def, askeyWilsonTrigWeight_def]
  exact mul_askeyWilsonMonomial_askeyWilsonLaurentWeight a b c d hq k m hz
    (hpoch_ne ha hz1 k) (hpoch_ne ha hzi1 k) (hpoch_ne hb hz1 m) (hpoch_ne hb hzi1 m)

/-! ### 3. Bilinear Orthogonality Pairing, Squared Norm, and Zero-Parameter Integral -/

/-- The Askey--Wilson bilinear orthogonality pairing
`⟨P, Q⟩_{a,b,c,d; q} = (2π)⁻¹ ∫_0^π P(cos θ) Q(cos θ) w(cos θ; a, b, c, d | q) dθ`
(KLS Eq. (14.1.2)). -/
noncomputable def askeyWilsonPairing (a b c d q : ℂ) (P Q : ℂ[X]) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..Real.pi,
      P.eval (Real.cos θ : ℂ) * Q.eval (Real.cos θ : ℂ) * askeyWilsonTrigWeight a b c d q θ

/-- Definitional expansion of `Polynomial.askeyWilsonPairing`. -/
theorem askeyWilsonPairing_def (a b c d q : ℂ) (P Q : ℂ[X]) :
    askeyWilsonPairing a b c d q P Q =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi,
          P.eval (Real.cos θ : ℂ) * Q.eval (Real.cos θ : ℂ) *
            askeyWilsonTrigWeight a b c d q θ := by
  rfl

/-- Squared orthogonality norm `h_m = ⟨p_m, p_m⟩_{a,b,c,d; q}` of `askeyWilsonPoly`. -/
noncomputable def askeyWilsonNormSq (a b c d q : ℂ) (m : ℕ) : ℂ :=
  askeyWilsonPairing a b c d q (askeyWilsonPoly a b c d q m) (askeyWilsonPoly a b c d q m)

/-- Definitional expansion of `Polynomial.askeyWilsonNormSq`. -/
theorem askeyWilsonNormSq_def (a b c d q : ℂ) (m : ℕ) :
    askeyWilsonNormSq a b c d q m =
      askeyWilsonPairing a b c d q (askeyWilsonPoly a b c d q m) (askeyWilsonPoly a b c d q m) := by
  rfl

/-- Symmetry `⟨P, Q⟩ = ⟨Q, P⟩` of `askeyWilsonPairing`. -/
theorem askeyWilsonPairing_comm (a b c d q : ℂ) (P Q : ℂ[X]) :
    askeyWilsonPairing a b c d q P Q = askeyWilsonPairing a b c d q Q P := by
  rw [askeyWilsonPairing_def, askeyWilsonPairing_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- Left vanishing `⟨0, Q⟩ = 0` of `askeyWilsonPairing`. -/
@[simp]
theorem askeyWilsonPairing_zero_left (a b c d q : ℂ) (Q : ℂ[X]) :
    askeyWilsonPairing a b c d q 0 Q = 0 := by
  simp [askeyWilsonPairing_def]

/-- Right vanishing `⟨P, 0⟩ = 0` of `askeyWilsonPairing`. -/
@[simp]
theorem askeyWilsonPairing_zero_right (a b c d q : ℂ) (P : ℂ[X]) :
    askeyWilsonPairing a b c d q P 0 = 0 := by
  simp [askeyWilsonPairing_def]

/-- Left additivity of `askeyWilsonPairing` in the absolutely continuous regime. -/
theorem askeyWilsonPairing_add_left {a b c d q : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (hq : ‖q‖ < 1)
    (P₁ P₂ Q : ℂ[X]) :
    askeyWilsonPairing a b c d q (P₁ + P₂) Q =
      askeyWilsonPairing a b c d q P₁ Q + askeyWilsonPairing a b c d q P₂ Q := by
  have hw := continuous_askeyWilsonTrigWeight ha hb hc hd hq
  have hcont (R : ℂ[X]) : Continuous (fun θ : ℝ ↦
      R.eval (Real.cos θ : ℂ) * Q.eval (Real.cos θ : ℂ) * askeyWilsonTrigWeight a b c d q θ) :=
    (((R.differentiable.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_cos)).mul
      (Q.differentiable.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_cos))).mul
      hw)
  rw [askeyWilsonPairing_def, askeyWilsonPairing_def, askeyWilsonPairing_def, ← mul_add,
    ← intervalIntegral.integral_add ((hcont P₁).intervalIntegrable _ _)
      ((hcont P₂).intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [eval_add]
  ring

/-- Left scalar linearity of `askeyWilsonPairing`. -/
theorem askeyWilsonPairing_smul_left (a b c d q α : ℂ) (P Q : ℂ[X]) :
    askeyWilsonPairing a b c d q (α • P) Q = α * askeyWilsonPairing a b c d q P Q := by
  rw [askeyWilsonPairing_def, askeyWilsonPairing_def]
  have hint : (∫ θ in (0 : ℝ)..Real.pi,
      (α • P).eval (Real.cos θ : ℂ) * Q.eval (Real.cos θ : ℂ) *
        askeyWilsonTrigWeight a b c d q θ) =
      α * ∫ θ in (0 : ℝ)..Real.pi,
        P.eval (Real.cos θ : ℂ) * Q.eval (Real.cos θ : ℂ) *
          askeyWilsonTrigWeight a b c d q θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [eval_smul, smul_eq_mul]
    ring
  rw [hint]
  ring

/-- Parameter symmetry of `askeyWilsonPairing` swapping `a` and `b`. -/
theorem askeyWilsonPairing_swap_ab (a b c d q : ℂ) (P Q : ℂ[X]) :
    askeyWilsonPairing b a c d q P Q = askeyWilsonPairing a b c d q P Q := by
  rw [askeyWilsonPairing_def, askeyWilsonPairing_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [askeyWilsonTrigWeight_def, askeyWilsonTrigWeight_def, askeyWilsonLaurentWeight_swap_ab]

/-- Parameter symmetry of `askeyWilsonPairing` swapping `b` and `c`. -/
theorem askeyWilsonPairing_swap_bc (a b c d q : ℂ) (P Q : ℂ[X]) :
    askeyWilsonPairing a c b d q P Q = askeyWilsonPairing a b c d q P Q := by
  rw [askeyWilsonPairing_def, askeyWilsonPairing_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [askeyWilsonTrigWeight_def, askeyWilsonTrigWeight_def, askeyWilsonLaurentWeight_swap_bc]

/-- Parameter symmetry of `askeyWilsonPairing` swapping `c` and `d`. -/
theorem askeyWilsonPairing_swap_cd (a b c d q : ℂ) (P Q : ℂ[X]) :
    askeyWilsonPairing a b d c q P Q = askeyWilsonPairing a b c d q P Q := by
  rw [askeyWilsonPairing_def, askeyWilsonPairing_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [askeyWilsonTrigWeight_def, askeyWilsonTrigWeight_def, askeyWilsonLaurentWeight_swap_cd]

/-- Strict nonvanishing of the zero-parameter Askey--Wilson integral `⟨1, 1⟩_{0,0,0,0; q} ≠ 0`
for `0 < q < 1`. -/
theorem askeyWilsonPairing_zero_params_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    askeyWilsonPairing 0 0 0 0 (q : ℂ) 1 1 ≠ 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  let f : ℝ → ℝ := fun θ ↦
    ‖TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ)‖ ^ 2
  have hf_eq : ∀ θ : ℝ,
      askeyWilsonTrigWeight 0 0 0 0 (q : ℂ) θ = (f θ : ℂ) := fun θ ↦ by
    rw [askeyWilsonTrigWeight_def, askeyWilsonLaurentWeight_def]
    simp only [zero_mul, TauCeti.qPochhammerInf_zero_left, mul_one, div_one]
    set w := Complex.exp (2 * (θ : ℂ) * Complex.I)
    have hp2 : (Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 = w := by
      dsimp only [w]; rw [sq, ← Complex.exp_add]; congr 1; ring
    have hm2 : (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-2 : ℤ) = star w := by
      rw [zpow_neg, zpow_ofNat, hp2, ← Complex.exp_neg]
      change _ = conj w
      dsimp only [w]
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hstar : TauCeti.qPochhammerInf (star w) (q : ℂ) =
        star (TauCeti.qPochhammerInf w (q : ℂ)) := by
      have hsq : star (q : ℂ) = (q : ℂ) := Complex.conj_ofReal q
      nth_rw 1 [← hsq]
      exact (TauCeti.star_qPochhammerInf hqc w).symm
    rw [hp2, hm2, hstar]
    change _ * conj _ = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hf_cont : Continuous f := by
    refine ((TauCeti.continuous_qPochhammerInf_left hqc).comp
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).norm.pow 2
  have hf_pos : 0 < f (Real.pi / 2) := by
    dsimp only [f]
    have hexp : Complex.exp (2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [show 2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    rw [hexp]
    exact pow_pos (norm_pos_iff.mpr
      (TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hqc (by simp) (by norm_num))) 2
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, f θ :=
    intervalIntegral.integral_pos Real.pi_pos hf_cont.continuousOn
      (fun θ _ ↦ sq_nonneg _)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hf_pos⟩
  have hint_c :
      (∫ θ in (0 : ℝ)..Real.pi, (f θ : ℂ)) = ((∫ θ in (0 : ℝ)..Real.pi, f θ : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    simpa only [Complex.coe_algebraMap] using
      _root_.integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioc 0 Real.pi)) (f := f)
  rw [askeyWilsonPairing_def]
  simp only [eval_one, one_mul, hf_eq]
  rw [hint_c]
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Complex.ofReal_ne_zero.mpr hint_pos.ne')

end Polynomial
