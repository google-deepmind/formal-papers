module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Romanovski (Pseudo-Jacobi) Polynomials

Defines the Romanovski (pseudo-Jacobi) polynomials `Polynomial.romanovskiPoly α β n` in `ℝ[X]`
for `α β : ℝ` (Romanovski 1929; Lesky 1996; Raposo–Weber–Alvarez-Castillo–Kirchbach 2007;
Koekoek–Lesky–Swarttouw §9.9) and their skewed Cauchy–Pearson weight
`Polynomial.romanovskiWeight α β x = (1 + x ^ 2) ^ (β - 1) * Real.exp (α * Real.arctan x)` on `ℝ`.

## Main declarations

* `Polynomial.romanovskiPoly`, `Polynomial.romanovskiPoly_def`,
  `Polynomial.map_algebraMap_romanovskiPoly`, `Polynomial.romanovskiPoly_zero`,
  `Polynomial.romanovskiPoly_one`, `Polynomial.romanovskiPoly_two`,
  `Polynomial.algebraMap_eval_romanovskiPoly`, `Polynomial.eval_romanovskiPoly_eq_re`,
  `Polynomial.romanovskiPoly_comp_neg_X`, `Polynomial.romanovskiPoly_eval_neg`,
  `Polynomial.degree_romanovskiPoly_le`, `Polynomial.natDegree_romanovskiPoly_le`,
  `Polynomial.coeff_romanovskiPoly_self`, `Polynomial.coeff_romanovskiPoly_self_eq_ascPochhammer`,
  `Polynomial.natDegree_romanovskiPoly`, `Polynomial.natDegree_romanovskiPoly_of_lt`,
  `Polynomial.natDegree_romanovskiPoly_of_le`.
* `Polynomial.romanovskiPoly_ode`, `Polynomial.romanovskiPoly_eval_ode`,
  `Polynomial.eq_zero_of_romanovski_ode_of_natDegree_lt`,
  `Polynomial.eq_C_mul_romanovskiPoly_of_ode`.
* `Polynomial.romanovskiWeight`, `Polynomial.romanovskiWeight_def`,
  `Polynomial.romanovskiWeight_zero`, `Polynomial.romanovskiWeight_pos`,
  `Polynomial.hasDerivAt_one_add_sq_mul_romanovskiWeight`,
  `Polynomial.integrable_romanovskiWeight_mul_eval`,
  `Polynomial.integrable_romanovskiWeight_mul_eval_iff`,
  `Polynomial.integral_romanovskiWeight_mul_romanovskiPoly_mul_eq_zero`,
  `Polynomial.integral_romanovskiWeight_mul_eval_mul_romanovskiPoly_eq_zero`,
  `Polynomial.not_integrable_romanovskiWeight_mul_romanovskiPoly_zero_sq`,
  `Polynomial.not_integrable_romanovskiWeight_mul_romanovskiPoly_sq`,
  `Polynomial.integral_romanovskiWeight_zero_zero`,
  `Polynomial.integral_romanovskiWeight_zero_beta`.

## References

* C. Quesne, *Quasi-exactly solvable extensions of the Kepler-Coulomb potential on the sphere*,
  arXiv:2206.01033 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Finset MeasureTheory
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: Definition, Complex Jacobi Bridge, Symmetries, and Exact Degree -/

section Algebraic

private lemma coe_algebraMap_real_complex (r : ℝ) : (algebraMap ℝ ℂ) r = (r : ℂ) := rfl

private lemma factorial_mul_choose_eq_ascPochhammer_real {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) : (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma complex_romanovski_conj_fixed (α β : ℝ) (n : ℕ) :
    ((-Complex.I) ^ n • (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
      ((β - 1 : ℝ) - Complex.I * α / 2) n).comp (C Complex.I * X)).map (starRingEnd ℂ) =
      (-Complex.I) ^ n • (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
        ((β - 1 : ℝ) - Complex.I * α / 2) n).comp (C Complex.I * X) := by
  set z₁ : ℂ := (β - 1 : ℝ) + Complex.I * α / 2; set z₂ : ℂ := (β - 1 : ℝ) - Complex.I * α / 2
  have hz₁ : (starRingEnd ℂ) z₁ = z₂ := by simp [z₁, z₂, Complex.conj_I, map_ofNat]; ring
  have hz₂ : (starRingEnd ℂ) z₂ = z₁ := by simp [z₁, z₂, Complex.conj_I, map_ofNat]; ring
  have harg : (C Complex.I * X : ℂ[X]).map (starRingEnd ℂ) = (-X).comp (C Complex.I * X) := by
    simp [Complex.conj_I]
  have hpow : (starRingEnd ℂ) ((-Complex.I) ^ n) = Complex.I ^ n := by
    rw [map_pow, map_neg, Complex.conj_I, neg_neg]
  rw [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, hpow, Polynomial.map_comp,
    map_jacobiPoly, hz₁, hz₂, harg, ← comp_assoc, jacobiPoly_comp_neg_X, mul_comp, C_comp,
    ← mul_assoc, ← map_mul, show Complex.I ^ n * (-1 : ℂ) ^ n = (-Complex.I) ^ n by
      rw [← mul_pow]; ring_nf, ← smul_eq_C_mul]

private lemma complex_romanovski_natDegree_le (α β : ℝ) (n : ℕ) :
    ((-Complex.I) ^ n • (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
      ((β - 1 : ℝ) - Complex.I * α / 2) n).comp (C Complex.I * X)).natDegree ≤ n := by
  refine (natDegree_smul_le _ _).trans ?_
  rw [natDegree_comp, natDegree_C_mul_X _ Complex.I_ne_zero, mul_one]
  exact natDegree_jacobiPoly_le ℂ _ _ n

/-- The `n`-th Romanovski (pseudo-Jacobi) polynomial $R_n^{(\alpha,\beta)}(X) \in \mathbb{R}[X]$
for real parameters `α β : ℝ`, defined via the real parts of the coefficients of the
conjugation-invariant complex Jacobi pullback. -/
noncomputable def romanovskiPoly (α β : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (((-Complex.I) ^ n •
    (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
      ((β - 1 : ℝ) - Complex.I * α / 2) n).comp (C Complex.I * X)).coeff k).re * X ^ k

/-- Definitional expansion of `Polynomial.romanovskiPoly`. -/
theorem romanovskiPoly_def (α β : ℝ) (n : ℕ) :
    romanovskiPoly α β n = ∑ k ∈ range (n + 1), C (((-Complex.I) ^ n •
      (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
        ((β - 1 : ℝ) - Complex.I * α / 2) n).comp (C Complex.I * X)).coeff k).re * X ^ k := by rfl

/-- Exact polynomial bridge from `romanovskiPoly α β n` over `ℂ` to `jacobiPoly ℂ` with
complex-conjugate parameters `(β - 1) ± i α / 2` and imaginary argument `i X`. -/
theorem map_algebraMap_romanovskiPoly (α β : ℝ) (n : ℕ) :
    (romanovskiPoly α β n).map (algebraMap ℝ ℂ) =
      (-Complex.I) ^ n •
        (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
          ((β - 1 : ℝ) - Complex.I * α / 2) n).comp (C Complex.I * X) := by
  set Q : ℂ[X] := (-Complex.I) ^ n • (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
    ((β - 1 : ℝ) - Complex.I * α / 2) n).comp (C Complex.I * X)
  have hconj : Q.map (starRingEnd ℂ) = Q := complex_romanovski_conj_fixed α β n
  have hdeg : Q.natDegree ≤ n := complex_romanovski_natDegree_le α β n
  ext k; rw [coeff_map, romanovskiPoly_def, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hkn : k < n + 1
  · rw [sum_eq_single k (fun j _ hjk ↦ ite_eq_right hjk.symm)
      (fun hk ↦ absurd (mem_range.mpr hkn) hk), ite_eq_left rfl, coe_algebraMap_real_complex]
    have hck : (starRingEnd ℂ) (Q.coeff k) = Q.coeff k := by
      simpa only [coeff_map] using congrArg (fun P ↦ P.coeff k) hconj
    have him : (Q.coeff k).im = 0 := by
      have h1 := congrArg Complex.im hck; simp only [Complex.conj_im] at h1; linarith
    exact Complex.ext rfl him.symm
  · rw [sum_eq_zero fun j hj ↦ ite_eq_right fun _ ↦ hkn (by rw [mem_range] at hj; omega),
      map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The degree-`0` Romanovski polynomial is `1`. -/
@[simp, grind =] theorem romanovskiPoly_zero (α β : ℝ) : romanovskiPoly α β 0 = 1 := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [map_algebraMap_romanovskiPoly, pow_zero, one_smul, jacobiPoly_zero, one_comp,
    Polynomial.map_one]

/-- The degree-`1` Romanovski polynomial is `β X + α / 2`. -/
theorem romanovskiPoly_one (α β : ℝ) : romanovskiPoly α β 1 = C β * X + C (α / 2) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [map_algebraMap_romanovskiPoly, pow_one, jacobiPoly_one]
  simp only [add_comp, mul_comp, C_comp, X_comp, smul_eq_C_mul, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, coe_algebraMap_real_complex,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hI2 : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  rw [show (((β : ℂ) - 1 + Complex.I * α / 2 + ((β : ℂ) - 1 - Complex.I * α / 2) + 2) / 2) = β by
      ring,
    show (((β : ℂ) - 1 + Complex.I * α / 2 - ((β : ℂ) - 1 - Complex.I * α / 2)) / 2) =
      Complex.I * (α / 2) by ring, map_neg, map_mul]
  linear_combination (-(C (β : ℂ) * X) - C ((α : ℂ) / 2)) * hI2

/-- The degree-`2` Romanovski polynomial is
`((β + 1) * (2 * β + 1) / 4) X^2 + (α * (2 * β + 1) / 4) X + (α^2 + 2 * β + 2) / 8`. -/
theorem romanovskiPoly_two (α β : ℝ) :
    romanovskiPoly α β 2 = C ((β + 1) * (2 * β + 1) / 4) * X ^ 2 +
      C (α * (2 * β + 1) / 4) * X + C ((α ^ 2 + 2 * β + 2) / 8) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  have hch2 : ∀ r : ℂ, Ring.choose r 2 = r * (r - 1) / 2 := fun r ↦ by
    have h := factorial_mul_choose_eq_ascPochhammer_real (r - 1) 2
    rw [show r - 1 + (2 : ℕ) - 1 = r by push_cast; ring, Nat.factorial_two, Nat.cast_ofNat,
      ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one, sub_add_cancel] at h
    exact eq_div_of_mul_eq two_ne_zero (by linear_combination h)
  rw [map_algebraMap_romanovskiPoly, jacobiPoly_eq_sum_sub_one, sum_range_succ, sum_range_succ,
    sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, Ring.choose_zero_right,
    Ring.choose_one_right, hch2, pow_zero, pow_one, mul_one, one_mul, add_comp, mul_comp, C_comp,
    pow_comp, sub_comp, X_comp, one_comp, smul_eq_C_mul, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, coe_algebraMap_real_complex,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hCI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, hI2, map_neg, map_one]
  rw [show (-Complex.I) ^ 2 = (-1 : ℂ) by linear_combination hI2]
  set u : ℂ := ((β : ℂ) - 1 + Complex.I * α / 2 + 2) * ((β : ℂ) - 1 + Complex.I * α / 2 + 2 - 1) / 2
  set v : ℂ := ((β : ℂ) - 1 + Complex.I * α / 2 + 2) *
    (2 + ((β : ℂ) - 1 + Complex.I * α / 2) + ((β : ℂ) - 1 - Complex.I * α / 2) + 1)
  set w : ℂ := (2 + ((β : ℂ) - 1 + Complex.I * α / 2) + ((β : ℂ) - 1 - Complex.I * α / 2) + 2) *
    (2 + ((β : ℂ) - 1 + Complex.I * α / 2) + ((β : ℂ) - 1 - Complex.I * α / 2) + 2 - 1) / 2
  have hc2 : -(w * 2⁻¹ ^ 2 * (-1)) = ((β : ℂ) + 1) * (2 * β + 1) / 4 := by dsimp only [w]; ring
  have hc1 : -(v * 2⁻¹ * Complex.I - 2 * w * 2⁻¹ ^ 2 * Complex.I) = (α : ℂ) * (2 * β + 1) / 4 := by
    dsimp only [v, w]; linear_combination -((α : ℂ) * (2 * β + 1) / 4) * hI2
  have hc0 : -(u - v * 2⁻¹ + w * 2⁻¹ ^ 2) = ((α : ℂ) ^ 2 + 2 * β + 2) / 8 := by
    dsimp only [u, v, w]; linear_combination -((α : ℂ) ^ 2 / 8) * hI2
  rw [← hc2, ← hc1, ← hc0]
  simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  linear_combination -(C w * C 2⁻¹ ^ 2 * X ^ 2) * hCI2

/-- Pointwise complex Jacobi evaluation formula for `romanovskiPoly α β n` at `x : ℝ`. -/
theorem algebraMap_eval_romanovskiPoly (α β : ℝ) (n : ℕ) (x : ℝ) :
    (algebraMap ℝ ℂ) ((romanovskiPoly α β n).eval x) = (-Complex.I) ^ n *
      (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
        ((β - 1 : ℝ) - Complex.I * α / 2) n).eval (Complex.I * x) := by
  have h := congrArg (eval ((algebraMap ℝ ℂ) x)) (map_algebraMap_romanovskiPoly α β n)
  rwa [eval_map_apply, eval_smul, eval_comp, eval_mul, eval_C, eval_X, smul_eq_mul,
    coe_algebraMap_real_complex] at h

/-- Real-part complex Jacobi evaluation formula for `romanovskiPoly α β n` at `x : ℝ`. -/
theorem eval_romanovskiPoly_eq_re (α β : ℝ) (n : ℕ) (x : ℝ) :
    (romanovskiPoly α β n).eval x = ((-Complex.I) ^ n *
      (jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
        ((β - 1 : ℝ) - Complex.I * α / 2) n).eval (Complex.I * x)).re := by
  rw [← algebraMap_eval_romanovskiPoly, coe_algebraMap_real_complex, Complex.ofReal_re]

/-- Reflection symmetry `R_n^{(α, β)}(-X) = (-1)^n R_n^{(-α, β)}(X)`. -/
theorem romanovskiPoly_comp_neg_X (α β : ℝ) (n : ℕ) :
    (romanovskiPoly α β n).comp (-X) = C ((-1 : ℝ) ^ n) * romanovskiPoly (-α) β n := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, map_algebraMap_romanovskiPoly, map_algebraMap_romanovskiPoly,
    smul_comp, comp_assoc, mul_comp, C_comp, X_comp]
  have harg : (C Complex.I * -X : ℂ[X]) = (-X).comp (C Complex.I * X) := by simp
  have hp1 : ((β - 1 : ℝ) + Complex.I * ((-α : ℝ) : ℂ) / 2) =
      ((β - 1 : ℝ) - Complex.I * α / 2) := by push_cast; ring
  have hp2 : ((β - 1 : ℝ) - Complex.I * ((-α : ℝ) : ℂ) / 2) =
      ((β - 1 : ℝ) + Complex.I * α / 2) := by push_cast; ring
  rw [harg, ← comp_assoc, jacobiPoly_comp_neg_X, mul_comp, C_comp, hp1, hp2, smul_eq_C_mul,
    smul_eq_C_mul, coe_algebraMap_real_complex, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]; ring

/-- Pointwise reflection symmetry `R_n^{(α, β)}(-x) = (-1)^n R_n^{(-α, β)}(x)`. -/
theorem romanovskiPoly_eval_neg (α β : ℝ) (n : ℕ) (x : ℝ) :
    (romanovskiPoly α β n).eval (-x) = (-1 : ℝ) ^ n * (romanovskiPoly (-α) β n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (romanovskiPoly_comp_neg_X α β n)

/-- Parity of the symmetric (`α = 0`) Romanovski polynomials. -/
theorem romanovskiPoly_zero_alpha_comp_neg_X (β : ℝ) (n : ℕ) :
    (romanovskiPoly 0 β n).comp (-X) = C ((-1 : ℝ) ^ n) * romanovskiPoly 0 β n := by
  simpa using romanovskiPoly_comp_neg_X 0 β n

/-- Pointwise parity of `romanovskiPoly 0 β n`. -/
theorem romanovskiPoly_zero_alpha_eval_neg (β : ℝ) (n : ℕ) (x : ℝ) :
    (romanovskiPoly 0 β n).eval (-x) = (-1 : ℝ) ^ n * (romanovskiPoly 0 β n).eval x := by
  simpa using romanovskiPoly_eval_neg 0 β n x

/-- Degree bound `degree (romanovskiPoly α β n) ≤ n`. -/
theorem degree_romanovskiPoly_le (α β : ℝ) (n : ℕ) :
    (romanovskiPoly α β n).degree ≤ (n : WithBot ℕ) := by
  rw [romanovskiPoly_def]
  exact (degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ (degree_C_mul_X_pow_le k _).trans
    (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))))

/-- Natural degree bound `natDegree (romanovskiPoly α β n) ≤ n`. -/
theorem natDegree_romanovskiPoly_le (α β : ℝ) (n : ℕ) : (romanovskiPoly α β n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_romanovskiPoly_le α β n)

/-- Top coefficient `[X^n] (romanovskiPoly α β n) = Ring.choose (2 * β + 2 * n - 2) n / 2^n`. -/
theorem coeff_romanovskiPoly_self (α β : ℝ) (n : ℕ) :
    (romanovskiPoly α β n).coeff n = Ring.choose (2 * β + 2 * (n : ℝ) - 2) n / 2 ^ n := by
  apply Complex.ofReal_injective
  have hmap := congrArg (fun P ↦ P.coeff n) (map_algebraMap_romanovskiPoly α β n)
  rw [coeff_map, coe_algebraMap_real_complex] at hmap
  rw [hmap, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  set J : ℂ[X] := jacobiPoly ℂ ((β - 1 : ℝ) + Complex.I * α / 2)
    ((β - 1 : ℝ) - Complex.I * α / 2) n
  have hJsum : J = ∑ k ∈ range (n + 1), C (J.coeff k) * X ^ k :=
    as_sum_range_C_mul_X_pow J |>.trans (sum_subset (range_mono
      (Nat.succ_le_succ (natDegree_jacobiPoly_le ℂ _ _ n))) fun k _ hk ↦ by
        rw [mem_range, not_lt] at hk
        rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), map_zero, zero_mul])
  have hcomp_coeff : (J.comp (C Complex.I * X)).coeff n = J.coeff n * Complex.I ^ n := by
    conv_lhs => rw [hJsum]
    rw [sum_comp, finsetSum_coeff]
    simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      coeff_C_mul_X_pow]
    rw [sum_eq_single n (fun k _ hkn ↦ ite_eq_right hkn.symm) (by simp), ite_eq_left rfl]
  rw [hcomp_coeff, ← mul_assoc, mul_right_comm ((-Complex.I) ^ n) (J.coeff n) (Complex.I ^ n),
    ← mul_pow, show (-Complex.I) * Complex.I = (1 : ℂ) by rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_pow, one_mul]; dsimp only [J]
  rw [coeff_jacobiPoly_self,
    show ((β - 1 : ℝ) + Complex.I * α / 2) + ((β - 1 : ℝ) - Complex.I * α / 2) + 2 * (n : ℂ) =
      (algebraMap ℝ ℂ) (2 * β + 2 * (n : ℝ) - 2) by
      rw [coe_algebraMap_real_complex]; push_cast; ring,
    ← Ring.map_choose (algebraMap ℝ ℂ), coe_algebraMap_real_complex,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- Rising-Pochhammer formula for `[X^n] (romanovskiPoly α β n)`. -/
theorem coeff_romanovskiPoly_self_eq_ascPochhammer (α β : ℝ) (n : ℕ) :
    (romanovskiPoly α β n).coeff n =
      (ascPochhammer ℝ n).eval (2 * β + (n : ℝ) - 1) / (2 ^ n * (n ! : ℝ)) := by
  have hpoch := factorial_mul_choose_eq_ascPochhammer_real (2 * β + (n : ℝ) - 1) n
  rw [show 2 * β + (n : ℝ) - 1 + (n : ℝ) - 1 = 2 * β + 2 * (n : ℝ) - 2 by ring] at hpoch
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [coeff_romanovskiPoly_self, ← hpoch, mul_comm (2 ^ n : ℝ) (n ! : ℝ), mul_div_mul_left _ _ hnf]

/-- Nonvanishing of `[X^n] (romanovskiPoly α β n)` when `∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0`. -/
theorem coeff_romanovskiPoly_self_ne_zero (α β : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0) : (romanovskiPoly α β n).coeff n ≠ 0 := by
  rw [coeff_romanovskiPoly_self_eq_ascPochhammer]
  refine div_ne_zero ?_ (mul_ne_zero (pow_ne_zero n two_ne_zero)
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩; exact hreg k hk (by linear_combination hkc)

/-- Exact degree `degree (romanovskiPoly α β n) = n` when `∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0`. -/
theorem degree_romanovskiPoly (α β : ℝ) (n : ℕ) (hreg : ∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0) :
    (romanovskiPoly α β n).degree = (n : WithBot ℕ) :=
  le_antisymm (degree_romanovskiPoly_le α β n)
    (le_degree_of_ne_zero (coeff_romanovskiPoly_self_ne_zero α β n hreg))

/-- Exact natural degree `natDegree (romanovskiPoly α β n) = n` whenever
`∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0`. -/
theorem natDegree_romanovskiPoly (α β : ℝ) (n : ℕ) (hreg : ∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0) :
    (romanovskiPoly α β n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_romanovskiPoly α β n hreg)

/-- Leading coefficient of `romanovskiPoly α β n` when `∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0`. -/
theorem leadingCoeff_romanovskiPoly (α β : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0) :
    (romanovskiPoly α β n).leadingCoeff =
      (ascPochhammer ℝ n).eval (2 * β + (n : ℝ) - 1) / (2 ^ n * (n ! : ℝ)) := by
  rw [leadingCoeff, natDegree_romanovskiPoly α β n hreg, coeff_romanovskiPoly_self_eq_ascPochhammer]

/-- Exact natural degree `natDegree (romanovskiPoly α β n) = n` whenever `β < 1 - (n : ℝ)`. -/
theorem natDegree_romanovskiPoly_of_lt (α : ℝ) {β : ℝ} {n : ℕ} (hβ : β < 1 - (n : ℝ)) :
    (romanovskiPoly α β n).natDegree = n :=
  natDegree_romanovskiPoly α β n fun k hk ↦ by
    have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    linarith

/-- Exact natural degree `natDegree (romanovskiPoly α β n) = n` whenever `β ≤ 1 / 2 - (n : ℝ)`. -/
theorem natDegree_romanovskiPoly_of_le (α : ℝ) {β : ℝ} {n : ℕ} (hβ : β ≤ 1 / 2 - (n : ℝ)) :
    (romanovskiPoly α β n).natDegree = n := natDegree_romanovskiPoly_of_lt α (by linarith)

/-- Sharpness of the nonvanishing condition in `natDegree_romanovskiPoly`: at `β = 0` and `n = 1`
(`2 * 0 + 1 - 1 + 0 = 0`), `romanovskiPoly α 0 1 = C (α / 2)` has natural degree `0 < 1`. -/
theorem natDegree_romanovskiPoly_zero_beta_one_lt (α : ℝ) :
    (romanovskiPoly α 0 1).natDegree = 0 := by
  rw [romanovskiPoly_one, map_zero, zero_mul, zero_add, natDegree_C]

end Algebraic

/-! ### Section 2: Romanovski Differential Equation and Polynomial Uniqueness -/

section DifferentialEquation

/-- **Romanovski second-order differential equation** in `ℝ[X]`:
`(1 + X^2) R_n''(X) + (2 β X + α) R_n'(X) - n (n + 2 β - 1) R_n(X) = 0`. -/
theorem romanovskiPoly_ode (α β : ℝ) (n : ℕ) :
    (1 + X ^ 2) * (romanovskiPoly α β n).derivative.derivative +
      (C (2 * β) * X + C α) * (romanovskiPoly α β n).derivative -
      C ((n : ℝ) * ((n : ℝ) + 2 * β - 1)) * romanovskiPoly α β n = 0 := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  set z₁ : ℂ := (β - 1 : ℝ) + Complex.I * α / 2; set z₂ : ℂ := (β - 1 : ℝ) - Complex.I * α / 2
  set J : ℂ[X] := jacobiPoly ℂ z₁ z₂ n; set Q : ℂ[X] := (-Complex.I) ^ n • J.comp (C Complex.I * X)
  have hmap : (romanovskiPoly α β n).map (algebraMap ℝ ℂ) = Q :=
    map_algebraMap_romanovskiPoly α β n
  have hQ1 :
      Q.derivative = C ((-Complex.I) ^ n * Complex.I) * J.derivative.comp (C Complex.I * X) := by
    dsimp only [Q]
    rw [smul_eq_C_mul, derivative_C_mul, derivative_comp, derivative_mul, derivative_C, zero_mul,
      zero_add, derivative_X, mul_one, ← mul_assoc, ← map_mul]
  have hQ2 : Q.derivative.derivative =
      -C ((-Complex.I) ^ n) * J.derivative.derivative.comp (C Complex.I * X) := by
    rw [hQ1, derivative_C_mul, derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, ← mul_assoc, ← map_mul, mul_assoc ((-Complex.I) ^ n),
      Complex.I_mul_I, mul_neg_one, map_neg]
  have hJode := congrArg (fun P ↦ P.comp (C Complex.I * X)) (jacobiPoly_ode ℂ z₁ z₂ n)
  rw [zero_comp] at hJode
  simp only [add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp, one_comp] at hJode
  have hz_sub : z₂ - z₁ = -Complex.I * (α : ℂ) := by dsimp only [z₁, z₂]; ring
  have hz_add : z₁ + z₂ + 2 = 2 * (β : ℂ) := by dsimp only [z₁, z₂]; push_cast; ring
  have hz_eig : (n : ℂ) + z₁ + z₂ + 1 = (n : ℂ) + 2 * (β : ℂ) - 1 := by
    dsimp only [z₁, z₂]; push_cast; ring
  have hX2 : (1 - (C Complex.I * X : ℂ[X]) ^ 2) = 1 + X ^ 2 := by
    rw [mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one]; ring
  have hlin : C (z₂ - z₁) - C (z₁ + z₂ + 2) * (C Complex.I * X) =
      -C Complex.I * (C (2 * (β : ℂ)) * X + C (α : ℂ)) := by
    rw [hz_sub, hz_add, map_mul, map_neg]; ring
  rw [hX2, hlin, hz_eig] at hJode
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_C,
    ← Polynomial.derivative_map (p := romanovskiPoly α β n),
    ← Polynomial.derivative_map (p := (romanovskiPoly α β n).derivative), hmap,
    coe_algebraMap_real_complex, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, Polynomial.map_zero]
  rw [hQ2, hQ1, show Q = C ((-Complex.I) ^ n) * J.comp (C Complex.I * X) from
    smul_eq_C_mul ((-Complex.I) ^ n)]
  simp only [map_mul, map_ofNat] at hJode ⊢
  linear_combination -C ((-Complex.I) ^ n) * hJode

/-- Pointwise real-analytic differential equation satisfied by `y ↦ (romanovskiPoly α β n).eval y`.
-/
theorem romanovskiPoly_eval_ode (α β : ℝ) (n : ℕ) (x : ℝ) :
    (1 + x ^ 2) * deriv (deriv fun y ↦ (romanovskiPoly α β n).eval y) x +
      (2 * β * x + α) * deriv (fun y ↦ (romanovskiPoly α β n).eval y) x -
      (n : ℝ) * ((n : ℝ) + 2 * β - 1) * (romanovskiPoly α β n).eval x = 0 := by
  have hd1 : (fun z ↦ deriv (fun y ↦ (romanovskiPoly α β n).eval y) z) =
      fun z ↦ (romanovskiPoly α β n).derivative.eval z :=
    _root_.funext fun _ ↦ (romanovskiPoly α β n).deriv
  have hd2 : deriv (deriv fun y ↦ (romanovskiPoly α β n).eval y) x =
      (romanovskiPoly α β n).derivative.derivative.eval x := by
    change deriv (fun z ↦ deriv (fun y ↦ (romanovskiPoly α β n).eval y) z) x = _
    rw [hd1, (romanovskiPoly α β n).derivative.deriv]
  rw [hd2, (romanovskiPoly α β n).deriv]
  simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] using
    congrArg (eval x) (romanovskiPoly_ode α β n)

private lemma coeff_romanovski_ode_eq (α β : ℝ) (n d : ℕ) {P : ℝ[X]} (hd : P.natDegree = d) :
    ((1 + X ^ 2) * P.derivative.derivative + (C (2 * β) * X + C α) * P.derivative -
      C ((n : ℝ) * ((n : ℝ) + 2 * β - 1)) * P).coeff d =
      ((d : ℝ) - n) * (2 * β + (n : ℝ) - 1 + d) * P.coeff d := by
  have h01 : P.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega), zero_mul]
  have h02 : P.derivative.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega),
      zero_mul, zero_mul]
  have hx2 : (X ^ 2 * P.derivative.derivative).coeff d = (d : ℝ) * ((d : ℝ) - 1) * P.coeff d := by
    rcases d with _ | _ | r; · simp
    · simp [coeff_X_pow_mul']
    · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative, show r + 1 + 1 = r + 2 from rfl]
      push_cast; ring
  have hx1 : (X * P.derivative).coeff d = (d : ℝ) * P.coeff d := by
    cases d with | zero => simp | succ r => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [add_mul, one_mul, add_mul, mul_assoc (C (2 * β)) X P.derivative, coeff_sub, coeff_add,
    coeff_add, coeff_add, h02, zero_add, hx2, coeff_C_mul, hx1, coeff_C_mul, h01, mul_zero,
    add_zero, coeff_C_mul]; ring

/-- Any polynomial of degree strictly less than `n` solving the `n`-th Romanovski differential
equation vanishes identically whenever `∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0`. -/
theorem eq_zero_of_romanovski_ode_of_natDegree_lt (α β : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0) {P : ℝ[X]} (hdeg : P.natDegree < n)
    (hode : (1 + X ^ 2) * P.derivative.derivative + (C (2 * β) * X + C α) * P.derivative -
      C ((n : ℝ) * ((n : ℝ) + 2 * β - 1)) * P = 0) : P = 0 := by
  by_contra hne
  have hcoeff := congrArg (fun Q ↦ Q.coeff P.natDegree) hode
  rw [coeff_romanovski_ode_eq α β n P.natDegree rfl, coeff_zero] at hcoeff
  rcases mul_eq_zero.mp hcoeff with h0 | h0
  · exact (mul_eq_zero.mp h0).elim (sub_ne_zero.mpr (Nat.cast_injective.ne hdeg.ne))
      (hreg P.natDegree hdeg)
  · exact leadingCoeff_ne_zero.mpr hne h0

/-- Any polynomial of degree at most `n` solving the `n`-th Romanovski differential equation is a
constant multiple of `romanovskiPoly α β n` when `∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0`. -/
theorem eq_C_mul_romanovskiPoly_of_ode (α β : ℝ) (n : ℕ)
    (hreg : ∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0) {P : ℝ[X]} (hdeg : P.natDegree ≤ n)
    (hode : (1 + X ^ 2) * P.derivative.derivative + (C (2 * β) * X + C α) * P.derivative -
      C ((n : ℝ) * ((n : ℝ) + 2 * β - 1)) * P = 0) :
    P = C (P.coeff n / (romanovskiPoly α β n).coeff n) * romanovskiPoly α β n := by
  set c := P.coeff n / (romanovskiPoly α β n).coeff n; set Q := P - C c * romanovskiPoly α β n
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  have hQ_ode : (1 + X ^ 2) * Q.derivative.derivative + (C (2 * β) * X + C α) * Q.derivative -
      C ((n : ℝ) * ((n : ℝ) + 2 * β - 1)) * Q = 0 := by
    have hR := congrArg (C c * ·) (romanovskiPoly_ode α β n); simp only [mul_zero] at hR
    dsimp only [Q]; rw [derivative_sub, derivative_C_mul, derivative_sub, derivative_C_mul]
    linear_combination hode - hR
  have hQ_coeff : Q.coeff n = 0 := by
    dsimp only [Q]
    rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ (coeff_romanovskiPoly_self_ne_zero α β n hreg),
      sub_self]
  have hQ_le : Q.natDegree ≤ n :=
    natDegree_sub_le_iff_left
      ((natDegree_C_mul_le _ _).trans (natDegree_romanovskiPoly_le α β n)) |>.mpr hdeg
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ_le), hQ_coeff, map_zero]
  · refine eq_zero_of_romanovski_ode_of_natDegree_lt α β n hreg
      (lt_of_le_of_ne hQ_le fun hnd ↦ ?_) hQ_ode
    have hQne : Q ≠ 0 := fun hz ↦ hn0 (by rw [hz, natDegree_zero] at hnd; exact hnd.symm)
    exact leadingCoeff_ne_zero.mpr hQne (by rw [leadingCoeff, hnd]; exact hQ_coeff)

end DifferentialEquation

/-! ### Section 3: Romanovski Weight, Sharp Integrability, and Finite Real Orthogonality -/

section RealOrthogonality

/-- The Romanovski (Pearson Type IV) weight
`w_{α, β}(x) = (1 + x^2) ^ (β - 1) * exp (α * arctan x)` on `ℝ`. -/
noncomputable def romanovskiWeight (α β x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (β - 1) * Real.exp (α * Real.arctan x)

/-- Definitional expansion of `Polynomial.romanovskiWeight`. -/
theorem romanovskiWeight_def (α β x : ℝ) :
    romanovskiWeight α β x = (1 + x ^ 2) ^ (β - 1) * Real.exp (α * Real.arctan x) := by rfl

/-- At `x = 0`, the Romanovski weight evaluates to `1`. -/
@[simp, grind =] theorem romanovskiWeight_zero (α β : ℝ) : romanovskiWeight α β 0 = 1 := by
  simp [romanovskiWeight_def]

/-- Strict positivity of `romanovskiWeight α β x` for all `α β x : ℝ`. -/
theorem romanovskiWeight_pos (α β x : ℝ) : 0 < romanovskiWeight α β x := by
  rw [romanovskiWeight_def]; positivity

/-- Nonnegativity of `romanovskiWeight α β x` for all `α β x : ℝ`. -/
theorem romanovskiWeight_nonneg (α β x : ℝ) : 0 ≤ romanovskiWeight α β x :=
  (romanovskiWeight_pos α β x).le

/-- Nonvanishing of `romanovskiWeight α β x` for all `α β x : ℝ`. -/
theorem romanovskiWeight_ne_zero (α β x : ℝ) : romanovskiWeight α β x ≠ 0 :=
  (romanovskiWeight_pos α β x).ne'

/-- Reflection identity `romanovskiWeight α β (-x) = romanovskiWeight (-α) β x`. -/
theorem romanovskiWeight_neg (α β x : ℝ) :
    romanovskiWeight α β (-x) = romanovskiWeight (-α) β x := by
  rw [romanovskiWeight_def, romanovskiWeight_def, neg_sq, Real.arctan_neg, mul_neg, neg_mul]

/-- Continuity of `x ↦ romanovskiWeight α β x` on `ℝ`. -/
theorem continuous_romanovskiWeight (α β : ℝ) : Continuous (romanovskiWeight α β) := by
  rw [_root_.funext fun x ↦ romanovskiWeight_def α β x]
  exact (Continuous.rpow_const (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2)
    (fun x ↦ Or.inl (by positivity))).mul
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_arctan))

private lemma one_add_sq_mul_rpow_sub_one (β x : ℝ) :
    (1 + x ^ 2) * (1 + x ^ 2) ^ (β - 1) = (1 + x ^ 2) ^ β := by
  have h := Real.rpow_add (by positivity : 0 < 1 + x ^ 2) 1 (β - 1)
  rw [add_sub_cancel, Real.rpow_one] at h; exact h.symm

/-- **Pearson differential equation** for `romanovskiWeight`:
`d/dx [(1 + x^2) * romanovskiWeight α β x] = (2 * β * x + α) * romanovskiWeight α β x`. -/
theorem hasDerivAt_one_add_sq_mul_romanovskiWeight (α β x : ℝ) :
    HasDerivAt (fun t ↦ (1 + t ^ 2) * romanovskiWeight α β t)
      ((2 * β * x + α) * romanovskiWeight α β x) x := by
  rw [show (fun t : ℝ ↦ (1 + t ^ 2) * romanovskiWeight α β t) =
      fun t : ℝ ↦ (1 + t ^ 2) ^ β * Real.exp (α * Real.arctan t) by
    ext t; rw [romanovskiWeight_def, ← mul_assoc, one_add_sq_mul_rpow_sub_one]]
  have hquad : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).const_add 1).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ β) (2 * β * x * (1 + x ^ 2) ^ (β - 1)) x :=
    ((Real.hasDerivAt_rpow_const (p := β) (Or.inl (by positivity))).comp x hquad).congr_deriv
      (by ring)
  refine (hrpow.mul (((Real.hasDerivAt_arctan' x).const_mul α).exp)).congr_deriv ?_
  have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
  rw [romanovskiWeight_def, ← one_add_sq_mul_rpow_sub_one β x]; field_simp [h1x2]

/-- Pointwise `deriv` form of the Pearson equation for `romanovskiWeight`. -/
theorem deriv_one_add_sq_mul_romanovskiWeight (α β x : ℝ) :
    deriv (fun t ↦ (1 + t ^ 2) * romanovskiWeight α β t) x =
      (2 * β * x + α) * romanovskiWeight α β x :=
  (hasDerivAt_one_add_sq_mul_romanovskiWeight α β x).deriv

private lemma exp_arctan_bounds (α x : ℝ) :
    Real.exp (-(|α| * (Real.pi / 2))) ≤ Real.exp (α * Real.arctan x) ∧
      Real.exp (α * Real.arctan x) ≤ Real.exp (|α| * (Real.pi / 2)) := by
  have h1 : |Real.arctan x| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have h2 : |α * Real.arctan x| ≤ |α| * (Real.pi / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg α)
  exact ⟨Real.exp_le_exp.mpr (by linarith [neg_abs_le (α * Real.arctan x)]),
    Real.exp_le_exp.mpr ((le_abs_self _).trans h2)⟩

private lemma abs_eval_le_sum_abs_coeff_mul_one_add_sq_rpow (P : ℝ[X]) (x : ℝ) :
    |P.eval x| ≤
      (∑ k ∈ range (P.natDegree + 1), |P.coeff k|) * (1 + x ^ 2) ^ ((P.natDegree : ℝ) / 2) := by
  rw [P.eval_eq_sum_range, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkd : (k : ℝ) / 2 ≤ (P.natDegree : ℝ) / 2 := by
    have : (k : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    linarith
  have hx_le : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
  have hpow_le : |x| ^ k ≤ (1 + x ^ 2) ^ ((k : ℝ) / 2) :=
    (pow_le_pow_left₀ (abs_nonneg x) hx_le k).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    (hpow_le.trans (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hkd)) (abs_nonneg _)

/-- Every real polynomial `P` of natural degree `(P.natDegree : ℝ) < 1 - 2 * β` is integrable on
`ℝ` against `romanovskiWeight α β`. -/
theorem integrable_romanovskiWeight_mul_eval (α : ℝ) {β : ℝ} {P : ℝ[X]}
    (hdeg : (P.natDegree : ℝ) < 1 - 2 * β) :
    Integrable (fun x ↦ romanovskiWeight α β x * P.eval x) := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < 2 - 2 * β - (P.natDegree : ℝ) := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hjap : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (β - 1 + (P.natDegree : ℝ) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs,
          show -(2 - 2 * β - (P.natDegree : ℝ)) / 2 = β - 1 + (P.natDegree : ℝ) / 2 by ring])
  set M : ℝ := Real.exp (|α| * (Real.pi / 2)) * ∑ k ∈ range (P.natDegree + 1), |P.coeff k|
  refine (hjap.const_mul M).mono'
    ((continuous_romanovskiWeight α β).mul P.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (romanovskiWeight_pos α β x), romanovskiWeight_def]
  calc (1 + x ^ 2) ^ (β - 1) * Real.exp (α * Real.arctan x) * |P.eval x|
      ≤ (1 + x ^ 2) ^ (β - 1) * Real.exp (|α| * (Real.pi / 2)) *
          ((∑ k ∈ range (P.natDegree + 1), |P.coeff k|) *
            (1 + x ^ 2) ^ ((P.natDegree : ℝ) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (exp_arctan_bounds α x).2 (by positivity))
          (abs_eval_le_sum_abs_coeff_mul_one_add_sq_rpow P x) (abs_nonneg _) (by positivity)
    _ = M * (1 + x ^ 2) ^ (β - 1 + (P.natDegree : ℝ) / 2) := by
        rw [Real.rpow_add (by positivity)]; dsimp only [M]; ring

private lemma exists_abs_eval_ge_lead {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x → (|P.leadingCoeff| / 2) * x ^ P.natDegree ≤ |P.eval x| := by
  set d := P.natDegree; set a := |P.leadingCoeff|
  have ha : 0 < a := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
  set B := ∑ k ∈ range d, |P.coeff k|
  refine ⟨max 1 (2 * B / a + 1), le_max_left _ _, fun x hxR ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hxR; have hx0 : 0 < x := by linarith
  have hxB : B ≤ (a / 2) * x := by
    have := (div_lt_iff₀ ha).mp (lt_of_lt_of_le (lt_add_one (2 * B / a))
      ((le_max_right _ _).trans hxR))
    linarith
  have hsplit : P.eval x = P.leadingCoeff * x ^ d + ∑ k ∈ range d, P.coeff k * x ^ k := by
    rw [P.eval_eq_sum_range, show P.natDegree = d from rfl, sum_range_succ, add_comm]; rfl
  have htail_mul : |∑ k ∈ range d, P.coeff k * x ^ k| * x ≤ B * x ^ d := by
    calc |∑ k ∈ range d, P.coeff k * x ^ k| * x
        ≤ ∑ k ∈ range d, |P.coeff k * x ^ k| * x :=
          (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hx0.le).trans_eq (sum_mul _ _ _)
      _ ≤ ∑ k ∈ range d, |P.coeff k| * x ^ d := Finset.sum_le_sum fun k hk ↦ by
          rw [abs_mul, abs_pow, abs_of_nonneg hx0.le, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (mem_range.mp hk)) (abs_nonneg _)
      _ = B * x ^ d := (sum_mul _ _ _).symm
  have htail : |∑ k ∈ range d, P.coeff k * x ^ k| ≤ (a / 2) * x ^ d :=
    le_of_mul_le_mul_right (htail_mul.trans ((mul_le_mul_of_nonneg_right hxB
      (by positivity)).trans_eq (by ring))) hx0
  have htri := abs_sub_abs_le_abs_sub (P.leadingCoeff * x ^ d) (-(∑ k ∈ range d, P.coeff k * x ^ k))
  rw [sub_neg_eq_add, ← hsplit, abs_neg, abs_mul, abs_pow, abs_of_nonneg hx0.le] at htri
  linarith

/-- Converse non-integrability: if `P ≠ 0` and `1 - 2 * β ≤ (P.natDegree : ℝ)`, then
`x ↦ romanovskiWeight α β x * P.eval x` is not integrable on `ℝ`. -/
theorem not_integrable_romanovskiWeight_mul_eval_of_le (α : ℝ) {β : ℝ} {P : ℝ[X]}
    (hP : P ≠ 0) (hdeg : 1 - 2 * β ≤ (P.natDegree : ℝ)) :
    ¬ Integrable (fun x ↦ romanovskiWeight α β x * P.eval x) := by
  intro hint
  obtain ⟨R, hR1, hpoly_lb⟩ := exists_abs_eval_ge_lead hP
  set d := P.natDegree; set a := |P.leadingCoeff|
  have ha : 0 < a := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
  set c₀ := Real.exp (-(|α| * (Real.pi / 2))) * (a / 2) / 2 ^ (d + 1)
  have hc₀ : 0 < c₀ := by positivity
  have hIoi : IntegrableOn (fun x ↦ c₀ * x ^ (-1 : ℝ)) (Set.Ioi R) := by
    refine hint.norm.integrableOn.mono'
      (((measurable_inv).const_mul c₀).aestronglyMeasurable.congr
        (Eventually.of_forall fun x ↦ by simp [Real.rpow_neg_one])) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxR : R ≤ x := hx.out.le; have hx1 : 1 ≤ x := hR1.trans hxR
    have hx_pos : 0 < x := by linarith
    have hsqrt_le : (1 + x ^ 2) ^ (1 / 2 : ℝ) ≤ 2 * x := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hp1 : (1 + x ^ 2) ^ (((d : ℝ) + 1) / 2) ≤ 2 ^ (d + 1) * x ^ (d + 1) := by
      rw [show (1 + x ^ 2) ^ (((d : ℝ) + 1) / 2) = ((1 + x ^ 2) ^ (1 / 2 : ℝ)) ^ (d + 1) by
        rw [← Real.rpow_natCast _ (d + 1), ← Real.rpow_mul (by positivity), Nat.cast_add,
          Nat.cast_one]; ring_nf]
      exact (pow_le_pow_left₀ (by positivity) hsqrt_le (d + 1)).trans_eq (mul_pow 2 x (d + 1))
    have hrpow_inv : (2 ^ (d + 1) * x ^ (d + 1))⁻¹ ≤ (1 + x ^ 2) ^ (β - 1) :=
      (inv_anti₀ (by positivity) hp1).trans ((Real.rpow_neg (by positivity) _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one,
      abs_of_pos (mul_pos hc₀ (inv_pos.mpr hx_pos)), abs_mul,
      abs_of_pos (romanovskiWeight_pos α β x), romanovskiWeight_def,
      show c₀ * x⁻¹ = (2 ^ (d + 1) * x ^ (d + 1))⁻¹ * Real.exp (-(|α| * (Real.pi / 2))) *
        ((a / 2) * x ^ d) by dsimp only [c₀]; rw [pow_succ x d]; field_simp [hx_pos.ne']]
    exact mul_le_mul
      (mul_le_mul hrpow_inv (exp_arctan_bounds α x).1 (by positivity) (by positivity))
      (hpoly_lb x hxR) (by positivity) (by positivity)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1 : ℝ))
    ((hIoi.const_mul c₀⁻¹).congr (Eventually.of_forall fun x ↦ inv_mul_cancel_left₀ hc₀.ne' _))

/-- Sharp polynomial integrability characterization for `romanovskiWeight α β`: for any nonzero
polynomial `P : ℝ[X]`, `w_{α, β} * P` is integrable on `ℝ` iff `(P.natDegree : ℝ) < 1 - 2 * β`. -/
theorem integrable_romanovskiWeight_mul_eval_iff (α : ℝ) {β : ℝ} {P : ℝ[X]} (hP : P ≠ 0) :
    Integrable (fun x ↦ romanovskiWeight α β x * P.eval x) ↔ (P.natDegree : ℝ) < 1 - 2 * β :=
  ⟨fun h ↦ lt_of_not_ge (fun hge ↦ not_integrable_romanovskiWeight_mul_eval_of_le α hP hge h),
    integrable_romanovskiWeight_mul_eval α⟩

/-- `romanovskiWeight α β` is integrable on `ℝ` whenever `β < 1 / 2`. -/
theorem integrable_romanovskiWeight (α : ℝ) {β : ℝ} (hβ : β < 1 / 2) :
    Integrable (romanovskiWeight α β) := by
  simpa using integrable_romanovskiWeight_mul_eval α (P := 1) (by simp; linarith)

/-- `romanovskiWeight α β` is integrable on `ℝ` if and only if `β < 1 / 2`. -/
theorem integrable_romanovskiWeight_iff (α β : ℝ) :
    Integrable (romanovskiWeight α β) ↔ β < 1 / 2 := by
  simpa only [eval_one, mul_one, natDegree_one, Nat.cast_zero, sub_pos,
    show (2 * β < 1) ↔ β < 1 / 2 by constructor <;> intro h1 <;> linarith] using
    integrable_romanovskiWeight_mul_eval_iff α (β := β) (P := 1) one_ne_zero

/-- Integrability of `romanovskiWeight α β x * R_m(x) * R_n(x)` when `(m : ℝ) + n < 1 - 2 * β`. -/
theorem integrable_romanovskiWeight_mul_romanovskiPoly_mul (α : ℝ) {β : ℝ} {m n : ℕ}
    (hmn : (m : ℝ) + n < 1 - 2 * β) :
    Integrable (fun x ↦
      romanovskiWeight α β x * (romanovskiPoly α β m).eval x * (romanovskiPoly α β n).eval x) := by
  have hcast : ((romanovskiPoly α β m * romanovskiPoly α β n).natDegree : ℝ) ≤ (m : ℝ) + n := by
    exact_mod_cast natDegree_mul_le.trans (add_le_add (natDegree_romanovskiPoly_le α β m)
      (natDegree_romanovskiPoly_le α β n))
  simpa only [eval_mul, ← mul_assoc] using
    integrable_romanovskiWeight_mul_eval α (P := romanovskiPoly α β m * romanovskiPoly α β n)
      (by linarith)

private lemma tendsto_one_add_sq_mul_romanovskiWeight_mul_eval_zero (α : ℝ) {β : ℝ} {S : ℝ[X]}
    (hS : (S.natDegree : ℝ) < -2 * β) :
    Tendsto (fun x ↦ (1 + x ^ 2) * romanovskiWeight α β x * S.eval x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ (1 + x ^ 2) * romanovskiWeight α β x * S.eval x) atBot (𝓝 0) := by
  set p : ℝ := -(β + (S.natDegree : ℝ) / 2); have hp : 0 < p := by dsimp only [p]; linarith
  set C_S : ℝ := Real.exp (|α| * (Real.pi / 2)) * ∑ k ∈ range (S.natDegree + 1), |S.coeff k|
  have hbound : ∀ x : ℝ,
      ‖(1 + x ^ 2) * romanovskiWeight α β x * S.eval x‖ ≤ C_S * (1 + x ^ 2) ^ (-p) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + x ^ 2),
      abs_of_pos (romanovskiWeight_pos α β x), romanovskiWeight_def]
    calc (1 + x ^ 2) * ((1 + x ^ 2) ^ (β - 1) * Real.exp (α * Real.arctan x)) * |S.eval x|
        ≤ (1 + x ^ 2) * ((1 + x ^ 2) ^ (β - 1) * Real.exp (|α| * (Real.pi / 2))) *
            ((∑ k ∈ range (S.natDegree + 1), |S.coeff k|) *
              (1 + x ^ 2) ^ ((S.natDegree : ℝ) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (exp_arctan_bounds α x).2 (by positivity)) (by positivity))
            (abs_eval_le_sum_abs_coeff_mul_one_add_sq_rpow S x) (abs_nonneg _) (by positivity)
      _ = C_S * (((1 + x ^ 2) * (1 + x ^ 2) ^ (β - 1)) * (1 + x ^ 2) ^ ((S.natDegree : ℝ) / 2)) :=
          by dsimp only [C_S]; ring
      _ = C_S * (1 + x ^ 2) ^ (-p) := by
          rw [one_add_sq_mul_rpow_sub_one, ← Real.rpow_add (by positivity)]; congr 2
          dsimp only [p]; ring
  have hquad_top : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hquad_bot : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atBot atTop := by
    rw [show (fun x : ℝ ↦ 1 + x ^ 2) = (fun x : ℝ ↦ 1 + x ^ 2) ∘ Neg.neg by ext; simp]
    exact hquad_top.comp tendsto_neg_atBot_atTop
  exact ⟨squeeze_zero_norm hbound (by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hp).comp hquad_top).const_mul C_S),
    squeeze_zero_norm hbound (by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hp).comp hquad_bot).const_mul C_S)⟩

private lemma natDegree_wronskian_le {P Q : ℝ[X]} {m n : ℕ} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ n) : (P.derivative * Q - P * Q.derivative).natDegree ≤ m + n - 1 := by
  have hstep : ∀ {A B : ℝ[X]} {a b : ℕ}, A.natDegree ≤ a → B.natDegree ≤ b →
      (A.derivative * B).natDegree ≤ a + b - 1 := fun {A B a b} hA hB ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hA), derivative_C, zero_mul,
        natDegree_zero]; exact Nat.zero_le _
    · have := (natDegree_derivative_le A).trans (Nat.sub_le_sub_right hA 1)
      exact natDegree_mul_le.trans (by omega)
  exact (natDegree_sub_le _ _).trans (max_le (hstep hP hQ)
    (mul_comm P Q.derivative ▸ add_comm n m ▸ hstep hQ hP))

/-- **Romanovski's finite orthogonality theorem**: for distinct indices `m ≠ n` satisfying
`(m : ℝ) + n < 1 - 2 * β`, `R_m^{(α, β)}` and `R_n^{(α, β)}` are orthogonal over `ℝ` against
`romanovskiWeight α β`. -/
theorem integral_romanovskiWeight_mul_romanovskiPoly_mul_eq_zero (α : ℝ) {β : ℝ} {m n : ℕ}
    (hmn : m ≠ n) (hdeg : (m : ℝ) + n < 1 - 2 * β) :
    ∫ x : ℝ, romanovskiWeight α β x *
      (romanovskiPoly α β m).eval x * (romanovskiPoly α β n).eval x = 0 := by
  set P := romanovskiPoly α β m; set Q := romanovskiPoly α β n
  set S := P.derivative * Q - P * Q.derivative
  set F : ℝ → ℝ := fun x ↦ (1 + x ^ 2) * romanovskiWeight α β x * S.eval x
  set eigDiff : ℝ := (m : ℝ) * ((m : ℝ) + 2 * β - 1) - (n : ℝ) * ((n : ℝ) + 2 * β - 1)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (eigDiff * (romanovskiWeight α β x * P.eval x * Q.eval x)) x := fun x ↦ by
    have hS : HasDerivAt (fun t ↦ S.eval t)
        (P.derivative.derivative.eval x * Q.eval x -
          P.eval x * Q.derivative.derivative.eval x) x := by
      have hd := S.hasDerivAt x
      have hSd : S.derivative = P.derivative.derivative * Q - P * Q.derivative.derivative := by
        dsimp only [S]; rw [derivative_sub, derivative_mul, derivative_mul]; ring
      rwa [hSd, eval_sub, eval_mul, eval_mul] at hd
    refine ((hasDerivAt_one_add_sq_mul_romanovskiWeight α β x).mul hS).congr_deriv ?_
    have hodeP := congrArg (eval x) (romanovskiPoly_ode α β m)
    have hodeQ := congrArg (eval x) (romanovskiPoly_ode α β n)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
      at hodeP hodeQ
    rw [show S.eval x = P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x by simp [S]]
    dsimp only [P, Q, eigDiff] at hodeP hodeQ ⊢
    linear_combination romanovskiWeight α β x * Q.eval x * hodeP -
      romanovskiWeight α β x * P.eval x * hodeQ
  have hmn_pos : 1 ≤ m + n := by omega
  have hS_deg : (S.natDegree : ℝ) < -2 * β := by
    have h1 : (S.natDegree : ℝ) ≤ ((m + n - 1 : ℕ) : ℝ) := by
      exact_mod_cast natDegree_wronskian_le (natDegree_romanovskiPoly_le α β m)
        (natDegree_romanovskiPoly_le α β n)
    rw [Nat.cast_sub hmn_pos, Nat.cast_add, Nat.cast_one] at h1; linarith
  obtain ⟨htop, hbot⟩ := tendsto_one_add_sq_mul_romanovskiWeight_mul_eval_zero α hS_deg
  have hint_eq := integral_of_hasDerivAt_of_tendsto hderiv
    ((integrable_romanovskiWeight_mul_romanovskiPoly_mul α hdeg).const_mul eigDiff) hbot htop
  rw [sub_self, integral_const_mul] at hint_eq
  have heig_ne : eigDiff ≠ 0 := by
    rw [show eigDiff = ((m : ℝ) - n) * ((m : ℝ) + n + 2 * β - 1) by dsimp only [eigDiff]; ring]
    exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hmn)) (by linarith)
  exact (mul_eq_zero.mp hint_eq).resolve_left heig_ne

/-- Orthogonality of `romanovskiPoly α β n` against every real polynomial `Q` of degree
`Q.natDegree < n` when `(Q.natDegree : ℝ) + n < 1 - 2 * β`. -/
theorem integral_romanovskiWeight_mul_eval_mul_romanovskiPoly_eq_zero (α : ℝ) {β : ℝ} {n : ℕ}
    {Q : ℝ[X]} (hQn : Q.natDegree < n) (hdeg : (Q.natDegree : ℝ) + n < 1 - 2 * β) :
    ∫ x : ℝ, romanovskiWeight α β x * Q.eval x * (romanovskiPoly α β n).eval x = 0 := by
  suffices ∀ d : ℕ, ∀ P : ℝ[X], P.natDegree = d → d < n → (d : ℝ) + n < 1 - 2 * β →
      ∫ x : ℝ, romanovskiWeight α β x * P.eval x * (romanovskiPoly α β n).eval x = 0 from
    this Q.natDegree Q rfl hQn hdeg
  intro d; induction d using Nat.strong_induction_on with
  | ind k ih =>
    intro P hPk hkn hk_int
    by_cases hP0 : P = 0; · simp [hP0]
    have hreg : ∀ j < k, 2 * β + (k : ℝ) - 1 + j ≠ 0 := fun j hj ↦ by
      have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hkn' : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      linarith
    set c := P.coeff k / (romanovskiPoly α β k).coeff k
    set R := P - C c * romanovskiPoly α β k
    have hR_coeff : R.coeff k = 0 := by
      dsimp only [R]
      rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ (coeff_romanovskiPoly_self_ne_zero α β k hreg),
        sub_self]
    have hR_le : R.natDegree ≤ k :=
      natDegree_sub_le_iff_left
        ((natDegree_C_mul_le _ _).trans (natDegree_romanovskiPoly_le α β k)) |>.mpr hPk.le
    have hint_R : ∫ x : ℝ,
        romanovskiWeight α β x * R.eval x * (romanovskiPoly α β n).eval x = 0 := by
      by_cases hR0 : R = 0; · simp [hR0]
      have hR_lt : R.natDegree < k := lt_of_le_of_ne hR_le fun hnd ↦
        leadingCoeff_ne_zero.mpr hR0 (by rw [leadingCoeff, hnd]; exact hR_coeff)
      have hR_cast : (R.natDegree : ℝ) < (k : ℝ) := by exact_mod_cast hR_lt
      exact ih R.natDegree hR_lt R rfl (hR_lt.trans hkn) (by linarith)
    have hintR : Integrable (fun x ↦
        romanovskiWeight α β x * R.eval x * (romanovskiPoly α β n).eval x) := by
      have hcast : ((R * romanovskiPoly α β n).natDegree : ℝ) ≤ (k : ℝ) + n := by
        exact_mod_cast natDegree_mul_le.trans
          (add_le_add hR_le (natDegree_romanovskiPoly_le α β n))
      simpa only [eval_mul, ← mul_assoc] using
        integrable_romanovskiWeight_mul_eval α (P := R * romanovskiPoly α β n) (by linarith)
    have hsplit : (fun x ↦ romanovskiWeight α β x * P.eval x * (romanovskiPoly α β n).eval x) =
        fun x ↦ (romanovskiWeight α β x * R.eval x * (romanovskiPoly α β n).eval x) +
          c * (romanovskiWeight α β x * (romanovskiPoly α β k).eval x *
            (romanovskiPoly α β n).eval x) := by
      ext x; rw [show P = R + C c * romanovskiPoly α β k by simp [R]]
      simp only [eval_add, eval_mul, eval_C]; ring
    rw [hsplit, integral_add hintR
        ((integrable_romanovskiWeight_mul_romanovskiPoly_mul α hk_int).const_mul c),
      integral_const_mul, hint_R,
      integral_romanovskiWeight_mul_romanovskiPoly_mul_eq_zero α hkn.ne hk_int, mul_zero, add_zero]

/-- **Sharpness of the finiteness bound (`n = 0`)**: when `1 / 2 ≤ β` (so `1 - 2 * β ≤ 0`),
`x ↦ romanovskiWeight α β x * ((romanovskiPoly α β 0).eval x) ^ 2` is not integrable on `ℝ`. -/
theorem not_integrable_romanovskiWeight_mul_romanovskiPoly_zero_sq (α : ℝ) {β : ℝ}
    (hβ : 1 / 2 ≤ β) :
    ¬ Integrable (fun x ↦ romanovskiWeight α β x * ((romanovskiPoly α β 0).eval x) ^ 2) := by
  simpa using fun h ↦ not_le.mpr ((integrable_romanovskiWeight_iff α β).mp h) hβ

/-- **Degree-`n` sharpness of the finiteness bound**: whenever
`∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0` and `1 / 2 - (n : ℝ) ≤ β`,
`x ↦ romanovskiWeight α β x * ((romanovskiPoly α β n).eval x) ^ 2` is not integrable on `ℝ`. -/
theorem not_integrable_romanovskiWeight_mul_romanovskiPoly_sq (α : ℝ) {β : ℝ} {n : ℕ}
    (hreg : ∀ k < n, 2 * β + (n : ℝ) - 1 + k ≠ 0) (hβ : 1 / 2 - (n : ℝ) ≤ β) :
    ¬ Integrable (fun x ↦ romanovskiWeight α β x * ((romanovskiPoly α β n).eval x) ^ 2) := by
  have hne : romanovskiPoly α β n ^ 2 ≠ 0 :=
    pow_ne_zero 2 fun hz ↦ coeff_romanovskiPoly_self_ne_zero α β n hreg (by rw [hz, coeff_zero])
  have hle : 1 - 2 * β ≤ ((romanovskiPoly α β n ^ 2).natDegree : ℝ) := by
    rw [natDegree_pow, natDegree_romanovskiPoly α β n hreg, Nat.cast_mul, Nat.cast_ofNat]; linarith
  simpa only [eval_pow] using not_integrable_romanovskiWeight_mul_eval_of_le α hne hle

/-- Ground-state normalization integral at `α = 0, β = 0`: `∫ x, romanovskiWeight 0 0 x = π`. -/
theorem integral_romanovskiWeight_zero_zero : ∫ x : ℝ, romanovskiWeight 0 0 x = Real.pi := by
  rw [show romanovskiWeight 0 0 = fun x : ℝ ↦ (1 + x ^ 2)⁻¹ by
    ext x; rw [romanovskiWeight_def, zero_sub, zero_mul, Real.exp_zero, mul_one, Real.rpow_neg_one],
    integral_univ_inv_one_add_sq]

/-- Skewed Cauchy ground-state integral at `β = 0` for `α ≠ 0`:
`∫ x, romanovskiWeight α 0 x = 2 * Real.sinh (α * Real.pi / 2) / α`. -/
theorem integral_romanovskiWeight_zero_beta {α : ℝ} (hα : α ≠ 0) :
    ∫ x : ℝ, romanovskiWeight α 0 x = 2 * Real.sinh (α * Real.pi / 2) / α := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (α * Real.arctan t) / α)
      (romanovskiWeight α 0 x) x := fun x ↦ by
    refine ((((Real.hasDerivAt_arctan' x).const_mul α).exp).div_const α).congr_deriv ?_
    rw [romanovskiWeight_def, zero_sub, Real.rpow_neg_one]; field_simp [hα]
  have htop : Tendsto (fun t : ℝ ↦ Real.exp (α * Real.arctan t) / α) atTop
      (𝓝 (Real.exp (α * (Real.pi / 2)) / α)) :=
    ((Real.continuous_exp.tendsto _).comp
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul α)).div_const α
  have hbot : Tendsto (fun t : ℝ ↦ Real.exp (α * Real.arctan t) / α) atBot
      (𝓝 (Real.exp (α * -(Real.pi / 2)) / α)) :=
    ((Real.continuous_exp.tendsto _).comp
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).const_mul α)).div_const α
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_romanovskiWeight α (by norm_num))
    hbot htop, Real.sinh_eq, show α * (Real.pi / 2) = α * Real.pi / 2 by ring,
    show α * -(Real.pi / 2) = -(α * Real.pi / 2) by ring]; ring

/-- Concrete non-vacuity witness at `β = -9 / 4` (`1 - 2 * β = 11 / 2`): `R_1` and `R_2` have
exact degrees `1` and `2`, are orthogonal against `w_{α, -9/4}`, and `R_3` is not
square-integrable. -/
theorem romanovskiPoly_finite_orthogonality_witness (α : ℝ) :
    (romanovskiPoly α (-9 / 4) 1).natDegree = 1 ∧ (romanovskiPoly α (-9 / 4) 2).natDegree = 2 ∧
      (∫ x : ℝ, romanovskiWeight α (-9 / 4) x *
        (romanovskiPoly α (-9 / 4) 1).eval x * (romanovskiPoly α (-9 / 4) 2).eval x = 0) ∧
      ¬ Integrable (fun x ↦
        romanovskiWeight α (-9 / 4) x * ((romanovskiPoly α (-9 / 4) 3).eval x) ^ 2) :=
  ⟨natDegree_romanovskiPoly_of_le α (by norm_num), natDegree_romanovskiPoly_of_le α (by norm_num),
    integral_romanovskiWeight_mul_romanovskiPoly_mul_eq_zero α (by decide) (by norm_num),
    not_integrable_romanovskiWeight_mul_romanovskiPoly_sq α
      (fun k hk ↦ by interval_cases k <;> norm_num) (by norm_num)⟩

end RealOrthogonality

end Polynomial
