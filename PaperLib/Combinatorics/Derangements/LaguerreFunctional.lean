module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Cleared Generalized Laguerre Polynomials and the Pochhammer Linear Functional

This module defines the cleared-denominator generalized Laguerre polynomials
`Polynomial.clearedGenLaguerre R α k` over any commutative ring `R` and the Pochhammer linear
functional `Polynomial.pochhammerEval α` (bundled as `Polynomial.pochhammerEvalLM`) on `R[X]`,
establishes the characteristic-zero field bridge to `Polynomial.genLaguerre`, proves the
Almkvist--Zeilberger polynomial integration-by-parts identity, and computes Gamma-weighted
polynomial integrals on `(0, ∞)` in terms of `Polynomial.pochhammerEval`.

## Main declarations

- `Polynomial.clearedGenLaguerre`, `Polynomial.clearedGenLaguerre_def`,
  `Polynomial.coeff_clearedGenLaguerre`, `Polynomial.clearedGenLaguerre_zero`,
  `Polynomial.clearedGenLaguerre_one`, `Polynomial.map_clearedGenLaguerre`,
  `Polynomial.clearedGenLaguerre_eq_factorial_mul_genLaguerre`: cleared-denominator Laguerre
  polynomials and bridge to `Polynomial.genLaguerre`.
- `Polynomial.pochhammerEval`, `Polynomial.pochhammerEval_def`, `Polynomial.pochhammerEval_zero`,
  `Polynomial.pochhammerEval_add`, `Polynomial.pochhammerEval_monomial`,
  `Polynomial.pochhammerEval_C_mul`, `Polynomial.pochhammerEval_C`,
  `Polynomial.pochhammerEval_one`, `Polynomial.pochhammerEval_X_pow`,
  `Polynomial.pochhammerEval_X`, `Polynomial.pochhammerEval_finsetSum`,
  `Polynomial.pochhammerEval_eq_sum_range`, `Polynomial.pochhammerEval_smul`,
  `Polynomial.pochhammerEvalLM`, `Polynomial.pochhammerEvalLM_apply`,
  `Polynomial.map_pochhammerEval`: Pochhammer evaluation linear functional and functoriality.
- `Polynomial.pochhammerEval_X_mul_derivative_add_sub_eq_zero`: Almkvist--Zeilberger polynomial
  integration-by-parts identity.
- `Polynomial.integrableOn_poly_mul_rpow_sub_one_exp_neg`,
  `Polynomial.integral_poly_mul_rpow_sub_one_exp_neg`,
  `Polynomial.inv_gamma_mul_integral_poly_mul_rpow_sub_one_exp_neg`: Gamma-integral bridge on
  `(0, ∞)` for `0 < α`.

## References

* Shalosh B. Ekhad, Doron Zeilberger, *Efficient Weighted Counting of Multiset Derangements*,
  arXiv:2501.04189 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section ClearedLaguerre

variable (R : Type*) [CommRing R]

/-- Cleared-denominator generalized Laguerre polynomial in `R[X]`. -/
noncomputable def clearedGenLaguerre (α : R) (k : ℕ) : R[X] :=
  ∑ j ∈ range (k + 1),
    C ((-1 : R) ^ j * (k.choose j : R) * (ascPochhammer R (k - j)).eval (α + j + 1)) * X ^ j

/-- Definitional expansion of `Polynomial.clearedGenLaguerre`. -/
theorem clearedGenLaguerre_def (α : R) (k : ℕ) :
    clearedGenLaguerre R α k =
      ∑ j ∈ range (k + 1),
        C ((-1 : R) ^ j * (k.choose j : R) * (ascPochhammer R (k - j)).eval (α + j + 1)) *
          X ^ j :=
  rfl

/-- Closed-form `m`-th coefficient of `clearedGenLaguerre R α k`. -/
@[simp, grind =]
theorem coeff_clearedGenLaguerre (α : R) (k m : ℕ) :
    (clearedGenLaguerre R α k).coeff m =
      if m ≤ k then
        (-1 : R) ^ m * (k.choose m : R) * (ascPochhammer R (k - m)).eval (α + m + 1)
      else 0 := by
  rw [clearedGenLaguerre_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hm : m ≤ k
  · rw [ite_eq_left hm, sum_eq_single m]
    · simp
    · intro j _ hjm; simp [hjm.symm]
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjm : m ≠ j := by have := mem_range.mp hj; omega
    simp [hjm]

/-- The degree-`0` cleared generalized Laguerre polynomial is `1`. -/
@[simp, grind =]
theorem clearedGenLaguerre_zero (α : R) : clearedGenLaguerre R α 0 = 1 := by
  rw [clearedGenLaguerre_def, range_one, sum_singleton]; simp

/-- The degree-`1` cleared generalized Laguerre polynomial is `C (α + 1) - X`. -/
theorem clearedGenLaguerre_one (α : R) : clearedGenLaguerre R α 1 = C (α + 1) - X := by
  rw [clearedGenLaguerre_def, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul, ascPochhammer_one, eval_X, mul_one, Nat.sub_self, pow_one, Nat.choose_self,
    ascPochhammer_zero, eval_one, neg_one_mul, map_neg, map_one]
  ring

end ClearedLaguerre

/-- Functoriality of `clearedGenLaguerre` under commutative ring homomorphisms. -/
@[simp]
theorem map_clearedGenLaguerre {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (α : R) (k : ℕ) :
    (clearedGenLaguerre R α k).map f = clearedGenLaguerre S (f α) k := by
  ext m; rw [coeff_map, coeff_clearedGenLaguerre, coeff_clearedGenLaguerre]
  by_cases hm : m ≤ k
  · have harg : f (α + (m : R) + 1) = f α + (m : S) + 1 := by simp
    rw [ite_eq_left hm, ite_eq_left hm, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
      ← harg, ← eval₂_hom, ← eval_map, ascPochhammer_map]
  · rw [ite_eq_right hm, ite_eq_right hm, map_zero]

/-- Bridge between `clearedGenLaguerre` and `genLaguerre` over a characteristic-zero field `K`. -/
theorem clearedGenLaguerre_eq_factorial_mul_genLaguerre (K : Type*) [Field K] [CharZero K]
    (α : K) (k : ℕ) :
    clearedGenLaguerre K α k = C (k ! : K) * genLaguerre K α k := by
  ext m; rw [coeff_clearedGenLaguerre, coeff_C_mul, coeff_genLaguerre]
  by_cases hm : m ≤ k
  · rw [ite_eq_left hm, ite_eq_left hm]
    have h1 : ((k - m)! : K) * Ring.multichoose (α + (m : K) + 1) (k - m) =
        (ascPochhammer ℕ (k - m)).smeval (α + (m : K) + 1) := by
      simpa [nsmul_eq_mul] using
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + (m : K) + 1) (k - m)
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show α + (m : K) + 1 + ((k - m : ℕ) : K) - 1 = α + (k : K) by
        rw [Nat.cast_sub hm]; ring] at h1
    have hbin : (k.choose m : K) * (m ! : K) * ((k - m)! : K) = (k ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
    have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [← h1, mul_div_assoc', eq_div_iff hm_ne]
    calc (-1 : K) ^ m * (k.choose m : K) *
          (((k - m)! : K) * Ring.choose (α + (k : K)) (k - m)) * (m ! : K)
        = (-1 : K) ^ m * ((k.choose m : K) * (m ! : K) * ((k - m)! : K)) *
            Ring.choose (α + (k : K)) (k - m) := by ring
      _ = (k ! : K) * ((-1 : K) ^ m * Ring.choose (α + (k : K)) (k - m)) := by rw [hbin]; ring
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]

section PochhammerLinearFunctional

variable {R : Type*} [CommSemiring R]

/-- The Pochhammer linear functional on `R[X]`, mapping `X ^ m` to `(ascPochhammer R m).eval α`. -/
noncomputable def pochhammerEval (α : R) (P : R[X]) : R :=
  P.sum fun m c ↦ c * (ascPochhammer R m).eval α

/-- Definitional expansion of `Polynomial.pochhammerEval`. -/
theorem pochhammerEval_def (α : R) (P : R[X]) :
    pochhammerEval α P = P.sum fun m c ↦ c * (ascPochhammer R m).eval α := rfl

/-- `pochhammerEval α` vanishes on `0`. -/
@[simp, grind =]
theorem pochhammerEval_zero (α : R) : pochhammerEval α (0 : R[X]) = 0 := by
  simp [pochhammerEval_def]

/-- `pochhammerEval α` preserves addition. -/
@[simp]
theorem pochhammerEval_add (α : R) (P Q : R[X]) :
    pochhammerEval α (P + Q) = pochhammerEval α P + pochhammerEval α Q :=
  sum_add_index _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- `pochhammerEval α` on a monomial. -/
@[simp]
theorem pochhammerEval_monomial (α : R) (m : ℕ) (c : R) :
    pochhammerEval α (monomial m c) = c * (ascPochhammer R m).eval α :=
  sum_monomial_index _ _ (zero_mul _)

/-- `pochhammerEval α` commutes with left multiplication by `C c`. -/
@[simp]
theorem pochhammerEval_C_mul (α : R) (c : R) (P : R[X]) :
    pochhammerEval α (C c * P) = c * pochhammerEval α P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [mul_add, pochhammerEval_add, pochhammerEval_add, ihP, ihQ, mul_add]
  | monomial m d => rw [C_mul_monomial, pochhammerEval_monomial, pochhammerEval_monomial, mul_assoc]

/-- `pochhammerEval α (C c) = c`. -/
@[simp]
theorem pochhammerEval_C (α c : R) : pochhammerEval α (C c) = c := by
  rw [← monomial_zero_left, pochhammerEval_monomial, ascPochhammer_zero, eval_one, mul_one]

/-- `pochhammerEval α 1 = 1`. -/
@[simp, grind =]
theorem pochhammerEval_one (α : R) : pochhammerEval α (1 : R[X]) = 1 := by
  simpa only [map_one] using pochhammerEval_C α 1

/-- `pochhammerEval α (X ^ m) = (ascPochhammer R m).eval α`. -/
@[simp]
theorem pochhammerEval_X_pow (α : R) (m : ℕ) :
    pochhammerEval α (X ^ m : R[X]) = (ascPochhammer R m).eval α := by
  rw [X_pow_eq_monomial, pochhammerEval_monomial, one_mul]

/-- `pochhammerEval α X = α`. -/
@[simp, grind =]
theorem pochhammerEval_X (α : R) : pochhammerEval α (X : R[X]) = α := by
  simpa only [pow_one, ascPochhammer_one, eval_X] using pochhammerEval_X_pow α 1

/-- `pochhammerEval α` preserves finite sums of polynomials. -/
theorem pochhammerEval_finsetSum {ι : Type*} (s : Finset ι) (α : R) (f : ι → R[X]) :
    pochhammerEval α (∑ i ∈ s, f i) = ∑ i ∈ s, pochhammerEval α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, pochhammerEval_add, ih]

/-- Expansion of `pochhammerEval α P` as a range sum over coefficients of `P`. -/
theorem pochhammerEval_eq_sum_range (α : R) (P : R[X]) :
    pochhammerEval α P =
      ∑ m ∈ range (P.natDegree + 1), P.coeff m * (ascPochhammer R m).eval α := by
  conv_lhs => rw [P.as_sum_range]
  rw [pochhammerEval_finsetSum]
  exact sum_congr rfl fun m _ ↦ pochhammerEval_monomial α m (P.coeff m)

/-- `pochhammerEval α` commutes with scalar multiplication. -/
@[simp]
theorem pochhammerEval_smul {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (α : R) (s : S) (P : R[X]) :
    pochhammerEval α (s • P) = s • pochhammerEval α P := by
  rw [pochhammerEval_eq_sum_range, pochhammerEval_eq_sum_range, Finset.smul_sum,
    sum_subset (range_mono (Nat.succ_le_succ (natDegree_smul_le s P)))]
  · exact sum_congr rfl fun m _ ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, smul_mul_assoc]
  · intro m _ hm
    have hgt : (s • P).natDegree < m := by simp only [mem_range, not_lt] at hm; omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

end PochhammerLinearFunctional

/-- The Pochhammer linear functional bundled as an `R`-linear map `R[X] →ₗ[R] R`. -/
noncomputable def pochhammerEvalLM (R : Type*) [CommSemiring R] (α : R) : R[X] →ₗ[R] R where
  toFun := pochhammerEval α
  map_add' := pochhammerEval_add α
  map_smul' := pochhammerEval_smul α

/-- Evaluation of `pochhammerEvalLM R α` on `P : R[X]`. -/
@[simp]
theorem pochhammerEvalLM_apply {R : Type*} [CommSemiring R] (α : R) (P : R[X]) :
    pochhammerEvalLM R α P = pochhammerEval α P := rfl

/-- Functoriality of `pochhammerEval` under commutative semiring homomorphisms. -/
theorem map_pochhammerEval {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (α : R) (P : R[X]) :
    pochhammerEval (f α) (P.map f) = f (pochhammerEval α P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [Polynomial.map_add, pochhammerEval_add, pochhammerEval_add, map_add, ihP, ihQ]
  | monomial m c =>
    rw [map_monomial, pochhammerEval_monomial, pochhammerEval_monomial, map_mul,
      ← ascPochhammer_map f m, eval_map, eval₂_hom]

/-- **Almkvist--Zeilberger polynomial integration-by-parts identity**:
`pochhammerEval α (X * P.derivative + (C α - X) * P) = 0` over any commutative ring `R`. -/
theorem pochhammerEval_X_mul_derivative_add_sub_eq_zero {R : Type*} [CommRing R]
    (α : R) (P : R[X]) :
    pochhammerEval α (X * P.derivative + (C α - X) * P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [derivative_add, mul_add, mul_add, add_add_add_comm, pochhammerEval_add, ihP, ihQ, add_zero]
  | monomial m c =>
    have hpow : C (m : R) * (X * X ^ (m - 1)) = C (m : R) * X ^ m := by
      cases m with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, ← pow_succ']
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow,
      show X * (C (c * (m : R)) * X ^ (m - 1)) = C c * (C (m : R) * (X * X ^ (m - 1))) by
        rw [map_mul]; ring,
      show (C α - X) * (C c * X ^ m) = C c * (C α * X ^ m - X ^ (m + 1)) by ring,
      ← mul_add, pochhammerEval_C_mul, hpow,
      show C (m : R) * X ^ m + (C α * X ^ m - X ^ (m + 1)) =
        C (α + (m : R)) * X ^ m + C (-1 : R) * X ^ (m + 1) by simp [map_add]; ring,
      pochhammerEval_add, pochhammerEval_C_mul, pochhammerEval_C_mul, pochhammerEval_X_pow,
      pochhammerEval_X_pow, ascPochhammer_succ_eval]
    ring

section GammaIntegral

/-- Every real polynomial is integrable on `(0, ∞)` against `x ^ (α - 1) * Real.exp (-x)`
for `0 < α`. -/
theorem integrableOn_poly_mul_rpow_sub_one_exp_neg {α : ℝ} (hα : 0 < α) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * (x ^ (α - 1) * Real.exp (-x))) (Set.Ioi 0) :=
  integrableOn_poly_mul_laguerreWeight (α := α - 1) (by linarith) P

private lemma integral_pow_mul_rpow_sub_one_exp_neg {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ m * (x ^ (α - 1) * Real.exp (-x)) =
      Real.Gamma α * (ascPochhammer ℝ m).eval α := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := α + m) (r := 1) (by linarith [Nat.cast_nonneg (α := ℝ) m]) one_pos
  rw [div_one, Real.one_rpow, one_mul] at h
  have hΓ := Real.Gamma_add_nat_div_Gamma_eq α (fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]) (n := m)
  rw [div_eq_iff (Real.Gamma_pos_of_pos hα).ne'] at hΓ
  rw [mul_comm, ← hΓ, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [one_mul, show α + (m : ℝ) - 1 = (α - 1) + (m : ℝ) by ring, Real.rpow_add hx,
    Real.rpow_natCast]; ring

/-- **Gamma-integral bridge for `pochhammerEval`**: for `0 < α` and any `P : ℝ[X]`,
`∫ x in Set.Ioi 0, P.eval x * (x ^ (α - 1) * Real.exp (-x)) = Real.Gamma α * pochhammerEval α P`. -/
theorem integral_poly_mul_rpow_sub_one_exp_neg {α : ℝ} (hα : 0 < α) (P : ℝ[X]) :
    ∫ x in Set.Ioi (0 : ℝ), P.eval x * (x ^ (α - 1) * Real.exp (-x)) =
      Real.Gamma α * pochhammerEval α P := by
  have hint : ∀ m ∈ range (P.natDegree + 1), IntegrableOn (fun x : ℝ ↦
      P.coeff m * (x ^ m * (x ^ (α - 1) * Real.exp (-x)))) (Set.Ioi 0) := fun m _ ↦
    ((integrableOn_poly_mul_rpow_sub_one_exp_neg hα (X ^ m)).congr_fun
      (fun x _ ↦ by simp) measurableSet_Ioi).const_mul _
  calc ∫ x in Set.Ioi (0 : ℝ), P.eval x * (x ^ (α - 1) * Real.exp (-x))
      = ∫ x in Set.Ioi (0 : ℝ), ∑ m ∈ range (P.natDegree + 1),
          P.coeff m * (x ^ m * (x ^ (α - 1) * Real.exp (-x))) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          rw [eval_eq_sum_range, sum_mul]; exact sum_congr rfl fun m _ ↦ by ring
    _ = ∑ m ∈ range (P.natDegree + 1), ∫ x in Set.Ioi (0 : ℝ),
          P.coeff m * (x ^ m * (x ^ (α - 1) * Real.exp (-x))) := integral_finsetSum _ hint
    _ = Real.Gamma α * pochhammerEval α P := by
        simp_rw [integral_const_mul, integral_pow_mul_rpow_sub_one_exp_neg hα]
        rw [pochhammerEval_eq_sum_range, mul_sum]; exact sum_congr rfl fun m _ ↦ by ring

/-- Divided Gamma-integral formula recovering `pochhammerEval α P` for `0 < α`. -/
theorem inv_gamma_mul_integral_poly_mul_rpow_sub_one_exp_neg {α : ℝ} (hα : 0 < α) (P : ℝ[X]) :
    (Real.Gamma α)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), P.eval x * (x ^ (α - 1) * Real.exp (-x)) =
      pochhammerEval α P := by
  rw [integral_poly_mul_rpow_sub_one_exp_neg hα P,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hα).ne']

end GammaIntegral

end Polynomial
