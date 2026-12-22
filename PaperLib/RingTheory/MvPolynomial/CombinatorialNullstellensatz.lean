module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Lagrange

/-!
# Combinatorial Nullstellensatz (Karasev–Petrov)

This module proves the quantitative Karasev–Petrov Combinatorial Nullstellensatz over arbitrary
fields, together with Lagrange nodal moment identities and concrete positive and
hypothesis-sharpness witnesses (combining with Alon's Combinatorial Nullstellensatz from
`Mathlib.Combinatorics.Nullstellensatz`):

1. **Lagrange nodal denominators and monomial moments**: over an integral domain `R`, nodal
   denominators `∏ c ∈ U.erase α, (α - c)` are nonzero; over a field `K`, for `U.card = d + 1`
   and `k ≤ d`, the monomial moment `∑ α ∈ U, α ^ k / ∏ c ∈ U.erase α, (α - c)` equals `1`
   when `k = d` and `0` when `k < d`.
2. **Karasev–Petrov quantitative Combinatorial Nullstellensatz**: over a field `K` and finite
   variable type `σ`, if `P.totalDegree ≤ ∑ i, d i` and `(U i).card = d i + 1` for all `i : σ`,
   then the coefficient of `∏ i, X i ^ d i` in `P` equals the Lagrange-weighted sum of `P.eval α`
   over the Cartesian grid `Fintype.piFinset U`.
3. **Ternary witness and hypothesis sharpness**: a `ZMod 3` witness realizing both the
   Karasev–Petrov sum and Alon nonvanishing on `{0, 1} × {0, 1}`, and `ℤ`-witnesses showing
   sharpness of both `P.totalDegree ≤ ∑ i, d i` and `d i < (U i).card`.

## Main declarations

* `Lagrange.prod_erase_sub_ne_zero`, `Lagrange.sum_pow_div_prod_sub_eq`.
* `MvPolynomial.coeff_eq_sum_eval_div_prod`.
* `MvPolynomial.karasevPetrov_zmod_three_witness`,
  `MvPolynomial.totalDegree_le_sum_sharpness_witness`,
  `MvPolynomial.lt_card_sharpness_witness`.

## References

* Cosmin Pohoata, Dmitriy Zakharov, *On the trifference problem for linear codes*,
  arXiv:2105.00122 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Lagrange

/-! ### Lagrange nodal denominators and monomial moments -/

/-- For any finite subset `U` and element `α` of an integral domain `R`, the Lagrange nodal
denominator `∏ c ∈ U.erase α, (α - c)` is nonzero. -/
theorem prod_erase_sub_ne_zero {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {U : Finset R} {α : R} :
    ∏ c ∈ U.erase α, (α - c) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hc ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hc).symm

open scoped Polynomial in
/-- For any finite subset `U` of a field `K` of cardinality `d + 1` and any exponent `k ≤ d`,
the Lagrange monomial moment `∑ α ∈ U, α ^ k / ∏ c ∈ U.erase α, (α - c)` equals `1` if `k = d`
and `0` if `k < d`. -/
theorem sum_pow_div_prod_sub_eq {K : Type*} [Field K] [DecidableEq K] {U : Finset K}
    {k d : ℕ} (hU : U.card = d + 1) (hk : k ≤ d) :
    (∑ α ∈ U, α ^ k / ∏ c ∈ U.erase α, (α - c)) = if k = d then (1 : K) else 0 := by
  have hdeg : ((Polynomial.X : K[X]) ^ k).degree < U.card := by
    rw [Polynomial.degree_X_pow, hU]
    exact_mod_cast Nat.lt_succ_of_le hk
  have hcoeff := Lagrange.coeff_eq_sum (s := U) (v := id)
    (P := (Polynomial.X : K[X]) ^ k) Function.injective_id.injOn hdeg
  rw [hU, Nat.add_sub_cancel, Polynomial.coeff_X_pow] at hcoeff
  simpa [Polynomial.eval_pow, Polynomial.eval_X, eq_comm] using hcoeff.symm

end Lagrange

namespace MvPolynomial

/-! ### Karasev–Petrov Combinatorial Nullstellensatz -/

/-- **Karasev–Petrov Quantitative Combinatorial Nullstellensatz**: over a field `K` and a finite
index type `σ`, if `P.totalDegree ≤ ∑ i : σ, d i` and `(U i).card = d i + 1` for every `i : σ`,
then the coefficient of `∏ i, X i ^ d i` in `P` equals the Lagrange-weighted sum of `P.eval α`
over `Fintype.piFinset U`. -/
theorem coeff_eq_sum_eval_div_prod {K σ : Type*} [Field K] [DecidableEq K] [Fintype σ]
    [DecidableEq σ] {P : MvPolynomial σ K} {d : σ → ℕ} (hdeg : P.totalDegree ≤ ∑ i : σ, d i)
    {U : σ → Finset K} (hU : ∀ i : σ, (U i).card = d i + 1) :
    P.coeff (Finsupp.equivFunOnFinite.symm d) =
      ∑ α ∈ Fintype.piFinset U, P.eval α / ∏ i : σ, ∏ c ∈ (U i).erase (α i), (α i - c) := by
  let D : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  let w : σ → K → K := fun i a ↦ ∏ c ∈ (U i).erase a, (a - c)
  have h_eval (α : σ → K) :
      P.eval α / (∏ i : σ, w i (α i)) =
        ∑ e ∈ P.support, P.coeff e * ∏ i : σ, (α i ^ e i / w i (α i)) := by
    conv_lhs => rw [P.as_sum, map_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _he ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← div_eq_mul_inv,
      mul_div_assoc, ← Finset.prod_div_distrib]
  have h_swap :
      (∑ α ∈ Fintype.piFinset U, P.eval α / ∏ i : σ, w i (α i)) =
        ∑ e ∈ P.support, P.coeff e * ∏ i : σ, ∑ a ∈ U i, a ^ e i / w i a := by
    simp_rw [h_eval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _he ↦ ?_
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum U (fun i a ↦ a ^ e i / w i a)]
  rw [show (∑ α ∈ Fintype.piFinset U,
      P.eval α / ∏ i : σ, ∏ c ∈ (U i).erase (α i), (α i - c)) =
      ∑ α ∈ Fintype.piFinset U, P.eval α / ∏ i : σ, w i (α i) from rfl, h_swap]
  have h_term (e : σ →₀ ℕ) (he : e ∈ P.support) :
      P.coeff e * (∏ i : σ, ∑ a ∈ U i, a ^ e i / w i a) =
        if e = D then P.coeff D else 0 := by
    split_ifs with heD
    · subst heD
      have hprod : (∏ i : σ, ∑ a ∈ U i, a ^ D i / w i a) = 1 :=
        Finset.prod_eq_one fun i _hi ↦ by
          have hi_eq : D i = d i := rfl
          simpa [w, hi_eq] using Lagrange.sum_pow_div_prod_sub_eq (hU i) (le_of_eq hi_eq)
      rw [hprod, mul_one]
    · have hsum_le : ∑ i : σ, e i ≤ ∑ i : σ, d i := by
        have h_e : e.sum (fun _ k ↦ k) = ∑ i : σ, e i :=
          Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)
        exact h_e ▸ (le_totalDegree he).trans hdeg
      have hex : ∃ i₀ : σ, e i₀ < d i₀ := by
        by_contra hno
        push Not at hno
        have hlt_false : ∀ i : σ, ¬ (d i < e i) := by
          intro i hlt
          have hsum_lt : ∑ j : σ, d j < ∑ j : σ, e j :=
            Finset.sum_lt_sum (fun j _hj ↦ hno j) ⟨i, Finset.mem_univ i, hlt⟩
          exact (not_lt_of_ge hsum_le) hsum_lt
        have heq : ∀ i : σ, e i = d i := fun i ↦ Nat.le_antisymm (not_lt.mp (hlt_false i)) (hno i)
        exact heD (Finsupp.ext fun i ↦ heq i)
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : ∑ a ∈ U i₀, a ^ e i₀ / w i₀ a = 0 := by
        have hmom := Lagrange.sum_pow_div_prod_sub_eq (hU i₀) (le_of_lt hi₀)
        simpa [w, hi₀.ne] using hmom
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
  rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact notMem_support_iff.mp hmem

/-! ### Concrete positive and hypothesis-sharpness witnesses -/

/-- **Positive `ZMod 3` witness**: for `P = 2 * X 0 * X 1 + X 0 + X 1` in
`MvPolynomial (Fin 2) (ZMod 3)`, `d = fun _ ↦ 1`, and `U = fun _ ↦ {0, 1}`, all grid nodal
denominators are nonzero, both the coefficient of `X 0 * X 1` and the Karasev–Petrov sum equal
`2`, and Alon's nonvanishing conclusion holds on `{0, 1} × {0, 1}`. -/
theorem karasevPetrov_zmod_three_witness :
    let P : MvPolynomial (Fin 2) (ZMod 3) := 2 * X 0 * X 1 + X 0 + X 1
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let U : Fin 2 → Finset (ZMod 3) := fun _ ↦ {0, 1}
    P.totalDegree ≤ ∑ i : Fin 2, d i ∧
      (∀ i : Fin 2, (U i).card = d i + 1) ∧
      P.coeff (Finsupp.equivFunOnFinite.symm d) = 2 ∧
      (∀ α ∈ Fintype.piFinset U, (∏ i : Fin 2, ∏ c ∈ (U i).erase (α i), (α i - c)) ≠ 0) ∧
      (∑ α ∈ Fintype.piFinset U,
        P.eval α / ∏ i : Fin 2, ∏ c ∈ (U i).erase (α i), (α i - c)) = 2 ∧
      (∃ α : Fin 2 → ZMod 3, (∀ i, α i ∈ U i) ∧ P.eval α ≠ 0) := by
  intro P d U
  have hdeg : P.totalDegree ≤ ∑ i : Fin 2, d i := by
    have hsum_d : ∑ i : Fin 2, d i = 2 := by simp [d]
    rw [hsum_d]
    have hmul : ((2 : MvPolynomial (Fin 2) (ZMod 3)) * X 0 * X 1).totalDegree ≤ 2 := by
      refine (totalDegree_mul _ _).trans ?_
      have h20 : ((2 : MvPolynomial (Fin 2) (ZMod 3)) * X 0).totalDegree ≤ 1 := by
        refine (totalDegree_mul _ _).trans ?_
        have hC : (2 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree = 0 := by
          rw [← map_ofNat (C : ZMod 3 →+* MvPolynomial (Fin 2) (ZMod 3)) 2, totalDegree_C]
        rw [hC, totalDegree_X, zero_add]
      rw [totalDegree_X]
      exact Nat.add_le_add_right h20 1
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hmul (by simp)))
      (by simp))
  have hU : ∀ i : Fin 2, (U i).card = d i + 1 := fun i ↦ by
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    simp [U, d, Finset.card_pair h01]
  have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm d) = 2 := by
    have hD : Finsupp.equivFunOnFinite.symm d = Finsupp.single 0 1 + Finsupp.single 1 1 :=
      Finsupp.ext fun i ↦ by fin_cases i <;> simp [d]
    have hm : (2 : MvPolynomial (Fin 2) (ZMod 3)) * X 0 * X 1 =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (2 : ZMod 3) := by
      rw [← map_ofNat (C : ZMod 3 →+* MvPolynomial (Fin 2) (ZMod 3)) 2, X, X, mul_assoc,
        monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
    rw [hD]
    dsimp [P]
    simp [hm, coeff_X]
  have hden : ∀ α ∈ Fintype.piFinset U,
      (∏ i : Fin 2, ∏ c ∈ (U i).erase (α i), (α i - c)) ≠ 0 := fun _ _ ↦
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Lagrange.prod_erase_sub_ne_zero
  have hkp : (∑ α ∈ Fintype.piFinset U,
      P.eval α / ∏ i : Fin 2, ∏ c ∈ (U i).erase (α i), (α i - c)) = 2 := by
    rw [← coeff_eq_sum_eval_div_prod hdeg hU, hcoeff]
  have halon : ∃ α : Fin 2 → ZMod 3, (∀ i, α i ∈ U i) ∧ P.eval α ≠ 0 := by
    have hcoeff_ne : P.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
      rw [hcoeff]
      decide
    have hdeg_eq : P.totalDegree = (Finsupp.equivFunOnFinite.symm d).degree :=
      le_antisymm
        (by
          rw [show (Finsupp.equivFunOnFinite.symm d).degree = ∑ i : Fin 2, d i from
            Finsupp.sum_fintype _ (fun _ k ↦ k) (fun _ ↦ rfl)]
          exact hdeg)
        (le_totalDegree (mem_support_iff.mpr hcoeff_ne))
    refine combinatorial_nullstellensatz_exists_eval_ne_zero P
      (Finsupp.equivFunOnFinite.symm d) hcoeff_ne hdeg_eq U fun i ↦ ?_
    simp [hU i]
  exact ⟨hdeg, hU, hcoeff, hden, hkp, halon⟩

/-- **Degree-bound sharpness witness over `ℤ`**: for `P = X 0 * (X 0 - 1)` in
`MvPolynomial (Fin 1) ℤ`, `d = fun _ ↦ 1`, and `U = fun _ ↦ {0, 1}`, one has `d 0 < (U 0).card`
and `P.coeff (Finsupp.equivFunOnFinite.symm d) = -1 ≠ 0`, yet `P.totalDegree = 2 > 1 = ∑ i, d i`
and `P` vanishes identically on `U 0`, showing `P.totalDegree ≤ ∑ i, d i` is sharp. -/
theorem totalDegree_le_sum_sharpness_witness :
    let P : MvPolynomial (Fin 1) ℤ := X 0 * (X 0 - 1)
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let U : Fin 1 → Finset ℤ := fun _ ↦ {0, 1}
    (∀ i : Fin 1, d i < (U i).card) ∧
      P.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 ∧
      ∑ i : Fin 1, d i < P.totalDegree ∧
      (∀ α : Fin 1 → ℤ, (∀ i, α i ∈ U i) → P.eval α = 0) := by
  intro P d U
  have hU : ∀ i : Fin 1, d i < (U i).card := fun i ↦ by
    have h01 : (0 : ℤ) ≠ 1 := by decide
    simp [U, d, Finset.card_pair h01]
  have hP_eq : P = monomial (Finsupp.single 0 2) (1 : ℤ) - monomial (Finsupp.single 0 1) 1 := by
    dsimp [P]
    rw [mul_sub, mul_one, ← sq, X_pow_eq_monomial, X]
  have hD : Finsupp.equivFunOnFinite.symm d = Finsupp.single 0 1 :=
    Finsupp.ext fun i ↦ by fin_cases i; simp [d]
  have h12 : (Finsupp.single (0 : Fin 1) 1) ≠ Finsupp.single 0 2 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
    rw [hD, hP_eq, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial, coeff_monomial,
      ite_eq_right_iff.mpr (fun h ↦ absurd h h12), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    norm_num
  have hdeg : ∑ i : Fin 1, d i < P.totalDegree := by
    have h2 : Finsupp.single (0 : Fin 1) 2 ∈ P.support := by
      rw [mem_support_iff, hP_eq, AddMonoidAlgebra.coeff_sub, sub_apply,
        coeff_monomial, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h12.symm)]
      norm_num
    have hle := le_totalDegree h2
    simp only [Finsupp.sum_single_index] at hle
    have hsum : ∑ i : Fin 1, d i = 1 := by simp [d]
    omega
  have heval : ∀ α : Fin 1 → ℤ, (∀ i, α i ∈ U i) → P.eval α = 0 := fun α hα ↦ by
    have hα0 := hα 0
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hα0
    rcases hα0 with h | h <;> simp [P, h]
  exact ⟨hU, hcoeff, hdeg, heval⟩

/-- **Cardinality-bound sharpness witness over `ℤ`**: for `P = X 0` in `MvPolynomial (Fin 1) ℤ`,
`d = fun _ ↦ 1`, and `U = fun _ ↦ {0}`, one has `P.totalDegree ≤ ∑ i, d i`,
`P.coeff (Finsupp.equivFunOnFinite.symm d) = 1 ≠ 0`, and `∀ i, (U i).card = d i`, yet `P` vanishes
identically on `U 0`, showing `d i < (U i).card` cannot be weakened to `d i ≤ (U i).card`. -/
theorem lt_card_sharpness_witness :
    let P : MvPolynomial (Fin 1) ℤ := X 0
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let U : Fin 1 → Finset ℤ := fun _ ↦ {0}
    P.totalDegree ≤ ∑ i : Fin 1, d i ∧
      P.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 ∧
      (∀ i : Fin 1, (U i).card = d i) ∧
      (∀ α : Fin 1 → ℤ, (∀ i, α i ∈ U i) → P.eval α = 0) := by
  intro P d U
  have hdeg : P.totalDegree ≤ ∑ i : Fin 1, d i := by
    simp [P, d]
  have hD : Finsupp.equivFunOnFinite.symm d = Finsupp.single 0 1 :=
    Finsupp.ext fun i ↦ by fin_cases i; simp [d]
  have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
    rw [hD]
    simp [P]
  have hcard : ∀ i : Fin 1, (U i).card = d i := fun i ↦ by
    simp [U, d]
  have heval : ∀ α : Fin 1 → ℤ, (∀ i, α i ∈ U i) → P.eval α = 0 := fun α hα ↦ by
    have hα0 := hα 0
    simp only [U, Finset.mem_singleton] at hα0
    simp [P, hα0]
  exact ⟨hdeg, hcoeff, hcard, heval⟩

end MvPolynomial
