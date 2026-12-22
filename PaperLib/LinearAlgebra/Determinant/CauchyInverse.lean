/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Closed-Form Inverses of Cauchy Matrices and Lagrange Leading-Coefficient Identities

Over an arbitrary field `K`, this module develops the explicit closed-form inverse formulas for
Cauchy matrices `Matrix.cauchyMatrix x y` (`(x i + y j)⁻¹`) and difference-denominator Cauchy
matrices `Matrix.cauchySubMatrix x y` (`(x i - y j)⁻¹`), complementing the determinant and
invertibility theory in `PaperLib.LinearAlgebra.Determinant.Cauchy`:

1. **Lagrange leading-coefficient sum identities** (`Lagrange.sum_eval_div_prod_sub_eq_one`,
   `Lagrange.sum_prod_sub_div_eq_one`): for any nonempty finite node set `s` on which `v : ι → K`
   is injective and any monic polynomial `f : K[X]` of degree `#s - 1`, equating leading
   coefficients in `Lagrange.eq_interpolate` yields
   `∑ i ∈ s, f.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) = 1`. Specializing to
   `f = ∏ k ∈ Finset.univ.erase j, (X - C (w k))` over `Fin n` (`0 < n`) gives the classical
   partial-fraction sum identity `∑ i, (∏ k ≠ j, (v i - w k)) / (∏ k ≠ i, (v i - v k)) = 1`.
2. **Closed-form Cauchy inverse** (`Matrix.invCauchyMatrix`, `Matrix.invCauchySubMatrix`):
   for `x y : Fin n → K`, the `(i, j)`-entry of `Matrix.invCauchyMatrix x y` is
   `((∏ k, (x j + y k)) * (∏ k, (x k + y i))) /`
   `((x j + y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *`
   `(∏ k ∈ Finset.univ.erase i, (y i - y k)))`,
   and `Matrix.invCauchySubMatrix x y := Matrix.invCauchyMatrix x (-y)` has `(i, j)`-entry
   `((∏ k, (x j - y k)) * (∏ k, (x k - y i))) /`
   `((x j - y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *`
   `(∏ k ∈ Finset.univ.erase i, (y k - y i)))`.
   Using `Lagrange.eq_interpolate` on `∏ k ∈ Finset.univ.erase r, (C (x k) + X)` evaluated at
   `-x j`, we prove `cauchyMatrix x y * invCauchyMatrix x y = 1`,
   `invCauchyMatrix x y * cauchyMatrix x y = 1`, and `(cauchyMatrix x y)⁻¹ = invCauchyMatrix x y`
   (together with their difference-denominator counterparts `Matrix.inv_cauchySubMatrix`) whenever
   `x` and `y` are injective with nonzero denominators.
3. **Low-order evaluations**: explicit `2 × 2` closed forms over arbitrary fields and `ℚ`.

## Main declarations

* `Lagrange.sum_eval_div_prod_sub_eq_one`, `Lagrange.sum_prod_sub_div_eq_one`
* `Matrix.invCauchyMatrix`, `Matrix.invCauchyMatrix_def`, `Matrix.invCauchyMatrix_apply`,
  `Matrix.invCauchyMatrix_transpose`, `Matrix.invCauchyMatrix_map`
* `Matrix.invCauchySubMatrix`, `Matrix.invCauchySubMatrix_def`, `Matrix.invCauchySubMatrix_apply`,
  `Matrix.invCauchySubMatrix_transpose`, `Matrix.invCauchySubMatrix_map`,
  `Matrix.invCauchySubMatrix_eq_invCauchyMatrix`
* `Matrix.cauchyMatrix_mul_invCauchyMatrix`, `Matrix.invCauchyMatrix_mul_cauchyMatrix`,
  `Matrix.inv_cauchyMatrix`
* `Matrix.cauchySubMatrix_mul_invCauchySubMatrix`, `Matrix.invCauchySubMatrix_mul_cauchySubMatrix`,
  `Matrix.inv_cauchySubMatrix`
* `Matrix.inv_cauchyMatrix_fin_two`, `Matrix.inv_cauchyMatrix_rat_two`,
  `Matrix.inv_cauchySubMatrix_rat_two`

## References

* Qing Liu, *A novel multi-step method for the partial pole assignment in symmetric quadratic
  pencil with time delay*, arXiv:2307.00582 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace Lagrange

section LeadingCoeffSum

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- **Lagrange leading-coefficient sum identity**: for a nonempty finite set `s : Finset ι`,
an injective node family `v : ι → K` on `s`, and any monic polynomial `f : K[X]` of degree
`#s - 1`, the weighted sum of `f (v i)` divided by the nodal products `∏ j ∈ s.erase i, (v i - v j)`
equals `1`. -/
theorem sum_eval_div_prod_sub_eq_one {s : Finset ι} (hs : s.Nonempty) {v : ι → K}
    (hvs : Set.InjOn v s) {f : K[X]} (hmonic : f.Monic) (hdeg : f.natDegree = #s - 1) :
    ∑ i ∈ s, f.eval (v i) / (∏ j ∈ s.erase i, (v i - v j)) = 1 := by
  have hdeg_lt : f.degree < #s := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg, Nat.cast_lt]
    exact Nat.sub_lt hs.card_pos zero_lt_one
  have hinterp : f = Lagrange.interpolate s v fun i ↦ f.eval (v i) :=
    Lagrange.eq_interpolate hvs hdeg_lt
  have hsum_coeff : ∀ t : Finset ι,
      (∑ i ∈ t, C (f.eval (v i)) * Lagrange.basis s v i).coeff (#s - 1) =
        ∑ i ∈ t, (C (f.eval (v i)) * Lagrange.basis s v i).coeff (#s - 1) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hcoeff := congr_arg (fun p : K[X] ↦ p.coeff (#s - 1)) hinterp
  rw [← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, hdeg, Lagrange.interpolate_apply,
    hsum_coeff s] at hcoeff
  refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) hcoeff.symm
  rw [Polynomial.coeff_C_mul, ← Lagrange.natDegree_basis hvs hi, Polynomial.coeff_natDegree,
    Lagrange.leadingCoeff_basis hvs hi, div_eq_mul_inv]

/-- **Lagrange nodal product sum identity**: for `0 < n` and distinct nodes `v : Fin n → K`,
the sum of `(∏ k ∈ Finset.univ.erase j, (v i - w k)) / ∏ k ∈ Finset.univ.erase i, (v i - v k)`
over `i : Fin n` equals `1` for any `w : Fin n → K` and `j : Fin n`. -/
theorem sum_prod_sub_div_eq_one {n : ℕ} (hn : 0 < n) {v : Fin n → K} (hv : Function.Injective v)
    (w : Fin n → K) (j : Fin n) :
    ∑ i : Fin n,
        (∏ k ∈ Finset.univ.erase j, (v i - w k)) / (∏ k ∈ Finset.univ.erase i, (v i - v k)) =
      1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : K[X] := ∏ k ∈ Finset.univ.erase j, (X - C (w k))
  have hmonic : f.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : f.natDegree = #(Finset.univ : Finset (Fin n)) - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hsum := sum_eval_div_prod_sub_eq_one (s := Finset.univ) Finset.univ_nonempty hv.injOn
    hmonic hdeg
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp [f, Polynomial.eval_prod]

end LeadingCoeffSum

end Lagrange

namespace Matrix

section CauchyInverseDefs

variable {K : Type*} [Field K]

/-- Closed-form inverse candidate for the `n × n` Cauchy matrix `cauchyMatrix x y` with entries
`(x i + y j)⁻¹`. -/
def invCauchyMatrix {n : ℕ} (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    ((∏ k : Fin n, (x j + y k)) * (∏ k : Fin n, (x k + y i))) /
      ((x j + y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
        (∏ k ∈ Finset.univ.erase i, (y i - y k)))

/-- Definitional unfolding of `Matrix.invCauchyMatrix`. -/
theorem invCauchyMatrix_def {n : ℕ} (x y : Fin n → K) :
    invCauchyMatrix x y =
      Matrix.of fun i j ↦
        ((∏ k : Fin n, (x j + y k)) * (∏ k : Fin n, (x k + y i))) /
          ((x j + y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
            (∏ k ∈ Finset.univ.erase i, (y i - y k))) :=
  rfl

/-- Entrywise formula for `Matrix.invCauchyMatrix`. -/
@[simp, grind =]
theorem invCauchyMatrix_apply {n : ℕ} (x y : Fin n → K) (i j : Fin n) :
    invCauchyMatrix x y i j =
      ((∏ k : Fin n, (x j + y k)) * (∏ k : Fin n, (x k + y i))) /
        ((x j + y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
          (∏ k ∈ Finset.univ.erase i, (y i - y k))) :=
  rfl

/-- Transposing `Matrix.invCauchyMatrix x y` swaps `x` and `y`. -/
@[simp]
theorem invCauchyMatrix_transpose {n : ℕ} (x y : Fin n → K) :
    (invCauchyMatrix x y)ᵀ = invCauchyMatrix y x := by
  ext i j
  simp only [transpose_apply, invCauchyMatrix_apply]
  have h1 : (∏ k : Fin n, (y j + x k)) = ∏ k : Fin n, (x k + y j) :=
    Finset.prod_congr rfl fun k _ ↦ add_comm _ _
  have h2 : (∏ k : Fin n, (y k + x i)) = ∏ k : Fin n, (x i + y k) :=
    Finset.prod_congr rfl fun k _ ↦ add_comm _ _
  rw [h1, h2, add_comm (y j) (x i)]
  ring

/-- Mapping entries along a field homomorphism commutes with `Matrix.invCauchyMatrix`. -/
theorem invCauchyMatrix_map {L : Type*} [Field L] {n : ℕ} (φ : K →+* L) (x y : Fin n → K) :
    φ.mapMatrix (invCauchyMatrix x y) =
      invCauchyMatrix (fun i ↦ φ (x i)) (fun j ↦ φ (y j)) := by
  ext i j
  simp [invCauchyMatrix_apply]

/-- Closed-form inverse candidate for the `n × n` difference-denominator Cauchy matrix
`cauchySubMatrix x y` with entries `(x i - y j)⁻¹`. -/
def invCauchySubMatrix {n : ℕ} (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    ((∏ k : Fin n, (x j - y k)) * (∏ k : Fin n, (x k - y i))) /
      ((x j - y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
        (∏ k ∈ Finset.univ.erase i, (y k - y i)))

/-- Definitional unfolding of `Matrix.invCauchySubMatrix`. -/
theorem invCauchySubMatrix_def {n : ℕ} (x y : Fin n → K) :
    invCauchySubMatrix x y =
      Matrix.of fun i j ↦
        ((∏ k : Fin n, (x j - y k)) * (∏ k : Fin n, (x k - y i))) /
          ((x j - y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
            (∏ k ∈ Finset.univ.erase i, (y k - y i))) :=
  rfl

/-- Entrywise formula for `Matrix.invCauchySubMatrix`. -/
@[simp, grind =]
theorem invCauchySubMatrix_apply {n : ℕ} (x y : Fin n → K) (i j : Fin n) :
    invCauchySubMatrix x y i j =
      ((∏ k : Fin n, (x j - y k)) * (∏ k : Fin n, (x k - y i))) /
        ((x j - y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
          (∏ k ∈ Finset.univ.erase i, (y k - y i))) :=
  rfl

/-- The difference-denominator Cauchy inverse candidate equals `invCauchyMatrix x (-y)`. -/
theorem invCauchySubMatrix_eq_invCauchyMatrix {n : ℕ} (x y : Fin n → K) :
    invCauchySubMatrix x y = invCauchyMatrix x (-y) := by
  ext i j
  simp only [invCauchySubMatrix_apply, invCauchyMatrix_apply, Pi.neg_apply, ← sub_eq_add_neg]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  ring

/-- Transposing `Matrix.invCauchySubMatrix x y` negates and swaps `x` and `y`. -/
@[simp]
theorem invCauchySubMatrix_transpose {n : ℕ} (x y : Fin n → K) :
    (invCauchySubMatrix x y)ᵀ = invCauchySubMatrix (-y) (-x) := by
  rw [invCauchySubMatrix_eq_invCauchyMatrix, invCauchyMatrix_transpose,
    invCauchySubMatrix_eq_invCauchyMatrix, neg_neg]

/-- Mapping entries along a field homomorphism commutes with `Matrix.invCauchySubMatrix`. -/
theorem invCauchySubMatrix_map {L : Type*} [Field L] {n : ℕ} (φ : K →+* L) (x y : Fin n → K) :
    φ.mapMatrix (invCauchySubMatrix x y) =
      invCauchySubMatrix (fun i ↦ φ (x i)) (fun j ↦ φ (y j)) := by
  ext i j
  simp [invCauchySubMatrix_apply]

end CauchyInverseDefs

section CauchyInverseProofs

variable {K : Type*} [Field K]

private lemma eval_lagrange_basis_neg {n : ℕ} (y : Fin n → K) (i : Fin n) (z : K) :
    (Lagrange.basis (Finset.univ : Finset (Fin n)) y i).eval (-z) =
      (-1 : K) ^ #(Finset.univ.erase i) *
        ∏ k ∈ Finset.univ.erase i, ((z + y k) / (y i - y k)) := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  have hterm : ∀ k ∈ Finset.univ.erase i,
      (Lagrange.basisDivisor (y i) (y k)).eval (-z) = (-1 : K) * ((z + y k) / (y i - y k)) := by
    intro k _
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]

/-- **Right inverse identity for Cauchy matrices**: when `x, y : Fin n → K` are injective and
`x i + y j ≠ 0` for all `i, j`, `cauchyMatrix x y * invCauchyMatrix x y = 1`. -/
theorem cauchyMatrix_mul_invCauchyMatrix {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i + y j ≠ 0) :
    cauchyMatrix x y * invCauchyMatrix x y = 1 := by
  ext r j
  rw [Matrix.mul_apply]
  have hn : 0 < n := Fin.pos r
  have hden_x : (∏ k ∈ Finset.univ.erase j, (x j - x k)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr ?_
    exact fun h ↦ (Finset.ne_of_mem_erase hk).symm (hx h)
  have hden_y : ∀ i : Fin n, (∏ k ∈ Finset.univ.erase i, (y i - y k)) ≠ 0 := by
    intro i
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr ?_
    exact fun h ↦ (Finset.ne_of_mem_erase hk).symm (hy h)
  let P : K[X] := ∏ k ∈ Finset.univ.erase r, (C (x k) + X)
  have hP_deg : P.degree < #(Finset.univ : Finset (Fin n)) := by
    refine lt_of_le_of_lt (Polynomial.degree_prod_le _ _) ?_
    have hle : ∑ k ∈ Finset.univ.erase r, (C (x k) + X).degree ≤
        ∑ _k ∈ Finset.univ.erase r, (1 : WithBot ℕ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [add_comm]
      exact (Polynomial.degree_X_add_C (x k)).le
    refine lt_of_le_of_lt hle ?_
    simp only [Finset.sum_const, Finset.mem_univ, Finset.card_erase_of_mem, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_lt, tsub_lt_self_iff, Order.lt_one_iff,
      and_true]
    exact hn
  have hP_interp := congr_arg (Polynomial.eval (-x j)) (Lagrange.eq_interpolate hy.injOn hP_deg)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hP_interp
  have hP_eval_y : ∀ i : Fin n, P.eval (y i) = ∏ k ∈ Finset.univ.erase r, (x k + y i) := by
    intro i
    simp [P, Polynomial.eval_prod]
  have hP_eval_xj : P.eval (-x j) =
      (-1 : K) ^ (n - 1) * ∏ k ∈ Finset.univ.erase r, (x j - x k) := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hcard : #(Finset.univ.erase r) = n - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring
  have hlag_sum :
      (∑ i : Fin n, (∏ k ∈ Finset.univ.erase r, (x k + y i)) *
          ∏ k ∈ Finset.univ.erase i, ((x j + y k) / (y i - y k))) =
        ∏ k ∈ Finset.univ.erase r, (x j - x k) := by
    have hsign_ne : ((-1 : K) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ hsign_ne
    rw [← hP_eval_xj, hP_interp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP_eval_y i, eval_lagrange_basis_neg y i (x j)]
    have hcard_i : #(Finset.univ.erase i) = n - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    rw [hcard_i]
    ring
  have hterm_eq : ∀ i : Fin n,
      cauchyMatrix x y r i * invCauchyMatrix x y i j =
        (∏ k ∈ Finset.univ.erase j, (x j - x k))⁻¹ *
          ((∏ k ∈ Finset.univ.erase r, (x k + y i)) *
            ∏ k ∈ Finset.univ.erase i, ((x j + y k) / (y i - y k))) := by
    intro i
    simp only [cauchyMatrix_apply, invCauchyMatrix_apply]
    have hprod_r : (∏ k : Fin n, (x k + y i)) =
        (x r + y i) * ∏ k ∈ Finset.univ.erase r, (x k + y i) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ x k + y i) (Finset.mem_univ r)).symm
    have hprod_i : (∏ k : Fin n, (x j + y k)) =
        (x j + y i) * ∏ k ∈ Finset.univ.erase i, (x j + y k) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ x j + y k) (Finset.mem_univ i)).symm
    have h_ri : x r + y i ≠ 0 := hxy r i
    have h_ji : x j + y i ≠ 0 := hxy j i
    have h_dy : (∏ k ∈ Finset.univ.erase i, (y i - y k)) ≠ 0 := hden_y i
    rw [hprod_r, hprod_i, Finset.prod_div_distrib]
    field_simp
  simp_rw [hterm_eq]
  rw [← Finset.mul_sum, hlag_sum]
  by_cases hrj : r = j
  · subst hrj
    rw [Matrix.one_apply_eq, inv_mul_cancel₀ hden_x]
  · rw [Matrix.one_apply_ne hrj]
    have hj_mem : j ∈ Finset.univ.erase r :=
      Finset.mem_erase.mpr ⟨Ne.symm hrj, Finset.mem_univ j⟩
    have hzero : ∏ k ∈ Finset.univ.erase r, (x j - x k) = 0 :=
      Finset.prod_eq_zero hj_mem (sub_self (x j))
    rw [hzero, mul_zero]

/-- **Left inverse identity for Cauchy matrices**: when `x, y : Fin n → K` are injective and
`x i + y j ≠ 0` for all `i, j`, `invCauchyMatrix x y * cauchyMatrix x y = 1`. -/
theorem invCauchyMatrix_mul_cauchyMatrix {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i + y j ≠ 0) :
    invCauchyMatrix x y * cauchyMatrix x y = 1 := by
  rw [← transpose_inj, transpose_mul, transpose_one, cauchyMatrix_transpose,
    invCauchyMatrix_transpose]
  exact cauchyMatrix_mul_invCauchyMatrix hy hx fun i j ↦ add_comm (y i) (x j) ▸ hxy j i

/-- **Closed-form inverse of a Cauchy matrix**: when `x, y : Fin n → K` are injective and
`x i + y j ≠ 0` for all `i, j`, `(cauchyMatrix x y)⁻¹ = invCauchyMatrix x y`. -/
theorem inv_cauchyMatrix {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y)⁻¹ = invCauchyMatrix x y :=
  Matrix.inv_eq_right_inv (cauchyMatrix_mul_invCauchyMatrix hx hy hxy)

/-- **Right inverse identity for difference-denominator Cauchy matrices**: when `x, y : Fin n → K`
are injective and `x i - y j ≠ 0` for all `i, j`,
`cauchySubMatrix x y * invCauchySubMatrix x y = 1`. -/
theorem cauchySubMatrix_mul_invCauchySubMatrix {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) :
    cauchySubMatrix x y * invCauchySubMatrix x y = 1 := by
  rw [cauchySubMatrix_eq_cauchyMatrix, invCauchySubMatrix_eq_invCauchyMatrix]
  exact cauchyMatrix_mul_invCauchyMatrix hx (neg_injective.comp hy) fun i j ↦ by
    simpa [sub_eq_add_neg] using hxy i j

/-- **Left inverse identity for difference-denominator Cauchy matrices**: when `x, y : Fin n → K`
are injective and `x i - y j ≠ 0` for all `i, j`,
`invCauchySubMatrix x y * cauchySubMatrix x y = 1`. -/
theorem invCauchySubMatrix_mul_cauchySubMatrix {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) :
    invCauchySubMatrix x y * cauchySubMatrix x y = 1 := by
  rw [cauchySubMatrix_eq_cauchyMatrix, invCauchySubMatrix_eq_invCauchyMatrix]
  exact invCauchyMatrix_mul_cauchyMatrix hx (neg_injective.comp hy) fun i j ↦ by
    simpa [sub_eq_add_neg] using hxy i j

/-- **Closed-form inverse of a difference-denominator Cauchy matrix**: when `x, y : Fin n → K`
are injective and `x i - y j ≠ 0` for all `i, j`,
`(cauchySubMatrix x y)⁻¹ = invCauchySubMatrix x y`. -/
theorem inv_cauchySubMatrix {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) :
    (cauchySubMatrix x y)⁻¹ = invCauchySubMatrix x y :=
  Matrix.inv_eq_right_inv (cauchySubMatrix_mul_invCauchySubMatrix hx hy hxy)

end CauchyInverseProofs

section CauchyInverseWitnesses

variable {K : Type*} [Field K]

/-- Explicit `2 × 2` closed-form Cauchy inverse over any field `K`. -/
theorem inv_cauchyMatrix_fin_two {x₀ x₁ y₀ y₁ : K}
    (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (h00 : x₀ + y₀ ≠ 0) (h01 : x₀ + y₁ ≠ 0) (h10 : x₁ + y₀ ≠ 0) (h11 : x₁ + y₁ ≠ 0) :
    (cauchyMatrix ![x₀, x₁] ![y₀, y₁])⁻¹ = invCauchyMatrix ![x₀, x₁] ![y₀, y₁] := by
  refine inv_cauchyMatrix ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all

/-- Concrete `2 × 2` Cauchy inverse witness over `ℚ` for `x = ![1, 2]` and `y = ![0, 1]`. -/
theorem inv_cauchyMatrix_rat_two :
    (cauchyMatrix (![1, 2] : Fin 2 → ℚ) ![0, 1])⁻¹ = Matrix.of ![![4, -6], ![-6, 12]] := by
  rw [inv_cauchyMatrix_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [invCauchyMatrix_apply, Fin.prod_univ_two, he0, he1]

/-- Concrete `2 × 2` difference-denominator Cauchy inverse witness over `ℚ` for `x = ![1, 2]` and
`y = ![0, -1]`. -/
theorem inv_cauchySubMatrix_rat_two :
    (cauchySubMatrix (![1, 2] : Fin 2 → ℚ) ![0, -1])⁻¹ = Matrix.of ![![4, -6], ![-6, 12]] := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [inv_cauchySubMatrix]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [invCauchySubMatrix_apply, Fin.prod_univ_two, he0, he1]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num

end CauchyInverseWitnesses

end Matrix
