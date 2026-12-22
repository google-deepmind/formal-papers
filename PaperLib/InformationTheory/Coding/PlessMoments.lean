module

public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Krawtchouk
public import TauCeti.InformationTheory.Coding.Tetracode

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General $q$-ary Pless Power Moments

This module develops the general $q$-ary Pless power-moment identities for arbitrary linear codes
$C \le F^\iota$ over finite fields $F$ of cardinality $q = \lvert F\rvert$, of length
$n = \lvert \iota\rvert$ and dimension $k = \dim_F C$, via the $1 + X$ specialization of the
MacWilliams identity:

1. **Polynomial $1 + X$ identity and general binomial Pless moments**: applying the univariate
   evaluation `MvPolynomial.aeval ![1, 1 + Polynomial.X]` to the MacWilliams identity of
   `C.euclideanDual` gives an exact identity in $\mathbb{Z}[X]$ relating
   $|C^\perp| \sum_{j=0}^n A_j (1 + X)^j$ to $\sum_{w=0}^n B_w (q + (q - 1) X)^{n - w} (-X)^w$.
   Extracting the coefficient of $X^r$ yields the general order-$r$ binomial Pless identity in
   $\mathbb{Z}$ for all $r \in \mathbb{N}$ (including $r > n$), as well as its divided form
   when $r \le k$.
2. **Division-free $q$-ary Pless power moments ($0 \le r \le 3$)**: exact identities in $\mathbb{Z}$
   expressing $q^r \sum_{j=0}^n j^r A_j$ in terms of $q^k$ and the low-order dual weights
   $B_1, \dots, B_r$ for $r = 0, 1, 2, 3$, valid unconditionally for all $n, k \in \mathbb{N}$,
   together with the projective ($B_1 = B_2 = 0$) specialization at order $3$.
3. **Divided $q^{k - r}$ power moments ($1 \le r \le 3$) and binary specialization**: cancelling
   $q^r$ whenever $r \le k$ (naming the general order-$3$ divided identity
   `sum_cube_mul_weightDistribution_of_finrank_ge_three` to avoid colliding with the binary-only
   declaration in `PaperLib.InformationTheory.Coding.BinaryMacWilliams`), plus the $q = 2$
   specialization yielding $\sum_{j=0}^n j^3 A_j = 2^{k-3}(n^2(n + 3) - 6 B_3)$ when $3 \le k$
   and $B_1 = B_2 = 0$.
4. **Full-length, projective, and minimum-distance bridges**: connecting `IsFullLength`,
   `IsProjective`, and lower bounds on `hammingMinDist` of `C.euclideanDual` directly to the
   vanishing conditions $B_1 = 0$ and $B_2 = 0$, and packaging the resulting simplified power
   moments.
5. **Concrete witnesses and sharpness**: verifying all power moments of orders $0$ through $3$ on
   the binary $[4, 3, 2]_2$ and $[5, 4, 2]_2$ even-weight codes, the ternary $[4, 2, 3]_3$
   tetracode, and the ternary $[4, 3, 2]_3$ single-parity-check code, and demonstrating via
   concrete $[4, 3, 1]_2$ codes that neither $B_1 = 0$ nor $B_2 = 0$ can be omitted.

## Main declarations

* `TauCeti.LinearCode.natCard_euclideanDual_mul_eval_one_add_X`,
  `TauCeti.LinearCode.pow_mul_sum_choose_weightDistribution_eq`,
  `TauCeti.LinearCode.sum_choose_weightDistribution_eq_of_le_finrank`.
* `TauCeti.LinearCode.sum_weightDistribution_eq_pow_finrank`,
  `TauCeti.LinearCode.card_mul_sum_mul_weightDistribution`,
  `TauCeti.LinearCode.card_sq_mul_sum_sq_mul_weightDistribution`,
  `TauCeti.LinearCode.card_cube_mul_sum_cube_mul_weightDistribution`,
  `TauCeti.LinearCode.card_cube_mul_sum_cube_mul_weightDistribution_of_dual_eq_zero`.
* `TauCeti.LinearCode.sum_mul_weightDistribution_of_one_le_finrank`,
  `TauCeti.LinearCode.sum_mul_weightDistribution_of_one_le_finrank_of_dual_eq_zero`,
  `TauCeti.LinearCode.sum_sq_mul_weightDistribution_of_two_le_finrank`,
  `TauCeti.LinearCode.sum_sq_mul_weightDistribution_of_two_le_finrank_of_dual_eq_zero`,
  `TauCeti.LinearCode.sum_cube_mul_weightDistribution_of_finrank_ge_three`,
  `TauCeti.LinearCode.sum_cube_mul_weightDistribution_of_three_le_finrank_of_dual_eq_zero`,
  `TauCeti.LinearCode.sum_cube_mul_weightDistribution_binary`.
* `TauCeti.LinearCode.weightDistribution_eq_zero_of_pos_of_lt_hammingMinDist`,
  `TauCeti.LinearCode.weightDistribution_euclideanDual_one_eq_zero_of_isFullLength`,
  `TauCeti.LinearCode.weightDistribution_euclideanDual_one_eq_zero_iff_isFullLength`,
  `TauCeti.LinearCode.weightDistribution_euclideanDual_one_eq_zero_of_two_le_hammingMinDist`,
  `TauCeti.LinearCode.weightDistribution_euclideanDual_le_two_eq_zero_of_isProjective`,
  `TauCeti.LinearCode.weightDistribution_euclideanDual_le_two_eq_zero_iff_isProjective`,
  `TauCeti.LinearCode.weightDistribution_euclideanDual_le_two_eq_zero_of_three_le_hammingMinDist`,
  `TauCeti.LinearCode.sum_mul_weightDistribution_of_isFullLength`,
  `TauCeti.LinearCode.sum_sq_mul_weightDistribution_of_isFullLength`,
  `TauCeti.LinearCode.sum_cube_mul_weightDistribution_of_isProjective`.
* `TauCeti.LinearCode.witness_singleParityCheckCode_fin_four`,
  `TauCeti.LinearCode.witness_singleParityCheckCode_fin_five`,
  `TauCeti.LinearCode.witness_tetracode`,
  `TauCeti.LinearCode.witness_singleParityCheckCode_zmod_three_fin_four`,
  `TauCeti.LinearCode.sharpness_dual_one_ne_zero_fin_four`,
  `TauCeti.LinearCode.sharpness_dual_two_ne_zero_fin_four`.

## References

* Ziling Heng, Dexiang Li, Jiao Du, Fuling Chen, *A family of projective two-weight linear
  codes*, arXiv:2103.13633 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.LinearCode

open Finset TauCeti

/-! ### 1. Polynomial `1 + X` identity and general binomial Pless moments -/

section BinomialMoments

variable {ι F : Type*} [Fintype ι] [Field F] [Finite F] [DecidableEq F]

/-- **Univariate `1 + X` specialization of the MacWilliams identity**: evaluating the MacWilliams
identity of `C.euclideanDual` at `(1, 1 + X)` in `ℤ[X]` relates the dual cardinality times
`∑ j, A_j (1 + X)^j` to `∑ w, B_w (q + (q - 1) X)^(n - w) (-X)^w`. -/
theorem natCard_euclideanDual_mul_eval_one_add_X (C : LinearCode F ι) :
    (Nat.card C.euclideanDual : ℤ) •
        ∑ j ∈ range (Fintype.card ι + 1),
          ((C : Set (ι → F)).weightDistribution j : ℤ) • (1 + Polynomial.X) ^ j =
      ∑ w ∈ range (Fintype.card ι + 1),
        ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) •
            ((Nat.card F : Polynomial ℤ) + ((Nat.card F : ℤ) - 1) • Polynomial.X) ^
              (Fintype.card ι - w) *
          (-Polynomial.X) ^ w := by
  have h := congrArg (MvPolynomial.aeval ![1, (1 + Polynomial.X : Polynomial ℤ)])
    (Submodule.natCard_mul_weightEnumerator_euclideanDual C.euclideanDual)
  rw [Submodule.euclideanDual_euclideanDual, map_mul, map_natCast, Set.weightEnumerator_def] at h
  have hvars : (fun i ↦ MvPolynomial.aeval ![1, (1 + Polynomial.X : Polynomial ℤ)]
      (![MvPolynomial.X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] i)) =
      ![(Nat.card F : Polynomial ℤ) + ((Nat.card F : ℤ) - 1) • Polynomial.X, -Polynomial.X] := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_sub, map_add, map_mul,
        map_natCast, map_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Polynomial.smul_eq_C_mul]
      ring
    · simp
  rw [MvPolynomial.comp_aeval_apply, hvars, Set.weightEnumerator_def] at h
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, Polynomial.algebraMap_eq] at h
  simpa only [Polynomial.smul_eq_C_mul, ← Polynomial.C_eq_natCast, zsmul_eq_mul,
    Int.cast_natCast, smul_mul_assoc] using h

private lemma coeff_neg_X_pow_mul (p : Polynomial ℤ) (w r : ℕ) :
    (p * (-Polynomial.X) ^ w).coeff r =
      if w ≤ r then (-1 : ℤ) ^ w * p.coeff (r - w) else 0 := by
  have hneg : (-Polynomial.X : Polynomial ℤ) ^ w =
      Polynomial.C ((-1 : ℤ) ^ w) * Polynomial.X ^ w := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
  rw [hneg, mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  split_ifs <;> simp

/-- **General order-`r` binomial Pless identity** in `ℤ`, valid for every `r : ℕ` (including
`Fintype.card ι < r`):
`q^r * ∑ j ≤ n, A_j * C(j, r) = q^k * ∑ w ≤ r, (-1)^w * B_w * C(n - w, r - w) * (q - 1)^(r - w)`.
-/
theorem pow_mul_sum_choose_weightDistribution_eq (C : LinearCode F ι) (r : ℕ) :
    (Nat.card F : ℤ) ^ r *
        ∑ j ∈ range (Fintype.card ι + 1),
          ((C : Set (ι → F)).weightDistribution j : ℤ) * (j.choose r : ℤ) =
      (Nat.card F : ℤ) ^ Module.finrank F C *
        ∑ w ∈ range (r + 1),
          (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
            ((Fintype.card ι - w).choose (r - w) : ℤ) * ((Nat.card F : ℤ) - 1) ^ (r - w) := by
  by_cases hr : Fintype.card ι < r
  · have hlhs : ∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution j : ℤ) * (j.choose r : ℤ) = 0 :=
      sum_eq_zero fun j hj ↦ by
        rw [Nat.choose_eq_zero_of_lt ((mem_range.mp hj).trans_le hr), Nat.cast_zero, mul_zero]
    have hrhs : ∑ w ∈ range (r + 1),
        (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
          ((Fintype.card ι - w).choose (r - w) : ℤ) * ((Nat.card F : ℤ) - 1) ^ (r - w) = 0 :=
      sum_eq_zero fun w hw ↦ by
        rcases lt_or_ge (Fintype.card ι) w with hnw | hwn
        · simp [Set.weightDistribution_eq_zero_of_card_lt hnw]
        · have hwlt : Fintype.card ι - w < r - w := by have := mem_range.mp hw; omega
          simp [Nat.choose_eq_zero_of_lt hwlt]
    rw [hlhs, hrhs, mul_zero, mul_zero]
  · have hrn : r ≤ Fintype.card ι := not_lt.mp hr
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff r)
      (natCard_euclideanDual_mul_eval_one_add_X C)
    have hlhs : ((Nat.card C.euclideanDual : ℤ) • ∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution j : ℤ) • (1 + Polynomial.X) ^ j :
          Polynomial ℤ).coeff r =
        (Nat.card C.euclideanDual : ℤ) * ∑ j ∈ range (Fintype.card ι + 1),
          ((C : Set (ι → F)).weightDistribution j : ℤ) * (j.choose r : ℤ) := by
      simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff,
        Polynomial.coeff_one_add_X_pow, smul_eq_mul]
    have hlin : (Nat.card F : Polynomial ℤ) + ((Nat.card F : ℤ) - 1) • Polynomial.X =
        Polynomial.C (Nat.card F : ℤ) + Polynomial.C ((Nat.card F : ℤ) - 1) * Polynomial.X := by
      rw [← Polynomial.C_eq_natCast, Polynomial.smul_eq_C_mul]
    have hrhs : (∑ w ∈ range (Fintype.card ι + 1),
        ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) •
            ((Nat.card F : Polynomial ℤ) + ((Nat.card F : ℤ) - 1) • Polynomial.X) ^
              (Fintype.card ι - w) *
          (-Polynomial.X) ^ w).coeff r =
        ∑ w ∈ range (r + 1),
          (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
            ((Fintype.card ι - w).choose (r - w) : ℤ) *
            (Nat.card F : ℤ) ^ (Fintype.card ι - w - (r - w)) *
            ((Nat.card F : ℤ) - 1) ^ (r - w) := by
      simp only [Polynomial.finsetSum_coeff, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, coeff_neg_X_pow_mul, hlin, coeff_C_add_C_mul_X_pow]
      have hite : ∀ w ∈ range (Fintype.card ι + 1),
          ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
              (if w ≤ r then (-1 : ℤ) ^ w *
                (((Fintype.card ι - w).choose (r - w) : ℤ) *
                  (Nat.card F : ℤ) ^ (Fintype.card ι - w - (r - w)) *
                  ((Nat.card F : ℤ) - 1) ^ (r - w)) else 0) =
            if w ∈ range (r + 1) then
              (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
                ((Fintype.card ι - w).choose (r - w) : ℤ) *
                (Nat.card F : ℤ) ^ (Fintype.card ι - w - (r - w)) *
                ((Nat.card F : ℤ) - 1) ^ (r - w) else 0 := by
        intro w _
        by_cases hw : w ≤ r
        · simp only [hw, ↓reduceIte, mem_range_succ_iff.mpr hw]
          ring
        · have hmem : w ∉ range (r + 1) := by rw [mem_range]; omega
          simp only [hw, ↓reduceIte, hmem, mul_zero]
      rw [sum_congr rfl hite, ← sum_filter]
      refine sum_congr (by ext w; simp only [mem_filter, mem_range]; omega) fun _ _ ↦ rfl
    rw [hlhs, hrhs] at hcoeff
    have hmul := congrArg ((Nat.card F : ℤ) ^ r * ·) hcoeff
    have hcard : (Nat.card F : ℤ) ^ Fintype.card ι =
        (Nat.card C.euclideanDual : ℤ) * (Nat.card F : ℤ) ^ Module.finrank F C := by
      have hprod := Submodule.natCard_mul_natCard_euclideanDual C
      rw [Module.natCard_eq_pow_finrank (K := F) (V := C), mul_comm] at hprod
      exact_mod_cast hprod.symm
    have hpow_r : (Nat.card F : ℤ) ^ r * ∑ w ∈ range (r + 1),
        (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
          ((Fintype.card ι - w).choose (r - w) : ℤ) *
          (Nat.card F : ℤ) ^ (Fintype.card ι - w - (r - w)) *
          ((Nat.card F : ℤ) - 1) ^ (r - w) =
        (Nat.card C.euclideanDual : ℤ) * ((Nat.card F : ℤ) ^ Module.finrank F C *
          ∑ w ∈ range (r + 1),
            (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
              ((Fintype.card ι - w).choose (r - w) : ℤ) * ((Nat.card F : ℤ) - 1) ^ (r - w)) := by
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun w hw ↦ ?_
      have hwle : w ≤ r := mem_range_succ_iff.mp hw
      have hexp : r + (Fintype.card ι - w - (r - w)) = Fintype.card ι := by omega
      calc (Nat.card F : ℤ) ^ r *
            ((-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
              ((Fintype.card ι - w).choose (r - w) : ℤ) *
              (Nat.card F : ℤ) ^ (Fintype.card ι - w - (r - w)) *
              ((Nat.card F : ℤ) - 1) ^ (r - w))
          = (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
              ((Fintype.card ι - w).choose (r - w) : ℤ) *
              ((Nat.card F : ℤ) ^ r * (Nat.card F : ℤ) ^ (Fintype.card ι - w - (r - w))) *
              ((Nat.card F : ℤ) - 1) ^ (r - w) := by ring
        _ = (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
              ((Fintype.card ι - w).choose (r - w) : ℤ) *
              (Nat.card F : ℤ) ^ Fintype.card ι * ((Nat.card F : ℤ) - 1) ^ (r - w) := by
            rw [← pow_add, hexp]
        _ = _ := by rw [hcard]; ring
    have hdual_ne : (Nat.card C.euclideanDual : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    apply mul_left_cancel₀ hdual_ne
    calc (Nat.card C.euclideanDual : ℤ) * ((Nat.card F : ℤ) ^ r *
            ∑ j ∈ range (Fintype.card ι + 1),
              ((C : Set (ι → F)).weightDistribution j : ℤ) * (j.choose r : ℤ))
        = (Nat.card F : ℤ) ^ r * ((Nat.card C.euclideanDual : ℤ) *
            ∑ j ∈ range (Fintype.card ι + 1),
              ((C : Set (ι → F)).weightDistribution j : ℤ) * (j.choose r : ℤ)) := by ring
      _ = (Nat.card C.euclideanDual : ℤ) * ((Nat.card F : ℤ) ^ Module.finrank F C *
            ∑ w ∈ range (r + 1),
              (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
                ((Fintype.card ι - w).choose (r - w) : ℤ) * ((Nat.card F : ℤ) - 1) ^ (r - w)) :=
          hmul.trans hpow_r

private lemma eq_pow_sub_mul_of_pow_mul_eq {q r k : ℕ} (hq : q ≠ 0) (hrk : r ≤ k)
    {lhs rhs : ℤ} (h : (q : ℤ) ^ r * lhs = (q : ℤ) ^ k * rhs) :
    lhs = (q : ℤ) ^ (k - r) * rhs := by
  have hqr : (q : ℤ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hq)
  apply mul_left_cancel₀ hqr
  rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le hrk]

/-- **Divided order-`r` binomial Pless identity**: whenever `r ≤ Module.finrank F C`, dividing
`pow_mul_sum_choose_weightDistribution_eq` by `q^r` yields the exact integer identity with
prefactor `q^(k - r)`. -/
theorem sum_choose_weightDistribution_eq_of_le_finrank (C : LinearCode F ι) {r : ℕ}
    (hr : r ≤ Module.finrank F C) :
    ∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution j : ℤ) * (j.choose r : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - r) *
        ∑ w ∈ range (r + 1),
          (-1 : ℤ) ^ w * ((C.euclideanDual : Set (ι → F)).weightDistribution w : ℤ) *
            ((Fintype.card ι - w).choose (r - w) : ℤ) * ((Nat.card F : ℤ) - 1) ^ (r - w) :=
  eq_pow_sub_mul_of_pow_mul_eq Nat.card_pos.ne' hr
    (pow_mul_sum_choose_weightDistribution_eq C r)

end BinomialMoments

/-! ### 2. Division-free $q$-ary Pless power moments (orders 0 through 3) -/

section DivisionFreeMoments

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m _ => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private lemma six_mul_choose_three_int (m : ℕ) :
    6 * (m.choose 3 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  induction m with
  | zero => simp
  | succ m _ =>
    rw [Nat.choose_succ_succ]; push_cast; have := two_mul_choose_two_int m; linarith

variable {ι F : Type*} [Fintype ι] [Field F] [Finite F] [DecidableEq F]

omit [Finite F] in
private lemma card_sub_one_mul_dual_one (C : LinearCode F ι) :
    ((Fintype.card ι - 1 : ℕ) : ℤ) *
        ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) =
      ((Fintype.card ι : ℤ) - 1) *
        ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) := by
  by_cases hn : Fintype.card ι = 0
  · simp [Set.weightDistribution_eq_zero_of_card_lt (by omega : Fintype.card ι < 1)]
  · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]

omit [Finite F] in
private lemma card_sub_two_mul_dual_two (C : LinearCode F ι) :
    ((Fintype.card ι - 2 : ℕ) : ℤ) *
        ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) =
      ((Fintype.card ι : ℤ) - 2) *
        ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) := by
  by_cases hn : Fintype.card ι < 2
  · simp [Set.weightDistribution_eq_zero_of_card_lt hn]
  · rw [Nat.cast_sub (not_lt.mp hn)]; push_cast; rfl

omit [Finite F] in
private lemma two_mul_choose_two_card_sub_one_mul_dual_one (C : LinearCode F ι) :
    2 * ((Fintype.card ι - 1).choose 2 : ℤ) *
        ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) =
      ((Fintype.card ι : ℤ) - 1) * ((Fintype.card ι : ℤ) - 2) *
        ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) := by
  rw [two_mul_choose_two_int]
  by_cases hn : Fintype.card ι = 0
  · simp [Set.weightDistribution_eq_zero_of_card_lt (by omega : Fintype.card ι < 1)]
  · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]; ring

/-- **Pless power moment of order `0`**: `∑ j ≤ n, A_j = q^k`. -/
theorem sum_weightDistribution_eq_pow_finrank (C : LinearCode F ι) :
    ∑ j ∈ range (Fintype.card ι + 1), (C : Set (ι → F)).weightDistribution j =
      Nat.card F ^ Module.finrank F C :=
  (Set.sum_weightDistribution (Set.toFinite (C : Set (ι → F)))).trans
    (Module.natCard_eq_pow_finrank (K := F) (V := C))

/-- **Division-free $q$-ary Pless power moment of order `1`**:
`q * ∑ j ≤ n, j * A_j = q^k * ((q - 1) * n - B₁)`. -/
theorem card_mul_sum_mul_weightDistribution (C : LinearCode F ι) :
    (Nat.card F : ℤ) *
        ∑ j ∈ range (Fintype.card ι + 1),
          (j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ Module.finrank F C *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) := by
  have h1 := pow_mul_sum_choose_weightDistribution_eq C 1
  simp only [Nat.choose_one_right, pow_one] at h1
  conv_rhs at h1 =>
    rw [sum_range_succ, sum_range_one]
    simp only [pow_zero, one_mul, mul_one, Set.weightDistribution_zero C.euclideanDual.zero_mem,
      Nat.cast_one, tsub_zero, tsub_self, Nat.choose_zero_right, Nat.choose_one_right, pow_one]
  simpa only [mul_comm _ (_ : ℤ)] using h1.trans (by ring)

/-- **Division-free $q$-ary Pless power moment of order `2`**:
`q^2 * ∑ j ≤ n, j^2 * A_j = q^k * ((q - 1) n (q n - n + 1) - (2 q n - 2 n - q + 2) B₁ + 2 B₂)`.
-/
theorem card_sq_mul_sum_sq_mul_weightDistribution (C : LinearCode F ι) :
    (Nat.card F : ℤ) ^ 2 *
        ∑ j ∈ range (Fintype.card ι + 1),
          (j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ Module.finrank F C *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Fintype.card ι : ℤ) + 1) -
          (2 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) - 2 * (Fintype.card ι : ℤ) -
              (Nat.card F : ℤ) + 2) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) +
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) := by
  have h2 := congrArg (2 * ·) (pow_mul_sum_choose_weightDistribution_eq C 2)
  have hlhs : 2 * ((Nat.card F : ℤ) ^ 2 *
      ∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution j : ℤ) * (j.choose 2 : ℤ)) =
      (Nat.card F : ℤ) ^ 2 * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ) -
      (Nat.card F : ℤ) * ((Nat.card F : ℤ) * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ)) := by
    calc _ = (Nat.card F : ℤ) ^ 2 * ∑ j ∈ range (Fintype.card ι + 1),
            ((C : Set (ι → F)).weightDistribution j : ℤ) * (2 * (j.choose 2 : ℤ)) := by
          rw [mul_left_comm, mul_sum]; refine congrArg _ (sum_congr rfl fun j _ ↦ by ring)
      _ = (Nat.card F : ℤ) ^ 2 * ∑ j ∈ range (Fintype.card ι + 1),
            ((j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ) -
              (j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ)) := by
          refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
          rw [two_mul_choose_two_int]; ring
      _ = _ := by rw [sum_sub_distrib, mul_sub]; ring
  rw [hlhs, card_mul_sum_mul_weightDistribution C] at h2
  have hB0 : (-1 : ℤ) ^ (2 : ℕ) = 1 := by norm_num
  have hsub1 : (2 : ℕ) - 1 = 1 := rfl
  conv_rhs at h2 =>
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [pow_zero, one_mul, Set.weightDistribution_zero C.euclideanDual.zero_mem,
      Nat.cast_one, tsub_zero, tsub_self, hsub1, Nat.choose_one_right, Nat.choose_zero_right,
      pow_one, hB0, mul_one]
  have h2' : (Nat.card F : ℤ) ^ 2 *
      ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ Module.finrank F C *
        (2 * ((Fintype.card ι).choose 2 : ℤ) * ((Nat.card F : ℤ) - 1) ^ 2 -
          2 * (((Fintype.card ι - 1 : ℕ) : ℤ) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) *
              ((Nat.card F : ℤ) - 1) +
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) +
      (Nat.card F : ℤ) * ((Nat.card F : ℤ) ^ Module.finrank F C *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) := by
    linarith
  rw [h2', two_mul_choose_two_int, card_sub_one_mul_dual_one]
  ring

/-- **Division-free $q$-ary Pless power moment of order `3`**, expressing
`q^3 * ∑ j ≤ n, j^3 * A_j` in `ℤ` in terms of `q^k`, `n`, `q`, `B₁`, `B₂`, and `B₃`. -/
theorem card_cube_mul_sum_cube_mul_weightDistribution (C : LinearCode F ι) :
    (Nat.card F : ℤ) ^ 3 *
        ∑ j ∈ range (Fintype.card ι + 1),
          (j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ Module.finrank F C *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) ^ 2 * (Fintype.card ι : ℤ) ^ 2 -
              2 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) ^ 2 +
              3 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Nat.card F : ℤ) +
              (Fintype.card ι : ℤ) ^ 2 - 3 * (Fintype.card ι : ℤ) + 2) -
          (3 * ((Nat.card F : ℤ) - 1) ^ 2 * (Fintype.card ι : ℤ) ^ 2 -
              3 * ((Nat.card F : ℤ) - 1) * ((Nat.card F : ℤ) - 3) * (Fintype.card ι : ℤ) +
              (Nat.card F : ℤ) ^ 2 - 6 * (Nat.card F : ℤ) + 6) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) +
          6 * (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) - (Nat.card F : ℤ) + 2) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) -
          6 * ((C.euclideanDual : Set (ι → F)).weightDistribution 3 : ℤ)) := by
  have h3 := congrArg (6 * ·) (pow_mul_sum_choose_weightDistribution_eq C 3)
  have hlhs : 6 * ((Nat.card F : ℤ) ^ 3 *
      ∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → F)).weightDistribution j : ℤ) * (j.choose 3 : ℤ)) =
      (Nat.card F : ℤ) ^ 3 * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) -
      3 * (Nat.card F : ℤ) * ((Nat.card F : ℤ) ^ 2 * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ)) +
      2 * (Nat.card F : ℤ) ^ 2 * ((Nat.card F : ℤ) * ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ)) := by
    calc _ = (Nat.card F : ℤ) ^ 3 * ∑ j ∈ range (Fintype.card ι + 1),
            ((C : Set (ι → F)).weightDistribution j : ℤ) * (6 * (j.choose 3 : ℤ)) := by
          rw [mul_left_comm, mul_sum]; refine congrArg _ (sum_congr rfl fun j _ ↦ by ring)
      _ = (Nat.card F : ℤ) ^ 3 * ∑ j ∈ range (Fintype.card ι + 1),
            ((j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) -
              3 * ((j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ)) +
              2 * ((j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ))) := by
          refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
          rw [six_mul_choose_three_int]; ring
      _ = _ := by
          have hs2 : ∑ j ∈ range (Fintype.card ι + 1),
              3 * ((j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ)) =
              3 * ∑ j ∈ range (Fintype.card ι + 1),
                (j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ) := by rw [← mul_sum]
          have hs1 : ∑ j ∈ range (Fintype.card ι + 1),
              2 * ((j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ)) =
              2 * ∑ j ∈ range (Fintype.card ι + 1),
                (j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ) := by rw [← mul_sum]
          rw [sum_add_distrib, sum_sub_distrib, hs2, hs1]
          ring
  rw [hlhs, card_sq_mul_sum_sq_mul_weightDistribution C,
    card_mul_sum_mul_weightDistribution C] at h3
  have hneg2 : (-1 : ℤ) ^ (2 : ℕ) = 1 := by norm_num
  have hneg3 : (-1 : ℤ) ^ (3 : ℕ) = -1 := by norm_num
  have hsub1 : (3 : ℕ) - 1 = 2 := rfl
  have hsub2 : (3 : ℕ) - 2 = 1 := rfl
  conv_rhs at h3 =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [pow_zero, one_mul, Set.weightDistribution_zero C.euclideanDual.zero_mem,
      Nat.cast_one, tsub_zero, tsub_self, hsub1, hsub2, Nat.choose_one_right,
      Nat.choose_zero_right, pow_one, hneg2, hneg3, mul_one]
  have h3' : (Nat.card F : ℤ) ^ 3 *
      ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ Module.finrank F C *
        (6 * ((Fintype.card ι).choose 3 : ℤ) * ((Nat.card F : ℤ) - 1) ^ 3 -
          3 * (2 * ((Fintype.card ι - 1).choose 2 : ℤ) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) *
              ((Nat.card F : ℤ) - 1) ^ 2 +
          6 * (((Fintype.card ι - 2 : ℕ) : ℤ) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) *
              ((Nat.card F : ℤ) - 1) -
          6 * ((C.euclideanDual : Set (ι → F)).weightDistribution 3 : ℤ)) +
      3 * (Nat.card F : ℤ) * ((Nat.card F : ℤ) ^ Module.finrank F C *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Fintype.card ι : ℤ) + 1) -
          (2 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) - 2 * (Fintype.card ι : ℤ) -
              (Nat.card F : ℤ) + 2) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) +
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ))) -
      2 * (Nat.card F : ℤ) ^ 2 * ((Nat.card F : ℤ) ^ Module.finrank F C *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ))) := by
    linarith
  rw [h3', six_mul_choose_three_int, two_mul_choose_two_card_sub_one_mul_dual_one,
    card_sub_two_mul_dual_two]
  ring

/-- **Division-free $q$-ary Pless power moment of order `3` when `B₁ = 0` and `B₂ = 0`**:
`q^3 * ∑ j ≤ n, j^3 * A_j = q^k * ((q - 1) n (q^2 n^2 - 2 q n^2 + 3 q n - q + n^2 - 3 n + 2)
- 6 B₃)`. -/
theorem card_cube_mul_sum_cube_mul_weightDistribution_of_dual_eq_zero (C : LinearCode F ι)
    (hB1 : (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0)
    (hB2 : (C.euclideanDual : Set (ι → F)).weightDistribution 2 = 0) :
    (Nat.card F : ℤ) ^ 3 *
        ∑ j ∈ range (Fintype.card ι + 1),
          (j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ Module.finrank F C *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) ^ 2 * (Fintype.card ι : ℤ) ^ 2 -
              2 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) ^ 2 +
              3 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Nat.card F : ℤ) +
              (Fintype.card ι : ℤ) ^ 2 - 3 * (Fintype.card ι : ℤ) + 2) -
          6 * ((C.euclideanDual : Set (ι → F)).weightDistribution 3 : ℤ)) := by
  have h := card_cube_mul_sum_cube_mul_weightDistribution C
  rw [hB1, hB2] at h
  simpa using h

end DivisionFreeMoments

/-! ### 3. Divided $q^{k - r}$ Pless power moments and binary specialization -/

section DividedMoments

variable {ι F : Type*} [Fintype ι] [Field F] [Finite F] [DecidableEq F]

/-- **Divided $q$-ary Pless power moment of order `1`** (`1 ≤ k`):
`∑ j ≤ n, j * A_j = q^(k - 1) * ((q - 1) * n - B₁)`. -/
theorem sum_mul_weightDistribution_of_one_le_finrank {C : LinearCode F ι}
    (hk : 1 ≤ Module.finrank F C) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 1) *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) -
          ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ)) := by
  simpa only [pow_one] using eq_pow_sub_mul_of_pow_mul_eq Nat.card_pos.ne' hk
    (by simpa only [pow_one] using card_mul_sum_mul_weightDistribution C)

/-- **Full-length divided $q$-ary Pless power moment of order `1`** (`1 ≤ k`, `B₁ = 0`):
`∑ j ≤ n, j * A_j = q^(k - 1) * (q - 1) * n`. -/
theorem sum_mul_weightDistribution_of_one_le_finrank_of_dual_eq_zero {C : LinearCode F ι}
    (hk : 1 ≤ Module.finrank F C)
    (hB1 : (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 1) *
        ((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) := by
  have h := sum_mul_weightDistribution_of_one_le_finrank hk
  rw [hB1, Nat.cast_zero, sub_zero, ← mul_assoc] at h
  exact h

/-- **Divided $q$-ary Pless power moment of order `2`** (`2 ≤ k`):
`∑ j ≤ n, j^2 * A_j = q^(k - 2) * ((q - 1) n (q n - n + 1) - (2 q n - 2 n - q + 2) B₁ + 2 B₂)`.
-/
theorem sum_sq_mul_weightDistribution_of_two_le_finrank {C : LinearCode F ι}
    (hk : 2 ≤ Module.finrank F C) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 2) *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Fintype.card ι : ℤ) + 1) -
          (2 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) - 2 * (Fintype.card ι : ℤ) -
              (Nat.card F : ℤ) + 2) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) +
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) :=
  eq_pow_sub_mul_of_pow_mul_eq Nat.card_pos.ne' hk
    (card_sq_mul_sum_sq_mul_weightDistribution C)

/-- **Full-length divided $q$-ary Pless power moment of order `2`** (`2 ≤ k`, `B₁ = 0`):
`∑ j ≤ n, j^2 * A_j = q^(k - 2) * ((q - 1) * n * (q * n - n + 1) + 2 * B₂)`. -/
theorem sum_sq_mul_weightDistribution_of_two_le_finrank_of_dual_eq_zero {C : LinearCode F ι}
    (hk : 2 ≤ Module.finrank F C)
    (hB1 : (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 2) *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Fintype.card ι : ℤ) + 1) +
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) := by
  have h := sum_sq_mul_weightDistribution_of_two_le_finrank hk
  rw [hB1, Nat.cast_zero, mul_zero, sub_zero] at h
  exact h

/-- **General divided $q$-ary Pless power moment of order `3`** (`3 ≤ k`).
Named `..._of_finrank_ge_three` to remain disjoint from the binary-only theorem
`TauCeti.sum_cube_mul_weightDistribution_of_three_le_finrank` in
`PaperLib.InformationTheory.Coding.BinaryMacWilliams`. -/
theorem sum_cube_mul_weightDistribution_of_finrank_ge_three {C : LinearCode F ι}
    (hk : 3 ≤ Module.finrank F C) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 3) *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) ^ 2 * (Fintype.card ι : ℤ) ^ 2 -
              2 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) ^ 2 +
              3 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Nat.card F : ℤ) +
              (Fintype.card ι : ℤ) ^ 2 - 3 * (Fintype.card ι : ℤ) + 2) -
          (3 * ((Nat.card F : ℤ) - 1) ^ 2 * (Fintype.card ι : ℤ) ^ 2 -
              3 * ((Nat.card F : ℤ) - 1) * ((Nat.card F : ℤ) - 3) * (Fintype.card ι : ℤ) +
              (Nat.card F : ℤ) ^ 2 - 6 * (Nat.card F : ℤ) + 6) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 1 : ℤ) +
          6 * (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) - (Nat.card F : ℤ) + 2) *
            ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ) -
          6 * ((C.euclideanDual : Set (ι → F)).weightDistribution 3 : ℤ)) :=
  eq_pow_sub_mul_of_pow_mul_eq Nat.card_pos.ne' hk
    (card_cube_mul_sum_cube_mul_weightDistribution C)

/-- **Projective divided $q$-ary Pless power moment of order `3`** (`3 ≤ k`, `B₁ = 0`, `B₂ = 0`):
`∑ j ≤ n, j^3 * A_j = q^(k - 3) * ((q - 1) n (q^2 n^2 - 2 q n^2 + 3 q n - q + n^2 - 3 n + 2)
- 6 B₃)`. -/
theorem sum_cube_mul_weightDistribution_of_three_le_finrank_of_dual_eq_zero {C : LinearCode F ι}
    (hk : 3 ≤ Module.finrank F C)
    (hB1 : (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0)
    (hB2 : (C.euclideanDual : Set (ι → F)).weightDistribution 2 = 0) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 3) *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) ^ 2 * (Fintype.card ι : ℤ) ^ 2 -
              2 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) ^ 2 +
              3 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Nat.card F : ℤ) +
              (Fintype.card ι : ℤ) ^ 2 - 3 * (Fintype.card ι : ℤ) + 2) -
          6 * ((C.euclideanDual : Set (ι → F)).weightDistribution 3 : ℤ)) :=
  eq_pow_sub_mul_of_pow_mul_eq Nat.card_pos.ne' hk
    (card_cube_mul_sum_cube_mul_weightDistribution_of_dual_eq_zero C hB1 hB2)

/-- **Binary (`q = 2`) projective Pless power moment of order `3`** (`Nat.card F = 2`, `3 ≤ k`,
`B₁ = 0`, `B₂ = 0`): `∑ j ≤ n, j^3 * A_j = 2^(k - 3) * (n^2 * (n + 3) - 6 * B₃)`. -/
theorem sum_cube_mul_weightDistribution_binary {C : LinearCode F ι} (hq : Nat.card F = 2)
    (hk : 3 ≤ Module.finrank F C)
    (hB1 : (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0)
    (hB2 : (C.euclideanDual : Set (ι → F)).weightDistribution 2 = 0) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (2 : ℤ) ^ (Module.finrank F C - 3) *
        ((Fintype.card ι : ℤ) ^ 2 * ((Fintype.card ι : ℤ) + 3) -
          6 * ((C.euclideanDual : Set (ι → F)).weightDistribution 3 : ℤ)) := by
  have h := sum_cube_mul_weightDistribution_of_three_le_finrank_of_dual_eq_zero hk hB1 hB2
  rw [hq] at h
  push_cast at h
  rw [h]
  ring

end DividedMoments

/-! ### 4. Full-length, projective, and minimum-distance dual weight-vanishing bridges -/

section DualBridges

section ArbitraryField

variable {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]

/-- Any positive weight strictly below the minimum distance of a linear code occurs with
multiplicity zero. -/
theorem weightDistribution_eq_zero_of_pos_of_lt_hammingMinDist {C : LinearCode F ι} {w : ℕ}
    (hw0 : 0 < w) (hw : w < (C : Set (ι → F)).hammingMinDist) :
    (C : Set (ι → F)).weightDistribution w = 0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine .inl ⟨fun y ↦ ?_⟩
  have hwt := y.property.2
  have hy0 : y.val ≠ 0 := hammingNorm_pos_iff.mp (by omega)
  have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem y.property.1 hy0
  omega

/-- A full-length linear code has `B₁ = 0`. -/
theorem weightDistribution_euclideanDual_one_eq_zero_of_isFullLength {C : LinearCode F ι}
    (hfull : C.IsFullLength) :
    (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine .inl ⟨fun y ↦ ?_⟩
  have hwt := y.property.2
  have hy0 : y.val ≠ 0 := hammingNorm_pos_iff.mp (by omega)
  have h2 := LinearCode.isFullLength_iff_euclideanDual.mp hfull y.val y.property.1 hy0
  omega

/-- If the dual code has minimum distance at least `2`, then `B₁ = 0`. -/
theorem weightDistribution_euclideanDual_one_eq_zero_of_two_le_hammingMinDist
    {C : LinearCode F ι} (hd : 2 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0 :=
  weightDistribution_eq_zero_of_pos_of_lt_hammingMinDist Nat.zero_lt_one (by omega)

/-- A projective linear code has `B₁ = 0` and `B₂ = 0`. -/
theorem weightDistribution_euclideanDual_le_two_eq_zero_of_isProjective {C : LinearCode F ι}
    (hproj : C.IsProjective) :
    (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0 ∧
      (C.euclideanDual : Set (ι → F)).weightDistribution 2 = 0 := by
  refine ⟨weightDistribution_euclideanDual_one_eq_zero_of_isFullLength hproj.isFullLength, ?_⟩
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine .inl ⟨fun y ↦ ?_⟩
  have hwt := y.property.2
  have hy0 : y.val ≠ 0 := hammingNorm_pos_iff.mp (by omega)
  have h3 := LinearCode.isProjective_iff_euclideanDual.mp hproj y.val y.property.1 hy0
  omega

/-- If the dual code has minimum distance at least `3`, then `B₁ = 0` and `B₂ = 0`. -/
theorem weightDistribution_euclideanDual_le_two_eq_zero_of_three_le_hammingMinDist
    {C : LinearCode F ι} (hd : 3 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0 ∧
      (C.euclideanDual : Set (ι → F)).weightDistribution 2 = 0 :=
  ⟨weightDistribution_eq_zero_of_pos_of_lt_hammingMinDist Nat.zero_lt_one (by omega),
    weightDistribution_eq_zero_of_pos_of_lt_hammingMinDist (by omega) (by omega)⟩

end ArbitraryField

section FiniteField

variable {ι F : Type*} [Fintype ι] [Field F] [Finite F] [DecidableEq F]

/-- Over a finite field, `B₁ = 0` iff `C` is full-length. -/
theorem weightDistribution_euclideanDual_one_eq_zero_iff_isFullLength (C : LinearCode F ι) :
    (C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0 ↔ C.IsFullLength := by
  refine ⟨fun hB1 ↦ LinearCode.isFullLength_iff_euclideanDual.mpr fun y hy hy0 ↦ ?_,
    weightDistribution_euclideanDual_one_eq_zero_of_isFullLength⟩
  have hpos := hammingNorm_pos_iff.mpr hy0
  by_contra hlt
  have hwt : hammingNorm y = 1 := by omega
  exact ((Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨y, hy, hwt⟩) hB1

/-- Over a finite field, `B₁ = 0 ∧ B₂ = 0` iff `C` is projective. -/
theorem weightDistribution_euclideanDual_le_two_eq_zero_iff_isProjective (C : LinearCode F ι) :
    ((C.euclideanDual : Set (ι → F)).weightDistribution 1 = 0 ∧
        (C.euclideanDual : Set (ι → F)).weightDistribution 2 = 0) ↔
      C.IsProjective := by
  refine ⟨fun ⟨hB1, hB2⟩ ↦ LinearCode.isProjective_iff_euclideanDual.mpr fun y hy hy0 ↦ ?_,
    weightDistribution_euclideanDual_le_two_eq_zero_of_isProjective⟩
  have h2 := LinearCode.isFullLength_iff_euclideanDual.mp
    ((weightDistribution_euclideanDual_one_eq_zero_iff_isFullLength C).mp hB1) y hy hy0
  by_contra hlt
  have hwt : hammingNorm y = 2 := by omega
  exact ((Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨y, hy, hwt⟩) hB2

/-- Order-`1` Pless power moment for a full-length linear code of dimension `k ≥ 1`. -/
theorem sum_mul_weightDistribution_of_isFullLength {C : LinearCode F ι}
    (hk : 1 ≤ Module.finrank F C) (hfull : C.IsFullLength) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 1) *
        ((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) :=
  sum_mul_weightDistribution_of_one_le_finrank_of_dual_eq_zero hk
    (weightDistribution_euclideanDual_one_eq_zero_of_isFullLength hfull)

/-- Order-`2` Pless power moment for a full-length linear code of dimension `k ≥ 2`. -/
theorem sum_sq_mul_weightDistribution_of_isFullLength {C : LinearCode F ι}
    (hk : 2 ≤ Module.finrank F C) (hfull : C.IsFullLength) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 2 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 2) *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Fintype.card ι : ℤ) + 1) +
          2 * ((C.euclideanDual : Set (ι → F)).weightDistribution 2 : ℤ)) :=
  sum_sq_mul_weightDistribution_of_two_le_finrank_of_dual_eq_zero hk
    (weightDistribution_euclideanDual_one_eq_zero_of_isFullLength hfull)

/-- Order-`3` Pless power moment for a projective linear code of dimension `k ≥ 3`. -/
theorem sum_cube_mul_weightDistribution_of_isProjective {C : LinearCode F ι}
    (hk : 3 ≤ Module.finrank F C) (hproj : C.IsProjective) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (j : ℤ) ^ 3 * ((C : Set (ι → F)).weightDistribution j : ℤ) =
      (Nat.card F : ℤ) ^ (Module.finrank F C - 3) *
        (((Nat.card F : ℤ) - 1) * (Fintype.card ι : ℤ) *
            ((Nat.card F : ℤ) ^ 2 * (Fintype.card ι : ℤ) ^ 2 -
              2 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) ^ 2 +
              3 * (Nat.card F : ℤ) * (Fintype.card ι : ℤ) - (Nat.card F : ℤ) +
              (Fintype.card ι : ℤ) ^ 2 - 3 * (Fintype.card ι : ℤ) + 2) -
          6 * ((C.euclideanDual : Set (ι → F)).weightDistribution 3 : ℤ)) :=
  let ⟨hB1, hB2⟩ := weightDistribution_euclideanDual_le_two_eq_zero_of_isProjective hproj
  sum_cube_mul_weightDistribution_of_three_le_finrank_of_dual_eq_zero hk hB1 hB2

end FiniteField

end DualBridges

/-! ### 5. Concrete `[Nontrivial]` witnesses and hypothesis sharpness -/

section Witnesses

private lemma finrank_singleParityCheckCode {F : Type*} [Field F] [Finite F] {n : ℕ} :
    Module.finrank F (singleParityCheckCode F (Fin n)) = n - 1 := by
  have hcard : Nat.card F ^ Module.finrank F (singleParityCheckCode F (Fin n)) =
      Nat.card F ^ (n - 1) := by
    rw [← Module.natCard_eq_pow_finrank (K := F), natCard_singleParityCheckCode, Fintype.card_fin]
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  exact Nat.pow_right_injective h1 hcard

private lemma weightDistribution_repetitionCode_of_lt {F : Type*} [Field F] [DecidableEq F]
    {n w : ℕ} (hw0 : 0 < w) (hwn : w < n) :
    (repetitionCode F (Fin n) : Set (Fin n → F)).weightDistribution w = 0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine .inl ⟨fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mem_repetitionCode F (Fin n)).mp y.property.1
  have hwt := y.property.2
  rw [← ha, hammingNorm_const] at hwt
  split_ifs at hwt with ha0
  · exact absurd hwt.symm hw0.ne'
  · rw [Fintype.card_fin] at hwt; exact hwn.ne' hwt

/-- Positive `[Nontrivial]` binary witness: the `[4, 3, 2]_2` single-parity-check code is
projective (`B₁ = B₂ = B₃ = 0`) and satisfies the exact Pless power moments of orders `0` through
`3`: `8`, `16`, `40`, and `112`. -/
theorem witness_singleParityCheckCode_fin_four :
    let C : LinearCode (ZMod 2) (Fin 4) := singleParityCheckCode (ZMod 2) (Fin 4)
    Module.finrank (ZMod 2) C = 3 ∧ C.IsProjective ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 1 = 0 ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 2 = 0 ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 3 = 0 ∧
      ∑ j ∈ range 5, (C : Set (Fin 4 → ZMod 2)).weightDistribution j = 8 ∧
      ∑ j ∈ range 5, (j : ℤ) * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 16 ∧
      ∑ j ∈ range 5, (j : ℤ) ^ 2 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 40 ∧
      ∑ j ∈ range 5, (j : ℤ) ^ 3 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 112 := by
  let C : LinearCode (ZMod 2) (Fin 4) := singleParityCheckCode (ZMod 2) (Fin 4)
  have hk : Module.finrank (ZMod 2) C = 3 := finrank_singleParityCheckCode
  have hB1 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 1 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 2) (Fin 4) from
      euclideanDual_singleParityCheckCode (ZMod 2) (Fin 4)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hB2 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 2 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 2) (Fin 4) from
      euclideanDual_singleParityCheckCode (ZMod 2) (Fin 4)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hB3 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 3 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 2) (Fin 4) from
      euclideanDual_singleParityCheckCode (ZMod 2) (Fin 4)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hproj : C.IsProjective :=
    (weightDistribution_euclideanDual_le_two_eq_zero_iff_isProjective C).mp ⟨hB1, hB2⟩
  have hm0 : ∑ j ∈ range 5, (C : Set (Fin 4 → ZMod 2)).weightDistribution j = 8 :=
    (sum_weightDistribution_eq_pow_finrank C).trans (by rw [hk, Nat.card_zmod]; norm_num)
  have hm1 :
      ∑ j ∈ range 5, (j : ℤ) * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 16 :=
    (sum_mul_weightDistribution_of_isFullLength
      (by rw [hk]; decide) hproj.isFullLength).trans (by
        rw [hk, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm2 :
      ∑ j ∈ range 5, (j : ℤ) ^ 2 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 40 :=
    (sum_sq_mul_weightDistribution_of_isFullLength
      (by rw [hk]; decide) hproj.isFullLength).trans (by
        rw [hk, hB2, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm3 :
      ∑ j ∈ range 5, (j : ℤ) ^ 3 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 112 :=
    (sum_cube_mul_weightDistribution_binary (Nat.card_zmod 2) (by rw [hk]) hB1 hB2).trans (by
      rw [hk, hB3, Fintype.card_fin]; norm_num)
  exact ⟨hk, hproj, hB1, hB2, hB3, hm0, hm1, hm2, hm3⟩

/-- Positive `[Nontrivial]` binary witness: the `[5, 4, 2]_2` single-parity-check code has
`B₁ = B₂ = B₃ = 0` and satisfies the exact Pless power moments of orders `0` through `3`:
`16`, `40`, `120`, and `400`. -/
theorem witness_singleParityCheckCode_fin_five :
    let C : LinearCode (ZMod 2) (Fin 5) := singleParityCheckCode (ZMod 2) (Fin 5)
    Module.finrank (ZMod 2) C = 4 ∧
      (C.euclideanDual : Set (Fin 5 → ZMod 2)).weightDistribution 1 = 0 ∧
      (C.euclideanDual : Set (Fin 5 → ZMod 2)).weightDistribution 2 = 0 ∧
      (C.euclideanDual : Set (Fin 5 → ZMod 2)).weightDistribution 3 = 0 ∧
      ∑ j ∈ range 6, (C : Set (Fin 5 → ZMod 2)).weightDistribution j = 16 ∧
      ∑ j ∈ range 6, (j : ℤ) * ((C : Set (Fin 5 → ZMod 2)).weightDistribution j : ℤ) = 40 ∧
      ∑ j ∈ range 6, (j : ℤ) ^ 2 * ((C : Set (Fin 5 → ZMod 2)).weightDistribution j : ℤ) = 120 ∧
      ∑ j ∈ range 6, (j : ℤ) ^ 3 * ((C : Set (Fin 5 → ZMod 2)).weightDistribution j : ℤ) = 400 := by
  let C : LinearCode (ZMod 2) (Fin 5) := singleParityCheckCode (ZMod 2) (Fin 5)
  have hk : Module.finrank (ZMod 2) C = 4 := finrank_singleParityCheckCode
  have hB1 : (C.euclideanDual : Set (Fin 5 → ZMod 2)).weightDistribution 1 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 2) (Fin 5) from
      euclideanDual_singleParityCheckCode (ZMod 2) (Fin 5)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hB2 : (C.euclideanDual : Set (Fin 5 → ZMod 2)).weightDistribution 2 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 2) (Fin 5) from
      euclideanDual_singleParityCheckCode (ZMod 2) (Fin 5)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hB3 : (C.euclideanDual : Set (Fin 5 → ZMod 2)).weightDistribution 3 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 2) (Fin 5) from
      euclideanDual_singleParityCheckCode (ZMod 2) (Fin 5)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hm0 : ∑ j ∈ range 6, (C : Set (Fin 5 → ZMod 2)).weightDistribution j = 16 :=
    (sum_weightDistribution_eq_pow_finrank C).trans (by rw [hk, Nat.card_zmod]; norm_num)
  have hm1 :
      ∑ j ∈ range 6, (j : ℤ) * ((C : Set (Fin 5 → ZMod 2)).weightDistribution j : ℤ) = 40 :=
    (sum_mul_weightDistribution_of_one_le_finrank_of_dual_eq_zero
      (by rw [hk]; decide) hB1).trans (by rw [hk, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm2 :
      ∑ j ∈ range 6, (j : ℤ) ^ 2 * ((C : Set (Fin 5 → ZMod 2)).weightDistribution j : ℤ) = 120 :=
    (sum_sq_mul_weightDistribution_of_two_le_finrank_of_dual_eq_zero
      (by rw [hk]; decide) hB1).trans (by
        rw [hk, hB2, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm3 :
      ∑ j ∈ range 6, (j : ℤ) ^ 3 * ((C : Set (Fin 5 → ZMod 2)).weightDistribution j : ℤ) = 400 :=
    (sum_cube_mul_weightDistribution_binary
      (Nat.card_zmod 2) (by rw [hk]; decide) hB1 hB2).trans (by
        rw [hk, hB3, Fintype.card_fin]; norm_num)
  exact ⟨hk, hB1, hB2, hB3, hm0, hm1, hm2, hm3⟩

/-- Positive `[Nontrivial]` ternary witness: the self-dual `[4, 2, 3]_3` tetracode has
`B₁ = B₂ = 0`, `B₃ = 8`, divided moments `9`, `24`, `72` at orders `0, 1, 2`, and division-free
order-`3` identity `27 * 216 = 5832`. -/
theorem witness_tetracode :
    Module.finrank (ZMod 3) tetracode = 2 ∧ tetracode.IsProjective ∧
      (tetracode.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 1 = 0 ∧
      (tetracode.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 2 = 0 ∧
      (tetracode.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 3 = 8 ∧
      ∑ j ∈ range 5, (tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j = 9 ∧
      ∑ j ∈ range 5, (j : ℤ) * ((tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 24 ∧
      ∑ j ∈ range 5,
        (j : ℤ) ^ 2 * ((tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 72 ∧
      (3 : ℤ) ^ 3 * ∑ j ∈ range 5,
        (j : ℤ) ^ 3 * ((tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 5832 := by
  have hB1 : (tetracode.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 1 = 0 := by
    simp [euclideanDual_tetracode, weightDistribution_tetracode]
  have hB2 : (tetracode.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 2 = 0 := by
    simp [euclideanDual_tetracode, weightDistribution_tetracode]
  have hB3 : (tetracode.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 3 = 8 := by
    simp [euclideanDual_tetracode, weightDistribution_tetracode]
  have hproj : tetracode.IsProjective :=
    (weightDistribution_euclideanDual_le_two_eq_zero_iff_isProjective tetracode).mp ⟨hB1, hB2⟩
  have hm0 : ∑ j ∈ range 5, (tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j = 9 :=
    (sum_weightDistribution_eq_pow_finrank tetracode).trans (by
      rw [finrank_tetracode, Nat.card_zmod]; norm_num)
  have hm1 :
      ∑ j ∈ range 5, (j : ℤ) * ((tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) =
        24 :=
    (sum_mul_weightDistribution_of_isFullLength
      (by rw [finrank_tetracode]; decide) hproj.isFullLength).trans (by
        rw [finrank_tetracode, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm2 :
      ∑ j ∈ range 5,
          (j : ℤ) ^ 2 * ((tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 72 :=
    (sum_sq_mul_weightDistribution_of_isFullLength
      (by rw [finrank_tetracode]) hproj.isFullLength).trans (by
        rw [finrank_tetracode, hB2, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm3 : (3 : ℤ) ^ 3 * ∑ j ∈ range 5,
      (j : ℤ) ^ 3 * ((tetracode : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 5832 := by
    simpa only [Nat.card_zmod, Fintype.card_fin, Nat.reduceAdd, Nat.cast_ofNat] using
      (card_cube_mul_sum_cube_mul_weightDistribution_of_dual_eq_zero
        tetracode hB1 hB2).trans (by
          rw [finrank_tetracode, hB3, Nat.card_zmod, Fintype.card_fin]; norm_num)
  exact ⟨finrank_tetracode, hproj, hB1, hB2, hB3, hm0, hm1, hm2, hm3⟩

/-- Positive `[Nontrivial]` ternary witness with `k ≥ 3`: the `[4, 3, 2]_3` single-parity-check
code is projective (`B₁ = B₂ = B₃ = 0`) and satisfies the divided ternary Pless power moments
of orders `0` through `3`: `27`, `72`, `216`, and `696`. -/
theorem witness_singleParityCheckCode_zmod_three_fin_four :
    let C : LinearCode (ZMod 3) (Fin 4) := singleParityCheckCode (ZMod 3) (Fin 4)
    Module.finrank (ZMod 3) C = 3 ∧ C.IsProjective ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 1 = 0 ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 2 = 0 ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 3 = 0 ∧
      ∑ j ∈ range 5, (C : Set (Fin 4 → ZMod 3)).weightDistribution j = 27 ∧
      ∑ j ∈ range 5, (j : ℤ) * ((C : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 72 ∧
      ∑ j ∈ range 5, (j : ℤ) ^ 2 * ((C : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 216 ∧
      ∑ j ∈ range 5, (j : ℤ) ^ 3 * ((C : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 696 := by
  let C : LinearCode (ZMod 3) (Fin 4) := singleParityCheckCode (ZMod 3) (Fin 4)
  have hk : Module.finrank (ZMod 3) C = 3 := finrank_singleParityCheckCode
  have hB1 : (C.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 1 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 3) (Fin 4) from
      euclideanDual_singleParityCheckCode (ZMod 3) (Fin 4)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hB2 : (C.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 2 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 3) (Fin 4) from
      euclideanDual_singleParityCheckCode (ZMod 3) (Fin 4)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hB3 : (C.euclideanDual : Set (Fin 4 → ZMod 3)).weightDistribution 3 = 0 := by
    rw [show C.euclideanDual = repetitionCode (ZMod 3) (Fin 4) from
      euclideanDual_singleParityCheckCode (ZMod 3) (Fin 4)]
    exact weightDistribution_repetitionCode_of_lt (by decide) (by decide)
  have hproj : C.IsProjective :=
    (weightDistribution_euclideanDual_le_two_eq_zero_iff_isProjective C).mp ⟨hB1, hB2⟩
  have hm0 : ∑ j ∈ range 5, (C : Set (Fin 4 → ZMod 3)).weightDistribution j = 27 :=
    (sum_weightDistribution_eq_pow_finrank C).trans (by rw [hk, Nat.card_zmod]; norm_num)
  have hm1 :
      ∑ j ∈ range 5, (j : ℤ) * ((C : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 72 :=
    (sum_mul_weightDistribution_of_isFullLength
      (by rw [hk]; decide) hproj.isFullLength).trans (by
        rw [hk, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm2 :
      ∑ j ∈ range 5, (j : ℤ) ^ 2 * ((C : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 216 :=
    (sum_sq_mul_weightDistribution_of_isFullLength
      (by rw [hk]; decide) hproj.isFullLength).trans (by
        rw [hk, hB2, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm3 :
      ∑ j ∈ range 5, (j : ℤ) ^ 3 * ((C : Set (Fin 4 → ZMod 3)).weightDistribution j : ℤ) = 696 :=
    (sum_cube_mul_weightDistribution_of_isProjective (by rw [hk]) hproj).trans (by
      rw [hk, hB3, Nat.card_zmod, Fintype.card_fin]; norm_num)
  exact ⟨hk, hproj, hB1, hB2, hB3, hm0, hm1, hm2, hm3⟩

private lemma weightDistribution_ker_proj_three_fin_four (w : ℕ) :
    ((LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 3) :
        LinearCode (ZMod 2) (Fin 4)) : Set (Fin 4 → ZMod 2)).weightDistribution w =
      (univ.filter fun x : Fin 4 → ZMod 2 ↦ x 3 = 0 ∧ hammingNorm x = w).card := by
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
  congr 1; ext x
  simp only [mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.proj_apply, mem_univ, true_and]

/-- Sharpness witness for `B₁ = 0`: the `[4, 3, 1]_2` code `{x | x 3 = 0}` has dimension `3`,
`B₁ = 1 ≠ 0`, and strictly smaller power moments (`12 ≠ 16`, `24 ≠ 40`, `54 ≠ 112`) than the
`B₁ = 0` formulas at orders `1`, `2`, and `3`, while satisfying the general Pless moments. -/
theorem sharpness_dual_one_ne_zero_fin_four :
    let C : LinearCode (ZMod 2) (Fin 4) :=
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 3)
    Module.finrank (ZMod 2) C = 3 ∧ ¬ C.IsFullLength ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 1 = 1 ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 2 = 0 ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 3 = 0 ∧
      ∑ j ∈ range 5, (j : ℤ) * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 12 ∧
      ∑ j ∈ range 5, (j : ℤ) ^ 2 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 24 ∧
      ∑ j ∈ range 5, (j : ℤ) ^ 3 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 54 := by
  let C : LinearCode (ZMod 2) (Fin 4) :=
    LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 3)
  have h0 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 0 = 1 := by
    rw [weightDistribution_ker_proj_three_fin_four]; decide
  have h1 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 1 = 3 := by
    rw [weightDistribution_ker_proj_three_fin_four]; decide
  have h2 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 2 = 3 := by
    rw [weightDistribution_ker_proj_three_fin_four]; decide
  have h3 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 3 = 1 := by
    rw [weightDistribution_ker_proj_three_fin_four]; decide
  have h4 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 4 = 0 := by
    rw [weightDistribution_ker_proj_three_fin_four]; decide
  have hk : Module.finrank (ZMod 2) C = 3 := by
    have hsum := sum_weightDistribution_eq_pow_finrank C
    rw [Fintype.card_fin, show range 5 = {0, 1, 2, 3, 4} from rfl,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton] at hsum
    change _ = _ at hsum
    rw [h0, h1, h2, h3, h4, Nat.card_zmod] at hsum
    exact (Nat.pow_right_injective (by decide : 1 < 2) (by omega)).symm
  have hnotfull : ¬ C.IsFullLength := fun hfull ↦ by
    obtain ⟨c, hc, hc3⟩ := (LinearCode.isFullLength_iff.mp hfull) 3
    exact hc3 (by simpa [C] using hc)
  have hdual_filter (w : ℕ) : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution w =
      (univ.filter fun y : Fin 4 → ZMod 2 ↦
        (∀ x : Fin 4 → ZMod 2, x 3 = 0 → x ⬝ᵥ y = 0) ∧ hammingNorm y = w).card := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    congr 1; ext y
    simp only [C, mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe, Submodule.mem_euclideanDual,
      LinearMap.mem_ker, LinearMap.proj_apply, mem_univ, true_and]
  have hB1 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 1 = 1 := by
    rw [hdual_filter]; decide
  have hB2 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 2 = 0 := by
    rw [hdual_filter]; decide
  have hB3 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 3 = 0 := by
    rw [hdual_filter]; decide
  have hm1 :
      ∑ j ∈ range 5, (j : ℤ) * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 12 :=
    (sum_mul_weightDistribution_of_one_le_finrank (C := C) (by rw [hk]; decide)).trans (by
      rw [hk, hB1, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm2 :
      ∑ j ∈ range 5, (j : ℤ) ^ 2 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 24 :=
    (sum_sq_mul_weightDistribution_of_two_le_finrank (C := C) (by rw [hk]; decide)).trans (by
      rw [hk, hB1, hB2, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm3 :
      ∑ j ∈ range 5, (j : ℤ) ^ 3 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 54 :=
    (sum_cube_mul_weightDistribution_of_finrank_ge_three (C := C) (by rw [hk])).trans (by
      rw [hk, hB1, hB2, hB3, Nat.card_zmod, Fintype.card_fin]; norm_num)
  exact ⟨hk, hnotfull, hB1, hB2, hB3, hm1, hm2, hm3⟩

private lemma weightDistribution_ker_proj_sub_fin_four (w : ℕ) :
    ((LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 2 -
        LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 3) :
        LinearCode (ZMod 2) (Fin 4)) : Set (Fin 4 → ZMod 2)).weightDistribution w =
      (univ.filter fun x : Fin 4 → ZMod 2 ↦ x 2 = x 3 ∧ hammingNorm x = w).card := by
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
  congr 1; ext x
  simp only [mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero, mem_univ, true_and]

/-- Sharpness witness for `B₂ = 0`: the full-length `[4, 3, 1]_2` code `{x | x 2 = x 3}` has
dimension `3`, `B₁ = 0`, `B₂ = 1 ≠ 0`, `B₃ = 0`, and third power moment `136 ≠ 112`, showing that
`B₂ = 0` cannot be omitted from the projective order-`3` Pless moment formulas. -/
theorem sharpness_dual_two_ne_zero_fin_four :
    let C : LinearCode (ZMod 2) (Fin 4) :=
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 2 -
        LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 3)
    Module.finrank (ZMod 2) C = 3 ∧ C.IsFullLength ∧ ¬ C.IsProjective ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 1 = 0 ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 2 = 1 ∧
      (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 3 = 0 ∧
      ∑ j ∈ range 5, (j : ℤ) ^ 2 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 44 ∧
      ∑ j ∈ range 5, (j : ℤ) ^ 3 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 136 := by
  let C : LinearCode (ZMod 2) (Fin 4) :=
    LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 2 -
      LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 4 ↦ ZMod 2) 3)
  have h0 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 0 = 1 := by
    rw [weightDistribution_ker_proj_sub_fin_four]; decide
  have h1 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 1 = 2 := by
    rw [weightDistribution_ker_proj_sub_fin_four]; decide
  have h2 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 2 = 2 := by
    rw [weightDistribution_ker_proj_sub_fin_four]; decide
  have h3 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 3 = 2 := by
    rw [weightDistribution_ker_proj_sub_fin_four]; decide
  have h4 : (C : Set (Fin 4 → ZMod 2)).weightDistribution 4 = 1 := by
    rw [weightDistribution_ker_proj_sub_fin_four]; decide
  have hk : Module.finrank (ZMod 2) C = 3 := by
    have hsum := sum_weightDistribution_eq_pow_finrank C
    rw [Fintype.card_fin, show range 5 = {0, 1, 2, 3, 4} from rfl,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton] at hsum
    change _ = _ at hsum
    rw [h0, h1, h2, h3, h4, Nat.card_zmod] at hsum
    exact (Nat.pow_right_injective (by decide : 1 < 2) (by omega)).symm
  have hdual_filter (w : ℕ) : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution w =
      (univ.filter fun y : Fin 4 → ZMod 2 ↦
        (∀ x : Fin 4 → ZMod 2, x 2 = x 3 → x ⬝ᵥ y = 0) ∧ hammingNorm y = w).card := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    congr 1; ext y
    simp only [C, mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe, Submodule.mem_euclideanDual,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero, mem_univ,
      true_and]
  have hB1 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 1 = 0 := by
    rw [hdual_filter]; decide
  have hB2 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 2 = 1 := by
    rw [hdual_filter]; decide
  have hB3 : (C.euclideanDual : Set (Fin 4 → ZMod 2)).weightDistribution 3 = 0 := by
    rw [hdual_filter]; decide
  have hfull : C.IsFullLength :=
    (weightDistribution_euclideanDual_one_eq_zero_iff_isFullLength C).mp hB1
  have hnotproj : ¬ C.IsProjective := fun hproj ↦ by
    have h20 := (weightDistribution_euclideanDual_le_two_eq_zero_of_isProjective hproj).2
    omega
  have hm2 :
      ∑ j ∈ range 5, (j : ℤ) ^ 2 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 44 :=
    (sum_sq_mul_weightDistribution_of_isFullLength (by rw [hk]; decide) hfull).trans (by
      rw [hk, hB2, Nat.card_zmod, Fintype.card_fin]; norm_num)
  have hm3 :
      ∑ j ∈ range 5, (j : ℤ) ^ 3 * ((C : Set (Fin 4 → ZMod 2)).weightDistribution j : ℤ) = 136 :=
    (sum_cube_mul_weightDistribution_of_finrank_ge_three (C := C) (by rw [hk])).trans (by
      rw [hk, hB1, hB2, hB3, Nat.card_zmod, Fintype.card_fin]; norm_num)
  exact ⟨hk, hfull, hnotproj, hB1, hB2, hB3, hm2, hm3⟩

end Witnesses

end TauCeti.LinearCode
