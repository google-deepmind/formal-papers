/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Polynomial Matrix Pencils, Rank Formula, and Norm-Evaluation Degree Rigidity

Establishes the polynomial-matrix determinant degree characterization of matrix rank over
arbitrary fields (`Matrix.rank_eq_sSup_natDegree_det_X_smul_add`) and the real-axis
norm-evaluation degree-equality lemma over `ℝ` or `ℂ` (`Polynomial.natDegree_eq_of_norm_eval_eq`),
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Matrix.natDegree_det_X_smul_add_le_rank`: for `A, B : Matrix (Fin n) (Fin n) F` over any
  field `F`, `(Polynomial.X • A.map Polynomial.C + B.map Polynomial.C).det.natDegree ≤ A.rank`.
* `Matrix.exists_det_X_smul_add_natDegree_eq_rank`: for any `A : Matrix (Fin n) (Fin n) F` over
  any field `F`, there exists `B` with `(Polynomial.X • A.map C + B.map C).det ≠ 0` and
  `natDegree = A.rank`.
* `Matrix.rank_eq_sSup_natDegree_det_X_smul_add`: exact supremum formula
  `A.rank = sSup { d | ∃ B, (X • A.map C + B.map C).det.natDegree = d }`.
* `Polynomial.natDegree_eq_of_norm_eval_eq`: over `[RCLike F]`, if `f, g : F[X]` satisfy
  `‖f.eval (r : F)‖ = ‖g.eval (r : F)‖` for all sufficiently large real `r`, then `(f = 0 ↔ g = 0)`
  and `f.natDegree = g.natDegree`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), 2nd ed., Cambridge University Press,
  Chapter 0 (§0.4, matrix rank and equivalence normal form), ISBN 978-0-521-54823-6.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics **211**,
  Springer, Chapters IV and XIII–XV, ISBN 978-0-387-95385-4, doi:10.1007/978-1-4613-0041-0.
* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).

## Tags

matrix pencil, matrix rank, determinant degree, polynomial asymptotics
-/

public section

namespace Matrix

open Polynomial

section PolynomialPencil

variable {F : Type*} [Field F] {n : ℕ}

private lemma det_X_smul_add_eq_mul (X Y A B : Matrix (Fin n) (Fin n) F) :
    ((Polynomial.X : F[X]) • (X * A * Y).map Polynomial.C + (X * B * Y).map Polynomial.C).det =
      Polynomial.C X.det * ((Polynomial.X : F[X]) • A.map Polynomial.C + B.map Polynomial.C).det *
        Polynomial.C Y.det := by
  have hmat :
      (Polynomial.X : F[X]) • (X * A * Y).map Polynomial.C + (X * B * Y).map Polynomial.C =
        X.map Polynomial.C * ((Polynomial.X : F[X]) • A.map Polynomial.C + B.map Polynomial.C) *
          Y.map Polynomial.C := by
    simp only [Matrix.map_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [hmat, Matrix.det_mul, Matrix.det_mul]
  exact congrArg₂ (· * ·) (congrArg (· * _) (RingHom.map_det Polynomial.C X).symm)
    (RingHom.map_det Polynomial.C Y).symm

private lemma natDegree_det_X_smul_rankNormalForm_add_le (r : ℕ) (B : Matrix (Fin n) (Fin n) F) :
    ((Polynomial.X : F[X]) • (rankNormalForm F n n r).map Polynomial.C +
      B.map Polynomial.C).det.natDegree ≤ r := by
  let P : Matrix (Fin n) (Fin n) F[X] :=
    (Polynomial.X : F[X]) • (rankNormalForm F n n r).map Polynomial.C + B.map Polynomial.C
  let e : Fin n → ℕ := fun j ↦ if j.val < r then 1 else 0
  have hcol : ∀ i j : Fin n, (P i j).natDegree ≤ e j := fun i j ↦ by
    simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, rankNormalForm_apply,
      smul_eq_mul, e]
    by_cases hcond : i.val = j.val ∧ i.val < r
    · rw [ite_eq_left hcond, map_one, mul_one, ite_eq_left (hcond.1 ▸ hcond.2)]
      exact (Polynomial.natDegree_X_add_C (B i j)).le
    · rw [ite_eq_right hcond, map_zero, mul_zero, zero_add, Polynomial.natDegree_C]
      exact Nat.zero_le _
  refine (natDegree_det_le_of_natDegree_le P e hcol).trans ?_
  rw [← Finset.card_filter]
  calc
    (Finset.univ.filter fun j : Fin n ↦ j.val < r).card ≤ (Finset.range r).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
    _ = r := Finset.card_range r

/-- Over any field `F`, for any square matrices `A, B : Matrix (Fin n) (Fin n) F`, the polynomial
`det (X • A + B)` has `natDegree` at most `A.rank`. -/
theorem natDegree_det_X_smul_add_le_rank (A B : Matrix (Fin n) (Fin n) F) :
    ((Polynomial.X : F[X]) • A.map Polynomial.C + B.map Polynomial.C).det.natDegree ≤ A.rank := by
  obtain ⟨Xmat, Ymat, hX, hY, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm A
  have hXdet : Xmat.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det Xmat).mp hX)
  have hYdet : Ymat.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det Ymat).mp hY)
  have heq := det_X_smul_add_eq_mul Xmat Ymat A B
  rw [hXY] at heq
  have hle := natDegree_det_X_smul_rankNormalForm_add_le A.rank (Xmat * B * Ymat)
  rw [heq, Polynomial.natDegree_mul_C hYdet, Polynomial.natDegree_C_mul hXdet] at hle
  exact hle

private lemma det_X_smul_add_rankNormalForm_one_sub {r : ℕ} (hr : r ≤ n) :
    ((Polynomial.X : F[X]) • (rankNormalForm F n n r).map Polynomial.C +
      (1 - rankNormalForm F n n r).map Polynomial.C).det = Polynomial.X ^ r := by
  have hdiag :
      (Polynomial.X : F[X]) • (rankNormalForm F n n r).map Polynomial.C +
        (1 - rankNormalForm F n n r).map Polynomial.C =
      Matrix.diagonal fun i : Fin n ↦ if i.val < r then Polynomial.X else 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, rankNormalForm_apply,
      smul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hir : i.val < r <;> simp [hir]
    · have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
      simp [hij, hij']
  rw [hdiag, Matrix.det_diagonal,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < r)]
  have h1 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < r),
        (if i.val < r then (Polynomial.X : F[X]) else 1) = Polynomial.X ^ r := by
    calc
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < r),
          (if i.val < r then (Polynomial.X : F[X]) else 1)
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < r), Polynomial.X :=
        Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
      _ = Polynomial.X ^ (Finset.univ.filter fun i : Fin n ↦ i.val < r).card :=
        Finset.prod_const _
      _ = Polynomial.X ^ r := by
        congr 1
        refine Eq.trans ?_ (Fintype.card_fin r)
        exact Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  have h2 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < r),
        (if i.val < r then (Polynomial.X : F[X]) else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
  rw [h1, h2, mul_one]

private lemma det_X_smul_add_witness (A : Matrix (Fin n) (Fin n) F) :
    ∃ (B : Matrix (Fin n) (Fin n) F) (cX cY : F), cX ≠ 0 ∧ cY ≠ 0 ∧
      ((Polynomial.X : F[X]) • A.map Polynomial.C + B.map Polynomial.C).det =
        Polynomial.C cX * Polynomial.X ^ A.rank * Polynomial.C cY := by
  obtain ⟨Xmat, Ymat, ⟨uX, huX⟩, ⟨uY, huY⟩, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm A
  subst huX huY
  let B' : Matrix (Fin n) (Fin n) F := 1 - rankNormalForm F n n A.rank
  let uXinv : Matrix (Fin n) (Fin n) F := ↑(uX⁻¹)
  let uYinv : Matrix (Fin n) (Fin n) F := ↑(uY⁻¹)
  let B : Matrix (Fin n) (Fin n) F := uXinv * B' * uYinv
  have hdetD := det_X_smul_add_rankNormalForm_one_sub (F := F) A.rank_le_height
  have hXdet : uXinv.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det uXinv).mp (uX⁻¹).isUnit)
  have hYdet : uYinv.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det uYinv).mp (uY⁻¹).isUnit)
  have heq' :
      ((Polynomial.X : F[X]) • A.map Polynomial.C + B.map Polynomial.C).det =
        Polynomial.C uXinv.det * Polynomial.X ^ A.rank * Polynomial.C uYinv.det := by
    have hmulA : uXinv * rankNormalForm F n n A.rank * uYinv = A := by
      rw [← hXY]
      simp [uXinv, uYinv, Matrix.mul_assoc]
    have heq2 := det_X_smul_add_eq_mul uXinv uYinv (rankNormalForm F n n A.rank) B'
    rw [hmulA, hdetD] at heq2
    exact heq2
  exact ⟨B, uXinv.det, uYinv.det, hXdet, hYdet, heq'⟩

/-- Over any field `F` and any square matrix `A : Matrix (Fin n) (Fin n) F`, there exists a matrix
`B` such that `det (X • A + B)` is nonzero and has `natDegree` equal to `A.rank`. -/
theorem exists_det_X_smul_add_natDegree_eq_rank (A : Matrix (Fin n) (Fin n) F) :
    ∃ B : Matrix (Fin n) (Fin n) F,
      ((Polynomial.X : F[X]) • A.map Polynomial.C + B.map Polynomial.C).det ≠ 0 ∧
        ((Polynomial.X : F[X]) • A.map Polynomial.C + B.map Polynomial.C).det.natDegree =
          A.rank := by
  obtain ⟨B, cX, cY, hcX, hcY, heq⟩ := det_X_smul_add_witness A
  refine ⟨B, ?_, ?_⟩
  · rw [heq]
    exact mul_ne_zero
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hcX) (pow_ne_zero A.rank Polynomial.X_ne_zero))
      (Polynomial.C_ne_zero.mpr hcY)
  · rw [heq, Polynomial.natDegree_mul_C hcY, Polynomial.natDegree_C_mul hcX,
      Polynomial.natDegree_X_pow]

/-- **Rank formula via polynomial pencils**: over any field `F`,
`A.rank = sSup { d : ℕ | ∃ B : Matrix (Fin n) (Fin n) F, det (X • A + B).natDegree = d }`. -/
theorem rank_eq_sSup_natDegree_det_X_smul_add (A : Matrix (Fin n) (Fin n) F) :
    A.rank = sSup { d : ℕ | ∃ B : Matrix (Fin n) (Fin n) F,
      ((Polynomial.X : F[X]) • A.map Polynomial.C + B.map Polynomial.C).det.natDegree = d } := by
  obtain ⟨B₀, _, hB₀⟩ := exists_det_X_smul_add_natDegree_eq_rank A
  refine le_antisymm ?_ ?_
  · exact le_csSup ⟨A.rank, by rintro _ ⟨B, rfl⟩; exact natDegree_det_X_smul_add_le_rank A B⟩
      ⟨B₀, hB₀⟩
  · exact csSup_le ⟨A.rank, ⟨B₀, hB₀⟩⟩ fun _ ⟨B, hB⟩ ↦
      hB ▸ natDegree_det_X_smul_add_le_rank A B

end PolynomialPencil

end Matrix

namespace Polynomial

section NormEvalDegree

private lemma norm_eval_le_sum_mul_pow {F : Type*} [RCLike F] (f : F[X]) {r : ℝ} (hr : 1 ≤ r) :
    ‖f.eval (r : F)‖ ≤ (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) * r ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hi_le) (norm_nonneg _)

private lemma lower_norm_eval_of_ne_zero {F : Type*} [RCLike F] {f : F[X]} (hf : f ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R ≤ r →
      (‖f.leadingCoeff‖ / 2) * r ^ f.natDegree ≤ ‖f.eval (r : F)‖ := by
  let S : ℝ := ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖
  let L : ℝ := ‖f.leadingCoeff‖
  have hL : 0 < L := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf)
  refine ⟨max 1 (2 * S / L + 1), le_max_left _ _, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := by linarith
  have hr_pow : 0 < r ^ f.natDegree := pow_pos hr_pos _
  -- Step 1: Bound the lower-degree tail by `S * r ^ d / r`.
  have htail_le : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * (r : F) ^ i‖ ≤
      S * r ^ f.natDegree / r := by
    have hsplit : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * (r : F) ^ i‖ ≤
        ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖ * r ^ i := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hr_pos.le]
    refine hsplit.trans ?_
    by_cases hd0 : f.natDegree = 0
    · simp [S, hd0]
    · have hmono : ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖ * r ^ i ≤
          ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖ * r ^ (f.natDegree - 1) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr1 (Nat.le_pred_of_lt (Finset.mem_range.mp hi))) (norm_nonneg _)
      refine hmono.trans ?_
      rw [← Finset.sum_mul, le_div_iff₀ hr_pos, mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
  -- Step 2: For `r ≥ 2 * S / L + 1`, the tail bound is at most `(L / 2) * r ^ d`.
  have hSL : S / r ≤ L / 2 := by
    rw [div_le_div_iff₀ hr_pos two_pos]
    have h1 : 2 * S ≤ (r - 1) * L := by
      have := mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr ((le_max_right _ _).trans hr)) hL.le
      rwa [div_mul_cancel₀ _ hL.ne'] at this
    nlinarith [hL]
  have htail2 : S * r ^ f.natDegree / r ≤ (L / 2) * r ^ f.natDegree := by
    calc S * r ^ f.natDegree / r = (S / r) * r ^ f.natDegree := by ring
      _ ≤ (L / 2) * r ^ f.natDegree := mul_le_mul_of_nonneg_right hSL hr_pow.le
  -- Step 3: Apply the reverse triangle inequality between leading term and tail.
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : ‖f.coeff f.natDegree * (r : F) ^ f.natDegree‖ = L * r ^ f.natDegree := by
    rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hr_pos.le]
    rfl
  have hneg : ‖-(∑ i ∈ Finset.range f.natDegree, f.coeff i * (r : F) ^ i)‖ =
      ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * (r : F) ^ i‖ := norm_neg _
  have htri : L * r ^ f.natDegree - ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * (r : F) ^ i‖ ≤
      ‖(∑ i ∈ Finset.range f.natDegree, f.coeff i * (r : F) ^ i) +
        f.coeff f.natDegree * (r : F) ^ f.natDegree‖ := by
    have h0 := norm_sub_norm_le (f.coeff f.natDegree * (r : F) ^ f.natDegree)
      (-(∑ i ∈ Finset.range f.natDegree, f.coeff i * (r : F) ^ i))
    rw [sub_neg_eq_add, hlead, hneg, add_comm] at h0
    exact h0
  linarith

private lemma eq_zero_of_norm_eval_eq_zero {F : Type*} [RCLike F] {p q : F[X]} {R₀ : ℝ}
    (hpq : ∀ r : ℝ, R₀ ≤ r → ‖p.eval (r : F)‖ = ‖q.eval (r : F)‖) (hp0 : p = 0) : q = 0 := by
  by_contra hq0
  obtain ⟨R₁, hR₁, hlow⟩ := lower_norm_eval_of_ne_zero hq0
  let r := max R₀ R₁
  have hr_pos : 0 < r := by
    have : R₁ ≤ r := le_max_right _ _
    linarith
  have hq_pos : 0 < (‖q.leadingCoeff‖ / 2) * r ^ q.natDegree :=
    mul_pos (half_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hq0))) (pow_pos hr_pos _)
  have h1 := hlow r (le_max_right _ _)
  rw [← hpq r (le_max_left _ _), hp0, eval_zero, norm_zero] at h1
  linarith

private lemma natDegree_le_of_norm_eval_eq {F : Type*} [RCLike F] {p q : F[X]} {R₀ : ℝ}
    (hp : p ≠ 0) (hpq : ∀ r : ℝ, R₀ ≤ r → ‖p.eval (r : F)‖ = ‖q.eval (r : F)‖) :
    p.natDegree ≤ q.natDegree := by
  by_contra! hlt
  obtain ⟨R₁, hR₁, hlow⟩ := lower_norm_eval_of_ne_zero hp
  let C : ℝ := ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖
  have hL : 0 < ‖p.leadingCoeff‖ / 2 :=
    half_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp))
  let r : ℝ := max (max R₀ R₁) (C / (‖p.leadingCoeff‖ / 2) + 1)
  have hr0 : R₀ ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hr1 : R₁ ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hrC : C / (‖p.leadingCoeff‖ / 2) + 1 ≤ r := le_max_right _ _
  have hr_ge1 : 1 ≤ r := hR₁.trans hr1
  have hr_pos : 0 < r := by linarith
  have h_low := hlow r hr1
  have h_up := norm_eval_le_sum_mul_pow q hr_ge1
  rw [← hpq r hr0] at h_up
  have hpow : r ^ q.natDegree * r ≤ r ^ p.natDegree := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hr_ge1 hlt
  have hCr : C < (‖p.leadingCoeff‖ / 2) * r := by
    have hltC : C / (‖p.leadingCoeff‖ / 2) < r := by linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hL).mp hltC
  have hcontra : C * r ^ q.natDegree < (‖p.leadingCoeff‖ / 2) * r ^ p.natDegree := by
    calc
      C * r ^ q.natDegree < ((‖p.leadingCoeff‖ / 2) * r) * r ^ q.natDegree :=
        mul_lt_mul_of_pos_right hCr (pow_pos hr_pos _)
      _ = (‖p.leadingCoeff‖ / 2) * (r ^ q.natDegree * r) := by ring
      _ ≤ (‖p.leadingCoeff‖ / 2) * r ^ p.natDegree := mul_le_mul_of_nonneg_left hpow hL.le
  linarith

/-- Over `F` with `[RCLike F]` (i.e. `ℝ` or `ℂ`), if two polynomials `f, g : F[X]` have equal norms
`‖f.eval (r : F)‖ = ‖g.eval (r : F)‖` for all sufficiently large real `r`, then `f = 0 ↔ g = 0` and
`f.natDegree = g.natDegree`. -/
theorem natDegree_eq_of_norm_eval_eq {F : Type*} [RCLike F] {f g : F[X]} {R₀ : ℝ}
    (heq : ∀ r : ℝ, R₀ ≤ r → ‖f.eval (r : F)‖ = ‖g.eval (r : F)‖) :
    (f = 0 ↔ g = 0) ∧ f.natDegree = g.natDegree := by
  have hiff : f = 0 ↔ g = 0 :=
    ⟨eq_zero_of_norm_eval_eq_zero heq, eq_zero_of_norm_eval_eq_zero fun r hr ↦ (heq r hr).symm⟩
  refine ⟨hiff, ?_⟩
  by_cases hf : f = 0
  · rw [hf, hiff.mp hf]
  · exact le_antisymm (natDegree_le_of_norm_eval_eq hf heq)
      (natDegree_le_of_norm_eval_eq (mt hiff.mpr hf) fun r hr ↦ (heq r hr).symm)

end NormEvalDegree

end Polynomial
