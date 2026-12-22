/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.LaurentSeries.Legendre
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Hankel Determinants and Convergent Degrees in $K((z^{-1}))$

This module develops the theory of Hankel matrices and Hankel determinants associated with
sequences and formal Laurent series $K((z^{-1}))$, connecting the nonvanishing of
$\Delta_h(\alpha) = \det(\alpha_{i+j+1})_{0 \le i,j < h}$ to the appearance of $h$ as a
convergent denominator degree $\deg q_n(\alpha)$:

1. **Hankel matrices and determinants**: `hankelMatrix x h` and `hankelDet x h`, with symmetry,
   small-order formulas (`h = 0, 1, 2`), and prefix congruence `hankelDet_congr`.
2. **Last-entry expansion**: `hankelMinorRemainder x h` and `hankelDet_succ_eq_add`, decomposing
   $D_{h+1}(x_1, \dots, x_{2h+1}) = x_{2h+1} D_h(x_1, \dots, x_{2h-1}) + P_h(x_1, \dots, x_{2h})$.
3. **Characteristic-$2$ diagonal cancellation**: `hankelCharTwoRemainder x h` and
   `hankelMinorRemainder_eq_add_of_charTwo`, proving that in characteristic $2$ for $h \ge 1$,
   $P_h(x_1, \dots, x_{2h}) = x_{2h}^2 D_{h-1}(x_1, \dots, x_{2h-3}) + Q_h(x_1, \dots, x_{2h-1})$.
4. **Hankel–continued-fraction criterion**: `hankelDet_coeff_ne_zero_iff`, characterizing
   $\Delta_h(\alpha) \ne 0$ ($h \ge 1$) by the existence of $n \ge 1$ with `IsCfIndex α n` and
   `(cfDen (cfPartialQuot α) n).natDegree = h`.
5. **Concrete example over $\mathbb{F}_2$**: the continued fraction $\xi = [0; z, z, \dots]$
   in $\mathbb{F}_2((z^{-1}))$ satisfies $\Delta_h(\xi) \ne 0$ for every $h \ge 1$.

## Main definitions

- `LaurentSeries.hankelMatrix`: the $h \times h$ Hankel matrix $(x_{i+j+1})_{0 \le i,j < h}$.
- `LaurentSeries.hankelDet`: the $h \times h$ Hankel determinant $\det(x_{i+j+1})_{0 \le i,j < h}$.
- `LaurentSeries.hankelMinorRemainder`: the remainder $P_h(x_1, \dots, x_{2h})$ obtained by
  setting $x_{2h+1} = 0$ in $D_{h+1}$.
- `LaurentSeries.hankelCharTwoRemainder`: the characteristic-$2$ remainder
  $Q_h(x_1, \dots, x_{2h-1})$ obtained by setting $x_{2h} = x_{2h+1} = 0$ in $D_{h+1}$.

## Main results

- `LaurentSeries.hankelMatrix_transpose`: every Hankel matrix is symmetric.
- `LaurentSeries.hankelDet_succ_eq_add`: last-entry expansion
  $D_{h+1}(x_1, \dots, x_{2h+1}) = x_{2h+1} D_h(x_1, \dots, x_{2h-1}) + P_h(x_1, \dots, x_{2h})$.
- `LaurentSeries.hankelMinorRemainder_eq_add_of_charTwo`: in characteristic $2$ for $h \ge 1$,
  $P_h(x_1, \dots, x_{2h}) = x_{2h}^2 D_{h-1}(x_1, \dots, x_{2h-3}) + Q_h(x_1, \dots, x_{2h-1})$.
- `LaurentSeries.hankelDet_coeff_ne_zero_iff`: Hankel–continued-fraction nonvanishing criterion.
- `LaurentSeries.hankelDet_zmodTwo_X_ne_zero`: nonvanishing of all Hankel determinants of
  $[0; z, z, \dots] \in \mathbb{F}_2((z^{-1}))$.

## References

- A. Bultheel, *Laurent Series and their Padé Approximations*, Birkhäuser, 1987
  (doi:10.1007/978-3-0348-9306-0, ISBN 978-3-7643-1940-3).
- C. Pommerenke, *On the Hankel determinants of univalent functions*, Mathematika 14 (1967),
  108–112 (doi:10.1112/s002557930000807x).
- W. M. Schmidt, *On continued fractions and diophantine approximation in power series fields*,
  Acta Arith. 95 (2000), 139–166 (doi:10.4064/aa-95-2-139-166).
- R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge Univ. Press, 1999
  (doi:10.1017/cbo9780511609589, ISBN 978-0-521-56069-6).
* Dmitry Gayfulin, Erez Nesharim, *Sums of Laurent series with bounded partial quotients*,
  arXiv:2511.11832 (2025) (source licensed under CC BY 4.0).
-/

public section

open HahnSeries
open scoped LaurentSeries Polynomial Matrix

namespace LaurentSeries

section HankelMatrix

variable {R : Type*}

/-- The $h \times h$ Hankel matrix $(x_{i+j+1})_{0 \le i,j < h}$ associated with a 1-indexed
sequence $x : \mathbb{N} \to R$. -/
@[expose] def hankelMatrix (x : ℕ → R) (h : ℕ) : Matrix (Fin h) (Fin h) R :=
  Matrix.of fun i j ↦ x (i.val + j.val + 1)

/-- Entry evaluation of `hankelMatrix`. -/
@[simp, grind =] theorem hankelMatrix_apply (x : ℕ → R) (h : ℕ) (i j : Fin h) :
    hankelMatrix x h i j = x (i.val + j.val + 1) := rfl

/-- Every Hankel matrix is symmetric: `(hankelMatrix x h)ᵀ = hankelMatrix x h`. -/
@[simp, grind =] theorem hankelMatrix_transpose (x : ℕ → R) (h : ℕ) :
    (hankelMatrix x h)ᵀ = hankelMatrix x h := by
  ext i j
  simp only [Matrix.transpose_apply, hankelMatrix_apply]
  congr 1
  omega

end HankelMatrix

section HankelDet

variable {R : Type*} [CommRing R]

/-- The $h \times h$ Hankel determinant
$D_h(x_1, \dots, x_{2h-1}) = \det(x_{i+j+1})_{0 \le i,j < h}$, with $D_0 = 1$ by convention. -/
@[expose] def hankelDet (x : ℕ → R) (h : ℕ) : R :=
  (hankelMatrix x h).det

/-- Definitional unfolding of `hankelDet`. -/
lemma hankelDet_def (x : ℕ → R) (h : ℕ) :
    hankelDet x h = (hankelMatrix x h).det := rfl

/-- Base case $D_0 = 1$ of the Hankel determinant. -/
@[simp, grind =] theorem hankelDet_zero (x : ℕ → R) : hankelDet x 0 = 1 := by
  simp [hankelDet_def]

/-- $1 \times 1$ Hankel determinant $D_1(x_1) = x_1$. -/
@[simp, grind =] theorem hankelDet_one (x : ℕ → R) : hankelDet x 1 = x 1 := by
  simp [hankelDet_def]

/-- $2 \times 2$ Hankel determinant $D_2(x_1, x_2, x_3) = x_1 x_3 - x_2^2$. -/
theorem hankelDet_two (x : ℕ → R) : hankelDet x 2 = x 1 * x 3 - x 2 * x 2 := by
  simp [hankelDet_def, Matrix.det_fin_two]

/-- `hankelDet x h` depends only on the values `x k` for `1 ≤ k ≤ 2 * h - 1`. -/
theorem hankelDet_congr {x y : ℕ → R} {h : ℕ}
    (hxy : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * h - 1 → x k = y k) :
    hankelDet x h = hankelDet y h := by
  cases h with
  | zero => simp
  | succ m =>
    have hmat : hankelMatrix x (m + 1) = hankelMatrix y (m + 1) := by
      ext i j
      simp only [hankelMatrix_apply]
      exact hxy (i.val + j.val + 1) (by omega) (by omega)
    simp only [hankelDet_def, hmat]

/-- The remainder polynomial $P_h(x_1, \dots, x_{2h})$ obtained by setting $x_{2h+1} = 0$ in
$D_{h+1}(x_1, \dots, x_{2h+1})$. -/
@[expose] def hankelMinorRemainder (x : ℕ → R) (h : ℕ) : R :=
  hankelDet (Function.update x (2 * h + 1) 0) (h + 1)

/-- Definitional unfolding of `hankelMinorRemainder`. -/
lemma hankelMinorRemainder_def (x : ℕ → R) (h : ℕ) :
    hankelMinorRemainder x h = hankelDet (Function.update x (2 * h + 1) 0) (h + 1) := rfl

/-- `hankelMinorRemainder x h` depends only on the first $2h$ entries `x 1, …, x (2 * h)`. -/
theorem hankelMinorRemainder_congr {x y : ℕ → R} {h : ℕ}
    (hxy : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * h → x k = y k) :
    hankelMinorRemainder x h = hankelMinorRemainder y h := by
  refine hankelDet_congr fun k hk1 hk2 ↦ ?_
  simp only [Function.update_apply]
  split_ifs with hk
  · rfl
  · exact hxy k hk1 (by omega)

/-- Last-entry expansion of the $(h+1) \times (h+1)$ Hankel determinant:
$D_{h+1}(x_1, \dots, x_{2h+1}) = x_{2h+1} D_h(x_1, \dots, x_{2h-1}) + P_h(x_1, \dots, x_{2h})$. -/
theorem hankelDet_succ_eq_add (x : ℕ → R) (h : ℕ) :
    hankelDet x (h + 1) = x (2 * h + 1) * hankelDet x h + hankelMinorRemainder x h := by
  rw [hankelDet_def, hankelDet_def, hankelMinorRemainder_def, hankelDet_def,
    Matrix.det_succ_row (hankelMatrix x (h + 1)) (Fin.last h),
    Matrix.det_succ_row (hankelMatrix (Function.update x (2 * h + 1) 0) (h + 1)) (Fin.last h),
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlast_sub :
      (hankelMatrix x (h + 1)).submatrix (Fin.last h).succAbove (Fin.last h).succAbove =
        hankelMatrix x h := by
    ext i j
    simp [Fin.succAbove_last]
  have hlast_term :
      (-1 : R) ^ ((Fin.last h).val + (Fin.last h).val) *
          hankelMatrix x (h + 1) (Fin.last h) (Fin.last h) *
          ((hankelMatrix x (h + 1)).submatrix (Fin.last h).succAbove (Fin.last h).succAbove).det =
        x (2 * h + 1) * (hankelMatrix x h).det := by
    rw [hlast_sub, hankelMatrix_apply]
    simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hlast_zero :
      (-1 : R) ^ ((Fin.last h).val + (Fin.last h).val) *
          hankelMatrix (Function.update x (2 * h + 1) 0) (h + 1) (Fin.last h) (Fin.last h) *
          ((hankelMatrix (Function.update x (2 * h + 1) 0) (h + 1)).submatrix
            (Fin.last h).succAbove (Fin.last h).succAbove).det = 0 := by
    simp only [hankelMatrix_apply, Fin.val_last, show h + h + 1 = 2 * h + 1 by omega,
      Function.update_self, mul_zero, zero_mul]
  have hsum_eq :
      ∑ j : Fin h, (-1 : R) ^ ((Fin.last h).val + j.castSucc.val) *
          hankelMatrix x (h + 1) (Fin.last h) j.castSucc *
          ((hankelMatrix x (h + 1)).submatrix
            (Fin.last h).succAbove j.castSucc.succAbove).det =
      ∑ j : Fin h, (-1 : R) ^ ((Fin.last h).val + j.castSucc.val) *
          hankelMatrix (Function.update x (2 * h + 1) 0) (h + 1) (Fin.last h) j.castSucc *
          ((hankelMatrix (Function.update x (2 * h + 1) 0) (h + 1)).submatrix
            (Fin.last h).succAbove j.castSucc.succAbove).det := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : hankelMatrix (Function.update x (2 * h + 1) 0) (h + 1) (Fin.last h) j.castSucc =
        hankelMatrix x (h + 1) (Fin.last h) j.castSucc := by
      simp only [hankelMatrix_apply, Fin.val_last, Fin.val_castSucc]
      exact Function.update_of_ne (by omega) 0 x
    have hsub :
        (hankelMatrix (Function.update x (2 * h + 1) 0) (h + 1)).submatrix
            (Fin.last h).succAbove j.castSucc.succAbove =
          (hankelMatrix x (h + 1)).submatrix (Fin.last h).succAbove j.castSucc.succAbove := by
      ext a b
      simp only [Matrix.submatrix_apply, hankelMatrix_apply, Fin.succAbove_last, Fin.val_castSucc]
      have hb : (j.castSucc.succAbove b).val ≤ h := Nat.le_of_lt_succ (j.castSucc.succAbove b).isLt
      exact Function.update_of_ne (by omega) 0 x
    rw [hentry, hsub]
  rw [hlast_term, hlast_zero, add_zero, hsum_eq]
  exact add_comm _ _

/-- The characteristic-$2$ remainder polynomial $Q_h(x_1, \dots, x_{2h-1})$ obtained by setting
$x_{2h} = x_{2h+1} = 0$ in $D_{h+1}(x_1, \dots, x_{2h+1})$. -/
@[expose] def hankelCharTwoRemainder (x : ℕ → R) (h : ℕ) : R :=
  hankelDet (Function.update (Function.update x (2 * h + 1) 0) (2 * h) 0) (h + 1)

/-- Definitional unfolding of `hankelCharTwoRemainder`. -/
lemma hankelCharTwoRemainder_def (x : ℕ → R) (h : ℕ) :
    hankelCharTwoRemainder x h =
      hankelDet (Function.update (Function.update x (2 * h + 1) 0) (2 * h) 0) (h + 1) := rfl

/-- `hankelCharTwoRemainder x h` depends only on `x 1, …, x (2 * h - 1)`. -/
theorem hankelCharTwoRemainder_congr {x y : ℕ → R} {h : ℕ}
    (hxy : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * h - 1 → x k = y k) :
    hankelCharTwoRemainder x h = hankelCharTwoRemainder y h := by
  refine hankelDet_congr fun k hk1 hk2 ↦ ?_
  simp only [Function.update_apply]
  split_ifs with h2h h2h1
  · rfl
  · rfl
  · exact hxy k hk1 (by omega)

private def embedPermTwoFun {m : ℕ} (ρ : Equiv.Perm (Fin m)) : Fin (m + 2) → Fin (m + 2) :=
  Fin.lastCases (Fin.last m).castSucc
    (Fin.lastCases (Fin.last (m + 1)) fun j ↦ (ρ j).castSucc.castSucc)

private lemma embedPermTwoFun_inv {m : ℕ} (ρ : Equiv.Perm (Fin m)) (x : Fin (m + 2)) :
    embedPermTwoFun ρ (embedPermTwoFun ρ⁻¹ x) = x := by
  refine Fin.lastCases ?_ ?_ x
  · simp [embedPermTwoFun]
  · intro y
    refine Fin.lastCases ?_ ?_ y
    · simp [embedPermTwoFun]
    · intro j
      simp [embedPermTwoFun]

private def embedPermTwo {m : ℕ} (ρ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2)) where
  toFun := embedPermTwoFun ρ
  invFun := embedPermTwoFun ρ⁻¹
  left_inv := embedPermTwoFun_inv ρ⁻¹
  right_inv := embedPermTwoFun_inv ρ

private lemma embedPermTwo_last {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    embedPermTwo ρ (Fin.last (m + 1)) = (Fin.last m).castSucc := by
  simp [embedPermTwo, embedPermTwoFun]

private lemma embedPermTwo_castSucc_last {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    embedPermTwo ρ (Fin.last m).castSucc = Fin.last (m + 1) := by
  simp [embedPermTwo, embedPermTwoFun]

private lemma embedPermTwo_castSucc_castSucc {m : ℕ} (ρ : Equiv.Perm (Fin m)) (j : Fin m) :
    embedPermTwo ρ j.castSucc.castSucc = (ρ j).castSucc.castSucc := by
  simp [embedPermTwo, embedPermTwoFun]

private lemma sign_embedPermTwo {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (embedPermTwo ρ) = -Equiv.Perm.sign ρ := by
  induction ρ using Equiv.Perm.swap_induction_on with
  | one =>
    have heq : embedPermTwo (1 : Equiv.Perm (Fin m)) =
        Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [embedPermTwo_last, Equiv.swap_apply_right]
      · intro y
        refine Fin.lastCases ?_ ?_ y
        · simp [embedPermTwo_castSucc_last, Equiv.swap_apply_left]
        · intro j
          have h1 : j.castSucc.castSucc ≠ (Fin.last m).castSucc := by
            intro h0; have := congrArg Fin.val h0; simp at this; omega
          have h2 : j.castSucc.castSucc ≠ Fin.last (m + 1) := by
            intro h0; have := congrArg Fin.val h0; simp at this; omega
          simp [embedPermTwo_castSucc_castSucc, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hne : ((Fin.last m).castSucc : Fin (m + 2)) ≠ Fin.last (m + 1) := by
      intro h0; have := congrArg Fin.val h0; simp at this
    rw [heq, Equiv.Perm.sign_swap hne, map_one]
  | swap_mul f a b hab ih =>
    have hmul : embedPermTwo (Equiv.swap a b * f) =
        Equiv.swap a.castSucc.castSucc b.castSucc.castSucc * embedPermTwo f := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · have h1 : ((Fin.last m).castSucc : Fin (m + 2)) ≠ a.castSucc.castSucc := by
          intro h0; have := congrArg Fin.val h0; simp at this; omega
        have h2 : ((Fin.last m).castSucc : Fin (m + 2)) ≠ b.castSucc.castSucc := by
          intro h0; have := congrArg Fin.val h0; simp at this; omega
        simp [embedPermTwo_last, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · intro y
        refine Fin.lastCases ?_ ?_ y
        · have h1 : Fin.last (m + 1) ≠ a.castSucc.castSucc := by
            intro h0; have := congrArg Fin.val h0; simp at this; omega
          have h2 : Fin.last (m + 1) ≠ b.castSucc.castSucc := by
            intro h0; have := congrArg Fin.val h0; simp at this; omega
          simp [embedPermTwo_castSucc_last, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro j
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, embedPermTwo_castSucc_castSucc]
          by_cases hja : f j = a
          · subst hja; simp [Equiv.swap_apply_left]
          · by_cases hjb : f j = b
            · subst hjb; simp [Equiv.swap_apply_right]
            · have h1 : (f j).castSucc.castSucc ≠ a.castSucc.castSucc := by
                intro h0
                have hval : (f j).val = a.val := by simpa using congrArg Fin.val h0
                exact hja (Fin.ext hval)
              have h2 : (f j).castSucc.castSucc ≠ b.castSucc.castSucc := by
                intro h0
                have hval : (f j).val = b.val := by simpa using congrArg Fin.val h0
                exact hjb (Fin.ext hval)
              simp [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hab' : a.castSucc.castSucc ≠ b.castSucc.castSucc := by
      intro h0
      have hval : a.val = b.val := by simpa using congrArg Fin.val h0
      exact hab (Fin.ext hval)
    simp [hmul, map_mul, Equiv.Perm.sign_swap hab', Equiv.Perm.sign_swap hab, ih]

/-- In characteristic $2$, for every $h \ge 1$, the off-corner expansion $P_h(x_1, \dots, x_{2h})$
satisfies $P_h(x_1, \dots, x_{2h}) = x_{2h}^2 D_{h-1}(x_1, \dots, x_{2h-3}) +
Q_h(x_1, \dots, x_{2h-1})$ because transposition pairs off all permutations using $x_{2h}$
exactly once. -/
theorem hankelMinorRemainder_eq_add_of_charTwo [CharP R 2] (x : ℕ → R) {h : ℕ} (hh : 1 ≤ h) :
    hankelMinorRemainder x h =
      x (2 * h) ^ 2 * hankelDet x (h - 1) + hankelCharTwoRemainder x h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp only [Nat.add_sub_cancel]
  let p : Fin (m + 2) := (Fin.last m).castSucc
  let q : Fin (m + 2) := Fin.last (m + 1)
  let y : ℕ → R := Function.update x (2 * (m + 1) + 1) 0
  let z : ℕ → R := Function.update y (2 * (m + 1)) 0
  have hy_2h : y (2 * (m + 1)) = x (2 * (m + 1)) := Function.update_of_ne (by omega) 0 x
  have h_idx_iff (i j : Fin (m + 2)) :
      i.val + j.val + 1 = 2 * (m + 1) ↔ (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by
    constructor
    · intro heq
      by_cases hip : i.val = m
      · left; refine ⟨Fin.ext hip, Fin.ext ?_⟩; simp [q]; omega
      · right; refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp [p, q] <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [p, q] <;> omega
  let termY (σ : Equiv.Perm (Fin (m + 2))) : R :=
    Equiv.Perm.sign σ • ∏ i : Fin (m + 2), hankelMatrix y (m + 2) (σ i) i
  let termZ (σ : Equiv.Perm (Fin (m + 2))) : R :=
    Equiv.Perm.sign σ • ∏ i : Fin (m + 2), hankelMatrix z (m + 2) (σ i) i
  have hLHS : hankelMinorRemainder x (m + 1) = ∑ σ : Equiv.Perm (Fin (m + 2)), termY σ := by
    simp only [hankelMinorRemainder, hankelDet, Matrix.det_apply, y, termY]
  have hRHS_z : hankelCharTwoRemainder x (m + 1) = ∑ σ : Equiv.Perm (Fin (m + 2)), termZ σ := by
    simp only [hankelCharTwoRemainder, hankelDet, Matrix.det_apply, z, y, termZ]
  -- Step 1: Partition S_{m+2} by usage of the symmetric off-corner pair (p, q) and (q, p).
  let S11 : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter fun σ ↦ σ p = q ∧ σ q = p
  let S00 : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter fun σ ↦ σ p ≠ q ∧ σ q ≠ p
  let Sxor : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter fun σ ↦ (σ p = q ∧ σ q ≠ p) ∨ (σ p ≠ q ∧ σ q = p)
  have hsplit : ∑ σ : Equiv.Perm (Fin (m + 2)), termY σ =
      (∑ σ ∈ S11, termY σ) + (∑ σ ∈ S00, termY σ) + ∑ σ ∈ Sxor, termY σ := by
    rw [← Finset.sum_union, ← Finset.sum_union]
    · congr 1
      ext σ
      simp only [S11, S00, Sxor, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : σ p = q <;> by_cases h2 : σ q = p <;> simp [h1, h2]
    · rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [S11, S00, Sxor, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases h2 with ⟨hp', hq'⟩ | ⟨hp', hq'⟩ <;>
        contradiction
    · rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [S11, S00, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.1 h1.1
  -- Step 2: Cancel odd-usage permutations via σ ↦ σ⁻¹ in characteristic 2.
  have hxor_zero : ∑ σ ∈ Sxor, termY σ = 0 := by
    refine Finset.sum_involution (fun σ _ ↦ σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ _
      have hterm_inv : termY σ⁻¹ = termY σ := by
        dsimp only [termY]
        rw [Equiv.Perm.sign_inv]
        congr 1
        refine Fintype.prod_equiv σ⁻¹ _ _ fun i ↦ ?_
        simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hankelMatrix_apply]
        congr 1
        omega
      rw [hterm_inv]
      exact CharTwo.add_self_eq_zero (termY σ)
    · intro σ hmem _ hinv_eq
      simp only [Sxor, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · apply hq
        calc σ q = σ (σ p) := by rw [hp]
          _ = σ⁻¹ (σ p) := by rw [hinv_eq]
          _ = p := σ.symm_apply_apply p
      · apply hp
        calc σ p = σ (σ q) := by rw [hq]
          _ = σ⁻¹ (σ q) := by rw [hinv_eq]
          _ = q := σ.symm_apply_apply q
    · intro σ hmem
      simp only [Sxor, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_inv] at hmem ⊢
      rcases hmem with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · right
        refine ⟨fun h ↦ hq ((Equiv.symm_apply_eq σ).mp h).symm, (Equiv.symm_apply_eq σ).mpr hp.symm⟩
      · left
        refine ⟨(Equiv.symm_apply_eq σ).mpr hq.symm, fun h ↦ hp ((Equiv.symm_apply_eq σ).mp h).symm⟩
    · intro σ _
      exact inv_inv σ
  -- Step 3: Identify zero-usage permutations with Q_{m+1}.
  have h00_eq : ∑ σ ∈ S00, termY σ = ∑ σ : Equiv.Perm (Fin (m + 2)), termZ σ := by
    have h_on_S00 : ∑ σ ∈ S00, termY σ = ∑ σ ∈ S00, termZ σ := by
      refine Finset.sum_congr rfl fun σ hmem ↦ ?_
      simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      dsimp only [termY, termZ]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [hankelMatrix_apply, z]
      refine (Function.update_of_ne ?_ 0 y).symm
      intro heq
      rcases (h_idx_iff (σ i) i).mp heq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact hmem.2 h1
      · exact hmem.1 h1
    rw [h_on_S00]
    refine Finset.sum_subset (Finset.subset_univ S00) fun σ _ hnot ↦ ?_
    simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
      not_ne_iff] at hnot
    dsimp only [termZ]
    suffices hprod0 : ∏ i : Fin (m + 2), hankelMatrix z (m + 2) (σ i) i = 0 by
      rw [hprod0, smul_zero]
    rcases hnot with hp | hq
    · refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      simp only [hankelMatrix_apply, hp, z]
      have hidx : q.val + p.val + 1 = 2 * (m + 1) := by simp [p, q]; omega
      rw [hidx, Function.update_self]
    · refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
      simp only [hankelMatrix_apply, hq, z]
      have hidx : p.val + q.val + 1 = 2 * (m + 1) := by simp [p, q]; omega
      rw [hidx, Function.update_self]
  -- Step 4: Identify double-usage permutations with S_m via embedPermTwo.
  let emb : Equiv.Perm (Fin m) ↪ Equiv.Perm (Fin (m + 2)) :=
    { toFun := embedPermTwo
      inj' := fun ρ₁ ρ₂ heq ↦ by
        ext j
        have := congrArg Fin.val (DFunLike.congr_fun heq j.castSucc.castSucc)
        simpa [embedPermTwo_castSucc_castSucc] using this }
  have hS11_map : S11 = Finset.univ.map emb := by
    ext σ
    simp only [S11, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hp, hq⟩
      have h_lt (j : Fin m) : (σ j.castSucc.castSucc).val < m := by
        have hlt := (σ j.castSucc.castSucc).isLt
        have h_ne_p : σ j.castSucc.castSucc ≠ p := by
          intro h0; have := σ.injective (h0.trans hq.symm)
          have := congrArg Fin.val this; simp [q] at this; omega
        have h_ne_q : σ j.castSucc.castSucc ≠ q := by
          intro h0; have := σ.injective (h0.trans hp.symm)
          have := congrArg Fin.val this; simp [p] at this; omega
        have hvp : (σ j.castSucc.castSucc).val ≠ m := fun h0 ↦ h_ne_p (Fin.ext h0)
        have hvq : (σ j.castSucc.castSucc).val ≠ m + 1 := fun h0 ↦ h_ne_q (Fin.ext h0)
        omega
      let f : Fin m → Fin m := fun j ↦ ⟨(σ j.castSucc.castSucc).val, h_lt j⟩
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ h0
        have hv : (σ j₁.castSucc.castSucc).val = (σ j₂.castSucc.castSucc).val :=
          congrArg (Fin.val : Fin m → ℕ) h0
        have := σ.injective (Fin.ext hv)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      let ρ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      refine ⟨ρ, Equiv.Perm.ext fun x ↦ ?_⟩
      change embedPermTwo ρ x = σ x
      refine Fin.lastCases ?_ ?_ x
      · rw [embedPermTwo_last]; exact hq.symm
      · intro w
        refine Fin.lastCases ?_ ?_ w
        · rw [embedPermTwo_castSucc_last]; exact hp.symm
        · intro j
          simp only [embedPermTwo_castSucc_castSucc, ρ, Equiv.ofBijective_apply, f]
          ext; simp
    · rintro ⟨ρ, rfl⟩
      exact ⟨embedPermTwo_castSucc_last ρ, embedPermTwo_last ρ⟩
  have h11_eq : ∑ σ ∈ S11, termY σ = x (2 * (m + 1)) ^ 2 * hankelDet x m := by
    rw [hS11_map, Finset.sum_map]
    rw [hankelDet, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    change termY (embedPermTwo ρ) = _
    dsimp only [termY]
    rw [sign_embedPermTwo, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      Units.val_neg, Int.cast_neg, neg_mul, CharTwo.neg_eq]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hq_val : hankelMatrix y (m + 2)
        (embedPermTwo ρ (Fin.last (m + 1))) (Fin.last (m + 1)) = x (2 * (m + 1)) := by
      rw [embedPermTwo_last, hankelMatrix_apply]
      have hidx : ((Fin.last m).castSucc : Fin (m + 2)).val + (Fin.last (m + 1)).val + 1 =
          2 * (m + 1) := by simp; omega
      rw [hidx, hy_2h]
    have hp_val : hankelMatrix y (m + 2)
        (embedPermTwo ρ (Fin.last m).castSucc) (Fin.last m).castSucc = x (2 * (m + 1)) := by
      rw [embedPermTwo_castSucc_last, hankelMatrix_apply]
      have hidx : (Fin.last (m + 1)).val + ((Fin.last m).castSucc : Fin (m + 2)).val + 1 =
          2 * (m + 1) := by simp; omega
      rw [hidx, hy_2h]
    have hrest :
        ∏ j : Fin m, hankelMatrix y (m + 2)
            (embedPermTwo ρ j.castSucc.castSucc) j.castSucc.castSucc =
          ∏ j : Fin m, hankelMatrix x m (ρ j) j := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [embedPermTwo_castSucc_castSucc, hankelMatrix_apply, hankelMatrix_apply]
      simp only [Fin.val_castSucc, y]
      exact Function.update_of_ne (by omega) 0 x
    rw [hq_val, hp_val, hrest]
    ring
  rw [hLHS, hsplit, hxor_zero, add_zero, h00_eq, ← hRHS_z, h11_eq]

end HankelDet

section HankelContinuedFractionCriterion

variable {K : Type*} [Field K]

private lemma coeff_sum_monomial_fin {h : ℕ} (v : Fin h → K) (d : ℕ) :
    (∑ j : Fin h, Polynomial.monomial j.val (v j)).coeff d =
      if hd : d < h then v ⟨d, hd⟩ else 0 := by
  change (Polynomial.lcoeff K d) (∑ j : Fin h, Polynomial.monomial j.val (v j)) = _
  rw [map_sum]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hb
      have hval : b.val ≠ d := fun h0 ↦ hb (Fin.ext h0)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hval]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hval : b.val ≠ d := by omega
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hval]

private lemma coeff_polyAtInf_mul_succ_eq_mulVec (α : LaurentSeries K) {h : ℕ}
    (v : Fin h → K) (i : Fin h) :
    (polyAtInf (∑ j : Fin h, Polynomial.monomial j.val (v j)) * α).coeff (i.val + 1 : ℤ) =
      ((hankelMatrix (fun n ↦ α.coeff (n : ℤ)) h).mulVec v) i := by
  rw [map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (i.val + 1 : ℤ) = -(j.val : ℤ) + ((i.val + j.val + 1 : ℕ) : ℤ) := by
    push_cast; omega
  rw [polyAtInf_monomial, hidx, HahnSeries.coeff_single_mul, add_sub_cancel_left, mul_comm (v j)]

private lemma hankelDet_coeff_eq_zero_iff (α : LaurentSeries K) {h : ℕ} (hh : 1 ≤ h) :
    hankelDet (fun n ↦ α.coeff (n : ℤ)) h = 0 ↔
      ∃ Q : Polynomial K, Q ≠ 0 ∧ Q.natDegree < h ∧
        infFracAbs (2 : ℝ) (polyAtInf Q * α) < (2 : ℝ) ^ (-(h : ℤ)) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [hankelDet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_mul⟩
    let Q : Polynomial K := ∑ j : Fin h, Polynomial.monomial j.val (v j)
    have hQ_coeff (j : Fin h) : Q.coeff j.val = v j := by
      dsimp only [Q]
      rw [coeff_sum_monomial_fin]
      simp only [j.isLt, ↓reduceDIte]
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      apply hv_ne
      ext j
      have := hQ_coeff j
      rw [hQ0, Polynomial.coeff_zero] at this
      exact this.symm
    have hQ_deg : Q.natDegree < h := by
      have hle : Q.natDegree ≤ h - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨by omega, fun j _ ↦ ?_⟩
        exact (Polynomial.natDegree_monomial_le (v j)).trans (by omega)
      omega
    refine ⟨Q, hQ_ne, hQ_deg, ?_⟩
    rw [infFracAbs_def, infAbs_lt_zpow_iff h2]
    intro k hk
    rw [coeff_tailCutoffProj]
    split_ifs with hk1
    · have hk_pos : 1 ≤ k.toNat := by omega
      have hk_le : k.toNat ≤ h := by omega
      let i : Fin h := ⟨k.toNat - 1, by omega⟩
      have hi_eq : (i.val + 1 : ℤ) = k := by dsimp [i]; omega
      have hrow := congrFun hv_mul i
      rw [Pi.zero_apply, ← coeff_polyAtInf_mul_succ_eq_mulVec, hi_eq] at hrow
      exact hrow
    · rfl
  · rintro ⟨Q, hQ_ne, hQ_deg, hlt⟩
    let v : Fin h → K := fun j ↦ Q.coeff j.val
    have hQ_eq : Q = ∑ j : Fin h, Polynomial.monomial j.val (v j) := by
      ext d
      rw [coeff_sum_monomial_fin]
      split_ifs with hd
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hQ_ne
      rw [hQ_eq]
      simp [hv0]
    refine ⟨v, hv_ne, ?_⟩
    ext i
    rw [Pi.zero_apply, ← coeff_polyAtInf_mul_succ_eq_mulVec, ← hQ_eq]
    rw [infFracAbs_def, infAbs_lt_zpow_iff h2] at hlt
    have hcoeff := hlt (i.val + 1 : ℤ) (by omega)
    rw [coeff_tailCutoffProj, ite_eq_left (by omega)] at hcoeff
    exact hcoeff

/-- **Hankel–continued-fraction criterion**: for any $\alpha \in K((z^{-1}))$ and $h \ge 1$, the
$h \times h$ Hankel determinant $\Delta_h(\alpha)$ is nonzero if and only if $h$ occurs as the
degree $\deg q_n(\alpha)$ of a valid convergent denominator of $\alpha$ ($n \ge 1$). -/
theorem hankelDet_coeff_ne_zero_iff (α : LaurentSeries K) {h : ℕ} (hh : 1 ≤ h) :
    hankelDet (fun n ↦ α.coeff (n : ℤ)) h ≠ 0 ↔
      ∃ n ≥ 1, IsCfIndex α n ∧ (cfDen (cfPartialQuot α) n).natDegree = h := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  constructor
  · -- Step 1: Forward direction via the minimal convergent index m with deg q_m ≥ h.
    intro hne
    by_cases hex : ∃ m : ℕ, IsCfIndex α m ∧ h ≤ (cfDen (cfPartialQuot α) m).natDegree
    · classical
      have hmin : ∃ m : ℕ, (IsCfIndex α m ∧ h ≤ (cfDen (cfPartialQuot α) m).natDegree) ∧
          ∀ k : ℕ, (IsCfIndex α k ∧ h ≤ (cfDen (cfPartialQuot α) k).natDegree) → m ≤ k :=
        ⟨Nat.find hex, Nat.find_spec hex, fun _ hk ↦ Nat.find_min' hex hk⟩
      obtain ⟨m, hm_spec, hm_min⟩ := hmin
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        have hdeg0 := hm_spec.2
        rw [hm0, cfDen_zero, Polynomial.natDegree_one] at hdeg0
        omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
      have hr_idx : IsCfIndex α r := hm_spec.1.pred
      have hr_lt : (cfDen (cfPartialQuot α) r).natDegree < h := by
        by_contra hge
        have := hm_min r ⟨hr_idx, by omega⟩
        omega
      refine ⟨r + 1, by omega, hm_spec.1, ?_⟩
      by_contra hdeg_ne
      have hdeg_gt : h < (cfDen (cfPartialQuot α) (r + 1)).natDegree := by
        have := hm_spec.2; omega
      exfalso
      apply hne
      rw [hankelDet_coeff_eq_zero_iff α hh]
      let q_r := cfDen (cfPartialQuot α) r
      let p_r := cfNum (cfPartialQuot α) r
      have hqr_ne : q_r ≠ 0 := cfDen_ne_zero_of_isCfIndex hr_idx
      have hqr_inf : polyAtInf q_r ≠ 0 := mt polyAtInf_eq_zero_iff.mp hqr_ne
      refine ⟨q_r, hqr_ne, hr_lt, ?_⟩
      have hfrac_le : infFracAbs (2 : ℝ) (polyAtInf q_r * α) ≤
          infAbs (2 : ℝ) (polyAtInf q_r * α - polyAtInf p_r) :=
        infFracAbs_le_infAbs_sub_polyAtInf h2 _ p_r
      have herr_eq : polyAtInf q_r * α - polyAtInf p_r =
          polyAtInf q_r * (α - cfConv (cfPartialQuot α) r) := by
        rw [mul_sub, cfConv_def, mul_div_cancel₀ _ hqr_inf]
      have herr_abs : infAbs (2 : ℝ) (polyAtInf q_r * α - polyAtInf p_r) =
          (2 : ℝ) ^ (-((cfDen (cfPartialQuot α) (r + 1)).natDegree : ℤ)) := by
        rw [herr_eq, infAbs_mul h2, infAbs_sub_cfConv_cfPartialQuot hm_spec.1, mul_inv,
          mul_inv_cancel_left₀ (infAbs_pos_of_ne_zero h2 hqr_inf).ne',
          infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hm_spec.1), ← zpow_natCast, zpow_neg]
      refine hfrac_le.trans_lt (herr_abs ▸ ?_)
      rw [zpow_lt_zpow_iff_right₀ h2]
      omega
    · push Not at hex
      have hfin : ∃ N : ℕ, IsCfIndex α N ∧ cfRem α N = 0 := by
        by_contra hinf
        push Not at hinf
        have hall : ∀ k : ℕ, IsCfIndex α k := by
          intro k
          induction k with
          | zero => exact isCfIndex_zero α
          | succ m ih => exact (isCfIndex_succ_iff α m).mpr (hinf m ih)
        have hge := natDegree_cfDen_ge_of_isCfIndex (hall h)
        have hlt := hex h (hall h)
        omega
      obtain ⟨N, hN_idx, hN_rem⟩ := hfin
      exfalso
      apply hne
      rw [hankelDet_coeff_eq_zero_iff α hh]
      let q_N := cfDen (cfPartialQuot α) N
      let p_N := cfNum (cfPartialQuot α) N
      have hqN_ne : q_N ≠ 0 := cfDen_ne_zero_of_isCfIndex hN_idx
      have hqN_inf : polyAtInf q_N ≠ 0 := mt polyAtInf_eq_zero_iff.mp hqN_ne
      have hα_eq : α = cfConv (cfPartialQuot α) N :=
        cfConv_cfPartialQuot_of_cfRem_eq_zero hN_idx hN_rem
      have hprod_eq : polyAtInf q_N * α = polyAtInf p_N := by
        calc
          polyAtInf q_N * α
            = polyAtInf q_N * (polyAtInf p_N / polyAtInf q_N) :=
              congrArg (fun x ↦ polyAtInf q_N * x) hα_eq
          _ = polyAtInf p_N := mul_div_cancel₀ _ hqN_inf
      refine ⟨q_N, hqN_ne, hex N hN_idx, ?_⟩
      rw [hprod_eq, infFracAbs_polyAtInf]
      exact zpow_pos (by norm_num) _
  · -- Step 2: Reverse direction from the best-approximation lower bound.
    rintro ⟨n, _, hn_idx, hn_deg⟩ h0
    rw [hankelDet_coeff_eq_zero_iff α hh] at h0
    obtain ⟨Q, hQ_ne, hQ_deg, hlt⟩ := h0
    have hge := infFracAbs_mul_ge_of_natDegree_lt hn_idx hQ_ne (hn_deg ▸ hQ_deg)
    rw [infAbs_polyAtInf (cfDen_ne_zero_of_isCfIndex hn_idx), hn_deg, ← zpow_natCast] at hge
    rw [zpow_neg] at hlt
    linarith

/-- For the continued fraction $\xi = [0; z, z, \dots] \in \mathbb{F}_2((z^{-1}))$, every Hankel
determinant $\Delta_h(\xi)$ ($h \ge 1$) is nonzero. -/
theorem hankelDet_zmodTwo_X_ne_zero {h : ℕ} (hh : 1 ≤ h) :
    hankelDet (fun n ↦ (cfLimit cfSeqZModTwoX).coeff (n : ℤ)) h ≠ 0 := by
  rw [hankelDet_coeff_ne_zero_iff _ hh]
  refine ⟨h, hh, ?_, ?_⟩
  · rw [isCfIndex_iff_coe_le_cfLength, (cfLength_eq_top_iff _).mpr cfPartialQuot_zmodTwo_X.1]
    exact le_top
  · rw [natDegree_cfDen_cfPartialQuot cfPartialQuot_zmodTwo_X.1,
      cfDenDegSum_zmodTwo_X]

end HankelContinuedFractionCriterion

end LaurentSeries
