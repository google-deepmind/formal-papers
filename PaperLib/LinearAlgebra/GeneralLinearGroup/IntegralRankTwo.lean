module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Torsion Orders and Unipotent Powers in $\mathrm{GL}_2(\mathbb{Z})$

This module characterizes the possible finite multiplicative orders of elements in the rank-two
integral general linear group $\mathrm{GL}_2(\mathbb{Z}) =
\mathrm{GL}(\mathrm{Fin}\;2, \mathbb{Z})$, following Baake and Roberts (1997), and establishes
explicit power formulas for unipotent elements.

## Main declarations

- `Matrix.GeneralLinearGroup.det_val_eq_one_or_neg_one`: every $g \in \mathrm{GL}_2(\mathbb{Z})$
  has $\det(g) \in \{1, -1\}$.
- `Matrix.GeneralLinearGroup.mkOfDetEqOne`, `Matrix.GeneralLinearGroup.mkOfDetEqNegOne`,
  `Matrix.GeneralLinearGroup.val_inv_of_det_eq_one`,
  `Matrix.GeneralLinearGroup.val_inv_of_det_eq_neg_one`: constructors and explicit inverse
  formulas in $\mathrm{GL}_2(\mathbb{Z})$.
- `Matrix.GeneralLinearGroup.pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero`,
  `Matrix.GeneralLinearGroup.zpow_eq_one_add_zsmul_of_sub_one_sq_eq_zero`: natural and integer
  power formulas for matrices satisfying $(g - 1)^2 = 0$.
- `Matrix.GeneralLinearGroup.orderOf_eq_one_iff`,
  `Matrix.GeneralLinearGroup.orderOf_eq_two_iff`,
  `Matrix.GeneralLinearGroup.orderOf_eq_three_iff`,
  `Matrix.GeneralLinearGroup.orderOf_eq_four_iff`,
  `Matrix.GeneralLinearGroup.orderOf_eq_six_iff`,
  `Matrix.GeneralLinearGroup.orderOf_mem_of_int`: exact trace-determinant characterization of
  elements of orders $1, 2, 3, 4, 6$ and proof that no other finite orders occur in
  $\mathrm{GL}_2(\mathbb{Z})$.

## References

* T. Nasybullov, I. Novikov, *Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$*,
  arXiv:2408.06589 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

section Helpers

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma of2_00 (a b c d : ℤ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a := rfl

private lemma of2_01 (a b c d : ℤ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = b := rfl

private lemma of2_10 (a b c d : ℤ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := rfl

private lemma of2_11 (a b c d : ℤ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d := rfl

private lemma mat_sq_eq_trace_smul_sub_det_smul (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  apply mat2_ext <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> ring

private lemma gl_sq_val (g : GL (Fin 2) ℤ) :
    (g ^ 2).val = g.val.trace • g.val - g.val.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [Units.val_pow_eq_pow_val, mat_sq_eq_trace_smul_sub_det_smul]

/-- Every matrix in `GL (Fin 2) ℤ` has determinant `1` or `-1`. -/
theorem det_val_eq_one_or_neg_one (g : GL (Fin 2) ℤ) : g.val.det = 1 ∨ g.val.det = -1 := by
  have hu : IsUnit g.val.det := by
    rw [← val_det_apply]
    exact Units.isUnit g.det
  exact Int.isUnit_iff.mp hu

/-- Construct an element of `GL (Fin 2) ℤ` from an integer matrix of determinant `1`. -/
def mkOfDetEqOne (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) : GL (Fin 2) ℤ where
  val := M
  inv := !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  val_inv := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    apply mat2_ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of2_00, of2_01, of2_10, of2_11,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  inv_val := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    apply mat2_ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of2_00, of2_01, of2_10, of2_11,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd

/-- Construct an element of `GL (Fin 2) ℤ` from an integer matrix of determinant `-1`. -/
def mkOfDetEqNegOne (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = -1) : GL (Fin 2) ℤ where
  val := M
  inv := !![-M 1 1, M 0 1; M 1 0, -M 0 0]
  val_inv := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by simpa [Matrix.det_fin_two] using hdet
    apply mat2_ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of2_00, of2_01, of2_10, of2_11,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd
  inv_val := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by simpa [Matrix.det_fin_two] using hdet
    apply mat2_ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of2_00, of2_01, of2_10, of2_11,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd

@[simp] theorem val_mkOfDetEqOne (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) :
    (mkOfDetEqOne M hdet).val = M := rfl

@[simp] theorem val_mkOfDetEqNegOne (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = -1) :
    (mkOfDetEqNegOne M hdet).val = M := rfl

/-- Explicit inverse matrix of `g : GL (Fin 2) ℤ` when `g.val.det = 1`. -/
theorem val_inv_of_det_eq_one {g : GL (Fin 2) ℤ} (hdet : g.val.det = 1) :
    g⁻¹.val = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
  have heq : g = mkOfDetEqOne g.val hdet := Units.ext rfl
  rw [heq]; rfl

/-- Explicit inverse matrix of `g : GL (Fin 2) ℤ` when `g.val.det = -1`. -/
theorem val_inv_of_det_eq_neg_one {g : GL (Fin 2) ℤ} (hdet : g.val.det = -1) :
    g⁻¹.val = !![-g 1 1, g 0 1; g 1 0, -g 0 0] := by
  have heq : g = mkOfDetEqNegOne g.val hdet := Units.ext rfl
  rw [heq]; rfl

private def lucasSeq (t d : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => t * lucasSeq t d (k + 1) - d * lucasSeq t d k

private lemma pow_succ_eq_lucasSeq (M : Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ) :
    M ^ (k + 1) = lucasSeq M.trace M.det (k + 1) • M -
      (M.det * lucasSeq M.trace M.det k) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction k with
  | zero =>
    simp [pow_one, lucasSeq]
  | succ k ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← sq,
      mat_sq_eq_trace_smul_sub_det_smul]
    apply mat2_ext <;>
      simp only [lucasSeq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

private lemma lucasSeq_abs_strictMono {t d : ℤ} (ht : 3 ≤ |t|) (hd : d = 1 ∨ d = -1) :
    ∀ k : ℕ, |lucasSeq t d k| < |lucasSeq t d (k + 1)| := by
  intro k
  induction k with
  | zero => simp [lucasSeq]
  | succ k ih =>
    have hd1 : |d| = 1 := by rcases hd with rfl | rfl <;> simp
    have htri : |t * lucasSeq t d (k + 1)| ≤
        |lucasSeq t d (k + 2)| + |d * lucasSeq t d k| := by
      have h1 := abs_sub_abs_le_abs_sub (t * lucasSeq t d (k + 1)) (d * lucasSeq t d k)
      change _ ≤ |lucasSeq t d (k + 2)| at h1
      linarith
    rw [abs_mul, abs_mul, hd1, one_mul] at htri
    have hpos : 0 < |lucasSeq t d (k + 1)| := lt_of_le_of_lt (abs_nonneg _) ih
    have h3 : 3 * |lucasSeq t d (k + 1)| ≤ |t| * |lucasSeq t d (k + 1)| :=
      mul_le_mul_of_nonneg_right ht (le_of_lt hpos)
    linarith

private lemma abs_trace_le_two_of_orderOf_ne_zero {g : GL (Fin 2) ℤ} (hn : orderOf g ≠ 0) :
    |g.val.trace| ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have ht : 3 ≤ |g.val.trace| := by omega
  have hd := det_val_eq_one_or_neg_one g
  have hmono := lucasSeq_abs_strictMono ht hd
  have hu_pos : ∀ k : ℕ, 0 < |lucasSeq g.val.trace g.val.det (k + 1)| :=
    fun k ↦ lt_of_le_of_lt (abs_nonneg _) (hmono k)
  have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have hval : g.val ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hm, pow_succ_eq_lucasSeq] at hval
  have hu0 : lucasSeq g.val.trace g.val.det (m + 1) ≠ 0 := abs_pos.mp (hu_pos m)
  have h01 : g.val 0 1 = 0 := by
    have h := congrFun (congrFun hval 0) 1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hu0
  have h10 : g.val 1 0 = 0 := by
    have h := congrFun (congrFun hval 1) 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hu0
  have h00_11 : g.val 0 0 = g.val 1 1 := by
    have h0 := congrFun (congrFun hval 0) 0
    have h1 := congrFun (congrFun hval 1) 1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      mul_one] at h0 h1
    have hdiff : lucasSeq g.val.trace g.val.det (m + 1) * (g.val 0 0 - g.val 1 1) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hu0)
  have hdet_eq : g.val.det = g.val 0 0 ^ 2 := by
    rw [Matrix.det_fin_two, h01, h10, h00_11]; ring
  have htr_eq : g.val.trace = 2 * g.val 0 0 := by
    rw [Matrix.trace_fin_two, h00_11]; ring
  rcases hd with hd1 | hdm1
  · rw [hd1] at hdet_eq
    rcases sq_eq_one_iff.mp hdet_eq.symm with ha | ha <;>
      · rw [htr_eq, ha] at ht; norm_num at ht
  · rw [hdm1] at hdet_eq
    nlinarith [sq_nonneg (g.val 0 0)]

/-- Unipotent power formula for `g : GL (Fin 2) ℤ` with `(g.val - 1) ^ 2 = 0`. -/
theorem pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero {g : GL (Fin 2) ℤ}
    (hsq : (g.val - 1) ^ 2 = 0) (n : ℕ) :
    (g ^ n).val = 1 + (n : ℤ) • (g.val - 1) := by
  induction n with
  | zero =>
    apply mat2_ext <;> simp only [pow_zero, Units.val_one, Nat.cast_zero, zero_smul, add_zero]
  | succ n ih =>
    have hstep : (1 + (n : ℤ) • (g.val - 1)) * g.val =
        1 + ((n : ℤ) + 1) • (g.val - 1) + (n : ℤ) • ((g.val - 1) ^ 2) := by
      calc (1 + (n : ℤ) • (g.val - 1)) * g.val
          = (1 + (n : ℤ) • (g.val - 1)) * (1 + (g.val - 1)) := by
              congr 1; exact (add_sub_cancel 1 g.val).symm
        _ = 1 + ((n : ℤ) + 1) • (g.val - 1) + (n : ℤ) • ((g.val - 1) ^ 2) := by
          apply mat2_ext <;>
            simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
              smul_eq_mul, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> ring
    rw [pow_succ, Units.val_mul, ih, hstep, hsq, smul_zero, add_zero, Nat.cast_add_one]

private lemma sub_one_sq_eq_zero_of_det_one_trace_two {g : GL (Fin 2) ℤ}
    (hdet : g.val.det = 1) (htr : g.val.trace = 2) : (g.val - 1) ^ 2 = 0 := by
  have hsq : g.val ^ 2 - 2 • g.val + 1 = 0 := by
    rw [mat_sq_eq_trace_smul_sub_det_smul, hdet, htr]
    apply mat2_ext <;>
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] <;> ring
  calc (g.val - 1) ^ 2 = g.val ^ 2 - 2 • g.val + 1 := by
        apply mat2_ext <;>
          simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> ring
    _ = 0 := hsq

/-- Integer power formula for `g : GL (Fin 2) ℤ` with `(g.val - 1) ^ 2 = 0`. -/
theorem zpow_eq_one_add_zsmul_of_sub_one_sq_eq_zero {g : GL (Fin 2) ℤ}
    (hsq : (g.val - 1) ^ 2 = 0) (m : ℤ) :
    (g ^ m).val = 1 + m • (g.val - 1) := by
  have hmul_id : (1 + (g.val - 1)) * (1 - (g.val - 1)) = 1 := by
    calc (1 + (g.val - 1)) * (1 - (g.val - 1)) = 1 - (g.val - 1) ^ 2 := by
          apply mat2_ext <;>
            simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
              Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> ring
      _ = 1 := by rw [hsq, sub_zero]
  have hmul_id' : (1 - (g.val - 1)) * (1 + (g.val - 1)) = 1 := by
    calc (1 - (g.val - 1)) * (1 + (g.val - 1)) = 1 - (g.val - 1) ^ 2 := by
          apply mat2_ext <;>
            simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
              Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> ring
      _ = 1 := by rw [hsq, sub_zero]
  have hinv : g⁻¹.val = 1 - (g.val - 1) := by
    let u : GL (Fin 2) ℤ := ⟨g.val, 1 - (g.val - 1),
      by simpa [add_sub_cancel] using hmul_id, by simpa [add_sub_cancel] using hmul_id'⟩
    have hu : u = g := Units.ext rfl
    rw [← hu]; rfl
  have hinv_sq : (g⁻¹.val - 1) ^ 2 = 0 := by
    rw [hinv, sub_sub_cancel_left, neg_sq]; exact hsq
  cases m with
  | ofNat n =>
    change (g ^ n).val = 1 + (n : ℤ) • (g.val - 1)
    exact pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero hsq n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero hinv_sq (n + 1),
      hinv, sub_sub_cancel_left, Int.negSucc_eq]
    apply mat2_ext <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul, Nat.cast_add_one] <;> ring

end Helpers

section FiniteOrders

private lemma orderOf_pow_ne_zero {g : GL (Fin 2) ℤ} (hn : orderOf g ≠ 0) (k : ℕ) :
    orderOf (g ^ k) ≠ 0 := by
  have hdvd : orderOf (g ^ k) ∣ orderOf g := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  exact ne_of_gt (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn))

private lemma eq_one_of_one_add_nsmul_eq_one {u : GL (Fin 2) ℤ} {k : ℕ} (hk : k ≠ 0)
    (h : 1 + (k : ℤ) • (u.val - 1) = 1) : u = 1 := by
  have hmul : (k : ℤ) • (u.val - 1) = 0 := add_left_cancel (h.trans (add_zero 1).symm)
  have hsub : u.val - 1 = 0 := by
    apply mat2_ext
    · have e := congrFun (congrFun hmul 0) 0
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
      exact (mul_eq_zero.mp e).resolve_left (Int.natCast_ne_zero.mpr hk)
    · have e := congrFun (congrFun hmul 0) 1
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
      exact (mul_eq_zero.mp e).resolve_left (Int.natCast_ne_zero.mpr hk)
    · have e := congrFun (congrFun hmul 1) 0
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
      exact (mul_eq_zero.mp e).resolve_left (Int.natCast_ne_zero.mpr hk)
    · have e := congrFun (congrFun hmul 1) 1
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
      exact (mul_eq_zero.mp e).resolve_left (Int.natCast_ne_zero.mpr hk)
  exact Units.ext (sub_eq_zero.mp hsub)

/-- An element `g : GL (Fin 2) ℤ` has multiplicative order `1` iff `g = 1`. -/
theorem orderOf_eq_one_iff (g : GL (Fin 2) ℤ) : orderOf g = 1 ↔ g = 1 :=
  _root_.orderOf_eq_one_iff

/-- An element `g : GL (Fin 2) ℤ` has multiplicative order `2` iff `g = -1` or
`g.val.det = -1 ∧ g.val.trace = 0`. -/
theorem orderOf_eq_two_iff (g : GL (Fin 2) ℤ) :
    orderOf g = 2 ↔ g = -1 ∨ (g.val.det = -1 ∧ g.val.trace = 0) := by
  constructor
  · intro hg2
    have hsq : g ^ 2 = 1 := calc
      g ^ 2 = g ^ orderOf g := by rw [hg2]
      _ = 1 := pow_orderOf_eq_one g
    have hne1 : g ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hg2; omega
    have hval : g.val.trace • g.val - g.val.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← gl_sq_val, hsq, Units.val_one]
    rcases det_val_eq_one_or_neg_one g with hdet | hdet
    · left
      rw [hdet, one_smul, sub_eq_iff_eq_add] at hval
      by_cases htr0 : g.val.trace = 0
      · rw [htr0, zero_smul] at hval
        have h00 := congrFun (congrFun hval 0) 0; simp at h00
      · have h01 : g.val 0 1 = 0 :=
          (mul_eq_zero.mp (by simpa using congrFun (congrFun hval 0) 1)).resolve_left htr0
        have h10 : g.val 1 0 = 0 :=
          (mul_eq_zero.mp (by simpa using congrFun (congrFun hval 1) 0)).resolve_left htr0
        have h00 : g.val.trace * g.val 0 0 = 2 := by
          simpa using congrFun (congrFun hval 0) 0
        have h11 : g.val.trace * g.val 1 1 = 2 := by
          simpa using congrFun (congrFun hval 1) 1
        have hdiag : g.val 0 0 = g.val 1 1 := mul_left_cancel₀ htr0 (h00.trans h11.symm)
        have hd : g.val 0 0 ^ 2 = 1 := by
          simpa [sq, Matrix.det_fin_two, h01, h10, hdiag] using hdet
        rcases sq_eq_one_iff.mp hd with ha | ha
        · exfalso; apply hne1; apply Units.ext; apply mat2_ext <;> simp [ha, ← hdiag, h01, h10]
        · apply Units.ext; apply mat2_ext <;> simp [ha, ← hdiag, h01, h10]
    · right
      refine ⟨hdet, ?_⟩
      rw [hdet, neg_one_smul, sub_neg_eq_add, add_eq_right] at hval
      by_contra htr0
      have h00 : g.val 0 0 = 0 :=
        (mul_eq_zero.mp (by simpa using congrFun (congrFun hval 0) 0)).resolve_left htr0
      have h11 : g.val 1 1 = 0 :=
        (mul_eq_zero.mp (by simpa using congrFun (congrFun hval 1) 1)).resolve_left htr0
      rw [Matrix.trace_fin_two, h00, h11] at htr0; exact htr0 rfl
  · rintro (rfl | ⟨hdet, htr⟩)
    · rw [orderOf_eq_iff (by omega)]
      refine ⟨Units.ext (mat2_ext (by simp [sq]) (by simp [sq]) (by simp [sq]) (by simp [sq])),
        fun m hm hm0 ↦ ?_⟩
      interval_cases m
      intro h1
      have h := congrArg (fun u : GL (Fin 2) ℤ ↦ u 0 0) h1; simp at h
    · rw [orderOf_eq_iff (by omega)]
      refine ⟨?_, fun m hm hm0 ↦ ?_⟩
      · apply Units.ext
        have h := gl_sq_val g
        rw [hdet, htr, zero_smul, neg_one_smul, zero_sub, neg_neg] at h
        exact h
      · interval_cases m
        intro h1; rw [pow_one] at h1; rw [h1, Units.val_one, Matrix.det_one] at hdet; omega

/-- An element `g : GL (Fin 2) ℤ` has multiplicative order `4` iff
`g.val.det = 1 ∧ g.val.trace = 0`. -/
theorem orderOf_eq_four_iff (g : GL (Fin 2) ℤ) :
    orderOf g = 4 ↔ g.val.det = 1 ∧ g.val.trace = 0 := by
  constructor
  · intro hg4
    have hsq_ord : orderOf (g ^ 2) = 2 := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨by rw [← pow_mul, show 2 * 2 = 4 from rfl, ← hg4, pow_orderOf_eq_one],
        fun m hm hm0 ↦ ?_⟩
      interval_cases m
      rw [pow_one]
      exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
    have hsq_cases := (orderOf_eq_two_iff (g ^ 2)).mp hsq_ord
    rcases hsq_cases with hneg1 | ⟨hdet2, _⟩
    · have hval : g.val.trace • g.val - g.val.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
        rw [← gl_sq_val, hneg1, Units.val_neg, Units.val_one]
      rcases det_val_eq_one_or_neg_one g with hdet | hdet
      · refine ⟨hdet, ?_⟩
        rw [hdet, one_smul, sub_eq_iff_eq_add] at hval
        by_contra htr0
        have h00 : g.val 0 0 = 0 :=
          (mul_eq_zero.mp (by simpa using congrFun (congrFun hval 0) 0)).resolve_left htr0
        have h11 : g.val 1 1 = 0 :=
          (mul_eq_zero.mp (by simpa using congrFun (congrFun hval 1) 1)).resolve_left htr0
        rw [Matrix.trace_fin_two, h00, h11] at htr0; exact htr0 rfl
      · exfalso
        have h00 := congrFun (congrFun hval 0) 0
        have h11 := congrFun (congrFun hval 1) 1
        rw [hdet] at h00 h11
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Matrix.neg_apply, mul_one] at h00 h11
        rw [Matrix.trace_fin_two] at h00 h11
        nlinarith [sq_nonneg (g.val 0 0 + g.val 1 1)]
    · exfalso
      have hdet_sq : (g ^ 2).val.det = g.val.det ^ 2 := by
        rw [Units.val_pow_eq_pow_val, Matrix.det_pow]
      rcases det_val_eq_one_or_neg_one g with hdet | hdet <;>
        rw [hdet] at hdet_sq <;> omega
  · rintro ⟨hdet, htr⟩
    have hsq : g ^ 2 = -1 := by
      apply Units.ext
      have h := gl_sq_val g
      rw [hdet, htr, zero_smul, one_smul, zero_sub] at h
      exact h
    rw [orderOf_eq_iff (by omega)]
    refine ⟨by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; simp [sq], fun m hm hm0 ↦ ?_⟩
    interval_cases m
    · intro h1; rw [pow_one] at h1; rw [h1, Units.val_one, Matrix.trace_one] at htr; simp at htr
    · intro h2; rw [hsq] at h2
      have h := congrArg (fun u : GL (Fin 2) ℤ ↦ u 0 0) h2; simp at h
    · intro h3
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hsq, pow_one, neg_one_mul] at h3
      have hg_neg1 : g = -1 := neg_eq_iff_eq_neg.mp h3
      rw [hg_neg1, Units.val_neg, Units.val_one, Matrix.trace_neg, Matrix.trace_one] at htr
      simp at htr

/-- An element `g : GL (Fin 2) ℤ` has multiplicative order `6` iff
`g.val.det = 1 ∧ g.val.trace = 1`. -/
theorem orderOf_eq_six_iff (g : GL (Fin 2) ℤ) :
    orderOf g = 6 ↔ g.val.det = 1 ∧ g.val.trace = 1 := by
  constructor
  · intro hg6
    rcases det_val_eq_one_or_neg_one g with hdet | hdet
    · refine ⟨hdet, ?_⟩
      have hcube_ord : orderOf (g ^ 3) = 2 := by
        rw [orderOf_eq_iff (by omega)]
        refine ⟨by rw [← pow_mul, show 3 * 2 = 6 from rfl, ← hg6, pow_orderOf_eq_one],
          fun m hm hm0 ↦ ?_⟩
        interval_cases m
        rw [pow_one]
        exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
      have hcube_cases := (orderOf_eq_two_iff (g ^ 3)).mp hcube_ord
      have hcube : g ^ 3 = -1 := by
        rcases hcube_cases with h | ⟨hdet3, _⟩
        · exact h
        · exfalso
          have hdet_cube : (g ^ 3).val.det = g.val.det ^ 3 := by
            rw [Units.val_pow_eq_pow_val, Matrix.det_pow]
          rw [hdet3, hdet] at hdet_cube
          norm_num at hdet_cube
      have hcube_val : (g ^ 3).val = -1 := by rw [hcube, Units.val_neg, Units.val_one]
      rw [Units.val_pow_eq_pow_val, pow_succ, mat_sq_eq_trace_smul_sub_det_smul, sub_mul,
        smul_mul_assoc, smul_mul_assoc, one_mul, ← sq, mat_sq_eq_trace_smul_sub_det_smul]
        at hcube_val
      have htr_le : |g.val.trace| ≤ 2 := abs_trace_le_two_of_orderOf_ne_zero (by omega)
      have htr_abs : -2 ≤ g.val.trace ∧ g.val.trace ≤ 2 := abs_le.mp htr_le
      have htr_vals : g.val.trace ∈ ({-2, -1, 0, 1, 2} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      rcases htr_vals with htr | htr | htr | htr | htr
      · exfalso
        rw [hdet, htr] at hcube_val
        have h00 := congrFun (congrFun hcube_val 0) 0
        have h01 := congrFun (congrFun hcube_val 0) 1
        have h10 := congrFun (congrFun hcube_val 1) 0
        have h11 := congrFun (congrFun hcube_val 1) 1
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
          Matrix.neg_apply, mul_one, mul_zero] at h00 h01 h10 h11
        have hg_neg1 : g = -1 := by
          apply Units.ext; apply mat2_ext <;>
            simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> omega
        have h2 : orderOf g = 2 := (orderOf_eq_two_iff g).mpr (Or.inl hg_neg1)
        omega
      · exfalso
        rw [hdet, htr] at hcube_val
        have h00 := congrFun (congrFun hcube_val 0) 0
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Matrix.neg_apply, mul_one] at h00
        omega
      · exfalso
        have h4 : orderOf g = 4 := (orderOf_eq_four_iff g).mpr ⟨hdet, htr⟩
        omega
      · exact htr
      · exfalso
        have hpow6 : (g ^ 6).val = 1 := by rw [← hg6, pow_orderOf_eq_one, Units.val_one]
        rw [pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero
          (sub_one_sq_eq_zero_of_det_one_trace_two hdet htr) 6] at hpow6
        have hg1 : g = 1 := eq_one_of_one_add_nsmul_eq_one (by decide) hpow6
        rw [hg1, orderOf_one] at hg6; omega
    · exfalso
      have hsq_tr : (g ^ 2).val.trace = g.val.trace ^ 2 + 2 := by
        rw [gl_sq_val, hdet]
        simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
          Fintype.card_fin]
        ring
      have hsq_ord : orderOf (g ^ 2) ≠ 0 := orderOf_pow_ne_zero (by omega) 2
      have hsq_le : |(g ^ 2).val.trace| ≤ 2 := abs_trace_le_two_of_orderOf_ne_zero hsq_ord
      have hsq_abs := abs_le.mp hsq_le
      rw [hsq_tr] at hsq_abs
      have htr0 : g.val.trace = 0 := by nlinarith [hsq_abs.2]
      have h2 : orderOf g = 2 := (orderOf_eq_two_iff g).mpr (Or.inr ⟨hdet, htr0⟩)
      omega
  · rintro ⟨hdet, htr⟩
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    have ht : g 0 0 + g 1 1 = 1 := by simpa [Matrix.trace_fin_two] using htr
    have hsq : (g ^ 2).val = g.val - 1 := by
      rw [gl_sq_val, hdet, htr]
      apply mat2_ext <;>
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> ring
    have hcube : g ^ 3 = -1 := by
      apply Units.ext
      rw [pow_succ, Units.val_mul, hsq]
      apply mat2_ext <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Units.val_neg,
          Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      · linear_combination -hd + g 0 0 * ht
      · linear_combination g 0 1 * ht
      · linear_combination g 1 0 * ht
      · linear_combination -hd + g 1 1 * ht
    rw [orderOf_eq_iff (by omega)]
    refine ⟨by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hcube]; simp [sq], fun m hm hm0 ↦ ?_⟩
    interval_cases m
    · intro h1; rw [pow_one] at h1; rw [h1, Units.val_one, Matrix.trace_one] at htr; simp at htr
    · intro h2
      have h := congrArg (fun u : GL (Fin 2) ℤ ↦ u 0 0) h2
      have h' := congrArg (fun u : GL (Fin 2) ℤ ↦ u 1 1) h2
      change (g ^ 2).val 0 0 = 1 at h; change (g ^ 2).val 1 1 = 1 at h'
      rw [hsq] at h h'; simp at h h'; omega
    · intro h3; rw [hcube] at h3
      have h := congrArg (fun u : GL (Fin 2) ℤ ↦ u 0 0) h3; simp at h
    · intro h4
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, hcube, pow_one, neg_one_mul] at h4
      have hg_neg1 : g = -1 := neg_eq_iff_eq_neg.mp h4
      rw [hg_neg1, Units.val_neg, Units.val_one, Matrix.trace_neg, Matrix.trace_one] at htr
      simp at htr
    · intro h5
      have hg1 : g = 1 := by
        calc g = g ^ 6 * (g ^ 5)⁻¹ := by group
          _ = 1 := by
            rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hcube, h5]; simp [sq]
      rw [hg1, Units.val_one, Matrix.trace_one] at htr; simp at htr

/-- An element `g : GL (Fin 2) ℤ` has multiplicative order `3` iff
`g.val.det = 1 ∧ g.val.trace = -1`. -/
theorem orderOf_eq_three_iff (g : GL (Fin 2) ℤ) :
    orderOf g = 3 ↔ g.val.det = 1 ∧ g.val.trace = -1 := by
  constructor
  · intro hg3
    have hcube : g ^ 3 = 1 := calc
      g ^ 3 = g ^ orderOf g := by rw [hg3]
      _ = 1 := pow_orderOf_eq_one g
    have hne1 : g ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hg3; omega
    have htr_le : |g.val.trace| ≤ 2 := abs_trace_le_two_of_orderOf_ne_zero (by omega)
    have htr_abs := abs_le.mp htr_le
    rcases det_val_eq_one_or_neg_one g with hdet | hdet
    · refine ⟨hdet, ?_⟩
      have htr_vals : g.val.trace ∈ ({-2, -1, 0, 1, 2} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      rcases htr_vals with htr | htr | htr | htr | htr
      · exfalso
        have hneg : (-g).val.det = 1 ∧ (-g).val.trace = 2 := by
          simp [Matrix.det_fin_two, Matrix.trace_fin_two] at hdet htr ⊢; omega
        have hneg_sq : (-g) ^ 2 = g ^ 2 := neg_sq g
        have hpow6 : ((-g) ^ 6).val = 1 := by
          calc ((-g) ^ 6).val = (((-g) ^ 2) ^ 3).val := by rw [← pow_mul]
            _ = ((g ^ 2) ^ 3).val := by rw [hneg_sq]
            _ = ((g ^ 3) ^ 2).val := by rw [← pow_mul, ← pow_mul]
            _ = 1 := by rw [hcube]; simp
        rw [pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero
          (sub_one_sq_eq_zero_of_det_one_trace_two hneg.1 hneg.2) 6] at hpow6
        have hneg1 : -g = 1 := eq_one_of_one_add_nsmul_eq_one (by decide) hpow6
        have hg_neg1 : g = -1 := neg_eq_iff_eq_neg.mp hneg1
        rw [hg_neg1] at hg3
        have h2 : orderOf (-1 : GL (Fin 2) ℤ) = 2 := (orderOf_eq_two_iff _).mpr (Or.inl rfl)
        omega
      · exact htr
      · exfalso
        have h4 : orderOf g = 4 := (orderOf_eq_four_iff g).mpr ⟨hdet, htr⟩
        omega
      · exfalso
        have h6 : orderOf g = 6 := (orderOf_eq_six_iff g).mpr ⟨hdet, htr⟩
        omega
      · exfalso
        have hpow3 : (g ^ 3).val = 1 := by rw [hcube, Units.val_one]
        rw [pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero
          (sub_one_sq_eq_zero_of_det_one_trace_two hdet htr) 3] at hpow3
        exact hne1 (eq_one_of_one_add_nsmul_eq_one (by decide) hpow3)
    · exfalso
      have hsq_tr : (g ^ 2).val.trace = g.val.trace ^ 2 + 2 := by
        rw [gl_sq_val, hdet]
        simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
          Fintype.card_fin]
        ring
      have hsq_ord : orderOf (g ^ 2) ≠ 0 := orderOf_pow_ne_zero (by omega) 2
      have hsq_le : |(g ^ 2).val.trace| ≤ 2 := abs_trace_le_two_of_orderOf_ne_zero hsq_ord
      have hsq_abs := abs_le.mp hsq_le
      rw [hsq_tr] at hsq_abs
      have htr0 : g.val.trace = 0 := by nlinarith [hsq_abs.2]
      have h2 : orderOf g = 2 := (orderOf_eq_two_iff g).mpr (Or.inr ⟨hdet, htr0⟩)
      omega
  · rintro ⟨hdet, htr⟩
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    have ht : g 0 0 + g 1 1 = -1 := by simpa [Matrix.trace_fin_two] using htr
    have hsq : (g ^ 2).val = -g.val - 1 := by
      rw [gl_sq_val, hdet, htr]
      apply mat2_ext <;>
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
          Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;> ring
    rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, fun m hm hm0 ↦ ?_⟩
    · apply Units.ext
      rw [pow_succ, Units.val_mul, hsq]
      apply mat2_ext <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.neg_apply,
          Units.val_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      · linear_combination hd - g 0 0 * ht
      · linear_combination -g 0 1 * ht
      · linear_combination -g 1 0 * ht
      · linear_combination hd - g 1 1 * ht
    · interval_cases m
      · intro h1; rw [pow_one] at h1; rw [h1, Units.val_one, Matrix.trace_one] at htr; simp at htr
      · intro h2
        have h := congrArg (fun u : GL (Fin 2) ℤ ↦ u 0 0) h2
        have h' := congrArg (fun u : GL (Fin 2) ℤ ↦ u 1 1) h2
        change (g ^ 2).val 0 0 = 1 at h; change (g ^ 2).val 1 1 = 1 at h'
        rw [hsq] at h h'; simp at h h'; omega

/-- Every element of `GL (Fin 2) ℤ` has multiplicative order in `{0, 1, 2, 3, 4, 6}` (where `0`
denotes infinite order in `orderOf`). -/
theorem orderOf_mem_of_int (g : GL (Fin 2) ℤ) : orderOf g ∈ ({0, 1, 2, 3, 4, 6} : Set ℕ) := by
  by_cases hn : orderOf g = 0
  · simp [hn]
  · have htr_le : |g.val.trace| ≤ 2 := abs_trace_le_two_of_orderOf_ne_zero hn
    have htr_abs := abs_le.mp htr_le
    have htr_vals : g.val.trace ∈ ({-2, -1, 0, 1, 2} : Set ℤ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rcases det_val_eq_one_or_neg_one g with hdet | hdet
    · rcases htr_vals with htr | htr | htr | htr | htr
      · have hneg : (-g).val.det = 1 ∧ (-g).val.trace = 2 := by
          simp [Matrix.det_fin_two, Matrix.trace_fin_two] at hdet htr ⊢; omega
        have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
        have hneg_sq : (-g) ^ 2 = g ^ 2 := neg_sq g
        have hpow2 : ((-g) ^ (2 * orderOf g)).val = 1 := by
          calc ((-g) ^ (2 * orderOf g)).val = (((-g) ^ 2) ^ orderOf g).val := by rw [pow_mul]
            _ = ((g ^ 2) ^ orderOf g).val := by rw [hneg_sq]
            _ = ((g ^ orderOf g) ^ 2).val := by rw [← pow_mul, mul_comm, pow_mul]
            _ = 1 := by rw [hpow]; simp
        rw [pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero
          (sub_one_sq_eq_zero_of_det_one_trace_two hneg.1 hneg.2) (2 * orderOf g)] at hpow2
        have hneg1 : -g = 1 := eq_one_of_one_add_nsmul_eq_one (by omega) hpow2
        have h2 : orderOf g = 2 := (orderOf_eq_two_iff g).mpr (Or.inl (neg_eq_iff_eq_neg.mp hneg1))
        simp [h2]
      · have h3 : orderOf g = 3 := (orderOf_eq_three_iff g).mpr ⟨hdet, htr⟩; simp [h3]
      · have h4 : orderOf g = 4 := (orderOf_eq_four_iff g).mpr ⟨hdet, htr⟩; simp [h4]
      · have h6 : orderOf g = 6 := (orderOf_eq_six_iff g).mpr ⟨hdet, htr⟩; simp [h6]
      · have hpow : (g ^ orderOf g).val = 1 := by rw [pow_orderOf_eq_one, Units.val_one]
        rw [pow_eq_one_add_nsmul_of_sub_one_sq_eq_zero
          (sub_one_sq_eq_zero_of_det_one_trace_two hdet htr) (orderOf g)] at hpow
        have hg1 : g = 1 := eq_one_of_one_add_nsmul_eq_one hn hpow
        simp [hg1]
    · rcases htr_vals with htr | htr | htr | htr | htr
      · exfalso
        have hsq_ord : orderOf (g ^ 2) ≠ 0 := orderOf_pow_ne_zero hn 2
        have hsq_abs := abs_le.mp (abs_trace_le_two_of_orderOf_ne_zero hsq_ord)
        have hsq_tr : (g ^ 2).val.trace = g.val.trace ^ 2 + 2 := by
          rw [gl_sq_val, hdet]
          simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
            Fintype.card_fin]
          ring
        rw [hsq_tr, htr] at hsq_abs; norm_num at hsq_abs
      · exfalso
        have hsq_ord : orderOf (g ^ 2) ≠ 0 := orderOf_pow_ne_zero hn 2
        have hsq_abs := abs_le.mp (abs_trace_le_two_of_orderOf_ne_zero hsq_ord)
        have hsq_tr : (g ^ 2).val.trace = g.val.trace ^ 2 + 2 := by
          rw [gl_sq_val, hdet]
          simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
            Fintype.card_fin]
          ring
        rw [hsq_tr, htr] at hsq_abs; norm_num at hsq_abs
      · have h2 : orderOf g = 2 := (orderOf_eq_two_iff g).mpr (Or.inr ⟨hdet, htr⟩); simp [h2]
      · exfalso
        have hsq_ord : orderOf (g ^ 2) ≠ 0 := orderOf_pow_ne_zero hn 2
        have hsq_abs := abs_le.mp (abs_trace_le_two_of_orderOf_ne_zero hsq_ord)
        have hsq_tr : (g ^ 2).val.trace = g.val.trace ^ 2 + 2 := by
          rw [gl_sq_val, hdet]
          simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
            Fintype.card_fin]
          ring
        rw [hsq_tr, htr] at hsq_abs; norm_num at hsq_abs
      · exfalso
        simp only [Set.mem_singleton_iff] at htr
        have hsq_ord : orderOf (g ^ 2) ≠ 0 := orderOf_pow_ne_zero hn 2
        have hsq_abs := abs_le.mp (abs_trace_le_two_of_orderOf_ne_zero hsq_ord)
        have hsq_tr : (g ^ 2).val.trace = g.val.trace ^ 2 + 2 := by
          rw [gl_sq_val, hdet]
          simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
            Fintype.card_fin]
          ring
        rw [hsq_tr, htr] at hsq_abs; norm_num at hsq_abs

end FiniteOrders

end Matrix.GeneralLinearGroup
