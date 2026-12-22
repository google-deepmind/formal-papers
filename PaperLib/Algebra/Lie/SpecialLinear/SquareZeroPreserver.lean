/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Algebra.Lie.SpecialLinear.SquareZeroCone
import PaperLib.Algebra.Lie.SpecialLinear.SquareZeroRank
import PaperLib.Algebra.Lie.SpecialLinear.SquareZeroSubspace
import Mathlib.Tactic.FinCases

/-!
# Square-Zero Preservers on the Special Linear Lie Algebra

This module formalizes Šemrl's classification of bijective linear maps preserving square-zero
matrices on the special linear Lie algebra `LieAlgebra.SpecialLinear.sl ι K`, together with
unconditional sufficiency of scaled conjugation and transpose conjugation, low-rank base cases,
the `2 × 2` determinant characterization, and sharpness counterexamples. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LieAlgebra.SpecialLinear.conjSl`, `LieAlgebra.SpecialLinear.conjTransposeSl`: trace-zero scaled
  conjugation and transpose-conjugation endomorphisms on `sl ι R`.
* `LieAlgebra.SpecialLinear.conjSlEquiv`, `LieAlgebra.SpecialLinear.conjTransposeSlEquiv`:
  trace-zero scaled conjugation and transpose-conjugation linear automorphisms of `sl ι R` for a
  unit scalar `c : Rˣ`.
* `LieAlgebra.SpecialLinear.shearSl2Equiv`: explicit linear automorphism of `sl (Fin 2) K` scaling
  the `(0, 1)` entry by `2` when `(2 : K) ≠ 0`.

## Main results

* `LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl`: Šemrl's classification theorem for
  bijective linear preservers of square-zero matrices on `sl ι K` over an algebraically closed
  field `K` of characteristic zero.
* `LieAlgebra.SpecialLinear.mem_sl_smul_conj`,
  `LieAlgebra.SpecialLinear.mem_sl_smul_conj_transpose`,
  `LieAlgebra.SpecialLinear.squareZeroPreserver_of_conj`,
  `LieAlgebra.SpecialLinear.squareZeroPreserver_of_conj_transpose`: preservation of `sl ι R` and
  of square-zero elements under scaled conjugation and transpose conjugation over any commutative
  ring `R`.
* `LieAlgebra.SpecialLinear.subsingleton_sl_of_card_le_one`,
  `LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl_subsingleton`: unconditional proof of
  the classification conclusion for `Fintype.card ι ≤ 1` over any field `K`.
* `LieAlgebra.SpecialLinear.sl_fin_two_sq_eq_neg_det_smul_one`,
  `LieAlgebra.SpecialLinear.sl_fin_two_sq_eq_zero_iff_det_eq_zero`: Cayley–Hamilton identity and
  determinant characterization of square-zero matrices in `sl (Fin 2) R`.
* `LieAlgebra.SpecialLinear.zero_map_not_bijective_sl`,
  `LieAlgebra.SpecialLinear.shear_not_squareZeroPreserver_sl2`: sharpness counterexamples showing
  that neither bijectivity nor square-zero preservation can be dropped.

## References

* P. Šemrl, "Linear mappings preserving square-zero matrices", *Bull. Austral. Math. Soc.* **48**
  (1993), 365–370, doi:10.1017/s0004972700015811.
* P. Botta, S. Pierce, and W. Watkins, "Linear transformations that preserve the nilpotent
  matrices", *Pacific J. Math.* **104** (1983), no. 1, 39–46, doi:10.2140/pjm.1983.104.39.
* C.-K. Li and N.-K. Tsing, "Linear preserver problems: A brief introduction and some special
  techniques", *Linear Algebra Appl.* **162–164** (1992), 217–235,
  doi:10.1016/0024-3795(92)90377-m.
* Shavkat Ayupov, Karimbergen Kudaybergenov, *Local automorphisms on finite-dimensional Lie and
  Leibniz algebras*, arXiv:1803.03142 (2018) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra.SpecialLinear

open scoped Matrix

/-! ### 1. Šemrl's Classification Theorem -/

private theorem sl_eq_zero_of_subsingleton {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] (z : sl ι R) : z = 0 := by
  ext i j
  rw [Subsingleton.elim j i]
  have htr : Matrix.trace z.val = 0 := z.property
  simpa [Matrix.trace, Matrix.diag, Fintype.sum_subsingleton _ i] using htr

private theorem semrl_squareZero_preserver_sl_fin
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (Ψ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K)
    (hΨ : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → (Ψ x).val ^ 2 = 0) :
    ∃ (c : K) (a : Matrix.GeneralLinearGroup (Fin n) K), c ≠ 0 ∧
      ((∀ x : sl (Fin n) K, (Ψ x).val = c • (a.val * x.val * (a⁻¹).val)) ∨
        (∀ x : sl (Fin n) K, (Ψ x).val = c • (a.val * x.valᵀ * (a⁻¹).val))) := by
  by_cases hn1 : n ≤ 1
  · have : Subsingleton (Fin n) := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hn1)
    refine ⟨1, 1, one_ne_zero, Or.inl fun x ↦ ?_⟩
    rw [sl_eq_zero_of_subsingleton (Ψ x), sl_eq_zero_of_subsingleton x]
    simp
  · by_cases hn2 : n = 2
    · subst hn2
      have : NeZero (3 : K) := ⟨Nat.cast_ne_zero.mpr (by decide)⟩
      obtain ⟨c, a, hc, hform⟩ := semrl_squareZero_preserver_sl_fin_two (K := K) Ψ hΨ
      exact ⟨c, a, hc, Or.inl hform⟩
    · have hn3 : 3 ≤ n := by omega
      have hiff := sq_eq_zero_iff_of_linearEquiv Ψ hΨ
      have hrank1 : ∀ x : sl (Fin n) K, x.val ^ 2 = 0 → x.val.rank = 1 → (Ψ x).val.rank = 1 :=
        fun x hx hr ↦ rank_map_eq_one_of_sq_eq_zero hn3 Ψ hiff hx hr
      exact semrl_squareZero_preserver_sl_of_three_le hn3 Ψ hrank1

/-- **Šemrl's classification of square-zero preservers on $\mathfrak{sl}_\iota(K)$**: over an
algebraically closed field $K$ of characteristic zero, every $K$-linear automorphism
$\Phi : \mathfrak{sl}_\iota(K) \simeq_K \mathfrak{sl}_\iota(K)$ preserving square-zero
elements ($X^2 = 0 \implies \Phi(X)^2 = 0$) is a nonzero scalar multiple of conjugation
$X \mapsto A X A^{-1}$ or transpose conjugation $X \mapsto A X^{\mathsf{T}} A^{-1}$ by some
invertible matrix $A \in \mathrm{GL}_\iota(K)$.

When $|\iota| \le 1$, $\mathfrak{sl}_\iota(K) = \{0\}$ is subsingleton so the conclusion holds
trivially; when $|\iota| = 2$, Cayley–Hamilton gives $X^2 = (-\det X) I_2$ on
$\mathfrak{sl}_2(K)$ and Cartan–Dieudonné yields pure conjugation; when $|\iota| \ge 3$,
bidirectional cone preservation and anticommuting span dimensions yield rank-one preservation,
from which the column/row-line subspace classification yields the result.

Published source: P. Šemrl, *"Linear mappings preserving square-zero matrices"*,
*Bull. Austral. Math. Soc.* **48** (1993), 365–370, Corollary 2. -/
theorem semrl_squareZero_preserver_sl
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : sl ι K ≃ₗ[K] sl ι K)
    (hsq : ∀ x : sl ι K, x.val ^ 2 = 0 → (Φ x).val ^ 2 = 0) :
    ∃ (c : K) (a : Matrix.GeneralLinearGroup ι K), c ≠ 0 ∧
      ((∀ x : sl ι K, (Φ x).val = c • (a.val * x.val * (a⁻¹).val)) ∨
        (∀ x : sl ι K, (Φ x).val = c • (a.val * x.valᵀ * (a⁻¹).val))) :=
  semrl_squareZero_preserver_sl_of_fin semrl_squareZero_preserver_sl_fin Φ hsq

/-! ### 2. Scaled Conjugation and Transpose Conjugation on `sl ι R` -/

section Conjugation

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem trace_smul_conj (c : R) (a : Matrix.GeneralLinearGroup ι R) (M : Matrix ι ι R) :
    Matrix.trace (c • (a.val * M * (a⁻¹).val)) = c • Matrix.trace M := by
  rw [Matrix.trace_smul, Matrix.trace_mul_comm (a.val * M) (a⁻¹).val, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

private theorem smul_conj_cancel_left (c : Rˣ) (a : Matrix.GeneralLinearGroup ι R)
    (M : Matrix ι ι R) :
    ((c⁻¹ : Rˣ) : R) • ((a⁻¹).val * ((c : R) • (a.val * M * (a⁻¹).val)) * a.val) = M := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul]
  rw [Matrix.mul_assoc (a⁻¹).val, Units.inv_mul_cancel_right, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

private theorem sq_smul_conj_eq_zero {c : R} {a : Matrix.GeneralLinearGroup ι R}
    {M : Matrix ι ι R} (hM : M ^ 2 = 0) :
    (c • (a.val * M * (a⁻¹).val)) ^ 2 = 0 := by
  rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul : (a.val * M * (a⁻¹).val) * (a.val * M * (a⁻¹).val) =
      a.val * (M ^ 2) * (a⁻¹).val := by
    calc
      (a.val * M * (a⁻¹).val) * (a.val * M * (a⁻¹).val)
          = a.val * M * ((a⁻¹).val * a.val) * M * (a⁻¹).val := by
            simp only [Matrix.mul_assoc]
      _ = a.val * (M ^ 2) * (a⁻¹).val := by
            rw [Units.inv_mul, Matrix.mul_one, sq]
            simp only [Matrix.mul_assoc]
  rw [hmul, hM, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- Scaled conjugation by an invertible matrix preserves trace zero, hence maps `sl ι R` into
itself. -/
theorem mem_sl_smul_conj (c : R) (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    c • (a.val * x.val * (a⁻¹).val) ∈ sl ι R := by
  change Matrix.trace (c • (a.val * x.val * (a⁻¹).val)) = 0
  have hx : Matrix.trace x.val = 0 := x.property
  rw [trace_smul_conj, hx, smul_zero]

/-- Scaled transpose conjugation by an invertible matrix preserves trace zero, hence maps `sl ι R`
into itself. -/
theorem mem_sl_smul_conj_transpose (c : R) (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    c • (a.val * x.valᵀ * (a⁻¹).val) ∈ sl ι R := by
  change Matrix.trace (c • (a.val * x.valᵀ * (a⁻¹).val)) = 0
  have hx : Matrix.trace x.val = 0 := x.property
  rw [trace_smul_conj, Matrix.trace_transpose, hx, smul_zero]

/-- The $R$-linear endomorphism of `sl ι R` given by $X \mapsto c (A X A^{-1})$. -/
def conjSl (c : R) (a : Matrix.GeneralLinearGroup ι R) : sl ι R →ₗ[R] sl ι R where
  toFun x := ⟨c • (a.val * x.val * (a⁻¹).val), mem_sl_smul_conj c a x⟩
  map_add' x y := by
    ext : 1
    change c • (a.val * (x.val + y.val) * (a⁻¹).val) =
      c • (a.val * x.val * (a⁻¹).val) + c • (a.val * y.val * (a⁻¹).val)
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' r x := by
    ext : 1
    change c • (a.val * (r • x.val) * (a⁻¹).val) = r • (c • (a.val * x.val * (a⁻¹).val))
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm r c]

/-- Evaluation formula for `conjSl`. -/
@[simp]
theorem val_conjSl (c : R) (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    (conjSl c a x).val = c • (a.val * x.val * (a⁻¹).val) := by
  rfl

/-- The $R$-linear endomorphism of `sl ι R` given by $X \mapsto c (A X^{\mathsf{T}} A^{-1})$. -/
def conjTransposeSl (c : R) (a : Matrix.GeneralLinearGroup ι R) : sl ι R →ₗ[R] sl ι R where
  toFun x := ⟨c • (a.val * x.valᵀ * (a⁻¹).val), mem_sl_smul_conj_transpose c a x⟩
  map_add' x y := by
    ext : 1
    change c • (a.val * (x.val + y.val)ᵀ * (a⁻¹).val) =
      c • (a.val * x.valᵀ * (a⁻¹).val) + c • (a.val * y.valᵀ * (a⁻¹).val)
    simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' r x := by
    ext : 1
    change c • (a.val * (r • x.val)ᵀ * (a⁻¹).val) = r • (c • (a.val * x.valᵀ * (a⁻¹).val))
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm r c]

/-- Evaluation formula for `conjTransposeSl`. -/
@[simp]
theorem val_conjTransposeSl (c : R) (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    (conjTransposeSl c a x).val = c • (a.val * x.valᵀ * (a⁻¹).val) := by
  rfl

/-- Scaled conjugation by $c \in R^\times$ and $A \in \mathrm{GL}_\iota(R)$ as a linear
automorphism of `sl ι R`. -/
def conjSlEquiv (c : Rˣ) (a : Matrix.GeneralLinearGroup ι R) : sl ι R ≃ₗ[R] sl ι R where
  toLinearMap := conjSl (c : R) a
  invFun := conjSl ((c⁻¹ : Rˣ) : R) a⁻¹
  left_inv x := by
    ext : 1
    simp only [LinearMap.toFun_eq_coe, val_conjSl, inv_inv]
    exact smul_conj_cancel_left c a x.val
  right_inv x := by
    ext : 1
    simp only [LinearMap.toFun_eq_coe, val_conjSl]
    simpa [inv_inv] using smul_conj_cancel_left c⁻¹ a⁻¹ x.val

/-- Evaluation formula for `conjSlEquiv`. -/
@[simp]
theorem val_conjSlEquiv (c : Rˣ) (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    (conjSlEquiv c a x).val = (c : R) • (a.val * x.val * (a⁻¹).val) := by
  rfl

/-- Evaluation formula for `(conjSlEquiv c a).symm`. -/
@[simp]
theorem val_conjSlEquiv_symm (c : Rˣ) (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    ((conjSlEquiv c a).symm x).val = ((c⁻¹ : Rˣ) : R) • ((a⁻¹).val * x.val * a.val) := by
  rfl

/-- Scaled transpose conjugation by $c \in R^\times$ and $A \in \mathrm{GL}_\iota(R)$ as a linear
automorphism of `sl ι R`. -/
def conjTransposeSlEquiv (c : Rˣ) (a : Matrix.GeneralLinearGroup ι R) :
    sl ι R ≃ₗ[R] sl ι R where
  toLinearMap := conjTransposeSl (c : R) a
  invFun := fun x ↦ ⟨((c⁻¹ : Rˣ) : R) • (a.valᵀ * x.valᵀ * (a⁻¹).valᵀ), by
    change Matrix.trace (((c⁻¹ : Rˣ) : R) • (a.valᵀ * x.valᵀ * (a⁻¹).valᵀ)) = 0
    have htr : Matrix.trace x.val = 0 := x.property
    rw [Matrix.trace_smul, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      Matrix.trace_transpose, Matrix.trace_mul_comm (a⁻¹).val (x.val * a.val),
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, htr, smul_zero]⟩
  left_inv x := by
    ext : 1
    simp only [LinearMap.toFun_eq_coe, val_conjTransposeSl]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    have h1 : a.valᵀ * (a⁻¹).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
    calc
      a.valᵀ * ((a⁻¹).valᵀ * (x.val * a.valᵀ)) * (a⁻¹).valᵀ
          = (a.valᵀ * (a⁻¹).valᵀ) * x.val * (a.valᵀ * (a⁻¹).valᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = x.val := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  right_inv x := by
    ext : 1
    simp only [LinearMap.toFun_eq_coe, val_conjTransposeSl]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose]
    simpa [inv_inv, Matrix.mul_assoc] using smul_conj_cancel_left c⁻¹ a⁻¹ x.val

/-- Evaluation formula for `conjTransposeSlEquiv`. -/
@[simp]
theorem val_conjTransposeSlEquiv (c : Rˣ) (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    (conjTransposeSlEquiv c a x).val = (c : R) • (a.val * x.valᵀ * (a⁻¹).val) := by
  rfl

/-- Evaluation formula for `(conjTransposeSlEquiv c a).symm`. -/
@[simp]
theorem val_conjTransposeSlEquiv_symm (c : Rˣ) (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    ((conjTransposeSlEquiv c a).symm x).val =
      ((c⁻¹ : Rˣ) : R) • (a.valᵀ * x.valᵀ * (a⁻¹).valᵀ) := by
  rfl

/-- Scaled conjugation preserves square-zero elements in `sl ι R` over any commutative ring `R`. -/
theorem squareZeroPreserver_of_conj {c : R} {a : Matrix.GeneralLinearGroup ι R} {x : sl ι R}
    (hx : x.val ^ 2 = 0) :
    (c • (a.val * x.val * (a⁻¹).val)) ^ 2 = 0 :=
  sq_smul_conj_eq_zero hx

/-- Scaled transpose conjugation preserves square-zero elements in `sl ι R` over any commutative
ring `R`. -/
theorem squareZeroPreserver_of_conj_transpose {c : R} {a : Matrix.GeneralLinearGroup ι R}
    {x : sl ι R} (hx : x.val ^ 2 = 0) :
    (c • (a.val * x.valᵀ * (a⁻¹).val)) ^ 2 = 0 := by
  refine sq_smul_conj_eq_zero ?_
  rw [sq, ← Matrix.transpose_mul, ← sq, hx, Matrix.transpose_zero]

end Conjugation

/-! ### 3. Low-Rank Base Cases (`card ι ≤ 1` and `card ι = 2`) -/

section LowRank

/-- Whenever `Fintype.card ι ≤ 1`, the special linear Lie algebra `sl ι R` is a subsingleton. -/
theorem subsingleton_sl_of_card_le_one {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι ≤ 1) :
    Subsingleton (sl ι R) := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact ⟨fun x y ↦ (sl_eq_zero_of_subsingleton x).trans (sl_eq_zero_of_subsingleton y).symm⟩

/-- Unconditional proof of the Šemrl classification conclusion over any field `K` whenever
`Fintype.card ι ≤ 1`. -/
theorem semrl_squareZero_preserver_sl_subsingleton {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι ≤ 1) (Φ : sl ι K ≃ₗ[K] sl ι K) :
    ∃ (c : K) (a : Matrix.GeneralLinearGroup ι K), c ≠ 0 ∧
      ((∀ x : sl ι K, (Φ x).val = c • (a.val * x.val * (a⁻¹).val)) ∨
        (∀ x : sl ι K, (Φ x).val = c • (a.val * x.valᵀ * (a⁻¹).val))) := by
  have : Subsingleton (sl ι K) := subsingleton_sl_of_card_le_one hcard
  refine ⟨1, 1, one_ne_zero, Or.inl fun x ↦ ?_⟩
  rw [Subsingleton.elim (Φ x) 0, Subsingleton.elim x 0]
  simp

/-- On `sl (Fin 2) R`, the square of a traceless `2 × 2` matrix equals `(-det X) • 1` by
Cayley–Hamilton. -/
theorem sl_fin_two_sq_eq_neg_det_smul_one {R : Type*} [CommRing R] (x : sl (Fin 2) R) :
    x.val ^ 2 = (-x.val.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [slFinTwoDetForm_sq, slFinTwoDetForm_apply]

/-- On `sl (Fin 2) R`, a matrix is square-zero if and only if its determinant vanishes. -/
theorem sl_fin_two_sq_eq_zero_iff_det_eq_zero {R : Type*} [CommRing R] (x : sl (Fin 2) R) :
    x.val ^ 2 = 0 ↔ x.val.det = 0 := by
  rw [sl_fin_two_sq_eq_neg_det_smul_one]
  constructor
  · intro h
    have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) R ↦ m 0 0) h
    simpa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply, neg_eq_zero] using h00
  · intro h
    simp [h]

end LowRank

/-! ### 4. Sharpness Counterexamples -/

section Sharpness

/-- The zero linear map on `sl (Fin 2) K` preserves square-zero elements, yet is neither bijective
nor of scaled conjugation / transpose-conjugation form. -/
theorem zero_map_not_bijective_sl (K : Type*) [Field K] :
    (∀ x : sl (Fin 2) K, x.val ^ 2 = 0 →
      ((0 : sl (Fin 2) K →ₗ[K] sl (Fin 2) K) x).val ^ 2 = 0) ∧
    ¬ Function.Bijective (0 : sl (Fin 2) K →ₗ[K] sl (Fin 2) K) ∧
    ¬ ∃ (c : K) (a : Matrix.GeneralLinearGroup (Fin 2) K), c ≠ 0 ∧
      ((∀ x : sl (Fin 2) K,
          ((0 : sl (Fin 2) K →ₗ[K] sl (Fin 2) K) x).val = c • (a.val * x.val * (a⁻¹).val)) ∨
        (∀ x : sl (Fin 2) K,
          ((0 : sl (Fin 2) K →ₗ[K] sl (Fin 2) K) x).val = c • (a.val * x.valᵀ * (a⁻¹).val))) := by
  let x₀ : sl (Fin 2) K := single (0 : Fin 2) (1 : Fin 2) (by decide) 1
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h01 := congrArg (fun m : sl (Fin 2) K ↦ m.val 0 1) h
    simp [x₀] at h01
  refine ⟨fun _ _ ↦ by simp, fun hbij ↦ hx₀_ne (hbij.1 (by simp)), ?_⟩
  rintro ⟨c, a, hc, hform⟩
  have hconj_zero : ∀ M : Matrix (Fin 2) (Fin 2) K,
      c • (a.val * M * (a⁻¹).val) = 0 → M = 0 := by
    intro M hM
    have hM' : a.val * M * (a⁻¹).val = 0 := (smul_eq_zero.mp hM).resolve_left hc
    have hM'' : (a⁻¹).val * (a.val * M * (a⁻¹).val) * a.val = 0 := by
      rw [hM', Matrix.mul_zero, Matrix.zero_mul]
    simpa [Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul_cancel_right] using hM''
  rcases hform with h1 | h2
  · exact hx₀_ne (Subtype.ext (hconj_zero x₀.val (by simpa using (h1 x₀).symm)))
  · have hx₀_t_zero := hconj_zero x₀.valᵀ (by simpa using (h2 x₀).symm)
    have hx₀_zero : x₀.val = 0 := by
      rw [← Matrix.transpose_transpose x₀.val, hx₀_t_zero, Matrix.transpose_zero]
    exact hx₀_ne (Subtype.ext hx₀_zero)

private def shearMatrix {K : Type*} [Field K] (s : K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then s * M i j else M i j

private theorem trace_shearMatrix {K : Type*} [Field K] (s : K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix.trace (shearMatrix s M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, shearMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases i <;> simp

/-- When `(2 : K) ≠ 0`, the linear automorphism of `sl (Fin 2) K` scaling the `(0, 1)` entry by `2`
via `(a, b; c, -a) ↦ (a, 2*b; c, -a)`. -/
def shearSl2Equiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    sl (Fin 2) K ≃ₗ[K] sl (Fin 2) K where
  toFun x := ⟨shearMatrix 2 x.val, by
    change Matrix.trace (shearMatrix 2 x.val) = 0
    rw [trace_shearMatrix]
    exact x.property⟩
  invFun x := ⟨shearMatrix (2 : K)⁻¹ x.val, by
    change Matrix.trace (shearMatrix (2 : K)⁻¹ x.val) = 0
    rw [trace_shearMatrix]
    exact x.property⟩
  map_add' x y := by
    ext i j
    change shearMatrix 2 (x.val + y.val) i j =
      shearMatrix 2 x.val i j + shearMatrix 2 y.val i j
    simp only [shearMatrix, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    ext i j
    change shearMatrix 2 (r • x.val) i j = r * shearMatrix 2 x.val i j
    simp only [shearMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv x := by
    ext i j
    simp only [shearMatrix, Matrix.of_apply]
    split_ifs with h
    · rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    · rfl
  right_inv x := by
    ext i j
    simp only [shearMatrix, Matrix.of_apply]
    split_ifs with h
    · rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    · rfl

/-- Entrywise evaluation formula for `shearSl2Equiv`. -/
@[simp]
theorem val_shearSl2Equiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : sl (Fin 2) K)
    (i j : Fin 2) :
    (shearSl2Equiv h2 x).val i j = if i = 0 ∧ j = 1 then 2 * x.val i j else x.val i j := by
  rfl

/-- Entrywise evaluation formula for `(shearSl2Equiv h2).symm`. -/
@[simp]
theorem val_shearSl2Equiv_symm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : sl (Fin 2) K)
    (i j : Fin 2) :
    ((shearSl2Equiv h2).symm x).val i j =
      if i = 0 ∧ j = 1 then (2 : K)⁻¹ * x.val i j else x.val i j := by
  rfl

/-- Sharpness counterexample: for `(2 : K) ≠ 0`, `shearSl2Equiv h2` is a linear automorphism of
`sl (Fin 2) K` that fails to preserve square-zero matrices, witnessed by
`[[1, 1], [-1, -1]]`. -/
theorem shear_not_squareZeroPreserver_sl2 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ∃ x : sl (Fin 2) K, x.val ^ 2 = 0 ∧ (shearSl2Equiv h2 x).val ^ 2 ≠ 0 := by
  let Xm : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => -1
  have htr : Matrix.trace Xm = 0 := by
    simp [Xm, Matrix.trace, Fin.sum_univ_two]
  refine ⟨⟨Xm, htr⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Xm, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hsq
    have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) K ↦ m 0 0) hsq
    have h00' : (1 : K) + -2 = 0 := by
      simpa [Xm, sq, Matrix.mul_apply, Fin.sum_univ_two] using h00
    have hneg : (-1 : K) = 0 := by rw [← h00']; ring
    exact neg_ne_zero.mpr one_ne_zero hneg

end Sharpness

end LieAlgebra.SpecialLinear
