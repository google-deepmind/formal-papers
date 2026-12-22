/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import PaperLib.LinearAlgebra.Quaternion.RealEmbedding

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Study and Dieudonné Determinants of Quaternionic Matrices

For any finite index type `n` and square quaternionic matrix `Q : Matrix n n ℍ[ℝ]`, the
**Study determinant** is `Q.studyDet := (Q.quatToComplex.det).re` and the **quaternionic
Dieudonné determinant** is `Q.quatDieudonneDet := Real.sqrt Q.studyDet`. Symplectic reality
`Q.quatToComplex * Matrix.J n ℂ = Matrix.J n ℂ * Q.quatToComplex.map star` forces
`Q.quatToComplex.det` to be purely real, yielding multiplicativity, conjugate-transpose invariance,
reindexing invariance, block-triangular factorization, Aitken's Schur-complement formula, and
**Study's nonnegativity theorem** `0 ≤ Q.studyDet` by inductive `2 × 2` block elimination without
Pfaffians, all unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Study positivity characterizes two-sided invertibility in `Matrix n n ℍ[ℝ]`, proves Dedekind
finiteness (`P * Q = 1 ↔ Q * P = 1`), and embeds `Matrix.quatToComplex` of quaternionic unitary
matrices into `Matrix.specialUnitaryGroup (n ⊕ n) ℂ`. Passing to the `4 × 4` real block embedding
`Q.quatToReal` establishes **Aslaksen's real determinant identities**:
`Q.quatToReal.det = Q.studyDet ^ 2`, and both left column-multiplication `v ↦ Q *ᵥ v` and right
row-multiplication `s ↦ fun j ↦ ∑ i, s i * Q i j` on `n → ℍ[ℝ]` have real determinant
`Q.studyDet ^ 2`, whereas naive transposition fails to preserve `Matrix.studyDet` already on
`Matrix (Fin 2) (Fin 2) ℍ[ℝ]`. Over any commutative ring `R`, we also record the `4 × 4`
diagonal-plus-skew Pfaffian determinant formula `Matrix.det_diagPlusSkew4`.

## Main definitions

* `Matrix.studyDet`: the Study determinant `(Q.quatToComplex.det).re` of a square quaternionic
  matrix `Q : Matrix n n ℍ[ℝ]`.
* `Matrix.quatDieudonneDet`: the quaternionic Dieudonné determinant `Real.sqrt Q.studyDet`.
* `Matrix.quatColLeftMulLinearMap`, `Matrix.quatRowRightMulLinearMap`: the `ℝ`-linear left
  column-multiplication and right row-multiplication endomorphisms of `n → ℍ[ℝ]`.
* `Matrix.diagPlusSkew4`: the `4 × 4` diagonal-plus-skew block matrix over any commutative ring `R`
  whose lower-right block combines `d₁ I₃` with `TauCeti.crossProductMatrix R k`.

## Main results

* `Matrix.im_det_quatToComplex_eq_zero`, `Matrix.det_quatToComplex_eq_studyDet`: exact reality of
  `Q.quatToComplex.det`.
* `Matrix.studyDet_one`, `Matrix.studyDet_zero`, `Matrix.studyDet_mul`,
  `Matrix.studyDet_conjTranspose`, `Matrix.studyDet_reindex`, `Matrix.studyDet_submatrix_equiv`,
  `Matrix.studyDet_fromBlocks_zero₂₁`, `Matrix.studyDet_fromBlocks_zero₁₂`,
  `Matrix.studyDet_fromBlocks_of_invertible₁₁`, `Matrix.studyDet_fromBlocks_of_isUnit₁₁`,
  `Matrix.studyDet_diagonal`, `Matrix.studyDet_smul_one`, `Matrix.studyDet_nonneg`: algebraic,
  block-triangular, Aitken Schur-complement, and diagonal formulas together with Study's
  nonnegativity theorem `0 ≤ Q.studyDet`.
* `Matrix.quatDieudonneDet_nonneg`, `Matrix.sq_quatDieudonneDet`, `Matrix.quatDieudonneDet_mul`,
  `Matrix.quatDieudonneDet_conjTranspose`, `Matrix.quatDieudonneDet_diagonal`: algebraic laws for
  the quaternionic Dieudonné determinant.
* `Matrix.isUnit_iff_studyDet_ne_zero`, `Matrix.isUnit_iff_studyDet_pos`,
  `Matrix.isUnit_iff_quatDieudonneDet_pos`, `Matrix.exists_mul_eq_one_iff_isUnit_quaternion`,
  `Matrix.exists_eq_one_mul_iff_isUnit_quaternion`, `Matrix.mul_eq_one_comm_quaternion`,
  `Matrix.studyDet_eq_one_of_mem_unitary`, `Matrix.quatDieudonneDet_eq_one_of_mem_unitary`,
  `Matrix.quatToComplex_mem_specialUnitaryGroup`: invertibility, Dedekind finiteness, and
  unimodularity of quaternionic unitary matrices.
* `Matrix.det_quatToReal_eq_sq_studyDet`, `Matrix.det_quatColLeftMulLinearMap`,
  `Matrix.det_quatRowRightMulLinearMap`, `Matrix.exists_studyDet_transpose_ne`: Aslaksen's real
  determinant identities and `2 × 2` transpose non-invariance.
* `Matrix.crossProductMatrix_apply_self`, `Matrix.det_diagPlusSkew4`: diagonal vanishing of
  `TauCeti.crossProductMatrix` and the `4 × 4` diagonal-plus-skew Pfaffian determinant formula.

## References

* H. Aslaksen, *Quaternionic determinants*, The Mathematical Intelligencer **18** (1996), no. 3,
  57–65, doi:10.1007/bf03024312.
* J. Dieudonné, *Les déterminants sur un corps non commutatif*, Bull. Soc. Math. France **71**
  (1943), 27–45, doi:10.24033/bsmf.1345.
* F. Zhang, *Quaternions and matrices of quaternions*, Linear Algebra Appl. **251** (1997), 21–57,
  doi:10.1016/0024-3795(95)00543-9.
* L. Rodman, *Topics in Quaternion Linear Algebra*, Princeton University Press, Princeton, NJ,
  2014, doi:10.23943/princeton/9780691161853.001.0001, ISBN 978-0-691-16185-3.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**,
  Springer-Verlag, New York, 1999, doi:10.1007/978-1-4612-0525-8, ISBN 978-0-387-98428-5.
* Sergey Grigorian, *The two-step spectral locus of the octonionic structure operator*,
  arXiv:2610.26613 (2026) (source licensed under CC BY 4.0).

## Tags

quaternion, Study determinant, Dieudonné determinant, Schur complement, Dedekind finite,
symplectic group, Aslaksen determinant
-/

public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### Definitions of the Study and Dieudonné determinants -/

section Defs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Study determinant $\mathrm{Sdet}(Q) = \mathrm{Re}(\det_{\mathbb{C}}(\chi_n(Q)))$ of a
square quaternionic matrix $Q \in M_n(\mathbb{H})$. -/
@[irreducible] noncomputable def studyDet (Q : Matrix n n ℍ[ℝ]) : ℝ :=
  (Q.quatToComplex.det).re

/-- Defining formula for `Matrix.studyDet`. -/
theorem studyDet_def (Q : Matrix n n ℍ[ℝ]) :
    Q.studyDet = (Q.quatToComplex.det).re := by
  unfold studyDet; rfl

/-- The quaternionic Dieudonné determinant $\det_{\mathrm{D}}(Q) = \sqrt{\mathrm{Sdet}(Q)}$
of a square quaternionic matrix $Q \in M_n(\mathbb{H})$. -/
noncomputable def quatDieudonneDet (Q : Matrix n n ℍ[ℝ]) : ℝ :=
  Real.sqrt Q.studyDet

/-- Defining formula for `Matrix.quatDieudonneDet`. -/
theorem quatDieudonneDet_def (Q : Matrix n n ℍ[ℝ]) :
    Q.quatDieudonneDet = Real.sqrt Q.studyDet := by
  rfl

end Defs

/-! ### Exact reality, multiplicativity, block/Schur formulas, and nonnegativity -/

section StudyDetProperties

section Basic

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem det_J_complex_ne_zero : (Matrix.J n ℂ).det ≠ 0 := by
  intro h0
  have hsq := congrArg Matrix.det (Matrix.J_squared n ℂ)
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_neg, Matrix.det_one, mul_one] at hsq
  have hpow : (-1 : ℂ) ^ Fintype.card (n ⊕ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hpow hsq.symm

/-- The complex determinant of the complex adjoint matrix `Q.quatToComplex` has zero imaginary
part. -/
theorem im_det_quatToComplex_eq_zero (Q : Matrix n n ℍ[ℝ]) :
    (Q.quatToComplex.det).im = 0 := by
  have hJ := congrArg Matrix.det (quatToComplex_mul_J Q)
  rw [Matrix.det_mul, Matrix.det_mul] at hJ
  have hmap : (Q.quatToComplex.map star).det = star (Q.quatToComplex.det) :=
    (RingHom.map_det (starRingEnd ℂ) Q.quatToComplex).symm
  rw [hmap] at hJ
  have hconj : Q.quatToComplex.det = star (Q.quatToComplex.det) :=
    mul_right_cancel₀ (det_J_complex_ne_zero (n := n)) (by
      rw [hJ, mul_comm (Matrix.J n ℂ).det])
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Exact reality of the Study determinant: `(Q.quatToComplex).det = (Q.studyDet : ℂ)`. -/
theorem det_quatToComplex_eq_studyDet (Q : Matrix n n ℍ[ℝ]) :
    Q.quatToComplex.det = (Q.studyDet : ℂ) :=
  Complex.ext (studyDet_def Q).symm (by simp [im_det_quatToComplex_eq_zero])

@[simp, grind =]
theorem studyDet_one : (1 : Matrix n n ℍ[ℝ]).studyDet = 1 := by
  simp [studyDet_def]

@[simp, grind =]
theorem studyDet_zero [Nonempty n] : (0 : Matrix n n ℍ[ℝ]).studyDet = 0 := by
  simp [studyDet_def]

@[simp, grind =]
theorem studyDet_mul (P Q : Matrix n n ℍ[ℝ]) :
    (P * Q).studyDet = P.studyDet * Q.studyDet := by
  apply Complex.ofReal_injective
  rw [← det_quatToComplex_eq_studyDet, quatToComplex_mul, Matrix.det_mul,
    det_quatToComplex_eq_studyDet, det_quatToComplex_eq_studyDet, Complex.ofReal_mul]

@[simp, grind =]
theorem studyDet_conjTranspose (Q : Matrix n n ℍ[ℝ]) :
    Qᴴ.studyDet = Q.studyDet := by
  apply Complex.ofReal_injective
  rw [← det_quatToComplex_eq_studyDet, quatToComplex_conjTranspose, Matrix.det_conjTranspose,
    det_quatToComplex_eq_studyDet, Complex.star_def, Complex.conj_ofReal]

@[simp, grind =]
theorem studyDet_neg_one : (-1 : Matrix n n ℍ[ℝ]).studyDet = 1 := by
  apply Complex.ofReal_injective
  rw [← det_quatToComplex_eq_studyDet, quatToComplex_neg, quatToComplex_one, Matrix.det_neg,
    Matrix.det_one, Fintype.card_sum, ← two_mul, pow_mul]
  norm_num

/-- Negating a square quaternionic matrix preserves `Matrix.studyDet`. -/
theorem studyDet_neg (Q : Matrix n n ℍ[ℝ]) : (-Q).studyDet = Q.studyDet := by
  rw [← neg_one_mul Q, studyDet_mul, studyDet_neg_one, one_mul]

end Basic

/-- Reindexing rows and columns along an equivalence preserves `Matrix.studyDet`. -/
theorem studyDet_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (Q : Matrix m m ℍ[ℝ]) :
    (Matrix.reindex e e Q).studyDet = Q.studyDet := by
  apply Complex.ofReal_injective
  rw [← det_quatToComplex_eq_studyDet, ← det_quatToComplex_eq_studyDet,
    quatToComplex_reindex, Matrix.det_reindex_self]

/-- Taking a square submatrix along an equivalence preserves `Matrix.studyDet`. -/
@[simp, grind =]
theorem studyDet_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (Q : Matrix n n ℍ[ℝ]) :
    (Q.submatrix e e).studyDet = Q.studyDet := by
  simpa [Matrix.reindex_apply] using studyDet_reindex e.symm Q

section BlockAndSchur

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

@[simp, grind =]
theorem studyDet_fromBlocks_zero₂₁ (A : Matrix m m ℍ[ℝ]) (B : Matrix m n ℍ[ℝ])
    (D : Matrix n n ℍ[ℝ]) :
    (Matrix.fromBlocks A B 0 D).studyDet = A.studyDet * D.studyDet := by
  apply Complex.ofReal_injective
  rw [← det_quatToComplex_eq_studyDet, ← Matrix.det_reindex_self (Equiv.sumSumSumComm m n m n),
    reindex_sumSumSumComm_quatToComplex_fromBlocks, quatToComplex_zero,
    Matrix.det_fromBlocks_zero₂₁, det_quatToComplex_eq_studyDet, det_quatToComplex_eq_studyDet,
    Complex.ofReal_mul]

@[simp, grind =]
theorem studyDet_fromBlocks_zero₁₂ (A : Matrix m m ℍ[ℝ]) (C : Matrix n m ℍ[ℝ])
    (D : Matrix n n ℍ[ℝ]) :
    (Matrix.fromBlocks A 0 C D).studyDet = A.studyDet * D.studyDet := by
  apply Complex.ofReal_injective
  rw [← det_quatToComplex_eq_studyDet, ← Matrix.det_reindex_self (Equiv.sumSumSumComm m n m n),
    reindex_sumSumSumComm_quatToComplex_fromBlocks, quatToComplex_zero,
    Matrix.det_fromBlocks_zero₁₂, det_quatToComplex_eq_studyDet, det_quatToComplex_eq_studyDet,
    Complex.ofReal_mul]

private theorem fromBlocks_eq_of_invertible₁₁_quat (A : Matrix m m ℍ[ℝ]) (B : Matrix m n ℍ[ℝ])
    (C : Matrix n m ℍ[ℝ]) (D : Matrix n n ℍ[ℝ]) [Invertible A] :
    Matrix.fromBlocks A B C D =
      Matrix.fromBlocks 1 0 (C * ⅟A) 1 * Matrix.fromBlocks A 0 0 (D - C * ⅟A * B) *
        Matrix.fromBlocks 1 (⅟A * B) 0 1 := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one, invOf_mul_self, Matrix.mul_invOf_cancel_left,
    Matrix.mul_assoc, add_sub_cancel]

/-- **Aitken's quaternionic block Schur-complement identity** (`Invertible` form): for any
invertible block `A`, `(fromBlocks A B C D).studyDet = A.studyDet * (D - C * ⅟A * B).studyDet`. -/
theorem studyDet_fromBlocks_of_invertible₁₁ (A : Matrix m m ℍ[ℝ]) (B : Matrix m n ℍ[ℝ])
    (C : Matrix n m ℍ[ℝ]) (D : Matrix n n ℍ[ℝ]) [Invertible A] :
    (Matrix.fromBlocks A B C D).studyDet = A.studyDet * (D - C * ⅟A * B).studyDet := by
  rw [fromBlocks_eq_of_invertible₁₁_quat A B C D, studyDet_mul, studyDet_mul,
    studyDet_fromBlocks_zero₁₂, studyDet_fromBlocks_zero₂₁, studyDet_fromBlocks_zero₂₁,
    studyDet_one, studyDet_one, one_mul, one_mul, mul_one]

/-- **Aitken's quaternionic block Schur-complement identity** (`IsUnit` form): for `hA : IsUnit A`,
`(fromBlocks A B C D).studyDet = A.studyDet * (D - C * ↑hA.unit⁻¹ * B).studyDet`. -/
theorem studyDet_fromBlocks_of_isUnit₁₁ {A : Matrix m m ℍ[ℝ]} (hA : IsUnit A)
    (B : Matrix m n ℍ[ℝ]) (C : Matrix n m ℍ[ℝ]) (D : Matrix n n ℍ[ℝ]) :
    (Matrix.fromBlocks A B C D).studyDet =
      A.studyDet * (D - C * (↑hA.unit⁻¹ : Matrix m m ℍ[ℝ]) * B).studyDet := by
  let invA : Invertible A := ⟨↑hA.unit⁻¹, hA.val_inv_mul, hA.mul_val_inv⟩
  exact studyDet_fromBlocks_of_invertible₁₁ A B C D

end BlockAndSchur

private def finOneSumFinEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | i
    · fin_cases i; rfl
    · rfl
  right_inv i := Fin.cases rfl (fun _ ↦ rfl) i

section DiagonalAndFinOne

@[simp]
theorem studyDet_fin_one (q : ℍ[ℝ]) :
    (Matrix.of fun _ _ : Fin 1 ↦ q).studyDet = Quaternion.normSq q := by
  rw [studyDet_def, det_quatToComplex_fin_one, Complex.ofReal_re]

private theorem studyDet_diagonal_fin :
    ∀ (k : ℕ) (d : Fin k → ℍ[ℝ]),
      (Matrix.diagonal d).studyDet = ∏ r : Fin k, Quaternion.normSq (d r)
  | 0, _ => by simp [Subsingleton.elim (Matrix.diagonal _) (1 : Matrix (Fin 0) (Fin 0) ℍ[ℝ])]
  | k + 1, d => by
    have hdiag :
        (Matrix.diagonal d).submatrix (finOneSumFinEquiv k) (finOneSumFinEquiv k) =
          Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ d 0) 0 0
            (Matrix.diagonal fun i : Fin k ↦ d i.succ) := by
      refine Matrix.ext fun x y ↦ ?_
      rcases x with i | i <;> rcases y with j | j
      · fin_cases i; fin_cases j; simp [finOneSumFinEquiv]
      · simp [finOneSumFinEquiv, (Fin.succ_ne_zero j).symm]
      · simp [finOneSumFinEquiv, Fin.succ_ne_zero i]
      · by_cases hij : i = j <;> simp [finOneSumFinEquiv, hij]
    rw [← studyDet_submatrix_equiv (finOneSumFinEquiv k) (Matrix.diagonal d), hdiag,
      studyDet_fromBlocks_zero₂₁, studyDet_fin_one,
      studyDet_diagonal_fin k (fun i ↦ d i.succ), Fin.prod_univ_succ]

@[simp, grind =]
theorem studyDet_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℍ[ℝ]) :
    (Matrix.diagonal d).studyDet = ∏ r : n, Quaternion.normSq (d r) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hdiag : Matrix.diagonal d = (Matrix.diagonal (d ∘ e.symm)).submatrix e e := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, studyDet_submatrix_equiv e, studyDet_diagonal_fin,
    ← Equiv.prod_comp e.symm (fun r ↦ Quaternion.normSq (d r))]
  rfl

@[simp, grind =]
theorem studyDet_smul_one {n : Type*} [Fintype n] [DecidableEq n] (q : ℍ[ℝ]) :
    (q • (1 : Matrix n n ℍ[ℝ])).studyDet = Quaternion.normSq q ^ Fintype.card n := by
  rw [Matrix.smul_one_eq_diagonal, studyDet_diagonal, Finset.prod_const, Finset.card_univ]

end DiagonalAndFinOne

/-! ### Invertibility via `quatToComplex` and Aitken nonnegativity -/

section InvertibilityPreNonneg

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invertibility criterion** (nonzero Study determinant form): a square quaternionic matrix `Q`
is a two-sided unit in `Matrix n n ℍ[ℝ]` if and only if `Q.studyDet ≠ 0`. -/
theorem isUnit_iff_studyDet_ne_zero {Q : Matrix n n ℍ[ℝ]} :
    IsUnit Q ↔ Q.studyDet ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ h0 ↦ ?_, fun h0 ↦ ?_⟩
  · -- Step 1: a two-sided unit has invertible Study determinant.
    have hmul : Q.studyDet * (↑u⁻¹ : Matrix n n ℍ[ℝ]).studyDet = 1 := by
      rw [← studyDet_mul, ← hu, u.mul_inv, studyDet_one]
    rw [h0, zero_mul] at hmul
    norm_num at hmul
  · -- Step 2: invert `Q.quatToComplex` over `ℂ` and check symplectic reality on the inverse.
    have hdet : IsUnit Q.quatToComplex.det := by
      rw [det_quatToComplex_eq_studyDet, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
      exact h0
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det Q.quatToComplex).mpr hdet
    let N : Matrix (n ⊕ n) (n ⊕ n) ℂ := ↑u⁻¹
    have hQN : Q.quatToComplex * N = 1 := by simpa [N, hu] using u.mul_inv
    have hNQ : N * Q.quatToComplex = 1 := by simpa [N, hu] using u.inv_mul
    have hmap : Q.quatToComplex.map star * N.map star = 1 := by
      have hmul : Q.quatToComplex.map star * N.map star = (Q.quatToComplex * N).map star := by
        ext r s
        simp [Matrix.mul_apply]
      rw [hmul, hQN]
      ext r s
      by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
    have hrange : N ∈ Set.range (quatToComplex (m := n) (n := n)) := by
      rw [mem_range_quatToComplex_iff]
      calc
        N * Matrix.J n ℂ = N * Matrix.J n ℂ * (Q.quatToComplex.map star * N.map star) := by
          rw [hmap, Matrix.mul_one]
        _ = N * (Matrix.J n ℂ * Q.quatToComplex.map star) * N.map star := by
          simp only [Matrix.mul_assoc]
        _ = N * (Q.quatToComplex * Matrix.J n ℂ) * N.map star := by
          rw [← quatToComplex_mul_J Q]
        _ = (N * Q.quatToComplex) * Matrix.J n ℂ * N.map star := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.J n ℂ * N.map star := by rw [hNQ, Matrix.one_mul]
    -- Step 3: pull the complex inverse back along injective `quatToComplex`.
    obtain ⟨R, hR⟩ := hrange
    refine ⟨⟨Q, R, ?_, ?_⟩, rfl⟩
    · exact quatToComplex_injective (by rw [quatToComplex_mul, hR, hQN, quatToComplex_one])
    · exact quatToComplex_injective (by rw [quatToComplex_mul, hR, hNQ, quatToComplex_one])

end InvertibilityPreNonneg

section AitkenAndRealDet

private lemma studyDet_eq_zero_of_not_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℍ[ℝ]} (hQ : ¬ IsUnit Q) : Q.studyDet = 0 := by
  by_contra hne
  exact hQ (isUnit_iff_studyDet_ne_zero.mpr hne)

@[instance_reducible]
private noncomputable def invertibleFinOneQuat {a : ℍ[ℝ]} (ha : a ≠ 0) :
    Invertible (Matrix.of fun _ _ : Fin 1 ↦ a) where
  invOf := Matrix.of fun _ _ ↦ a⁻¹
  invOf_mul_self := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, inv_mul_cancel₀ ha]
  mul_invOf_self := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ ha]

private theorem quatToReal_map_coe {m n : Type*} (M : Matrix m n ℝ) :
    Matrix.reindex (Equiv.prodComm (Fin 4) m) (Equiv.prodComm (Fin 4) n)
        (M.map ((↑) : ℝ → ℍ[ℝ])).quatToReal =
      Matrix.blockDiagonal (fun _ : Fin 4 ↦ M) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [Matrix.blockDiagonal_apply]

private theorem det_quatToReal_map_coe {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    (M.map ((↑) : ℝ → ℍ[ℝ])).quatToReal.det = M.det ^ 4 := by
  rw [← Matrix.det_reindex_self (Equiv.prodComm (Fin 4) n), quatToReal_map_coe,
    Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin]

private theorem studyDet_map_coe {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    (M.map ((↑) : ℝ → ℍ[ℝ])).studyDet = M.det ^ 2 := by
  apply Complex.ofReal_injective
  rw [← det_quatToComplex_eq_studyDet, quatToComplex_map_coe, Matrix.det_fromBlocks_zero₂₁]
  have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom M).symm
  rw [hdet]
  push_cast
  ring

private theorem quatToReal_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ n₁ ℍ[ℝ]) (B : Matrix m₁ n₂ ℍ[ℝ])
    (C : Matrix m₂ n₁ ℍ[ℝ]) (D : Matrix m₂ n₂ ℍ[ℝ]) :
    Matrix.reindex (Equiv.prodSumDistrib (Fin 4) m₁ m₂) (Equiv.prodSumDistrib (Fin 4) n₁ n₂)
        (Matrix.fromBlocks A B C D).quatToReal =
      Matrix.fromBlocks A.quatToReal B.quatToReal C.quatToReal D.quatToReal := by
  ext r s
  rcases r with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases s with ⟨b, j⟩ | ⟨b, j⟩ <;>
    fin_cases a <;> fin_cases b <;> simp

private lemma det_quatToReal_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℍ[ℝ]) (B : Matrix m n ℍ[ℝ]) (D : Matrix n n ℍ[ℝ]) :
    (Matrix.fromBlocks A B 0 D).quatToReal.det = A.quatToReal.det * D.quatToReal.det := by
  rw [← Matrix.det_reindex_self (Equiv.prodSumDistrib (Fin 4) m n), quatToReal_fromBlocks,
    quatToReal_zero, Matrix.det_fromBlocks_zero₂₁]

private lemma det_quatToReal_fromBlocks_zero₁₂ {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℍ[ℝ]) (C : Matrix n m ℍ[ℝ]) (D : Matrix n n ℍ[ℝ]) :
    (Matrix.fromBlocks A 0 C D).quatToReal.det = A.quatToReal.det * D.quatToReal.det := by
  rw [← Matrix.det_reindex_self (Equiv.prodSumDistrib (Fin 4) m n), quatToReal_fromBlocks,
    quatToReal_zero, Matrix.det_fromBlocks_zero₁₂]

private theorem exists_perm_aitken_fin_succ {k : ℕ}
    (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) (hQ : IsUnit Q) :
    ∃ (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ])
      (a : ℍ[ℝ]) (B : Matrix (Fin 1) (Fin k) ℍ[ℝ])
      (C : Matrix (Fin k) (Fin 1) ℍ[ℝ]) (D : Matrix (Fin k) (Fin k) ℍ[ℝ]),
      a ≠ 0 ∧ P.studyDet = 1 ∧ P.quatToReal.det = 1 ∧
        (P * Q).submatrix (finOneSumFinEquiv k) (finOneSumFinEquiv k) =
          Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a) B C D := by
  -- Step 1: an invertible matrix has a nonzero pivot in column `0`.
  have hcol : ∃ r : Fin (k + 1), Q r 0 ≠ 0 := by
    by_contra h0
    push Not at h0
    let e0 : Fin (k + 1) → ℍ[ℝ] := Pi.single 0 1
    have hQe : Q *ᵥ e0 = 0 := by
      funext r
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
      · simp [e0, h0 r]
      · intro j _ hj; simp [e0, hj]
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    obtain ⟨u, hu⟩ := hQ
    have he : e0 = (↑u⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) *ᵥ (Q *ᵥ e0) := by
      rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec]
    rw [hQe, Matrix.mulVec_zero] at he
    have h00 := congr_fun he 0
    simp [e0] at h00
  obtain ⟨r, hr⟩ := hcol
  -- Step 2: swap row `r` to row `0` via a real transposition matrix of unit determinant.
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 r
  let P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := σ.permMatrix ℝ
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := P₀.map ((↑) : ℝ → ℍ[ℝ])
  have hP₀_det_sq : P₀.det ^ 2 = 1 := by
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hP_study : P.studyDet = 1 := by
    rw [studyDet_map_coe, hP₀_det_sq]
  have hP_real : P.quatToReal.det = 1 := by
    rw [det_quatToReal_map_coe, show P₀.det ^ 4 = (P₀.det ^ 2) ^ 2 by ring, hP₀_det_sq, one_pow]
  -- Step 3: partition `P * Q` into `1 + k` blocks with `(0, 0)` pivot `Q r 0`.
  let M := (P * Q).submatrix (finOneSumFinEquiv k) (finOneSumFinEquiv k)
  have hM00 : M (Sum.inl 0) (Sum.inl 0) = Q r 0 := by
    change (P * Q) 0 0 = Q r 0
    rw [Matrix.mul_apply]
    have hrow : ∀ j : Fin (k + 1), P 0 j = if j = r then (1 : ℍ[ℝ]) else 0 := fun j ↦ by
      change (P₀ 0 j : ℍ[ℝ]) = _
      have hP0 : P₀ 0 j = if j = r then 1 else 0 := by
        simp only [P₀, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, σ,
          Equiv.swap_apply_left]
        by_cases hj : r = j
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      rw [hP0]
      split_ifs <;> simp
    simp [hrow]
  have hM_blocks :
      M = Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ Q r 0)
        M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    exact hM00
  exact ⟨P, Q r 0, M.toBlocks₁₂, M.toBlocks₂₁, M.toBlocks₂₂, hr, hP_study, hP_real, hM_blocks⟩

private theorem studyDet_nonneg_fin :
    ∀ (k : ℕ) (Q : Matrix (Fin k) (Fin k) ℍ[ℝ]), 0 ≤ Q.studyDet
  | 0, _ => by simp [Subsingleton.elim _ (1 : Matrix (Fin 0) (Fin 0) ℍ[ℝ])]
  | k + 1, Q => by
    by_cases hQ : IsUnit Q
    · obtain ⟨P, a, B, C, D, ha, hP_study, _, hPQ⟩ := exists_perm_aitken_fin_succ Q hQ
      let A : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ a
      let _ : Invertible A := invertibleFinOneQuat ha
      have hPQ_det : Q.studyDet = (P * Q).studyDet := by
        rw [studyDet_mul, hP_study, one_mul]
      rw [hPQ_det, ← studyDet_submatrix_equiv (finOneSumFinEquiv k), hPQ,
        studyDet_fromBlocks_of_invertible₁₁ A B C D, studyDet_fin_one]
      exact mul_nonneg Quaternion.normSq_nonneg
        (studyDet_nonneg_fin k (D - C * ⅟A * B))
    · rw [studyDet_eq_zero_of_not_isUnit hQ]

/-- **Study's nonnegativity theorem**: for every finite index type `n` and every square
quaternionic matrix $Q \in M_n(\mathbb{H})$, $0 \le \mathrm{Sdet}(Q)$. -/
theorem studyDet_nonneg {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℍ[ℝ]) :
    0 ≤ Q.studyDet := by
  rw [← studyDet_reindex (Fintype.equivFin n) Q]
  exact studyDet_nonneg_fin (Fintype.card n) _

end AitkenAndRealDet

/-! ### Quaternionic Dieudonné determinant API -/

section DieudonneDet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Matrix.quatDieudonneDet` is always nonnegative. -/
theorem quatDieudonneDet_nonneg (Q : Matrix n n ℍ[ℝ]) : 0 ≤ Q.quatDieudonneDet :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_quatDieudonneDet (Q : Matrix n n ℍ[ℝ]) : Q.quatDieudonneDet ^ 2 = Q.studyDet :=
  Real.sq_sqrt (studyDet_nonneg Q)

@[simp, grind =]
theorem quatDieudonneDet_one : (1 : Matrix n n ℍ[ℝ]).quatDieudonneDet = 1 := by
  simp [quatDieudonneDet_def]

@[simp, grind =]
theorem quatDieudonneDet_mul (P Q : Matrix n n ℍ[ℝ]) :
    (P * Q).quatDieudonneDet = P.quatDieudonneDet * Q.quatDieudonneDet := by
  rw [quatDieudonneDet_def, quatDieudonneDet_def, quatDieudonneDet_def, studyDet_mul,
    Real.sqrt_mul (studyDet_nonneg P)]

@[simp, grind =]
theorem quatDieudonneDet_conjTranspose (Q : Matrix n n ℍ[ℝ]) :
    Qᴴ.quatDieudonneDet = Q.quatDieudonneDet := by
  rw [quatDieudonneDet_def, quatDieudonneDet_def, studyDet_conjTranspose]

@[simp, grind =]
theorem quatDieudonneDet_diagonal (d : n → ℍ[ℝ]) :
    (Matrix.diagonal d).quatDieudonneDet = ∏ r : n, ‖d r‖ := by
  refine (sq_eq_sq₀ (quatDieudonneDet_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
  rw [sq_quatDieudonneDet, studyDet_diagonal, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [sq, Quaternion.normSq_eq_norm_mul_self]

end DieudonneDet

end StudyDetProperties

/-! ### Invertibility, Dedekind finiteness, and unimodularity of $\mathrm{Sp}(n)$ -/

section InvertibilityAndUnimodularity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invertibility criterion** (positive Study determinant form): `IsUnit Q ↔ 0 < Q.studyDet`. -/
theorem isUnit_iff_studyDet_pos {Q : Matrix n n ℍ[ℝ]} :
    IsUnit Q ↔ 0 < Q.studyDet := by
  rw [isUnit_iff_studyDet_ne_zero, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨studyDet_nonneg Q, h.symm⟩, fun h ↦ h.2.symm⟩

/-- **Invertibility criterion** (positive Dieudonné determinant form):
`IsUnit Q ↔ 0 < Q.quatDieudonneDet`. -/
theorem isUnit_iff_quatDieudonneDet_pos {Q : Matrix n n ℍ[ℝ]} :
    IsUnit Q ↔ 0 < Q.quatDieudonneDet := by
  rw [isUnit_iff_studyDet_pos, quatDieudonneDet_def, Real.sqrt_pos]

/-- A square quaternionic matrix `Q` has a right inverse `Q * R = 1` if and only if `IsUnit Q`. -/
theorem exists_mul_eq_one_iff_isUnit_quaternion {Q : Matrix n n ℍ[ℝ]} :
    (∃ R : Matrix n n ℍ[ℝ], Q * R = 1) ↔ IsUnit Q := by
  refine ⟨fun ⟨R, hQR⟩ ↦ isUnit_iff_studyDet_ne_zero.mpr fun h0 ↦ ?_,
    fun hQ ↦ ⟨↑hQ.unit⁻¹, hQ.mul_val_inv⟩⟩
  have hmul : Q.studyDet * R.studyDet = 1 := by rw [← studyDet_mul, hQR, studyDet_one]
  rw [h0, zero_mul] at hmul
  norm_num at hmul

/-- A square quaternionic matrix `Q` has a left inverse `L * Q = 1` if and only if `IsUnit Q`. -/
theorem exists_eq_one_mul_iff_isUnit_quaternion {Q : Matrix n n ℍ[ℝ]} :
    (∃ L : Matrix n n ℍ[ℝ], L * Q = 1) ↔ IsUnit Q := by
  refine ⟨fun ⟨L, hLQ⟩ ↦ isUnit_iff_studyDet_ne_zero.mpr fun h0 ↦ ?_,
    fun hQ ↦ ⟨↑hQ.unit⁻¹, hQ.val_inv_mul⟩⟩
  have hmul : L.studyDet * Q.studyDet = 1 := by rw [← studyDet_mul, hLQ, studyDet_one]
  rw [h0, mul_zero] at hmul
  norm_num at hmul

/-- **Dedekind finiteness of $M_n(\mathbb{H})$**: for square quaternionic matrices `P` and `Q`,
`P * Q = 1 ↔ Q * P = 1`. -/
theorem mul_eq_one_comm_quaternion {P Q : Matrix n n ℍ[ℝ]} :
    P * Q = 1 ↔ Q * P = 1 := by
  have himp : ∀ {A B : Matrix n n ℍ[ℝ]}, A * B = 1 → B * A = 1 := fun {A B} hAB ↦ by
    obtain ⟨u, hu⟩ := exists_mul_eq_one_iff_isUnit_quaternion.mp ⟨B, hAB⟩
    have hB : B = ↑u⁻¹ := by
      calc
        B = (↑u⁻¹ : Matrix n n ℍ[ℝ]) * A * B := by
          rw [← hu, u.inv_mul, Matrix.one_mul]
        _ = ↑u⁻¹ := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
    rw [hB, ← hu, u.inv_mul]
  exact ⟨himp, himp⟩

/-- Every quaternionic unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ has Study determinant `1`. -/
theorem studyDet_eq_one_of_mem_unitary {U : Matrix n n ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) : U.studyDet = 1 := by
  have hU' : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hsq : U.studyDet ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← studyDet_conjTranspose U]
    rw [← studyDet_mul, hU', studyDet_one]
  nlinarith [studyDet_nonneg U]

/-- Every quaternionic unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ has Dieudonné
determinant `1`. -/
theorem quatDieudonneDet_eq_one_of_mem_unitary {U : Matrix n n ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) : U.quatDieudonneDet = 1 := by
  rw [quatDieudonneDet_def, studyDet_eq_one_of_mem_unitary hU, Real.sqrt_one]

/-- Unimodularity of $\mathrm{Sp}(n)$: for every quaternionic unitary matrix
$U \in \mathrm{U}_n(\mathbb{H})$, its complex adjoint $\chi_n(U)$ lies in
`Matrix.specialUnitaryGroup (n ⊕ n) ℂ`. -/
theorem quatToComplex_mem_specialUnitaryGroup {U : Matrix n n ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    U.quatToComplex ∈ Matrix.specialUnitaryGroup (n ⊕ n) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨quatToComplex_mem_unitaryGroup hU, ?_⟩
  rw [det_quatToComplex_eq_studyDet, studyDet_eq_one_of_mem_unitary hU, Complex.ofReal_one]

end InvertibilityAndUnimodularity

/-! ### Aslaksen's real determinant identities and $4 \times 4$ diagonal-plus-skew Pfaffian -/

section RealDeterminantAndTranspose

private theorem det_quatToReal_fin_eq_sq_studyDet :
    ∀ (k : ℕ) (Q : Matrix (Fin k) (Fin k) ℍ[ℝ]), Q.quatToReal.det = Q.studyDet ^ 2
  | 0, Q => by
    have h0 : Q.quatToReal.det = 1 := Matrix.det_isEmpty
    have h1 : Q.studyDet = 1 := by
      rw [Subsingleton.elim Q (1 : Matrix (Fin 0) (Fin 0) ℍ[ℝ]), studyDet_one]
    rw [h0, h1, one_pow]
  | k + 1, Q => by
    by_cases hQ : IsUnit Q
    · -- Step 1: pivot an invertible matrix into `1 + k` block form with nonzero `(0, 0)` entry `a`.
      obtain ⟨P, a, B, C, D, ha, hP_study, hP_real, hPQ⟩ := exists_perm_aitken_fin_succ Q hQ
      let A : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ a
      let _ : Invertible A := invertibleFinOneQuat ha
      have hPQ_real : Q.quatToReal.det = (P * Q).quatToReal.det := by
        rw [quatToReal_mul, Matrix.det_mul, hP_real, one_mul]
      have hPQ_study : Q.studyDet = (P * Q).studyDet := by
        rw [studyDet_mul, hP_study, one_mul]
      have hsub_real :
          ((P * Q).submatrix (finOneSumFinEquiv k) (finOneSumFinEquiv k)).quatToReal.det =
            (P * Q).quatToReal.det := by
        rw [quatToReal_submatrix]
        exact Matrix.det_submatrix_equiv_self
          ((Equiv.refl (Fin 4)).prodCongr (finOneSumFinEquiv k)) (P * Q).quatToReal
      -- Step 2: evaluate both determinants via Aitken's factorization and the induction hypothesis.
      have hL : (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) 0 (C * ⅟A)
          (1 : Matrix (Fin k) (Fin k) ℍ[ℝ])).quatToReal.det = 1 := by
        rw [det_quatToReal_fromBlocks_zero₁₂, quatToReal_one, quatToReal_one,
          Matrix.det_one, Matrix.det_one, one_mul]
      have hU : (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) (⅟A * B) 0
          (1 : Matrix (Fin k) (Fin k) ℍ[ℝ])).quatToReal.det = 1 := by
        rw [det_quatToReal_fromBlocks_zero₂₁, quatToReal_one, quatToReal_one,
          Matrix.det_one, Matrix.det_one, one_mul]
      rw [hPQ_real, ← hsub_real, hPQ, fromBlocks_eq_of_invertible₁₁_quat A B C D,
        quatToReal_mul, quatToReal_mul, Matrix.det_mul, Matrix.det_mul, hL, hU,
        det_quatToReal_fromBlocks_zero₂₁, one_mul, mul_one, det_quatToReal_fin_one,
        det_quatToReal_fin_eq_sq_studyDet k (D - C * ⅟A * B)]
      rw [hPQ_study, ← studyDet_submatrix_equiv (finOneSumFinEquiv k), hPQ,
        studyDet_fromBlocks_of_invertible₁₁, studyDet_fin_one, mul_pow]
    · -- Non-invertible case: both determinants vanish.
      have hstudy : Q.studyDet = 0 := studyDet_eq_zero_of_not_isUnit hQ
      have hnotreal : ¬ IsUnit Q.quatToReal := by rwa [isUnit_quatToReal_iff]
      have hdet : Q.quatToReal.det = 0 := by
        by_contra hne
        exact hnotreal
          ((Matrix.isUnit_iff_isUnit_det Q.quatToReal).mpr (isUnit_iff_ne_zero.mpr hne))
      rw [hdet, hstudy, zero_pow two_ne_zero]

/-- **Aslaksen's real determinant identity**: for any finite index type `n` and every square
quaternionic matrix $Q \in M_n(\mathbb{H})$, $\det(\Phi_{\mathbb{R}}(Q)) =
\mathrm{Sdet}(Q)^2$. -/
theorem det_quatToReal_eq_sq_studyDet {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℍ[ℝ]) : Q.quatToReal.det = Q.studyDet ^ 2 := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  rw [← studyDet_reindex e Q, ← det_quatToReal_fin_eq_sq_studyDet (Fintype.card n),
    quatToReal_reindex, Matrix.det_reindex_self]

section LeftAndRightLinearMaps

variable {n : Type*} [Fintype n]

/-- The $\mathbb{R}$-linear endomorphism $v \mapsto M v$ of $\mathbb{H}^n$ given by left
column multiplication by $M \in M_n(\mathbb{H})$. -/
def quatColLeftMulLinearMap (M : Matrix n n ℍ[ℝ]) :
    (n → ℍ[ℝ]) →ₗ[ℝ] (n → ℍ[ℝ]) where
  toFun v := M *ᵥ v
  map_add' := M.mulVec_add
  map_smul' r v := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]

/-- Defining formula for `Matrix.quatColLeftMulLinearMap`. -/
theorem quatColLeftMulLinearMap_def (M : Matrix n n ℍ[ℝ]) :
    quatColLeftMulLinearMap M =
      { toFun := fun v ↦ M *ᵥ v
        map_add' := M.mulVec_add
        map_smul' := fun r v ↦ by
          funext i
          simp [Matrix.mulVec, dotProduct, Finset.smul_sum] } := by
  rfl

@[simp, grind =]
theorem quatColLeftMulLinearMap_apply (M : Matrix n n ℍ[ℝ]) (v : n → ℍ[ℝ]) :
    quatColLeftMulLinearMap M v = M *ᵥ v := by
  rfl

@[simp, grind =]
theorem quatColLeftMulLinearMap_zero :
    quatColLeftMulLinearMap (0 : Matrix n n ℍ[ℝ]) = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp

@[simp, grind =]
theorem quatColLeftMulLinearMap_one [DecidableEq n] :
    quatColLeftMulLinearMap (1 : Matrix n n ℍ[ℝ]) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp

@[simp, grind =]
theorem quatColLeftMulLinearMap_add (M N : Matrix n n ℍ[ℝ]) :
    quatColLeftMulLinearMap (M + N) =
      quatColLeftMulLinearMap M + quatColLeftMulLinearMap N := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp [Matrix.add_mulVec]

@[simp, grind =]
theorem quatColLeftMulLinearMap_smul (r : ℝ) (M : Matrix n n ℍ[ℝ]) :
    quatColLeftMulLinearMap (r • M) = r • quatColLeftMulLinearMap M := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp [Matrix.mulVec, dotProduct, Finset.smul_sum]

@[simp, grind =]
theorem quatColLeftMulLinearMap_mul (M N : Matrix n n ℍ[ℝ]) :
    quatColLeftMulLinearMap (M * N) =
      (quatColLeftMulLinearMap M).comp (quatColLeftMulLinearMap N) := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp [Matrix.mulVec_mulVec]

/-- Real determinant of left column multiplication:
`LinearMap.det (quatColLeftMulLinearMap M) = M.studyDet ^ 2`. -/
@[simp, grind =]
theorem det_quatColLeftMulLinearMap [DecidableEq n] (M : Matrix n n ℍ[ℝ]) :
    LinearMap.det (quatColLeftMulLinearMap M) = M.studyDet ^ 2 := by
  let e : (n → ℍ[ℝ]) ≃ₗ[ℝ] (Fin 4 × n → ℝ) := Quaternion.vecToRealLinearEquiv ℝ n
  have hconj :
      e.toLinearMap ∘ₗ quatColLeftMulLinearMap M ∘ₗ e.symm.toLinearMap =
        M.quatToReal.mulVecLin := by
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply]
    change e (M *ᵥ e.symm w) = M.quatToReal *ᵥ w
    rw [Quaternion.vecToRealLinearEquiv_apply, Matrix.vecToReal_mulVec,
      Quaternion.vecToReal_vecToRealLinearEquiv_symm]
  rw [← LinearMap.det_conj (quatColLeftMulLinearMap M) e, hconj, Matrix.det_mulVecLin,
    det_quatToReal_eq_sq_studyDet]

/-- The $\mathbb{R}$-linear endomorphism $s \mapsto s M$ of $\mathbb{H}^n$ given by right
row multiplication by $M \in M_n(\mathbb{H})$. -/
def quatRowRightMulLinearMap (M : Matrix n n ℍ[ℝ]) :
    (n → ℍ[ℝ]) →ₗ[ℝ] (n → ℍ[ℝ]) where
  toFun s := fun j ↦ ∑ i : n, s i * M i j
  map_add' s t := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r s := by
    funext j
    simp [Finset.smul_sum]

/-- Defining formula for `Matrix.quatRowRightMulLinearMap`. -/
theorem quatRowRightMulLinearMap_def (M : Matrix n n ℍ[ℝ]) :
    quatRowRightMulLinearMap M =
      { toFun := fun s j ↦ ∑ i : n, s i * M i j
        map_add' := fun s t ↦ by funext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r s ↦ by funext j; simp [Finset.smul_sum] } := by
  rfl

@[simp, grind =]
theorem quatRowRightMulLinearMap_apply (M : Matrix n n ℍ[ℝ]) (s : n → ℍ[ℝ]) (j : n) :
    quatRowRightMulLinearMap M s j = ∑ i : n, s i * M i j := by
  rfl

@[simp, grind =]
theorem quatRowRightMulLinearMap_zero :
    quatRowRightMulLinearMap (0 : Matrix n n ℍ[ℝ]) = 0 := by
  refine LinearMap.ext fun s ↦ funext fun j ↦ ?_
  simp

@[simp, grind =]
theorem quatRowRightMulLinearMap_one [DecidableEq n] :
    quatRowRightMulLinearMap (1 : Matrix n n ℍ[ℝ]) = LinearMap.id := by
  refine LinearMap.ext fun s ↦ funext fun j ↦ ?_
  simp [Matrix.one_apply]

@[simp, grind =]
theorem quatRowRightMulLinearMap_add (M N : Matrix n n ℍ[ℝ]) :
    quatRowRightMulLinearMap (M + N) =
      quatRowRightMulLinearMap M + quatRowRightMulLinearMap N := by
  refine LinearMap.ext fun s ↦ funext fun j ↦ ?_
  simp [mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem quatRowRightMulLinearMap_smul (r : ℝ) (M : Matrix n n ℍ[ℝ]) :
    quatRowRightMulLinearMap (r • M) = r • quatRowRightMulLinearMap M := by
  refine LinearMap.ext fun s ↦ funext fun j ↦ ?_
  simp [Finset.smul_sum]

/-- Right row multiplication reverses multiplication order under composition:
`quatRowRightMulLinearMap (M * N) = (quatRowRightMulLinearMap N).comp (quatRowRightMulLinearMap M)`.
-/
@[simp, grind =]
theorem quatRowRightMulLinearMap_mul (M N : Matrix n n ℍ[ℝ]) :
    quatRowRightMulLinearMap (M * N) =
      (quatRowRightMulLinearMap N).comp (quatRowRightMulLinearMap M) := by
  refine LinearMap.ext fun s ↦ funext fun k ↦ ?_
  simp only [quatRowRightMulLinearMap_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, LinearMap.comp_apply]
  exact Finset.sum_comm

private def vecStarEquiv (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℝ] (n → ℍ[ℝ]) where
  toFun s := fun i ↦ star (s i)
  map_add' s t := by funext i; simp
  map_smul' r s := by funext i; simp
  invFun s := fun i ↦ star (s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

/-- Real determinant of right row multiplication:
`LinearMap.det (quatRowRightMulLinearMap M) = M.studyDet ^ 2`. -/
@[simp, grind =]
theorem det_quatRowRightMulLinearMap [DecidableEq n] (M : Matrix n n ℍ[ℝ]) :
    LinearMap.det (quatRowRightMulLinearMap M) = M.studyDet ^ 2 := by
  let τ : (n → ℍ[ℝ]) ≃ₗ[ℝ] (n → ℍ[ℝ]) := vecStarEquiv n
  have hconj :
      τ.toLinearMap ∘ₗ quatRowRightMulLinearMap M ∘ₗ τ.symm.toLinearMap =
        quatColLeftMulLinearMap Mᴴ := by
    refine LinearMap.ext fun s ↦ funext fun j ↦ ?_
    simp [τ, vecStarEquiv, star_sum, star_mul, Matrix.mulVec, dotProduct, conjTranspose_apply]
  rw [← LinearMap.det_conj (quatRowRightMulLinearMap M) τ, hconj,
    det_quatColLeftMulLinearMap, studyDet_conjTranspose]

end LeftAndRightLinearMaps

/-- Failure of naive transposition to preserve the Study determinant on $M_2(\mathbb{H})$:
for $M = \begin{pmatrix} 1 & \mathbf{i} \\ \mathbf{j} & \mathbf{k} \end{pmatrix}$,
$\mathrm{Sdet}(M) = 4$ whereas $\mathrm{Sdet}(M^{\mathsf{T}}) = 0$. -/
theorem exists_studyDet_transpose_ne :
    ∃ M : Matrix (Fin 2) (Fin 2) ℍ[ℝ], (Mᵀ).studyDet ≠ M.studyDet := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  let B : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ qi
  let C : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ qj
  let D : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ qk
  let M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) B C D).reindex
      (finOneSumFinEquiv 1) (finOneSumFinEquiv 1)
  have hM_sub :
      M.submatrix (finOneSumFinEquiv 1) (finOneSumFinEquiv 1) =
        Matrix.fromBlocks 1 B C D := by
    refine Matrix.ext fun x y ↦ ?_
    simp [M, Matrix.reindex_apply]
  have hMT_sub :
      (Mᵀ).submatrix (finOneSumFinEquiv 1) (finOneSumFinEquiv 1) =
        Matrix.fromBlocks 1 Cᵀ Bᵀ Dᵀ := by
    refine Matrix.ext fun x y ↦ ?_
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have : Invertible (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) := invertibleOne
  -- Step 1: compute `M.studyDet = 4` via the Schur complement `k - j * i = 2k`.
  have hM_det : M.studyDet = 4 := by
    rw [← studyDet_submatrix_equiv (finOneSumFinEquiv 1) M, hM_sub,
      studyDet_fromBlocks_of_invertible₁₁, invOf_one, Matrix.mul_one, studyDet_one, one_mul]
    have hD : D - C * B = Matrix.of fun _ _ : Fin 1 ↦ (⟨0, 0, 0, 2⟩ : ℍ[ℝ]) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j
      ext <;> simp [B, C, D, qi, qj, qk, Matrix.mul_apply]
      norm_num
    rw [hD, studyDet_fin_one, Quaternion.normSq_def']
    norm_num
  -- Step 2: compute `(Mᵀ).studyDet = 0` via the Schur complement `k - i * j = 0`.
  have hMT_det : (Mᵀ).studyDet = 0 := by
    rw [← studyDet_submatrix_equiv (finOneSumFinEquiv 1) Mᵀ, hMT_sub,
      studyDet_fromBlocks_of_invertible₁₁, invOf_one, Matrix.mul_one, studyDet_one, one_mul]
    have hD : Dᵀ - Bᵀ * Cᵀ = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j
      ext <;> simp [B, C, D, qi, qj, qk, Matrix.mul_apply]
    rw [hD, studyDet_zero]
  refine ⟨M, ?_⟩
  rw [hM_det, hMT_det]
  norm_num

end RealDeterminantAndTranspose

/-! ### $4 \times 4$ diagonal-plus-skew Pfaffian determinant -/

section DiagPlusSkew4

variable {R : Type*} [CommRing R]

/-- The diagonal entries of `TauCeti.crossProductMatrix R k` vanish. -/
@[simp, grind =]
theorem crossProductMatrix_apply_self (k : Fin 3 → R) (i : Fin 3) :
    TauCeti.crossProductMatrix R k i i = 0 := by
  rw [TauCeti.crossProductMatrix_apply]
  fin_cases i <;> rfl

/-- The $4 \times 4$ block matrix
$\begin{pmatrix} d_0 & -w^{\mathsf{T}} \\ w & d_1 I_3 + [k]_\times \end{pmatrix}$
over a commutative ring $R$. -/
def diagPlusSkew4 (d₀ d₁ : R) (w k : Fin 3 → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d₀   | 0, 1 => -w 0 | 0, 2 => -w 1 | 0, 3 => -w 2
    | 1, 0 => w 0  | 1, 1 => d₁   | 1, 2 => -k 2 | 1, 3 => k 1
    | 2, 0 => w 1  | 2, 1 => k 2  | 2, 2 => d₁   | 2, 3 => -k 0
    | 3, 0 => w 2  | 3, 1 => -k 1 | 3, 2 => k 0  | 3, 3 => d₁

/-- Defining entry formula for `Matrix.diagPlusSkew4`. -/
theorem diagPlusSkew4_def (d₀ d₁ : R) (w k : Fin 3 → R) :
    diagPlusSkew4 d₀ d₁ w k = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => d₀   | 0, 1 => -w 0 | 0, 2 => -w 1 | 0, 3 => -w 2
      | 1, 0 => w 0  | 1, 1 => d₁   | 1, 2 => -k 2 | 1, 3 => k 1
      | 2, 0 => w 1  | 2, 1 => k 2  | 2, 2 => d₁   | 2, 3 => -k 0
      | 3, 0 => w 2  | 3, 1 => -k 1 | 3, 2 => k 0  | 3, 3 => d₁ := by
  rfl

@[simp, grind =]
theorem diagPlusSkew4_zero_zero (d₀ d₁ : R) (w k : Fin 3 → R) :
    diagPlusSkew4 d₀ d₁ w k 0 0 = d₀ := by
  rfl

@[simp, grind =]
theorem diagPlusSkew4_zero_succ (d₀ d₁ : R) (w k : Fin 3 → R) (j : Fin 3) :
    diagPlusSkew4 d₀ d₁ w k 0 j.succ = -w j := by fin_cases j <;> rfl

@[simp, grind =]
theorem diagPlusSkew4_succ_zero (d₀ d₁ : R) (w k : Fin 3 → R) (i : Fin 3) :
    diagPlusSkew4 d₀ d₁ w k i.succ 0 = w i := by fin_cases i <;> rfl

@[simp, grind =]
theorem diagPlusSkew4_succ_succ (d₀ d₁ : R) (w k : Fin 3 → R) (i j : Fin 3) :
    diagPlusSkew4 d₀ d₁ w k i.succ j.succ =
      (if i = j then d₁ else 0) + TauCeti.crossProductMatrix R k i j := by
  rw [TauCeti.crossProductMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [diagPlusSkew4]

/-- **$4 \times 4$ diagonal-plus-skew Pfaffian determinant formula**: over any commutative ring $R$,
$\det(\mathrm{diagPlusSkew4}(d_0, d_1, w, k)) =
d_0 d_1^3 + d_1^2 (w \cdot w) + d_0 d_1 (k \cdot k) + (w \cdot k)^2$. -/
theorem det_diagPlusSkew4 (d₀ d₁ : R) (w k : Fin 3 → R) :
    (diagPlusSkew4 d₀ d₁ w k).det =
      d₀ * d₁ ^ 3 + d₁ ^ 2 * (w ⬝ᵥ w) + d₀ * d₁ * (k ⬝ᵥ k) + (w ⬝ᵥ k) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, dotProduct, Fin.sum_univ_three, diagPlusSkew4]
  ring

end DiagPlusSkew4

end Matrix

end
