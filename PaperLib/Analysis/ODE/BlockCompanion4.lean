/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability

import PaperLib.Analysis.ODE.QuarticRouthHurwitz

/-!
# Fourth-Order Block Companion Matrices, Characteristic Polynomials, and Stability Criteria

This module develops fourth-order `4 × 4` block companion matrices on `Fin 4 × ι`, their exact
characteristic polynomials over arbitrary commutative rings via unimodular block elimination and
rotation shears, determinant and characteristic-polynomial reductions for block and pointwise
lower-triangular couplings, Hurwitz-stability criteria via the quartic Routh–Hurwitz criterion
in `PaperLib.Analysis.ODE.QuarticRouthHurwitz`, and positive and sharpness witnesses:

1. **Fourth-order block companion matrices (`Matrix.blockCompanion4`)**:
   the `4 × 4` block companion matrix `Matrix.blockCompanion4 k₁ k₂ k₃ k₄ M` on `Fin 4 × ι` with
   definitional and entrywise `@[simp, grind =]` evaluation lemmas and the blockwise `mulVec`
   identity `Matrix.blockCompanion4_mulVec`.
2. **Exact characteristic polynomials and coupling reductions**:
   `Matrix.charpoly_blockCompanion4` over any commutative ring `R`, determinant reductions
   `Matrix.det_sub_smul_of_blockLowerTriangular` and `Matrix.det_sub_smul_of_isLowerTriangular`,
   and quartic-power factorizations `Matrix.charpoly_blockCompanion4_of_fromBlocks`,
   `Matrix.charpoly_blockCompanion4_of_isLowerTriangular`, and
   `Matrix.charpoly_blockCompanion4_neg_one`.
3. **Hurwitz stability criteria via quartic powers**:
   `Matrix.isHurwitzStable_iff_of_quartic_pow` and the three specializations
   `Matrix.isHurwitzStable_blockCompanion4_fromBlocks_iff`,
   `Matrix.isHurwitzStable_blockCompanion4_isLowerTriangular_iff`, and
   `Matrix.isHurwitzStable_blockCompanion4_neg_one_iff`.
4. **Positive and sharpness witnesses**:
   active coupled `Fin 3 ⊕ Fin 2` (`(10, 35, 50, 35)`) and `Fin 2`/`Fin 3` (`(4, 6, 4, 1)`)
   Hurwitz witnesses `Matrix.exists_isHurwitzStable_blockCompanion4_witnesses`, together with nine
   sharpness counterexamples `Matrix.exists_not_isHurwitzStable_blockCompanion4_sharpness`
   isolating `k₁ = 0`, `k₁ < 0`, `k₃ = 0`, `k₃ < 0`, `k₄ = 0`, `k₄ < 0`, Hopf equality, strict
   Hopf violation, and `k₂ < 0` with `k₁, k₃, k₄ > 0`.

## Main declarations

* `Matrix.blockCompanion4`, `Matrix.blockCompanion4_def`,
  `Matrix.blockCompanion4_apply_zero`, `Matrix.blockCompanion4_apply_one`,
  `Matrix.blockCompanion4_apply_two`, `Matrix.blockCompanion4_apply_three`,
  `Matrix.blockCompanion4_mulVec`.
* `Matrix.charpoly_blockCompanion4`, `Matrix.det_sub_smul_of_blockLowerTriangular`,
  `Matrix.det_sub_smul_of_isLowerTriangular`,
  `Matrix.charpoly_blockCompanion4_of_fromBlocks`,
  `Matrix.charpoly_blockCompanion4_of_isLowerTriangular`,
  `Matrix.charpoly_blockCompanion4_neg_one`.
* `Matrix.isHurwitzStable_iff_of_quartic_pow`,
  `Matrix.isHurwitzStable_blockCompanion4_fromBlocks_iff`,
  `Matrix.isHurwitzStable_blockCompanion4_isLowerTriangular_iff`,
  `Matrix.isHurwitzStable_blockCompanion4_neg_one_iff`.
* `Matrix.exists_isHurwitzStable_blockCompanion4_witnesses`,
  `Matrix.exists_not_isHurwitzStable_blockCompanion4_sharpness`.

## References

* Hamid Emadi, Harshvardhan Uppaluru, Hashem Ashrafiuon, Hossein Rastgoftar, *Collision-Free
  Continuum Deformation Coordination of a Multi-Quadcopter System Using Cooperative
  Localization*, arXiv:2111.05821 (2021) (source licensed under CC0 1.0).
-/

public section

open Matrix Polynomial

namespace Matrix

section BlockCompanion4

/-! ### 1. Definition and Entrywise/Blockwise Action -/

/-- Fourth-order `4 × 4` **block companion matrix** on `Fin 4 × ι` associated to scalar gains
`k₁, k₂, k₃, k₄ : R` and coupling matrix `M : Matrix ι ι R`, with block rows
`(0, 1, 0, 0)`, `(0, 0, 1, 0)`, `(0, 0, 0, 1)`, and `(k₄ • M, k₃ • M, k₂ • M, k₁ • M)`. -/
def blockCompanion4 {ι R : Type*} [DecidableEq ι] [Ring R]
    (k₁ k₂ k₃ k₄ : R) (M : Matrix ι ι R) : Matrix (Fin 4 × ι) (Fin 4 × ι) R :=
  Matrix.of fun (r, i) (c, j) ↦
    match r, c with
    | 0, 1 => (1 : Matrix ι ι R) i j
    | 1, 2 => (1 : Matrix ι ι R) i j
    | 2, 3 => (1 : Matrix ι ι R) i j
    | 3, 0 => (k₄ • M) i j
    | 3, 1 => (k₃ • M) i j
    | 3, 2 => (k₂ • M) i j
    | 3, 3 => (k₁ • M) i j
    | _, _ => 0

section BlockCompanion4API

variable {ι R : Type*} [DecidableEq ι] [Ring R]

/-- Definitional unfolding of `Matrix.blockCompanion4`. -/
theorem blockCompanion4_def (k₁ k₂ k₃ k₄ : R) (M : Matrix ι ι R) :
    blockCompanion4 k₁ k₂ k₃ k₄ M =
      Matrix.of fun (r, i) (c, j) ↦
        match r, c with
        | 0, 1 => (1 : Matrix ι ι R) i j
        | 1, 2 => (1 : Matrix ι ι R) i j
        | 2, 3 => (1 : Matrix ι ι R) i j
        | 3, 0 => (k₄ • M) i j
        | 3, 1 => (k₃ • M) i j
        | 3, 2 => (k₂ • M) i j
        | 3, 3 => (k₁ • M) i j
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `Matrix.blockCompanion4` on block row `0`. -/
@[simp, grind =]
theorem blockCompanion4_apply_zero (k₁ k₂ k₃ k₄ : R) (M : Matrix ι ι R)
    (i : ι) (c : Fin 4) (j : ι) :
    blockCompanion4 k₁ k₂ k₃ k₄ M (0, i) (c, j) =
      if c = 1 ∧ i = j then 1 else 0 := by
  fin_cases c <;> simp [blockCompanion4, Matrix.one_apply]

/-- Entrywise evaluation of `Matrix.blockCompanion4` on block row `1`. -/
@[simp, grind =]
theorem blockCompanion4_apply_one (k₁ k₂ k₃ k₄ : R) (M : Matrix ι ι R)
    (i : ι) (c : Fin 4) (j : ι) :
    blockCompanion4 k₁ k₂ k₃ k₄ M (1, i) (c, j) =
      if c = 2 ∧ i = j then 1 else 0 := by
  fin_cases c <;> simp [blockCompanion4, Matrix.one_apply]

/-- Entrywise evaluation of `Matrix.blockCompanion4` on block row `2`. -/
@[simp, grind =]
theorem blockCompanion4_apply_two (k₁ k₂ k₃ k₄ : R) (M : Matrix ι ι R)
    (i : ι) (c : Fin 4) (j : ι) :
    blockCompanion4 k₁ k₂ k₃ k₄ M (2, i) (c, j) =
      if c = 3 ∧ i = j then 1 else 0 := by
  fin_cases c <;> simp [blockCompanion4, Matrix.one_apply]

/-- Entrywise evaluation of `Matrix.blockCompanion4` on block row `3`. -/
@[simp, grind =]
theorem blockCompanion4_apply_three (k₁ k₂ k₃ k₄ : R) (M : Matrix ι ι R)
    (i : ι) (c : Fin 4) (j : ι) :
    blockCompanion4 k₁ k₂ k₃ k₄ M (3, i) (c, j) =
      (if c = 0 then k₄ else if c = 1 then k₃ else if c = 2 then k₂ else k₁) * M i j := by
  fin_cases c <;> simp [blockCompanion4]

/-- Blockwise action of `Matrix.blockCompanion4 k₁ k₂ k₃ k₄ M` on a vector `v : Fin 4 × ι → R`. -/
theorem blockCompanion4_mulVec [Fintype ι] (k₁ k₂ k₃ k₄ : R) (M : Matrix ι ι R)
    (v : Fin 4 × ι → R) :
    blockCompanion4 k₁ k₂ k₃ k₄ M *ᵥ v = fun (r, i) ↦
      match r with
      | 0 => v (1, i)
      | 1 => v (2, i)
      | 2 => v (3, i)
      | 3 => (k₄ • (M *ᵥ fun j ↦ v (0, j)) + k₃ • (M *ᵥ fun j ↦ v (1, j)) +
          k₂ • (M *ᵥ fun j ↦ v (2, j)) + k₁ • (M *ᵥ fun j ↦ v (3, j))) i := by
  ext ⟨r, i⟩
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      blockCompanion4, Matrix.one_apply, Finset.mul_sum, mul_assoc, add_assoc]

end BlockCompanion4API

/-! ### 2. Characteristic Polynomials and Lower-Triangular Coupling Reductions -/

section BlockCompanion4Charpoly

private def finFourProdEquiv (ι : Type*) : Fin 4 × ι ≃ (ι ⊕ ι) ⊕ (ι ⊕ ι) where
  toFun
    | (0, i) => Sum.inl (Sum.inl i)
    | (1, i) => Sum.inl (Sum.inr i)
    | (2, i) => Sum.inr (Sum.inl i)
    | (3, i) => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl (Sum.inl i) => (0, i)
    | Sum.inl (Sum.inr i) => (1, i)
    | Sum.inr (Sum.inl i) => (2, i)
    | Sum.inr (Sum.inr i) => (3, i)
  left_inv := by rintro ⟨r, i⟩; fin_cases r <;> rfl
  right_inv := by rintro ((i | i) | (i | i)) <;> rfl

private def rotMiddleBlockEquiv (ι : Type*) :
    (ι ⊕ ι) ⊕ (ι ⊕ ι) ≃ (ι ⊕ ι) ⊕ (ι ⊕ ι) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inr i)
    | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
    | Sum.inl (Sum.inr i) => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)
  left_inv := by rintro ((i | i) | (i | i)) <;> rfl
  right_inv := by rintro ((i | i) | (i | i)) <;> rfl

private lemma det_blockSkewSwap {ι S : Type*} [CommRing S] [Fintype ι] [DecidableEq ι] :
    (Matrix.fromBlocks (0 : Matrix ι ι S) 1 (-1) (0 : Matrix ι ι S)).det = 1 := by
  let I : Matrix ι ι S := 1
  let W : Matrix (ι ⊕ ι) (ι ⊕ ι) S := Matrix.fromBlocks 0 I (-I) 0
  have hfac : W =
      Matrix.fromBlocks I I 0 I *
        Matrix.fromBlocks I 0 (-I) I *
        Matrix.fromBlocks I I 0 I := by
    simp [W, I, Matrix.fromBlocks_multiply]
  rw [show (Matrix.fromBlocks (0 : Matrix ι ι S) 1 (-1) 0) = W from rfl, hfac, Matrix.det_mul,
    Matrix.det_mul]
  simp [I]

/-- **Exact characteristic polynomial of a fourth-order block companion matrix**: over any
commutative ring `R` and finite index type `ι`,
`(blockCompanion4 k₁ k₂ k₃ k₄ M).charpoly =
  ((X ^ 4) • 1 - (C k₁ * X ^ 3 + C k₂ * X ^ 2 + C k₃ * X + C k₄) • M.map C).det`. -/
theorem charpoly_blockCompanion4 {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (k₁ k₂ k₃ k₄ : R) (M : Matrix ι ι R) :
    (blockCompanion4 k₁ k₂ k₃ k₄ M).charpoly =
      ((Polynomial.X ^ 4 : R[X]) • (1 : Matrix ι ι R[X]) -
        (Polynomial.C k₁ * Polynomial.X ^ 3 + Polynomial.C k₂ * Polynomial.X ^ 2 +
          Polynomial.C k₃ * Polynomial.X + Polynomial.C k₄) • M.map Polynomial.C).det := by
  let Xₚ : R[X] := Polynomial.X
  let I : Matrix ι ι R[X] := 1
  let I₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) R[X] := 1
  let M_C : Matrix ι ι R[X] := M.map Polynomial.C
  let q : R[X] :=
    Polynomial.C k₁ * Xₚ ^ 3 + Polynomial.C k₂ * Xₚ ^ 2 + Polynomial.C k₃ * Xₚ + Polynomial.C k₄
  let B₄ : Matrix ι ι R[X] := (Xₚ ^ 4) • I - q • M_C
  let e := finFourProdEquiv ι
  have hreidx_eq :
      Matrix.reindex e e (blockCompanion4 k₁ k₂ k₃ k₄ M) =
        Matrix.fromBlocks
          (Matrix.fromBlocks (0 : Matrix ι ι R) 1 0 0)
          (Matrix.fromBlocks 0 0 1 0)
          (Matrix.fromBlocks 0 0 (k₄ • M) (k₃ • M))
          (Matrix.fromBlocks 0 1 (k₂ • M) (k₁ • M)) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [e, finFourProdEquiv, Matrix.one_apply, blockCompanion4]
  have hcharmat :
      (Matrix.reindex e e (blockCompanion4 k₁ k₂ k₃ k₄ M)).charmatrix =
        Matrix.fromBlocks
          (Matrix.fromBlocks (Xₚ • I) (-I) 0 (Xₚ • I))
          (Matrix.fromBlocks 0 0 (-I) 0)
          (Matrix.fromBlocks 0 0 (-Polynomial.C k₄ • M_C) (-Polynomial.C k₃ • M_C))
          (Matrix.fromBlocks (Xₚ • I) (-I) (-Polynomial.C k₂ • M_C)
            (Xₚ • I - Polynomial.C k₁ • M_C)) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      by_cases h : i = j <;>
      simp [hreidx_eq, Matrix.charmatrix, Matrix.scalar_apply, Xₚ, I, M_C, h, sub_eq_add_neg]
  let V₁ : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) R[X] :=
    Matrix.fromBlocks (Matrix.fromBlocks I 0 (Xₚ • I) I) 0
      (Matrix.fromBlocks ((Xₚ ^ 2) • I) 0 ((Xₚ ^ 3) • I) 0) I₂
  have hV₁_det : V₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
    simp [I, I₂]
  let W : Matrix (ι ⊕ ι) (ι ⊕ ι) R[X] := Matrix.fromBlocks 0 I (-I) 0
  have hW_det : W.det = 1 := det_blockSkewSwap
  let R₀₁ : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) R[X] := Matrix.fromBlocks W 0 0 I₂
  let R₁₂ : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) R[X] :=
    Matrix.reindex (rotMiddleBlockEquiv ι) (rotMiddleBlockEquiv ι) (Matrix.fromBlocks W 0 0 I₂)
  let R₂₃ : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) R[X] := Matrix.fromBlocks I₂ 0 0 W
  have hI₂_eq : I₂ = Matrix.fromBlocks I 0 0 I := by
    ext (i | i) (j | j) <;> simp [I, I₂, Matrix.one_apply]
  have hR₁₂_blocks :
      R₁₂ = Matrix.fromBlocks (Matrix.fromBlocks I 0 0 0) (Matrix.fromBlocks 0 0 I 0)
        (Matrix.fromBlocks 0 (-I) 0 0) (Matrix.fromBlocks 0 0 0 I) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [R₁₂, rotMiddleBlockEquiv, W, I, I₂, Matrix.one_apply]
  let R_rot : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) R[X] :=
    Matrix.fromBlocks (Matrix.fromBlocks 0 0 (-I) 0) (Matrix.fromBlocks 0 I 0 0)
      (Matrix.fromBlocks 0 (-I) 0 0) (Matrix.fromBlocks 0 0 (-I) 0)
  have hR_eq : R₀₁ * R₁₂ * R₂₃ = R_rot := by
    rw [hR₁₂_blocks]
    dsimp [R₀₁, R₂₃, R_rot, W]
    rw [hI₂_eq]
    simp [Matrix.fromBlocks_multiply, I]
  have hR_det : R_rot.det = 1 := by
    rw [← hR_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, hW_det]
    simp [I₂]
  have hMV :
      (Matrix.reindex e e (blockCompanion4 k₁ k₂ k₃ k₄ M)).charmatrix * V₁ =
        Matrix.fromBlocks (Matrix.fromBlocks 0 (-I) 0 (Xₚ • I)) (Matrix.fromBlocks 0 0 (-I) 0)
          (Matrix.fromBlocks 0 0 B₄ (-Polynomial.C k₃ • M_C))
          (Matrix.fromBlocks (Xₚ • I) (-I) (-Polynomial.C k₂ • M_C)
            (Xₚ • I - Polynomial.C k₁ • M_C)) := by
    rw [hcharmat]
    dsimp [V₁]
    rw [hI₂_eq]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    apply Matrix.ext
    rintro ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [B₄, q, M_C, Xₚ, I, Matrix.one_apply] <;> split_ifs <;> ring
  let T : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) R[X] :=
    Matrix.fromBlocks (Matrix.fromBlocks I 0 (-Xₚ • I) I) 0
      (Matrix.fromBlocks 0 (-Xₚ • I) (Polynomial.C k₃ • M_C) (Polynomial.C k₂ • M_C))
      (Matrix.fromBlocks I 0 (-Xₚ • I + Polynomial.C k₁ • M_C) B₄)
  have hMVR :
      (Matrix.reindex e e (blockCompanion4 k₁ k₂ k₃ k₄ M)).charmatrix * V₁ * R_rot = T := by
    rw [hMV]
    dsimp [R_rot, T]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_neg, neg_neg, Matrix.mul_one, I]
    apply Matrix.ext
    rintro ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [B₄, q, M_C, Xₚ, Matrix.one_apply]; split_ifs <;> ring
  have hT_det : T.det = B₄.det := by
    dsimp [T]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
    simp [I]
  have hfinal := congrArg Matrix.det hMVR
  rw [Matrix.det_mul, Matrix.det_mul, hV₁_det, hR_det, mul_one, mul_one, hT_det] at hfinal
  rw [← Matrix.charpoly_reindex e (blockCompanion4 k₁ k₂ k₃ k₄ M), Matrix.charpoly, hfinal]

/-- Determinant reduction for `(p • 1 - q • fromBlocks A 0 C D)` over any commutative ring. -/
theorem det_sub_smul_of_blockLowerTriangular {α β S : Type*}
    [CommRing S] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p q : S) (A : Matrix α α S) (C : Matrix β α S) (D : Matrix β β S) :
    (p • (1 : Matrix (α ⊕ β) (α ⊕ β) S) - q • Matrix.fromBlocks A 0 C D).det =
      (p • (1 : Matrix α α S) - q • A).det * (p • (1 : Matrix β β S) - q • D).det := by
  have heq :
      p • (1 : Matrix (α ⊕ β) (α ⊕ β) S) - q • Matrix.fromBlocks A 0 C D =
        Matrix.fromBlocks (p • (1 : Matrix α α S) - q • A) 0 (-q • C)
          (p • (1 : Matrix β β S) - q • D) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [heq, Matrix.det_fromBlocks_zero₁₂]

/-- Determinant reduction for `(p • 1 - q • M)` when `M` is lower-triangular on a linearly
ordered index type `ι` with all diagonal entries equal to `-1`. -/
theorem det_sub_smul_of_isLowerTriangular {ι S : Type*}
    [CommRing S] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {p q : S} {M : Matrix ι ι S} (hM : M.IsLowerTriangular) (hdiag : ∀ i, M i i = -1) :
    (p • (1 : Matrix ι ι S) - q • M).det = (p + q) ^ Fintype.card ι := by
  have hlt : (p • (1 : Matrix ι ι S) - q • M).IsLowerTriangular := fun i j hij ↦ by
    have hne : i ≠ j := ne_of_lt hij
    simp [hne, hM hij]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  calc
    ∏ i : ι, (p • (1 : Matrix ι ι S) - q • M) i i = ∏ _ : ι, (p + q) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [hdiag i, sub_neg_eq_add]
    _ = (p + q) ^ Fintype.card ι := by simp

private lemma map_C_neg_one {γ R : Type*} [CommRing R] [DecidableEq γ] :
    (-1 : Matrix γ γ R).map Polynomial.C = (-1 : Matrix γ γ R[X]) := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma det_sub_smul_neg_one {γ S : Type*} [CommRing S] [Fintype γ] [DecidableEq γ]
    (p q : S) :
    (p • (1 : Matrix γ γ S) - q • (-1 : Matrix γ γ S)).det = (p + q) ^ Fintype.card γ := by
  rw [smul_neg, sub_neg_eq_add, ← add_smul, Matrix.det_smul, Matrix.det_one, mul_one]

/-- Characteristic polynomial of `Matrix.blockCompanion4 k₁ k₂ k₃ k₄ M` for a block
lower-triangular coupling matrix `M = Matrix.fromBlocks (-1) 0 W₀ (-1)` on `α ⊕ β`. -/
theorem charpoly_blockCompanion4_of_fromBlocks {α β R : Type*}
    [CommRing R] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (k₁ k₂ k₃ k₄ : R) (W₀ : Matrix β α R) :
    (blockCompanion4 k₁ k₂ k₃ k₄
      (Matrix.fromBlocks (-1 : Matrix α α R) 0 W₀ (-1 : Matrix β β R))).charpoly =
      (Polynomial.X ^ 4 + Polynomial.C k₁ * Polynomial.X ^ 3 +
        Polynomial.C k₂ * Polynomial.X ^ 2 + Polynomial.C k₃ * Polynomial.X +
        Polynomial.C k₄) ^ Fintype.card (α ⊕ β) := by
  have hmap :
      (Matrix.fromBlocks (-1 : Matrix α α R) 0 W₀ (-1 : Matrix β β R)).map Polynomial.C =
        Matrix.fromBlocks (-1 : Matrix α α R[X]) 0 (W₀.map Polynomial.C)
          (-1 : Matrix β β R[X]) := by
    rw [Matrix.fromBlocks_map, map_C_neg_one, map_C_neg_one,
      show (0 : Matrix α β R).map Polynomial.C = 0 from by ext i j; simp]
  rw [charpoly_blockCompanion4, hmap, det_sub_smul_of_blockLowerTriangular,
    det_sub_smul_neg_one, det_sub_smul_neg_one, ← pow_add, Fintype.card_sum]
  ring

/-- Characteristic polynomial of `Matrix.blockCompanion4 k₁ k₂ k₃ k₄ M` for any lower-triangular
coupling matrix `M : Matrix ι ι R` on a linearly ordered index type `ι` (in particular `Fin n`)
with diagonal entries equal to `-1`. -/
theorem charpoly_blockCompanion4_of_isLowerTriangular {ι R : Type*}
    [CommRing R] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (k₁ k₂ k₃ k₄ : R) {M : Matrix ι ι R} (hM : M.IsLowerTriangular) (hdiag : ∀ i, M i i = -1) :
    (blockCompanion4 k₁ k₂ k₃ k₄ M).charpoly =
      (Polynomial.X ^ 4 + Polynomial.C k₁ * Polynomial.X ^ 3 +
        Polynomial.C k₂ * Polynomial.X ^ 2 + Polynomial.C k₃ * Polynomial.X +
        Polynomial.C k₄) ^ Fintype.card ι := by
  have hM_C : (M.map Polynomial.C).IsLowerTriangular := fun i j hij ↦ by
    simp [hM hij]
  have hdiag_C : ∀ i, (M.map Polynomial.C) i i = -1 := fun i ↦ by
    simp [hdiag i]
  rw [charpoly_blockCompanion4, det_sub_smul_of_isLowerTriangular hM_C hdiag_C]
  ring

/-- Characteristic polynomial of `Matrix.blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix ι ι R)` for
any finite index type `ι`. -/
theorem charpoly_blockCompanion4_neg_one {ι R : Type*}
    [CommRing R] [Fintype ι] [DecidableEq ι] (k₁ k₂ k₃ k₄ : R) :
    (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix ι ι R)).charpoly =
      (Polynomial.X ^ 4 + Polynomial.C k₁ * Polynomial.X ^ 3 +
        Polynomial.C k₂ * Polynomial.X ^ 2 + Polynomial.C k₃ * Polynomial.X +
        Polynomial.C k₄) ^ Fintype.card ι := by
  rw [charpoly_blockCompanion4, map_C_neg_one, det_sub_smul_neg_one]
  ring

end BlockCompanion4Charpoly

/-! ### 3. Hurwitz Stability Criteria via Quartic Powers -/

section BlockCompanion4Hurwitz

/-- **Quartic-power Hurwitz stability criterion**: if a real matrix `A : Matrix κ κ ℝ` has
characteristic polynomial `(X ^ 4 + C k₁ * X ^ 3 + C k₂ * X ^ 2 + C k₃ * X + C k₄) ^ m` with
`m ≠ 0`, then `A` is Hurwitz stable if and only if `0 < k₁`, `0 < k₃`, `0 < k₄`, and
`k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃`. -/
theorem isHurwitzStable_iff_of_quartic_pow {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} {m : ℕ} (hm : m ≠ 0) (k₁ k₂ k₃ k₄ : ℝ)
    (hchar : A.charpoly =
      (Polynomial.X ^ 4 + Polynomial.C k₁ * Polynomial.X ^ 3 +
        Polynomial.C k₂ * Polynomial.X ^ 2 + Polynomial.C k₃ * Polynomial.X +
        Polynomial.C k₄) ^ m) :
    A.IsHurwitzStable ↔ 0 < k₁ ∧ 0 < k₃ ∧ 0 < k₄ ∧ k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃ := by
  rw [Matrix.isHurwitzStable_iff]
  have hroot : ∀ z : ℂ,
      (z ^ 4 + (k₁ : ℂ) * z ^ 3 + (k₂ : ℂ) * z ^ 2 + (k₃ : ℂ) * z + (k₄ : ℂ) = 0) ↔
        aeval z A.charpoly = 0 := fun z ↦ by
    rw [hchar, map_pow, pow_eq_zero_iff hm]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rfl
  simp_rw [← hroot]
  rw [Polynomial.forall_re_neg_of_quartic_iff_minimal k₁ k₂ k₃ k₄]
  exact ⟨fun ⟨h₁, h₃, h₄, h⟩ ↦ ⟨h₁, h₃, h₄, by linarith⟩,
    fun ⟨h₁, h₃, h₄, h⟩ ↦ ⟨h₁, h₃, h₄, by linarith⟩⟩

/-- **Hurwitz stability of a fourth-order block companion matrix with `fromBlocks`
lower-triangular coupling**: for nonempty `α ⊕ β`,
`blockCompanion4 k₁ k₂ k₃ k₄ (Matrix.fromBlocks (-1) 0 W₀ (-1))` is Hurwitz stable if and only if
`0 < k₁`, `0 < k₃`, `0 < k₄`, and `k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃`. -/
theorem isHurwitzStable_blockCompanion4_fromBlocks_iff {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty (α ⊕ β)]
    (k₁ k₂ k₃ k₄ : ℝ) (W₀ : Matrix β α ℝ) :
    (blockCompanion4 k₁ k₂ k₃ k₄
      (Matrix.fromBlocks (-1 : Matrix α α ℝ) 0 W₀ (-1 : Matrix β β ℝ))).IsHurwitzStable ↔
      0 < k₁ ∧ 0 < k₃ ∧ 0 < k₄ ∧ k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃ :=
  isHurwitzStable_iff_of_quartic_pow Fintype.card_ne_zero k₁ k₂ k₃ k₄
    (charpoly_blockCompanion4_of_fromBlocks k₁ k₂ k₃ k₄ W₀)

/-- **Hurwitz stability of a fourth-order block companion matrix with lower-triangular coupling**:
for a nonempty linearly ordered finite index type `ι` (in particular `Fin (n + 1)`), if `M` is
lower-triangular with diagonal `-1`, then `blockCompanion4 k₁ k₂ k₃ k₄ M` is Hurwitz stable if and
only if `0 < k₁`, `0 < k₃`, `0 < k₄`, and `k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃`. -/
theorem isHurwitzStable_blockCompanion4_isLowerTriangular_iff {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (k₁ k₂ k₃ k₄ : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsLowerTriangular) (hdiag : ∀ i, M i i = -1) :
    (blockCompanion4 k₁ k₂ k₃ k₄ M).IsHurwitzStable ↔
      0 < k₁ ∧ 0 < k₃ ∧ 0 < k₄ ∧ k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃ :=
  isHurwitzStable_iff_of_quartic_pow Fintype.card_ne_zero k₁ k₂ k₃ k₄
    (charpoly_blockCompanion4_of_isLowerTriangular k₁ k₂ k₃ k₄ hM hdiag)

/-- **Hurwitz stability of `Matrix.blockCompanion4 k₁ k₂ k₃ k₄ (-1)`**: for any nonempty finite
index type `ι`, `blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix ι ι ℝ)` is Hurwitz stable if and only if
`0 < k₁`, `0 < k₃`, `0 < k₄`, and `k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃`. -/
theorem isHurwitzStable_blockCompanion4_neg_one_iff {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (k₁ k₂ k₃ k₄ : ℝ) :
    (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix ι ι ℝ)).IsHurwitzStable ↔
      0 < k₁ ∧ 0 < k₃ ∧ 0 < k₄ ∧ k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃ :=
  isHurwitzStable_iff_of_quartic_pow Fintype.card_ne_zero k₁ k₂ k₃ k₄
    (charpoly_blockCompanion4_neg_one k₁ k₂ k₃ k₄)

end BlockCompanion4Hurwitz

end BlockCompanion4

/-! ### 4. Positive Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma aeval_charpoly_neg_one_blockCompanion4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k₁ k₂ k₃ k₄ : ℝ) (z : ℂ) :
    aeval z (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix ι ι ℝ)).charpoly =
      (z ^ 4 + (k₁ : ℂ) * z ^ 3 + (k₂ : ℂ) * z ^ 2 + (k₃ : ℂ) * z + (k₄ : ℂ)) ^
        Fintype.card ι := by
  rw [charpoly_blockCompanion4_neg_one, map_pow]
  congr 1
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

/-- Positive `[Nontrivial]` witnesses for `Matrix.IsHurwitzStable` on fourth-order block companion
matrices:
1. Gains `(10, 35, 50, 35)` with a nonzero coupled lower-left block `W₀` on `Fin 3 ⊕ Fin 2`,
   together with bijectivity of its `mulVec` action.
2. Gains `(4, 6, 4, 1)` on `Fin 2` with `-1` (and with a coupled lower-triangular `Fin 3` matrix
   with diagonal `-1`), verifying Hurwitz stability and the explicit root `-1`. -/
theorem exists_isHurwitzStable_blockCompanion4_witnesses :
    (∃ (W₀ : Matrix (Fin 2) (Fin 3) ℝ), W₀ ≠ 0 ∧
      (blockCompanion4 10 35 50 35
        (Matrix.fromBlocks (-1 : Matrix (Fin 3) (Fin 3) ℝ) 0 W₀
          (-1 : Matrix (Fin 2) (Fin 2) ℝ))).IsHurwitzStable ∧
      Function.Bijective (blockCompanion4 10 35 50 35
        (Matrix.fromBlocks (-1 : Matrix (Fin 3) (Fin 3) ℝ) 0 W₀
          (-1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec) ∧
    ((blockCompanion4 4 6 4 1 (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable ∧
      aeval (-1 : ℂ) (blockCompanion4 4 6 4 1 (-1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = 0) ∧
    (∃ (M : Matrix (Fin 3) (Fin 3) ℝ), M.IsLowerTriangular ∧ M 1 0 ≠ 0 ∧
      (∀ i, M i i = -1) ∧ (blockCompanion4 4 6 4 1 M).IsHurwitzStable) := by
  let W₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ (i : ℝ) + (j : ℝ) + 1
  have hW₀_ne : W₀ ≠ 0 := by
    intro h0
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 3) ℝ ↦ A 0 0) h0
    norm_num [W₀] at h00
  have hA₁ :
      (blockCompanion4 10 35 50 35
        (Matrix.fromBlocks (-1 : Matrix (Fin 3) (Fin 3) ℝ) 0 W₀
          (-1 : Matrix (Fin 2) (Fin 2) ℝ))).IsHurwitzStable := by
    rw [isHurwitzStable_blockCompanion4_fromBlocks_iff]
    norm_num
  have hA₂ : (blockCompanion4 4 6 4 1 (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable := by
    rw [isHurwitzStable_blockCompanion4_neg_one_iff]
    norm_num
  have hroot₂ :
      aeval (-1 : ℂ) (blockCompanion4 4 6 4 1 (-1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = 0 := by
    rw [aeval_charpoly_neg_one_blockCompanion4]
    norm_num
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then -1 else if j < i then 1 else 0
  have hL_lt : L.IsLowerTriangular := fun i j hij ↦ by
    have hne : i ≠ j := ne_of_lt hij
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp [L, hne, hnot]
  have hL_diag : ∀ i, L i i = -1 := fun i ↦ by simp [L]
  have hL_stab : (blockCompanion4 4 6 4 1 L).IsHurwitzStable := by
    rw [isHurwitzStable_blockCompanion4_isLowerTriangular_iff 4 6 4 1 hL_lt hL_diag]
    norm_num
  refine ⟨⟨W₀, hW₀_ne, hA₁, hA₁.mulVec_bijective⟩, ⟨hA₂, hroot₂⟩,
    ⟨L, hL_lt, by norm_num [L], hL_diag, hL_stab⟩⟩

/-- Negative sharpness witnesses on `blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)`
isolating every quartic Routh–Hurwitz inequality individually:
1. `k₁ = 0` (`(0, 2, 1, 1)`), with `0 < k₂, 0 < k₃, 0 < k₄`.
2. `k₁ < 0` (`(-1, 2, 1, 1)`), with `0 < k₂, 0 < k₃, 0 < k₄`.
3. `k₃ = 0` (`(1, 2, 0, 1)`), with `0 < k₁, 0 < k₂, 0 < k₄, 0 < k₁ * k₂ - k₃`.
4. `k₃ < 0` (`(1, 2, -1, 1)`), with `0 < k₁, 0 < k₂, 0 < k₄, 0 < k₁ * k₂ - k₃`.
5. `k₄ = 0` (`(2, 3, 2, 0)`), with `0 < k₁, 0 < k₂, 0 < k₃`, `k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃`,
   and explicit zero eigenvalue.
6. `k₄ < 0` (`(2, 3, 2, -1)`), with `0 < k₁, 0 < k₂, 0 < k₃, 0 < k₁ * k₂ - k₃`, and
   `k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃`.
7. Exact Hopf boundary (`(1, 2, 1, 1)`), with all strict coefficient signs positive,
   `k₁ ^ 2 * k₄ = (k₁ * k₂ - k₃) * k₃`, and purely imaginary eigenvalue `Complex.I`.
8. Strict Hopf violation (`(1, 2, 1, 2)`), with all strict coefficient signs and `0 < k₁ * k₂ - k₃`
   positive, yet `(k₁ * k₂ - k₃) * k₃ < k₁ ^ 2 * k₄`.
9. Negative second coefficient (`(1, -1, 1, 1)`), with `0 < k₁, 0 < k₃, 0 < k₄`. -/
theorem exists_not_isHurwitzStable_blockCompanion4_sharpness :
    (∃ k₁ k₂ k₃ k₄ : ℝ, k₁ = 0 ∧ 0 < k₂ ∧ 0 < k₃ ∧ 0 < k₄ ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) ∧
    (∃ k₁ k₂ k₃ k₄ : ℝ, k₁ < 0 ∧ 0 < k₂ ∧ 0 < k₃ ∧ 0 < k₄ ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) ∧
    (∃ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ k₃ = 0 ∧ 0 < k₄ ∧ 0 < k₁ * k₂ - k₃ ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) ∧
    (∃ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ k₃ < 0 ∧ 0 < k₄ ∧ 0 < k₁ * k₂ - k₃ ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) ∧
    (∃ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ k₄ = 0 ∧
      k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃ ∧
      aeval (0 : ℂ) (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = 0 ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) ∧
    (∃ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ k₄ < 0 ∧ 0 < k₁ * k₂ - k₃ ∧
      k₁ ^ 2 * k₄ < (k₁ * k₂ - k₃) * k₃ ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) ∧
    (∃ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ 0 < k₄ ∧ 0 < k₁ * k₂ - k₃ ∧
      k₁ ^ 2 * k₄ = (k₁ * k₂ - k₃) * k₃ ∧
      aeval Complex.I (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = 0 ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) ∧
    (∃ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ 0 < k₄ ∧ 0 < k₁ * k₂ - k₃ ∧
      (k₁ * k₂ - k₃) * k₃ < k₁ ^ 2 * k₄ ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) ∧
    (∃ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ ∧ k₂ < 0 ∧ 0 < k₃ ∧ 0 < k₄ ∧
      ¬ (blockCompanion4 k₁ k₂ k₃ k₄ (-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable) := by
  refine ⟨⟨0, 2, 1, 1, rfl, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨-1, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1, 2, 0, 1, by norm_num, by norm_num, rfl, by norm_num, by norm_num, ?_⟩,
    ⟨1, 2, -1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨2, 3, 2, 0, by norm_num, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_⟩,
    ⟨2, 3, 2, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩,
    ⟨1, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_, ?_⟩,
    ⟨1, 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩,
    ⟨1, -1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num
  · rw [aeval_charpoly_neg_one_blockCompanion4]; norm_num
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num
  · rw [aeval_charpoly_neg_one_blockCompanion4, Fintype.card_fin]
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; ring
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    simp [hI4, hI3, Complex.I_sq]; ring
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num
  · rw [isHurwitzStable_blockCompanion4_neg_one_iff]; norm_num

end Witnesses

end Matrix

end
