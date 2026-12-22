/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Data.Finset.Piecewise

/-!
# Characteristic Polynomials of Complete Graph Joins and Rank-One Determinant Updates

This module proves the Cvetković–Rowlinson–Simić formula for the monic adjacency characteristic
polynomial of the complete join `SimpleGraph.join` of two arbitrary finite simple graphs over any
commutative ring `R`, together with its algebraic matrix-determinant foundations and concrete
specializations.

## Main declarations

- **Rank-one determinant updates (`Matrix`)**: `Matrix.det_add_vecMulVec_adjugate`,
  `Matrix.det_sub_vecMulVec_adjugate`, `Matrix.det_diagonal_add_vecMulVec_prod_erase`,
  `Matrix.det_diagonal_sub_vecMulVec`, `Matrix.det_fromBlocks_vecMulVec`,
  `Matrix.det_fromBlocks_neg_vecMulVec`.
- **Complement adjacency matrices and characteristic polynomials (`SimpleGraph`)**:
  `SimpleGraph.adjMatrix_compl`, `SimpleGraph.det_charmatrix_add_vecMulVec_one`,
  `SimpleGraph.charpoly_adjMatrix_compl_comp_neg_X_sub_one`.
- **Cvetković–Rowlinson–Simić join characteristic polynomial (`SimpleGraph`)**:
  `SimpleGraph.adjMatrix_join_eq_fromBlocks`, `SimpleGraph.charmatrix_adjMatrix_join`,
  `SimpleGraph.charpoly_adjMatrix_join`.
- **Elementary spectra, join specializations, and concrete witnesses (`SimpleGraph`)**:
  `SimpleGraph.charpoly_adjMatrix_bot`, `SimpleGraph.charpoly_adjMatrix_top`,
  `SimpleGraph.charpoly_adjMatrix_join_bot_left`, `SimpleGraph.charpoly_adjMatrix_join_top_left`,
  `SimpleGraph.charpoly_adjMatrix_join_bot_bot`,
  `SimpleGraph.charpoly_adjMatrix_join_bot_fin_two_bot_fin_one`,
  `SimpleGraph.charpoly_adjMatrix_join_top_fin_two_bot_fin_one`.

## References

* Shivani Goel, *On distance matrices of helm graphs obtained from wheel graphs with an even
  number of vertices*, arXiv:2012.12705 (2020) (source licensed under CC0 1.0).
-/

public section

open scoped Matrix Polynomial

/-! ### 1. Rank-One Matrix Determinant Lemma and Block Rank-One Perturbations -/

namespace Matrix

section RankOneDet

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private lemma sum_mul_det_updateRow_eq_dotProduct_adjugate (M : Matrix n n R) (u v : n → R) :
    ∑ i : n, u i * (M.updateRow i v).det = v ⬝ᵥ (M.adjugate *ᵥ u) := by
  have hrow (i : n) : (M.updateRow i v).det = (M.adjugateᵀ *ᵥ v) i := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, adjugate_transpose]
  simp_rw [hrow, dotProduct, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Matrix determinant lemma** over an arbitrary commutative ring `R`, requiring no invertibility
assumptions on `M`:
`det (M + u ⊗ v) = det M + v ⬝ᵥ (adjugate M *ᵥ u)`. -/
theorem det_add_vecMulVec_adjugate (M : Matrix n n R) (u v : n → R) :
    (M + vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  let D : (n → R) [⋀^n]→ₗ[R] R := detRowAlternating
  let e (s : Finset n) : R := D (s.piecewise (fun _ ↦ v) (fun i ↦ M i))
  have hexpand : (M + vecMulVec u v).det = ∑ s : Finset n, (∏ i ∈ s, u i) * e s := by
    have hm : (fun i ↦ (M + vecMulVec u v) i) = (fun i ↦ u i • v) + (fun i ↦ M i) := by
      ext i j
      simp [vecMulVec_apply, add_comm]
    refine (congrArg D hm).trans <| (D.map_add_univ _ _).trans <|
      Finset.sum_congr rfl fun s _ ↦ ?_
    convert D.map_piecewise_smul u (s.piecewise (fun _ ↦ v) fun i ↦ M i) s using 2
    exact congrArg D <| s.piecewise_congr (fun i hi ↦ by simp [hi]) fun i hi ↦ by simp [hi]
  have hterm (s : Finset n) : (∏ i ∈ s, u i) * e s =
      (if s = ∅ then M.det else 0) +
        ∑ i : n, if s = {i} then u i * (M.updateRow i v).det else 0 := by
    obtain rfl | hs := s.eq_empty_or_nonempty
    · have he0 : e ∅ = M.det := by simp only [e, Finset.piecewise_empty]; rfl
      simp [he0, fun i : n ↦ (Finset.singleton_nonempty i).ne_empty.symm]
    · obtain ⟨i, rfl⟩ | ⟨i, hi, j, hj, hij⟩ := hs.exists_eq_singleton_or_nontrivial
      · have hei : e {i} = (M.updateRow i v).det := by
          refine congrArg D (funext fun k ↦ ?_)
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk, Matrix.updateRow_ne]
        simp [hei, Finset.singleton_inj]
      · have hzero : e s = 0 :=
          D.map_eq_zero_of_eq _ (by simp [Finset.mem_coe.mp hi, Finset.mem_coe.mp hj]) hij
        have hne_single : ∀ k : n, s ≠ {k} := fun k hk ↦ by
          subst hk
          exact hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)
        simp [hzero, hs.ne_empty, hne_single]
  rw [hexpand, Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_comm]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  rw [sum_mul_det_updateRow_eq_dotProduct_adjugate]

/-- Subtracted rank-one matrix determinant lemma over an arbitrary commutative ring `R`:
`det (M - u ⊗ v) = det M - v ⬝ᵥ (adjugate M *ᵥ u)`. -/
theorem det_sub_vecMulVec_adjugate (M : Matrix n n R) (u v : n → R) :
    (M - vecMulVec u v).det = M.det - v ⬝ᵥ (M.adjugate *ᵥ u) := by
  rw [sub_eq_add_neg, ← neg_vecMulVec, det_add_vecMulVec_adjugate, mulVec_neg, dotProduct_neg,
    ← sub_eq_add_neg]

/-- Additive rank-one perturbation of a diagonal matrix over any commutative ring `R`:
`det (diagonal d + u ⊗ v) = ∏ i, d i + ∑ i, u i * v i * ∏ j ∈ univ.erase i, d j`. -/
theorem det_diagonal_add_vecMulVec_prod_erase (d u v : n → R) :
    (diagonal d + vecMulVec u v).det =
      (∏ i, d i) + ∑ i, u i * v i * ∏ j ∈ Finset.univ.erase i, d j := by
  rw [det_add_vecMulVec_adjugate, det_diagonal, adjugate_diagonal, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_diagonal]
  ring

/-- Rank-one perturbation of a diagonal matrix over any commutative ring `R`:
`det (diagonal d - u ⊗ v) = ∏ i, d i - ∑ i, u i * v i * ∏ j ∈ univ.erase i, d j`. -/
theorem det_diagonal_sub_vecMulVec (d u v : n → R) :
    (diagonal d - vecMulVec u v).det =
      (∏ i, d i) - ∑ i, u i * v i * ∏ j ∈ Finset.univ.erase i, d j := by
  rw [det_sub_vecMulVec_adjugate, det_diagonal, adjugate_diagonal, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_diagonal]
  ring

end RankOneDet

section BlockRankOneDet

variable {V W R : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [CommRing R]

/-- Determinant of a `2 × 2` block matrix whose off-diagonal blocks are rank-one matrices
`u₁ ⊗ v₂` and `u₂ ⊗ v₁` over an arbitrary commutative ring `R`:
`det [A, u₁ ⊗ v₂; u₂ ⊗ v₁, B] = det A * det B - (v₁ ⬝ᵥ adj A *ᵥ u₁) * (v₂ ⬝ᵥ adj B *ᵥ u₂)`. -/
theorem det_fromBlocks_vecMulVec (A : Matrix V V R) (B : Matrix W W R)
    (u₁ v₁ : V → R) (u₂ v₂ : W → R) :
    (fromBlocks A (vecMulVec u₁ v₂) (vecMulVec u₂ v₁) B).det =
      A.det * B.det - (v₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * (v₂ ⬝ᵥ (B.adjugate *ᵥ u₂)) := by
  let M₁ : Matrix (V ⊕ W) (V ⊕ W) R := fromBlocks A (vecMulVec u₁ v₂) 0 B
  let c₂ : V ⊕ W → R := Sum.elim 0 u₂
  let r₁ : V ⊕ W → R := Sum.elim v₁ 0
  have hM : fromBlocks A (vecMulVec u₁ v₂) (vecMulVec u₂ v₁) B = M₁ + vecMulVec c₂ r₁ := by
    ext (i | i) (j | j) <;> simp [M₁, c₂, r₁, vecMulVec_apply]
  have hM₁_det : M₁.det = A.det * B.det := det_fromBlocks_zero₂₁ A (vecMulVec u₁ v₂) B
  have hrow_det (w : W) :
      (M₁.updateRow (.inr w) r₁).det =
        -(v₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * (B.updateRow w v₂).det := by
    let N₀ : Matrix (V ⊕ W) (V ⊕ W) R := (fromBlocks A 0 0 B).updateRow (.inr w) r₁
    let c₁ : V ⊕ W → R := Sum.elim u₁ 0
    let r₂ : V ⊕ W → R := Sum.elim 0 v₂
    have hN : M₁.updateRow (.inr w) r₁ = N₀ + vecMulVec c₁ r₂ := by
      ext (i | i) (j | j)
      · simp [M₁, N₀, c₁, r₂, vecMulVec_apply, Matrix.updateRow_ne]
      · simp [M₁, N₀, c₁, r₂, vecMulVec_apply, Matrix.updateRow_ne]
      · by_cases hi : i = w
        · subst hi; simp [M₁, N₀, c₁, r₂, vecMulVec_apply]
        · simp [M₁, N₀, c₁, r₂, vecMulVec_apply, Matrix.updateRow_ne, hi]
      · by_cases hi : i = w
        · subst hi; simp [M₁, N₀, c₁, r₂, vecMulVec_apply]
        · simp [M₁, N₀, c₁, r₂, vecMulVec_apply, Matrix.updateRow_ne, hi]
    have hN₀_eq : N₀ = fromBlocks A 0 (of fun i j ↦ if i = w then v₁ j else 0)
        (B.updateRow w 0) := by
      ext (i | i) (j | j)
      · simp [N₀, Matrix.updateRow_ne]
      · simp [N₀, Matrix.updateRow_ne]
      · by_cases hi : i = w
        · subst hi; simp [N₀, r₁]
        · simp [N₀, Matrix.updateRow_ne, hi]
      · by_cases hi : i = w
        · subst hi; simp [N₀, r₁]
        · simp [N₀, Matrix.updateRow_ne, hi]
    have hN₀_det : N₀.det = 0 := by
      rw [hN₀_eq, det_fromBlocks_zero₁₂, det_eq_zero_of_row_eq_zero w (by simp), mul_zero]
    have hswap (v : V) :
        (N₀.updateRow (.inl v) r₂).det = -((A.updateRow v v₁).det * (B.updateRow w v₂).det) := by
      let σ : Equiv.Perm (V ⊕ W) := Equiv.swap (.inl v) (.inr w)
      have hsub : (N₀.updateRow (.inl v) r₂).submatrix σ id =
          fromBlocks (A.updateRow v v₁) 0 0 (B.updateRow w v₂) := by
        ext (i | i) (j | j)
        · by_cases hi : i = v
          · subst hi; simp [σ, N₀, r₁, Matrix.updateRow_ne]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne, hi, N₀, Matrix.updateRow_ne]
        · by_cases hi : i = v
          · subst hi; simp [σ, N₀, r₁, Matrix.updateRow_ne]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne, hi, N₀, Matrix.updateRow_ne]
        · by_cases hi : i = w
          · subst hi; simp [σ, r₂]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne, hi, N₀, Matrix.updateRow_ne]
        · by_cases hi : i = w
          · subst hi; simp [σ, r₂]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne, hi, N₀, Matrix.updateRow_ne]
      have hdet_sub := congrArg Matrix.det hsub
      rw [det_permute, Equiv.Perm.sign_swap (by simp : (Sum.inl v : V ⊕ W) ≠ Sum.inr w),
        det_fromBlocks_zero₁₂] at hdet_sub
      simpa using neg_eq_iff_eq_neg.mp (by simpa using hdet_sub)
    rw [hN, det_add_vecMulVec_adjugate, hN₀_det, zero_add,
      ← sum_mul_det_updateRow_eq_dotProduct_adjugate, Fintype.sum_sum_type]
    simp only [c₁, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
    simp_rw [hswap, mul_neg, ← mul_assoc, Finset.sum_neg_distrib, ← Finset.sum_mul,
      sum_mul_det_updateRow_eq_dotProduct_adjugate, neg_mul]
  rw [hM, det_add_vecMulVec_adjugate, hM₁_det, ← sum_mul_det_updateRow_eq_dotProduct_adjugate,
    Fintype.sum_sum_type]
  simp only [c₂, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add]
  have hsumW : ∑ x : W, u₂ x * (M₁.updateRow (.inr x) r₁).det =
      -(v₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * ∑ x : W, u₂ x * (B.updateRow x v₂).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hrow_det]
    ring
  rw [hsumW, sum_mul_det_updateRow_eq_dotProduct_adjugate]
  ring

/-- Negated-off-diagonal form of `Matrix.det_fromBlocks_vecMulVec`:
`det [A, -(u₁ ⊗ v₂); -(u₂ ⊗ v₁), B] = det A * det B - (v₁ ⬝ᵥ adj A *ᵥ u₁) * (v₂ ⬝ᵥ adj B *ᵥ u₂)`.
-/
theorem det_fromBlocks_neg_vecMulVec (A : Matrix V V R) (B : Matrix W W R)
    (u₁ v₁ : V → R) (u₂ v₂ : W → R) :
    (fromBlocks A (-vecMulVec u₁ v₂) (-vecMulVec u₂ v₁) B).det =
      A.det * B.det - (v₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * (v₂ ⬝ᵥ (B.adjugate *ᵥ u₂)) := by
  rw [← neg_vecMulVec u₁ v₂, ← neg_vecMulVec u₂ v₁, det_fromBlocks_vecMulVec,
    mulVec_neg, mulVec_neg, dotProduct_neg, dotProduct_neg, neg_mul_neg]

end BlockRankOneDet

end Matrix

/-! ### 2. Complement Adjacency Matrix and Characteristic Polynomial -/

namespace SimpleGraph

section ComplementCharpoly

/-- Over any ring `R`, the adjacency matrix of the complement `Gᶜ` satisfies
`A(Gᶜ) = J - I - A(G)`, where `J = Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)` is the all-ones
matrix. -/
theorem adjMatrix_compl {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Ring R] :
    Gᶜ.adjMatrix R = Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) - 1 - G.adjMatrix R := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [adjMatrix_apply, Matrix.vecMulVec_apply]
  · by_cases hadj : G.Adj i j <;>
      simp [adjMatrix_apply, compl_adj, hij, hadj, Matrix.vecMulVec_apply, Matrix.one_apply_ne]

/-- Over any commutative ring `R`, adding the all-ones matrix `J` to the characteristic matrix of
`G` evaluates the complement characteristic polynomial at `-X - 1` up to `(-1) ^ |V|`:
`det (charmatrix A(G) + J) = (-1) ^ |V| * χ_{Gᶜ}(-X - 1)`. -/
theorem det_charmatrix_add_vecMulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    ((G.adjMatrix R).charmatrix + Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det =
      (-1 : R[X]) ^ Fintype.card V * ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) := by
  have hcomp :
      ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
        (-((G.adjMatrix R).charmatrix + Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1))).det := by
    let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X - 1)
    have hφ (p : R[X]) : φ p = p.comp (-Polynomial.X - 1) := by
      rw [Polynomial.comp]
      rfl
    rw [← hφ, Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.charmatrix_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, mul_one, adjMatrix_compl, Matrix.sub_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [φ]
      ring
    · by_cases hadj : G.Adj i j <;> simp [φ, hij, hadj, adjMatrix_apply]
  rw [hcomp, Matrix.det_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Over any commutative ring `R`, the complement characteristic polynomial evaluated at `-X - 1`
satisfies
`(-1) ^ |V| * χ_{Gᶜ}(-X - 1) = χ_G(X) + 1 ⬝ᵥ (adjugate (charmatrix A(G)) *ᵥ 1)`. -/
theorem charpoly_adjMatrix_compl_comp_neg_X_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (-1 : R[X]) ^ Fintype.card V * ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
      (G.adjMatrix R).charpoly +
        (fun _ ↦ 1) ⬝ᵥ ((G.adjMatrix R).charmatrix.adjugate *ᵥ (fun _ ↦ 1)) := by
  rw [← det_charmatrix_add_vecMulVec_one, Matrix.det_add_vecMulVec_adjugate, Matrix.charpoly]

end ComplementCharpoly

/-! ### 3. Cvetković–Rowlinson–Simić Join Characteristic Polynomial Formula -/

section JoinCharpoly

/-- Over any semiring `R`, the adjacency matrix of the complete join `G.join H` is the `2 × 2`
block matrix with diagonal blocks `A(G)` and `A(H)` and all-ones off-diagonal rank-one blocks. -/
theorem adjMatrix_join_eq_fromBlocks {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (R : Type*) [Semiring R] :
    (G.join H).adjMatrix R =
      Matrix.fromBlocks (G.adjMatrix R) (Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1))
        (Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)) (H.adjMatrix R) := by
  ext (u | w) (v | z) <;> simp [adjMatrix_apply, Matrix.vecMulVec_apply]

/-- Over any commutative ring `R`, the characteristic matrix of `(G.join H).adjMatrix R` is the
`2 × 2` block matrix with diagonal blocks `(G.adjMatrix R).charmatrix` and
`(H.adjMatrix R).charmatrix` and negated all-ones off-diagonal blocks. -/
theorem charmatrix_adjMatrix_join {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (R : Type*) [CommRing R] :
    ((G.join H).adjMatrix R).charmatrix =
      Matrix.fromBlocks (G.adjMatrix R).charmatrix
        (-Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1))
        (-Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1))
        (H.adjMatrix R).charmatrix := by
  ext (u | w) (v | z)
  · by_cases huv : u = v
    · subst huv; simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne, huv, adjMatrix_apply]
  · simp [Matrix.charmatrix_apply_ne, adjMatrix_apply, Matrix.vecMulVec_apply]
  · simp [Matrix.charmatrix_apply_ne, adjMatrix_apply, Matrix.vecMulVec_apply]
  · by_cases hwz : w = z
    · subst hwz; simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne, hwz, adjMatrix_apply]

/-- **Cvetković–Rowlinson–Simić join characteristic polynomial formula**: for any finite simple
graphs `G` on `V` and `H` on `W` and any commutative ring `R`,
`χ_{G.join H}(X) = (-1)^|W| χ_G(X) χ_{Hᶜ}(-X - 1) + (-1)^|V| χ_H(X) χ_{Gᶜ}(-X - 1) -`
`(-1)^{|V|+|W|} χ_{Gᶜ}(-X - 1) χ_{Hᶜ}(-X - 1)`. -/
theorem charpoly_adjMatrix_join {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (R : Type*) [CommRing R] :
    ((G.join H).adjMatrix R).charpoly =
      (-1 : R[X]) ^ Fintype.card W * (G.adjMatrix R).charpoly *
        ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) +
      (-1 : R[X]) ^ Fintype.card V * (H.adjMatrix R).charpoly *
        ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) -
      (-1 : R[X]) ^ (Fintype.card V + Fintype.card W) *
        ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) *
        ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) := by
  have hG := G.charpoly_adjMatrix_compl_comp_neg_X_sub_one R
  have hH := H.charpoly_adjMatrix_compl_comp_neg_X_sub_one R
  have hsG : (fun _ ↦ 1) ⬝ᵥ ((G.adjMatrix R).charmatrix.adjugate *ᵥ (fun _ ↦ 1)) =
      (-1 : R[X]) ^ Fintype.card V * ((Gᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) -
        (G.adjMatrix R).charpoly := eq_sub_of_add_eq' hG.symm
  have hsH : (fun _ ↦ 1) ⬝ᵥ ((H.adjMatrix R).charmatrix.adjugate *ᵥ (fun _ ↦ 1)) =
      (-1 : R[X]) ^ Fintype.card W * ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) -
        (H.adjMatrix R).charpoly := eq_sub_of_add_eq' hH.symm
  rw [Matrix.charpoly, charmatrix_adjMatrix_join, Matrix.det_fromBlocks_neg_vecMulVec,
    ← Matrix.charpoly, ← Matrix.charpoly, hsG, hsH, pow_add]
  ring

end JoinCharpoly

/-! ### 4. Elementary Spectra, Join Specializations, and Concrete Witnesses -/

section SpecializationsAndWitnesses

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of the edgeless
graph `⊥` on `V` is `X ^ Fintype.card V`. -/
theorem charpoly_adjMatrix_bot {V : Type*} [Fintype V] [DecidableEq V] (R : Type*) [CommRing R] :
    ((⊥ : SimpleGraph V).adjMatrix R).charpoly = Polynomial.X ^ Fintype.card V := by
  rw [adjMatrix_bot, Matrix.charpoly_zero]

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of the complete
graph `⊤` on any nonempty finite vertex type `V` is `(X - (|V| - 1)) * (X + 1) ^ (|V| - 1)`. -/
theorem charpoly_adjMatrix_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : Type*) [CommRing R] :
    ((⊤ : SimpleGraph V).adjMatrix R).charpoly =
      (Polynomial.X - ((Fintype.card V - 1 : ℕ) : R[X])) *
        (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
  have hcm : ((⊤ : SimpleGraph V).adjMatrix R).charmatrix =
      Matrix.diagonal (fun _ ↦ Polynomial.X + 1) -
        Matrix.vecMulVec (fun _ : V ↦ (1 : R[X])) (fun _ ↦ 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply_eq, Matrix.vecMulVec_apply]
    · simp [Matrix.charmatrix_apply_ne, hij, Matrix.vecMulVec_apply]
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : (Polynomial.X + 1 : R[X]) ^ Fintype.card V =
      (Polynomial.X + 1) * (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcard]
  have hcast : ((Fintype.card V - 1 : ℕ) : R[X]) = (Fintype.card V : R[X]) - 1 := by
    rw [Nat.cast_sub hcard, Nat.cast_one]
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal_sub_vecMulVec]
  simp only [Finset.prod_const, Finset.card_univ, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul, hpow, hcast]
  ring

private lemma neg_one_pow_mul_charpoly_bot_compl_comp {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (R : Type*) [CommRing R] :
    (-1 : R[X]) ^ Fintype.card V *
        (((⊥ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
      (Polynomial.X + (Fintype.card V : R[X])) * Polynomial.X ^ (Fintype.card V - 1) := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcast : ((Fintype.card V - 1 : ℕ) : R[X]) = (Fintype.card V : R[X]) - 1 := by
    rw [Nat.cast_sub hcard, Nat.cast_one]
  have htop : (((⊥ : SimpleGraph V)ᶜ.adjMatrix R).charpoly) =
      (Polynomial.X - ((Fintype.card V - 1 : ℕ) : R[X])) *
        (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
    convert charpoly_adjMatrix_top (V := V) R
    exact compl_bot
  rw [htop, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.natCast_comp, Polynomial.one_comp, hcast]
  have h1 : (-Polynomial.X - 1 + 1 : R[X]) = -Polynomial.X := by ring
  have h2 : (-Polynomial.X - 1 - ((Fintype.card V : R[X]) - 1)) =
      -(Polynomial.X + (Fintype.card V : R[X])) := by ring
  have hsign : (-1 : R[X]) ^ Fintype.card V * (-1 : R[X]) ^ (Fintype.card V - 1) = -1 := by
    rw [← pow_add,
      show Fintype.card V + (Fintype.card V - 1) = 2 * (Fintype.card V - 1) + 1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [h1, h2, neg_pow (Polynomial.X : R[X])]
  calc
    (-1 : R[X]) ^ Fintype.card V *
        (-(Polynomial.X + (Fintype.card V : R[X])) *
          ((-1 : R[X]) ^ (Fintype.card V - 1) * Polynomial.X ^ (Fintype.card V - 1)))
        = -((-1 : R[X]) ^ Fintype.card V * (-1 : R[X]) ^ (Fintype.card V - 1)) *
            ((Polynomial.X + (Fintype.card V : R[X])) * Polynomial.X ^ (Fintype.card V - 1)) := by
          ring
    _ = (Polynomial.X + (Fintype.card V : R[X])) * Polynomial.X ^ (Fintype.card V - 1) := by
          rw [hsign]; ring

private lemma neg_one_pow_mul_charpoly_top_compl_comp {V : Type*} [Fintype V] [DecidableEq V]
    (R : Type*) [CommRing R] :
    (-1 : R[X]) ^ Fintype.card V *
        (((⊤ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
      (Polynomial.X + 1) ^ Fintype.card V := by
  have hbot : (((⊤ : SimpleGraph V)ᶜ.adjMatrix R).charpoly) = Polynomial.X ^ Fintype.card V := by
    convert charpoly_adjMatrix_bot (V := V) R
    exact compl_top
  rw [hbot, Polynomial.pow_comp, Polynomial.X_comp, ← mul_pow]
  congr 1
  ring

/-- Joining an edgeless graph `⊥` on a nonempty finite vertex set `V` with an arbitrary finite
simple graph `H` on `W` yields
`χ_{⊥.join H}(X) = X^(|V|-1) * ((X + |V|) χ_H(X) - |V| * (-1)^|W| * χ_{Hᶜ}(-X - 1))`. -/
theorem charpoly_adjMatrix_join_bot_left {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (R : Type*) [CommRing R] :
    (((⊥ : SimpleGraph V).join H).adjMatrix R).charpoly =
      Polynomial.X ^ (Fintype.card V - 1) *
        ((Polynomial.X + (Fintype.card V : R[X])) * (H.adjMatrix R).charpoly -
          (Fintype.card V : R[X]) * (-1 : R[X]) ^ Fintype.card W *
            ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : (Polynomial.X : R[X]) ^ Fintype.card V =
      Polynomial.X * Polynomial.X ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcard]
  have hc := neg_one_pow_mul_charpoly_bot_compl_comp (V := V) R
  rw [charpoly_adjMatrix_join, charpoly_adjMatrix_bot, pow_add]
  have hre :
      (-1 : R[X]) ^ Fintype.card V * (H.adjMatrix R).charpoly *
          (((⊥ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
        (H.adjMatrix R).charpoly *
          ((-1 : R[X]) ^ Fintype.card V *
            (((⊥ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) := by ring
  have hre2 :
      (-1 : R[X]) ^ Fintype.card V * (-1 : R[X]) ^ Fintype.card W *
          (((⊥ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) *
          ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
        ((-1 : R[X]) ^ Fintype.card V *
          (((⊥ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) *
          ((-1 : R[X]) ^ Fintype.card W *
            ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) := by ring
  rw [hre, hre2, hc, hpow]
  ring

/-- Joining a complete graph `⊤` on a nonempty finite vertex set `V` with an arbitrary finite
simple graph `H` on `W` yields
`χ_{⊤.join H}(X) = (X + 1)^(|V|-1) * ((X + 1) χ_H(X) - |V| * (-1)^|W| * χ_{Hᶜ}(-X - 1))`. -/
theorem charpoly_adjMatrix_join_top_left {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (R : Type*) [CommRing R] :
    (((⊤ : SimpleGraph V).join H).adjMatrix R).charpoly =
      (Polynomial.X + 1) ^ (Fintype.card V - 1) *
        ((Polynomial.X + 1) * (H.adjMatrix R).charpoly -
          (Fintype.card V : R[X]) * (-1 : R[X]) ^ Fintype.card W *
            ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : (Polynomial.X + 1 : R[X]) ^ Fintype.card V =
      (Polynomial.X + 1) * (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcard]
  have hcast : ((Fintype.card V - 1 : ℕ) : R[X]) = (Fintype.card V : R[X]) - 1 := by
    rw [Nat.cast_sub hcard, Nat.cast_one]
  have hc := neg_one_pow_mul_charpoly_top_compl_comp (V := V) R
  rw [charpoly_adjMatrix_join, charpoly_adjMatrix_top, pow_add]
  have hre :
      (-1 : R[X]) ^ Fintype.card V * (H.adjMatrix R).charpoly *
          (((⊤ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
        (H.adjMatrix R).charpoly *
          ((-1 : R[X]) ^ Fintype.card V *
            (((⊤ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) := by ring
  have hre2 :
      (-1 : R[X]) ^ Fintype.card V * (-1 : R[X]) ^ Fintype.card W *
          (((⊤ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) *
          ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1) =
        ((-1 : R[X]) ^ Fintype.card V *
          (((⊤ : SimpleGraph V)ᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) *
          ((-1 : R[X]) ^ Fintype.card W *
            ((Hᶜ.adjMatrix R).charpoly).comp (-Polynomial.X - 1)) := by ring
  rw [hre, hre2, hc, hpow, hcast]
  ring

/-- Complete bipartite characteristic polynomial via complete join: for nonempty finite vertex sets
`V` and `W` and any commutative ring `R`,
`χ_{(⊥ : SimpleGraph V).join (⊥ : SimpleGraph W)}(X) = X^(|V| + |W| - 2) * (X^2 - |V| * |W|)`. -/
theorem charpoly_adjMatrix_join_bot_bot {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W] (R : Type*) [CommRing R] :
    (((⊥ : SimpleGraph V).join (⊥ : SimpleGraph W)).adjMatrix R).charpoly =
      Polynomial.X ^ (Fintype.card V + Fintype.card W - 2) *
        (Polynomial.X ^ 2 - (Fintype.card V * Fintype.card W : R[X])) := by
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos
  have hW : 1 ≤ Fintype.card W := Fintype.card_pos
  have hpowW : (Polynomial.X : R[X]) ^ Fintype.card W =
      Polynomial.X * Polynomial.X ^ (Fintype.card W - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hW]
  have hexp : Fintype.card V - 1 + (Fintype.card W - 1) = Fintype.card V + Fintype.card W - 2 := by
    omega
  rw [charpoly_adjMatrix_join_bot_left, charpoly_adjMatrix_bot, mul_assoc (Fintype.card V : R[X]),
    neg_one_pow_mul_charpoly_bot_compl_comp, hpowW, ← hexp, pow_add]
  ring

/-- Concrete witness (`K_{2, 1}`): joining the edgeless graph on `Fin 2` with the edgeless graph on
`Fin 1` has monic adjacency characteristic polynomial `X ^ 3 - 2 * X` over any commutative ring
`R`. -/
theorem charpoly_adjMatrix_join_bot_fin_two_bot_fin_one (R : Type*) [CommRing R] :
    (((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 1))).adjMatrix R).charpoly =
      Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [charpoly_adjMatrix_join_bot_bot]
  simp only [Fintype.card_fin]
  norm_num
  ring

/-- Concrete witness (`K_3`): joining the complete graph on `Fin 2` with the edgeless graph on
`Fin 1` has monic adjacency characteristic polynomial `(X - 2) * (X + 1) ^ 2` over any commutative
ring `R`. -/
theorem charpoly_adjMatrix_join_top_fin_two_bot_fin_one (R : Type*) [CommRing R] :
    (((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 1))).adjMatrix R).charpoly =
      (Polynomial.X - 2) * (Polynomial.X + 1) ^ 2 := by
  rw [charpoly_adjMatrix_join_top_left, charpoly_adjMatrix_bot,
    mul_assoc (Fintype.card (Fin 2) : R[X]), neg_one_pow_mul_charpoly_bot_compl_comp]
  simp only [Fintype.card_fin]
  norm_num
  ring

end SpecializationsAndWitnesses

end SimpleGraph
