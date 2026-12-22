/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Limited-Memory Rectangular Broyden Two-Loop Recursions

Exact formulation, algebraic matrix equivalence, block-column submatrix structure, and `ℓ²`
operator-norm theory of limited-memory rectangular Broyden rank-one updates over arbitrary finite
row and column index types `ι` and `κ` (`[Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]`).

Given an initial rectangular matrix `H₀ : Matrix ι κ ℝ` and a newest-first history list
`triples : List (ℝ × (κ → ℝ) × (ι → ℝ))` of triples `(p, s, y)` (typically with
`p = (s ⬝ᵥ s)⁻¹`), each Broyden rank-one update acts by
`broydenUpdate B p s y = B * (1 - p • vecMulVec s s) + p • vecMulVec y s`. Both the direct
action `B *ᵥ q` (`q : κ → ℝ`) and the transpose action `Bᵀ *ᵥ u` (`u : ι → ℝ`) admit exact
matrix-free two-loop recursions.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Optimization.broydenProjector`: rank-one right projector `1 - p • vecMulVec s s`.
* `Optimization.broydenUpdate`: rectangular Broyden rank-one update
  `B * broydenProjector p s + p • vecMulVec y s`.
* `Optimization.broydenMatrix`, `Optimization.broydenProjectorProd`: chronological limited-memory
  Broyden matrix fold and cumulative right projector product over a newest-first triple list.
* `Optimization.broydenTwoLoopDirect`, `Optimization.broydenDirectBackwardAlphas`,
  `Optimization.broydenDirectForwardSweep`: direct limited-memory Broyden two-loop recursion and
  its explicit backward/forward sweep decomposition.
* `Optimization.broydenTwoLoopTranspose`, `Optimization.broydenTransposeBackwardAlphas`,
  `Optimization.broydenTransposeForwardSweep`: transpose limited-memory Broyden two-loop recursion
  and its explicit backward/forward sweep decomposition.
* `Optimization.broydenPushTriple`: bounded-memory history queue push retaining at most `M` triples.

## Main results

* `Optimization.isSymm_broydenProjector`, `Optimization.broydenUpdate_eq_add_vecMulVec`,
  `Optimization.broydenUpdate_mulVec_eq`, `Optimization.broydenUpdate_mulVec_self`: projector
  symmetry, residual rank-one representation, matrix-vector action, and secant identity.
* `Optimization.broydenUpdate_submatrix_right`, `Optimization.broydenUpdate_submatrix_left`,
  `Optimization.broydenUpdate_finSum_right`, `Optimization.broydenUpdate_finSum_left`,
  `Optimization.broydenUpdate_submatrix_natAdd`, `Optimization.broydenUpdate_submatrix_castAdd`:
  block-column submatrix equivalence for partitioned rectangular updates.
* `Optimization.broydenMatrix_sub_eq`, `Optimization.broydenTwoLoopDirect_eq_forwardSweep`,
  `Optimization.broydenTwoLoopDirect_eq_broydenMatrix_mulVec`,
  `Optimization.broydenMatrix_reverse_mulVec_eq_broydenTwoLoopDirect`,
  `Optimization.broydenTwoLoopTranspose_eq_forwardSweep`,
  `Optimization.broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec`,
  `Optimization.transpose_broydenMatrix_reverse_mulVec_eq_broydenTwoLoopTranspose`: difference
  factorization and exact algebraic equivalence of direct and transpose two-loop recursions with
  dense iterated Broyden matrix-vector products.
* `Optimization.euclideanSpace_norm_sq_broydenProjector_mulVec`,
  `Optimization.l2_opNorm_broydenProjector_le_one_of_le_two`,
  `Optimization.l2_opNorm_broydenProjector_le_one`, `Optimization.l2_opNorm_vecMulVec_eq`,
  `Optimization.l2_opNorm_broydenProjectorProd_le_one`,
  `Optimization.l2_opNorm_broydenMatrix_sub_le`, `Optimization.l2_opNorm_broydenMatrix_le`: exact
  rank-one outer-product norm, projector non-expansiveness, initialization difference contraction,
  and linear operator-norm growth bounds.
* `Optimization.exists_finTwoThree_broydenTwoLoop_witness`,
  `Optimization.finTwo_broydenProjector_norm_gt_one_of_gt_two`,
  `Optimization.exists_finTwo_broydenProjector_norm_gt_one`: concrete `2 × 3` rectangular witness
  and sharpness of the `p * (s ⬝ᵥ s) ≤ 2` non-expansiveness threshold.

## References

* C. G. Broyden, *A Class of Methods for Solving Nonlinear Simultaneous Equations*, Mathematics of
  Computation 19 (1965), 577–593, `doi:10.1090/s0025-5718-1965-0198670-6`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
* Katherine Rossella Foglia, Francesco Sergio Pisani, Vittorio Colao, *Limited-Memory LRSGA: An
  Iterative Method for Computing Nash Equilibria in Competitive Optimization Problems*,
  arXiv:2510.26983 (2026) (source licensed under CC BY 4.0).

## Tags

Broyden method, quasi-Newton, limited-memory, two-loop recursion, rank-one update, operator norm
-/

public section

open Matrix

namespace Optimization

section RankOneUpdate

section Projector

variable {κ : Type*} [DecidableEq κ]

/-- Rank-one Broyden right projection matrix `1 - p • s sᵀ` on `κ → ℝ`. -/
@[expose] noncomputable def broydenProjector (p : ℝ) (s : κ → ℝ) : Matrix κ κ ℝ :=
  1 - p • Matrix.vecMulVec s s

/-- Definitional unfolding of `Optimization.broydenProjector`. -/
theorem broydenProjector_def (p : ℝ) (s : κ → ℝ) :
    broydenProjector p s = 1 - p • Matrix.vecMulVec s s := rfl

@[simp, grind =]
theorem broydenProjector_apply (p : ℝ) (s : κ → ℝ) (j k : κ) :
    broydenProjector p s j k = (if j = k then 1 else 0) - p * (s j * s k) := by
  simp only [broydenProjector_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

/-- Symmetry of `Optimization.broydenProjector`. -/
theorem isSymm_broydenProjector (p : ℝ) (s : κ → ℝ) :
    (broydenProjector p s).IsSymm := by
  rw [IsSymm, broydenProjector_def]
  simp only [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

private lemma broydenProjector_mulVec [Fintype κ] (p : ℝ) (s v : κ → ℝ) :
    broydenProjector p s *ᵥ v = v - (p * (s ⬝ᵥ v)) • s := by
  rw [broydenProjector_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]

end Projector

section Update

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- General rectangular Broyden rank-one update
`B⁺ = B * (1 - p • s sᵀ) + p • y sᵀ`. -/
@[expose] noncomputable def broydenUpdate (B : Matrix ι κ ℝ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ) :
    Matrix ι κ ℝ :=
  B * broydenProjector p s + p • Matrix.vecMulVec y s

/-- Definitional unfolding of `Optimization.broydenUpdate`. -/
theorem broydenUpdate_def (B : Matrix ι κ ℝ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ) :
    broydenUpdate B p s y = B * broydenProjector p s + p • Matrix.vecMulVec y s := rfl

/-- Residual rank-one form `B + p • vecMulVec (y - B *ᵥ s) s` of
`Optimization.broydenUpdate`. -/
theorem broydenUpdate_eq_add_vecMulVec (B : Matrix ι κ ℝ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ) :
    broydenUpdate B p s y = B + p • Matrix.vecMulVec (y - B *ᵥ s) s := by
  rw [broydenUpdate_def, broydenProjector_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    mul_vecMulVec]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.sub_apply]
  ring

@[simp, grind =]
theorem broydenUpdate_apply (B : Matrix ι κ ℝ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ) (i : ι) (j : κ) :
    broydenUpdate B p s y i j = B i j + p * ((y i - (B *ᵥ s) i) * s j) := by
  rw [broydenUpdate_eq_add_vecMulVec]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Pi.sub_apply]

/-- Matrix-vector action of `Optimization.broydenUpdate`. -/
theorem broydenUpdate_mulVec_eq (B : Matrix ι κ ℝ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ) (v : κ → ℝ) :
    broydenUpdate B p s y *ᵥ v = B *ᵥ v + (p * (s ⬝ᵥ v)) • (y - B *ᵥ s) := by
  rw [broydenUpdate_eq_add_vecMulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]

/-- **Broyden secant identity**: when `p * (s ⬝ᵥ s) = 1`, `broydenUpdate B p s y *ᵥ s = y`. -/
theorem broydenUpdate_mulVec_self (B : Matrix ι κ ℝ) {p : ℝ} {s : κ → ℝ} (y : ι → ℝ)
    (hp : p * (s ⬝ᵥ s) = 1) :
    broydenUpdate B p s y *ᵥ s = y := by
  rw [broydenUpdate_mulVec_eq, hp, one_smul, add_sub_cancel]

/-- **Broyden secant identity** with canonical inverse squared step norm `p = 1 / (s ⬝ᵥ s)`. -/
theorem broydenUpdate_mulVec_self_inv (B : Matrix ι κ ℝ) {s : κ → ℝ} (y : ι → ℝ)
    (hs : s ⬝ᵥ s ≠ 0) :
    broydenUpdate B (1 / (s ⬝ᵥ s)) s y *ᵥ s = y :=
  broydenUpdate_mulVec_self B y (one_div_mul_cancel hs)

/-- Column-equivalence covariance of `Optimization.broydenUpdate`. -/
theorem broydenUpdate_submatrix_equiv {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (B : Matrix ι κ' ℝ) (p : ℝ) (s : κ' → ℝ) (y : ι → ℝ) (e : κ ≃ κ') :
    (broydenUpdate B p s y).submatrix id e =
      broydenUpdate (B.submatrix id e) p (s ∘ e) y := by
  ext i j
  have hmul : (B.submatrix id e *ᵥ (s ∘ e)) i = (B *ᵥ s) i := by
    simp only [mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun k ↦ rfl
  simp only [Matrix.submatrix_apply, id_eq, broydenUpdate_apply, Function.comp_apply, hmul]

end Update

section SubmatrixBlocks

private lemma blockRow_mulVec_sumElim {ι κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (M₁ : Matrix ι κ₁ ℝ) (M₂ : Matrix ι κ₂ ℝ) (s₁ : κ₁ → ℝ) (s₂ : κ₂ → ℝ) (i : ι) :
    (Matrix.of (fun r ↦ Sum.elim (M₁ r) (M₂ r)) *ᵥ Sum.elim s₁ s₂) i =
      (M₁ *ᵥ s₁) i + (M₂ *ᵥ s₂) i := by
  simp only [mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]

/-- **Right block-column submatrix equivalence** for `Optimization.broydenUpdate`: updating a
horizontally partitioned matrix `M = [M₁ | M₂]` with step `w = (s₁, s₂)` and extracting the
right block equals `M₂ + p • vecMulVec (y - M₁ *ᵥ s₁ - M₂ *ᵥ s₂) s₂`. -/
theorem broydenUpdate_submatrix_right {ι κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    (M₁ : Matrix ι κ₁ ℝ) (M₂ : Matrix ι κ₂ ℝ)
    (p : ℝ) (s₁ : κ₁ → ℝ) (s₂ : κ₂ → ℝ) (y : ι → ℝ) :
    (broydenUpdate (Matrix.of (fun i ↦ Sum.elim (M₁ i) (M₂ i)))
        p (Sum.elim s₁ s₂) y).submatrix id Sum.inr =
      M₂ + p • Matrix.vecMulVec (y - M₁ *ᵥ s₁ - M₂ *ᵥ s₂) s₂ := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, broydenUpdate_apply, Matrix.of_apply, Sum.elim_inr,
    blockRow_mulVec_sumElim, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.sub_apply]
  ring

/-- **Left block-column submatrix equivalence** for `Optimization.broydenUpdate`: updating a
horizontally partitioned matrix `M = [M₁ | M₂]` with step `w = (s₁, s₂)` and extracting the
left block equals `M₁ + p • vecMulVec (y - M₁ *ᵥ s₁ - M₂ *ᵥ s₂) s₁`. -/
theorem broydenUpdate_submatrix_left {ι κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    (M₁ : Matrix ι κ₁ ℝ) (M₂ : Matrix ι κ₂ ℝ)
    (p : ℝ) (s₁ : κ₁ → ℝ) (s₂ : κ₂ → ℝ) (y : ι → ℝ) :
    (broydenUpdate (Matrix.of (fun i ↦ Sum.elim (M₁ i) (M₂ i)))
        p (Sum.elim s₁ s₂) y).submatrix id Sum.inl =
      M₁ + p • Matrix.vecMulVec (y - M₁ *ᵥ s₁ - M₂ *ᵥ s₂) s₁ := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, broydenUpdate_apply, Matrix.of_apply, Sum.elim_inl,
    blockRow_mulVec_sumElim, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.sub_apply]
  ring

/-- **`Fin (m + n)` right block-column equivalence** via `finSumFinEquiv` for
`Optimization.broydenUpdate`. -/
theorem broydenUpdate_finSum_right {ι : Type*} (m n : ℕ)
    (M₁ : Matrix ι (Fin m) ℝ) (M₂ : Matrix ι (Fin n) ℝ)
    (p : ℝ) (s₁ : Fin m → ℝ) (s₂ : Fin n → ℝ) (y : ι → ℝ) :
    let M : Matrix ι (Fin (m + n)) ℝ :=
      (Matrix.of (fun i ↦ Sum.elim (M₁ i) (M₂ i))).submatrix id finSumFinEquiv.symm
    let w : Fin (m + n) → ℝ := Sum.elim s₁ s₂ ∘ finSumFinEquiv.symm
    (broydenUpdate M p w y).submatrix id (Fin.natAdd m) =
      M₂ + p • Matrix.vecMulVec (y - M₁ *ᵥ s₁ - M₂ *ᵥ s₂) s₂ := by
  intro M w
  have hcomp : (Fin.natAdd m : Fin n → Fin (m + n)) = finSumFinEquiv ∘ Sum.inr := rfl
  have hsub :
      (broydenUpdate M p w y).submatrix id (Fin.natAdd m) =
        ((broydenUpdate M p w y).submatrix id finSumFinEquiv).submatrix id Sum.inr := by
    rw [hcomp, Matrix.submatrix_submatrix, Function.comp_id]
  rw [hsub, broydenUpdate_submatrix_equiv]
  have hM : M.submatrix id finSumFinEquiv = Matrix.of (fun i ↦ Sum.elim (M₁ i) (M₂ i)) := by
    ext i j
    simp [M]
  have hw : w ∘ finSumFinEquiv = Sum.elim s₁ s₂ := by
    ext j
    simp [w]
  rw [hM, hw, broydenUpdate_submatrix_right]

/-- **`Fin (m + n)` left block-column equivalence** via `finSumFinEquiv` for
`Optimization.broydenUpdate`. -/
theorem broydenUpdate_finSum_left {ι : Type*} (m n : ℕ)
    (M₁ : Matrix ι (Fin m) ℝ) (M₂ : Matrix ι (Fin n) ℝ)
    (p : ℝ) (s₁ : Fin m → ℝ) (s₂ : Fin n → ℝ) (y : ι → ℝ) :
    let M : Matrix ι (Fin (m + n)) ℝ :=
      (Matrix.of (fun i ↦ Sum.elim (M₁ i) (M₂ i))).submatrix id finSumFinEquiv.symm
    let w : Fin (m + n) → ℝ := Sum.elim s₁ s₂ ∘ finSumFinEquiv.symm
    (broydenUpdate M p w y).submatrix id (Fin.castAdd n) =
      M₁ + p • Matrix.vecMulVec (y - M₁ *ᵥ s₁ - M₂ *ᵥ s₂) s₁ := by
  intro M w
  have hcomp : (Fin.castAdd n : Fin m → Fin (m + n)) = finSumFinEquiv ∘ Sum.inl := rfl
  have hsub :
      (broydenUpdate M p w y).submatrix id (Fin.castAdd n) =
        ((broydenUpdate M p w y).submatrix id finSumFinEquiv).submatrix id Sum.inl := by
    rw [hcomp, Matrix.submatrix_submatrix, Function.comp_id]
  rw [hsub, broydenUpdate_submatrix_equiv]
  have hM : M.submatrix id finSumFinEquiv = Matrix.of (fun i ↦ Sum.elim (M₁ i) (M₂ i)) := by
    ext i j
    simp [M]
  have hw : w ∘ finSumFinEquiv = Sum.elim s₁ s₂ := by
    ext j
    simp [w]
  rw [hM, hw, broydenUpdate_submatrix_left]

private lemma matrix_eq_submatrix_finSumFinEquiv {ι : Type*} (m n : ℕ)
    (M : Matrix ι (Fin (m + n)) ℝ) :
    M = (Matrix.of (fun i ↦
      Sum.elim (M.submatrix id (Fin.castAdd n) i) (M.submatrix id (Fin.natAdd m) i))).submatrix
        id finSumFinEquiv.symm := by
  ext i j
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;> simp

private lemma vec_eq_sumElim_finSumFinEquiv (m n : ℕ) (w : Fin (m + n) → ℝ) :
    w = Sum.elim (w ∘ Fin.castAdd n) (w ∘ Fin.natAdd m) ∘ finSumFinEquiv.symm := by
  ext j
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;> simp

/-- Extracting the trailing `Fin n` block from a `broydenUpdate` on `Matrix ι (Fin (m + n)) ℝ`. -/
theorem broydenUpdate_submatrix_natAdd {ι : Type*} (m n : ℕ)
    (M : Matrix ι (Fin (m + n)) ℝ) (p : ℝ) (w : Fin (m + n) → ℝ) (y : ι → ℝ) :
    (broydenUpdate M p w y).submatrix id (Fin.natAdd m) =
      M.submatrix id (Fin.natAdd m) +
        p • Matrix.vecMulVec
          (y - M.submatrix id (Fin.castAdd n) *ᵥ (w ∘ Fin.castAdd n) -
            M.submatrix id (Fin.natAdd m) *ᵥ (w ∘ Fin.natAdd m))
          (w ∘ Fin.natAdd m) := by
  conv_lhs => rw [matrix_eq_submatrix_finSumFinEquiv m n M, vec_eq_sumElim_finSumFinEquiv m n w]
  exact broydenUpdate_finSum_right m n _ _ p _ _ y

/-- Extracting the leading `Fin m` block from a `broydenUpdate` on `Matrix ι (Fin (m + n)) ℝ`. -/
theorem broydenUpdate_submatrix_castAdd {ι : Type*} (m n : ℕ)
    (M : Matrix ι (Fin (m + n)) ℝ) (p : ℝ) (w : Fin (m + n) → ℝ) (y : ι → ℝ) :
    (broydenUpdate M p w y).submatrix id (Fin.castAdd n) =
      M.submatrix id (Fin.castAdd n) +
        p • Matrix.vecMulVec
          (y - M.submatrix id (Fin.castAdd n) *ᵥ (w ∘ Fin.castAdd n) -
            M.submatrix id (Fin.natAdd m) *ᵥ (w ∘ Fin.natAdd m))
          (w ∘ Fin.castAdd n) := by
  conv_lhs => rw [matrix_eq_submatrix_finSumFinEquiv m n M, vec_eq_sumElim_finSumFinEquiv m n w]
  exact broydenUpdate_finSum_left m n _ _ p _ _ y

end SubmatrixBlocks

end RankOneUpdate

section TwoLoop

section DirectCore

variable {ι κ : Type*} [Fintype κ]

/-- Direct limited-memory Broyden two-loop recursion computing `B *ᵥ q` (`q : κ → ℝ`) from base
matrix `H₀ : Matrix ι κ ℝ` and newest-first history `triples`. -/
@[expose] noncomputable def broydenTwoLoopDirect (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) : ι → ℝ :=
  match triples with
  | [] => H₀ *ᵥ q
  | t :: tail =>
    let α : ℝ := t.1 * (t.2.1 ⬝ᵥ q)
    broydenTwoLoopDirect H₀ tail (q - α • t.2.1) + α • t.2.2

/-- Definitional unfolding of `Optimization.broydenTwoLoopDirect`. -/
theorem broydenTwoLoopDirect_def (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    broydenTwoLoopDirect H₀ triples q =
      match triples with
      | [] => H₀ *ᵥ q
      | t :: tail =>
        let α : ℝ := t.1 * (t.2.1 ⬝ᵥ q)
        broydenTwoLoopDirect H₀ tail (q - α • t.2.1) + α • t.2.2 := by
  cases triples <;> rfl

@[simp, grind =]
theorem broydenTwoLoopDirect_nil (H₀ : Matrix ι κ ℝ) (q : κ → ℝ) :
    broydenTwoLoopDirect H₀ [] q = H₀ *ᵥ q := rfl

@[simp, grind =]
theorem broydenTwoLoopDirect_cons (H₀ : Matrix ι κ ℝ) (t : ℝ × (κ → ℝ) × (ι → ℝ))
    (tail : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    broydenTwoLoopDirect H₀ (t :: tail) q =
      let α : ℝ := t.1 * (t.2.1 ⬝ᵥ q)
      broydenTwoLoopDirect H₀ tail (q - α • t.2.1) + α • t.2.2 := rfl

/-- Backward pass of the explicit two-pass direct Broyden recursion, scanning `triples` from newest
to oldest to record multipliers `α` (ordered oldest-to-newest) and the projected query vector. -/
@[expose] noncomputable def broydenDirectBackwardAlphas
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) : List ℝ × (κ → ℝ) :=
  match triples with
  | [] => ([], q)
  | t :: tail =>
    let α : ℝ := t.1 * (t.2.1 ⬝ᵥ q)
    let res := broydenDirectBackwardAlphas tail (q - α • t.2.1)
    (res.1 ++ [α], res.2)

@[simp, grind =]
theorem broydenDirectBackwardAlphas_nil (q : κ → ℝ) :
    broydenDirectBackwardAlphas (ι := ι) [] q = ([], q) := rfl

@[simp, grind =]
theorem broydenDirectBackwardAlphas_cons (t : ℝ × (κ → ℝ) × (ι → ℝ))
    (tail : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    broydenDirectBackwardAlphas (t :: tail) q =
      let α : ℝ := t.1 * (t.2.1 ⬝ᵥ q)
      let res := broydenDirectBackwardAlphas tail (q - α • t.2.1)
      (res.1 ++ [α], res.2) := rfl

private lemma length_broydenDirectBackwardAlphas_fst
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    (broydenDirectBackwardAlphas triples q).1.length = triples.length := by
  induction triples generalizing q with
  | nil => simp
  | cons t tail ih => simp [ih]

/-- Forward pass of the explicit two-pass direct Broyden recursion, accumulating `r + α • y`
from oldest to newest starting from `r₀ = H₀ *ᵥ q_old`. -/
@[expose] noncomputable def broydenDirectForwardSweep (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) : ι → ℝ :=
  let bw := broydenDirectBackwardAlphas triples q
  (triples.reverse.zip bw.1).foldl
    (fun r ta ↦ r + ta.2 • ta.1.2.2)
    (H₀ *ᵥ bw.2)

/-- Definitional unfolding of `Optimization.broydenDirectForwardSweep`. -/
theorem broydenDirectForwardSweep_def (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    broydenDirectForwardSweep H₀ triples q =
      let bw := broydenDirectBackwardAlphas triples q
      (triples.reverse.zip bw.1).foldl
        (fun r ta ↦ r + ta.2 • ta.1.2.2)
        (H₀ *ᵥ bw.2) := rfl

/-- Exact equality between `Optimization.broydenTwoLoopDirect` and the explicit two-pass sweep
`Optimization.broydenDirectForwardSweep`. -/
theorem broydenTwoLoopDirect_eq_forwardSweep (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    broydenTwoLoopDirect H₀ triples q = broydenDirectForwardSweep H₀ triples q := by
  induction triples generalizing q with
  | nil => simp [broydenDirectForwardSweep_def]
  | cons t tail ih =>
    simp only [broydenTwoLoopDirect_cons, broydenDirectForwardSweep_def,
      broydenDirectBackwardAlphas_cons, List.reverse_cons]
    set α : ℝ := t.1 * (t.2.1 ⬝ᵥ q)
    have hlen :
        tail.reverse.length = (broydenDirectBackwardAlphas tail (q - α • t.2.1)).1.length := by
      rw [List.length_reverse, length_broydenDirectBackwardAlphas_fst]
    have hzip :
        (tail.reverse ++ [t]).zip ((broydenDirectBackwardAlphas tail (q - α • t.2.1)).1 ++ [α]) =
          tail.reverse.zip (broydenDirectBackwardAlphas tail (q - α • t.2.1)).1 ++ [(t, α)] :=
      List.zip_append hlen
    rw [hzip, List.foldl_concat]
    have ihq := ih (q - α • t.2.1)
    rw [broydenDirectForwardSweep_def] at ihq
    simp only [← ihq]

end DirectCore

section TransposeCore

variable {ι κ : Type*} [Fintype ι]

/-- Backward pass of the explicit two-pass transpose Broyden recursion, scanning `triples` from
newest to oldest to record multipliers `α_k = p_k * (y_k ⬝ᵥ q)` in chronological order. -/
@[expose] noncomputable def broydenTransposeBackwardAlphas
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) : List ℝ :=
  match triples with
  | [] => []
  | t :: tail =>
    let α : ℝ := t.1 * (t.2.2 ⬝ᵥ q)
    broydenTransposeBackwardAlphas tail q ++ [α]

@[simp, grind =]
theorem broydenTransposeBackwardAlphas_nil (q : ι → ℝ) :
    broydenTransposeBackwardAlphas (κ := κ) [] q = [] := rfl

@[simp, grind =]
theorem broydenTransposeBackwardAlphas_cons (t : ℝ × (κ → ℝ) × (ι → ℝ))
    (tail : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    broydenTransposeBackwardAlphas (t :: tail) q =
      broydenTransposeBackwardAlphas tail q ++ [t.1 * (t.2.2 ⬝ᵥ q)] := rfl

private lemma length_broydenTransposeBackwardAlphas
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    (broydenTransposeBackwardAlphas triples q).length = triples.length := by
  induction triples with
  | nil => simp
  | cons t tail ih => simp [ih]

variable [Fintype κ]

/-- Transpose limited-memory Broyden two-loop recursion computing `Bᵀ *ᵥ q` (`q : ι → ℝ`) from base
matrix `H₀ : Matrix ι κ ℝ` and newest-first history `triples`. -/
@[expose] noncomputable def broydenTwoLoopTranspose (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) : κ → ℝ :=
  match triples with
  | [] => H₀ᵀ *ᵥ q
  | t :: tail =>
    let α : ℝ := t.1 * (t.2.2 ⬝ᵥ q)
    let r : κ → ℝ := broydenTwoLoopTranspose H₀ tail q
    let β : ℝ := t.1 * (t.2.1 ⬝ᵥ r)
    r + (α - β) • t.2.1

/-- Definitional unfolding of `Optimization.broydenTwoLoopTranspose`. -/
theorem broydenTwoLoopTranspose_def (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    broydenTwoLoopTranspose H₀ triples q =
      match triples with
      | [] => H₀ᵀ *ᵥ q
      | t :: tail =>
        let α : ℝ := t.1 * (t.2.2 ⬝ᵥ q)
        let r : κ → ℝ := broydenTwoLoopTranspose H₀ tail q
        let β : ℝ := t.1 * (t.2.1 ⬝ᵥ r)
        r + (α - β) • t.2.1 := by
  cases triples <;> rfl

@[simp, grind =]
theorem broydenTwoLoopTranspose_nil (H₀ : Matrix ι κ ℝ) (q : ι → ℝ) :
    broydenTwoLoopTranspose H₀ [] q = H₀ᵀ *ᵥ q := rfl

@[simp, grind =]
theorem broydenTwoLoopTranspose_cons (H₀ : Matrix ι κ ℝ) (t : ℝ × (κ → ℝ) × (ι → ℝ))
    (tail : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    broydenTwoLoopTranspose H₀ (t :: tail) q =
      let α : ℝ := t.1 * (t.2.2 ⬝ᵥ q)
      let r : κ → ℝ := broydenTwoLoopTranspose H₀ tail q
      let β : ℝ := t.1 * (t.2.1 ⬝ᵥ r)
      r + (α - β) • t.2.1 := rfl

/-- Forward pass of the explicit two-pass transpose Broyden recursion, updating
`r ← r + (α - p * (s ⬝ᵥ r)) • s` from oldest to newest starting from `r₀ = H₀ᵀ *ᵥ q`. -/
@[expose] noncomputable def broydenTransposeForwardSweep (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) : κ → ℝ :=
  let alphas := broydenTransposeBackwardAlphas triples q
  (triples.reverse.zip alphas).foldl
    (fun r ta ↦ r + (ta.2 - ta.1.1 * (ta.1.2.1 ⬝ᵥ r)) • ta.1.2.1)
    (H₀ᵀ *ᵥ q)

/-- Definitional unfolding of `Optimization.broydenTransposeForwardSweep`. -/
theorem broydenTransposeForwardSweep_def (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    broydenTransposeForwardSweep H₀ triples q =
      let alphas := broydenTransposeBackwardAlphas triples q
      (triples.reverse.zip alphas).foldl
        (fun r ta ↦ r + (ta.2 - ta.1.1 * (ta.1.2.1 ⬝ᵥ r)) • ta.1.2.1)
        (H₀ᵀ *ᵥ q) := rfl

/-- Exact equality between `Optimization.broydenTwoLoopTranspose` and the explicit two-pass sweep
`Optimization.broydenTransposeForwardSweep`. -/
theorem broydenTwoLoopTranspose_eq_forwardSweep (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    broydenTwoLoopTranspose H₀ triples q = broydenTransposeForwardSweep H₀ triples q := by
  induction triples with
  | nil => simp [broydenTransposeForwardSweep_def]
  | cons t tail ih =>
    simp only [broydenTwoLoopTranspose_cons, broydenTransposeForwardSweep_def,
      broydenTransposeBackwardAlphas_cons, List.reverse_cons]
    set α : ℝ := t.1 * (t.2.2 ⬝ᵥ q)
    have hlen :
        tail.reverse.length = (broydenTransposeBackwardAlphas tail q).length := by
      rw [List.length_reverse, length_broydenTransposeBackwardAlphas]
    have hzip :
        (tail.reverse ++ [t]).zip (broydenTransposeBackwardAlphas tail q ++ [α]) =
          tail.reverse.zip (broydenTransposeBackwardAlphas tail q) ++ [(t, α)] :=
      List.zip_append hlen
    rw [hzip, List.foldl_concat]
    rw [broydenTransposeForwardSweep_def] at ih
    simp only [← ih]

end TransposeCore

section MatrixEquiv

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Limited-memory rectangular Broyden matrix fold `broydenMatrix H₀ triples`, folding
`Optimization.broydenUpdate` chronologically from the oldest triple at the tail of `triples` to the
newest triple at the head. -/
@[expose] noncomputable def broydenMatrix (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) : Matrix ι κ ℝ :=
  triples.foldr (fun t B ↦ broydenUpdate B t.1 t.2.1 t.2.2) H₀

/-- Definitional unfolding of `Optimization.broydenMatrix`. -/
theorem broydenMatrix_def (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenMatrix H₀ triples =
      triples.foldr (fun t B ↦ broydenUpdate B t.1 t.2.1 t.2.2) H₀ := rfl

@[simp, grind =]
theorem broydenMatrix_nil (H₀ : Matrix ι κ ℝ) : broydenMatrix H₀ [] = H₀ := rfl

@[simp, grind =]
theorem broydenMatrix_cons (H₀ : Matrix ι κ ℝ) (t : ℝ × (κ → ℝ) × (ι → ℝ))
    (tail : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenMatrix H₀ (t :: tail) =
      broydenUpdate (broydenMatrix H₀ tail) t.1 t.2.1 t.2.2 := rfl

/-- Appending an older triple at the end of `triples` updates the base matrix first. -/
theorem broydenMatrix_append_singleton (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (t : ℝ × (κ → ℝ) × (ι → ℝ)) :
    broydenMatrix H₀ (triples ++ [t]) =
      broydenMatrix (broydenUpdate H₀ t.1 t.2.1 t.2.2) triples := by
  induction triples with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-- Most recent secant identity for `Optimization.broydenMatrix`: when `t.1 * (t.2.1 ⬝ᵥ t.2.1) = 1`,
`broydenMatrix H₀ (t :: tail) *ᵥ t.2.1 = t.2.2`. -/
theorem broydenMatrix_mulVec_head (H₀ : Matrix ι κ ℝ) {t : ℝ × (κ → ℝ) × (ι → ℝ)}
    (tail : List (ℝ × (κ → ℝ) × (ι → ℝ))) (ht : t.1 * (t.2.1 ⬝ᵥ t.2.1) = 1) :
    broydenMatrix H₀ (t :: tail) *ᵥ t.2.1 = t.2.2 := by
  rw [broydenMatrix_cons]
  exact broydenUpdate_mulVec_self (broydenMatrix H₀ tail) t.2.2 ht

/-- Cumulative right projection product `∏ (1 - p_k s_k s_kᵀ)` associated with a newest-first list
of Broyden triples. -/
@[expose] noncomputable def broydenProjectorProd
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) : Matrix κ κ ℝ :=
  triples.foldr (fun t V ↦ V * broydenProjector t.1 t.2.1) 1

/-- Definitional unfolding of `Optimization.broydenProjectorProd`. -/
theorem broydenProjectorProd_def (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenProjectorProd triples =
      triples.foldr (fun t V ↦ V * broydenProjector t.1 t.2.1) 1 := rfl

@[simp, grind =]
theorem broydenProjectorProd_nil :
    broydenProjectorProd (ι := ι) (κ := κ) [] = 1 := rfl

@[simp, grind =]
theorem broydenProjectorProd_cons (t : ℝ × (κ → ℝ) × (ι → ℝ))
    (tail : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenProjectorProd (t :: tail) =
      broydenProjectorProd tail * broydenProjector t.1 t.2.1 := rfl

/-- Exact difference identity between two limited-memory Broyden approximations sharing the same
history `triples`: `broydenMatrix B₀ triples - broydenMatrix H₀ triples =
(B₀ - H₀) * broydenProjectorProd triples`. -/
theorem broydenMatrix_sub_eq (B₀ H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenMatrix B₀ triples - broydenMatrix H₀ triples =
      (B₀ - H₀) * broydenProjectorProd triples := by
  induction triples with
  | nil => simp
  | cons t tail ih =>
    rw [broydenMatrix_cons, broydenMatrix_cons, broydenProjectorProd_cons,
      broydenUpdate_def, broydenUpdate_def, add_sub_add_right_eq_sub, ← Matrix.sub_mul, ih,
      Matrix.mul_assoc]

/-- **Direct Broyden Two-Loop Equivalence**: `Optimization.broydenTwoLoopDirect H₀ triples q`
equals the dense iterated Broyden matrix-vector product
`Optimization.broydenMatrix H₀ triples *ᵥ q`. -/
theorem broydenTwoLoopDirect_eq_broydenMatrix_mulVec (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    broydenTwoLoopDirect H₀ triples q = broydenMatrix H₀ triples *ᵥ q := by
  induction triples generalizing q with
  | nil => simp
  | cons t tail ih =>
    rw [broydenTwoLoopDirect_cons, broydenMatrix_cons, broydenUpdate_def, add_mulVec,
      ← mulVec_mulVec, broydenProjector_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      smul_smul, ← ih]

private lemma foldl_broydenUpdate_eq_broydenMatrix_reverse (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    triples.foldl (fun B t ↦ broydenUpdate B t.1 t.2.1 t.2.2) H₀ =
      broydenMatrix H₀ triples.reverse := by
  rw [broydenMatrix_def, List.foldr_reverse]

/-- Chronological (`foldl`, oldest-to-newest) limited-memory Broyden matrix-vector product equals
`Optimization.broydenTwoLoopDirect` applied to `triples.reverse`. -/
theorem broydenMatrix_reverse_mulVec_eq_broydenTwoLoopDirect (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    triples.foldl (fun B t ↦ broydenUpdate B t.1 t.2.1 t.2.2) H₀ *ᵥ q =
      broydenTwoLoopDirect H₀ triples.reverse q := by
  rw [foldl_broydenUpdate_eq_broydenMatrix_reverse, broydenTwoLoopDirect_eq_broydenMatrix_mulVec]

variable [Fintype ι]

private lemma transpose_broydenUpdate_mulVec (B : Matrix ι κ ℝ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ)
    (q : ι → ℝ) :
    (broydenUpdate B p s y)ᵀ *ᵥ q =
      let α : ℝ := p * (y ⬝ᵥ q)
      let r : κ → ℝ := Bᵀ *ᵥ q
      let β : ℝ := p * (s ⬝ᵥ r)
      r + (α - β) • s := by
  dsimp only
  rw [broydenUpdate_def, transpose_add, transpose_mul, transpose_smul, transpose_vecMulVec,
    (isSymm_broydenProjector p s).eq, add_mulVec, ← mulVec_mulVec, broydenProjector_mulVec,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]

/-- **Transpose Broyden Two-Loop Equivalence**: `Optimization.broydenTwoLoopTranspose H₀ triples q`
equals the transposed iterated Broyden matrix-vector product
`(Optimization.broydenMatrix H₀ triples)ᵀ *ᵥ q`. -/
theorem broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    broydenTwoLoopTranspose H₀ triples q = (broydenMatrix H₀ triples)ᵀ *ᵥ q := by
  induction triples with
  | nil => simp
  | cons t tail ih =>
    rw [broydenTwoLoopTranspose_cons, broydenMatrix_cons, transpose_broydenUpdate_mulVec]
    simp only [ih]

/-- Chronological (`foldl`, oldest-to-newest) transposed limited-memory Broyden matrix-vector
product equals `Optimization.broydenTwoLoopTranspose` applied to `triples.reverse`. -/
theorem transpose_broydenMatrix_reverse_mulVec_eq_broydenTwoLoopTranspose (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    (triples.foldl (fun B t ↦ broydenUpdate B t.1 t.2.1 t.2.2) H₀)ᵀ *ᵥ q =
      broydenTwoLoopTranspose H₀ triples.reverse q := by
  rw [foldl_broydenUpdate_eq_broydenMatrix_reverse,
    broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec]

end MatrixEquiv

section Linearity

variable {ι κ : Type*} [Fintype κ]

/-- Zero-vector preservation of `Optimization.broydenTwoLoopDirect`. -/
@[simp]
theorem broydenTwoLoopDirect_zero (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenTwoLoopDirect H₀ triples 0 = 0 := by
  classical
  rw [broydenTwoLoopDirect_eq_broydenMatrix_mulVec, Matrix.mulVec_zero]

/-- Additivity of `Optimization.broydenTwoLoopDirect` in the query vector `q`. -/
theorem broydenTwoLoopDirect_add (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q₁ q₂ : κ → ℝ) :
    broydenTwoLoopDirect H₀ triples (q₁ + q₂) =
      broydenTwoLoopDirect H₀ triples q₁ + broydenTwoLoopDirect H₀ triples q₂ := by
  classical
  simp only [broydenTwoLoopDirect_eq_broydenMatrix_mulVec, Matrix.mulVec_add]

/-- Scalar homogeneity of `Optimization.broydenTwoLoopDirect` in the query vector `q`. -/
theorem broydenTwoLoopDirect_smul (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (a : ℝ) (q : κ → ℝ) :
    broydenTwoLoopDirect H₀ triples (a • q) = a • broydenTwoLoopDirect H₀ triples q := by
  classical
  simp only [broydenTwoLoopDirect_eq_broydenMatrix_mulVec, Matrix.mulVec_smul]

variable [Fintype ι]

/-- Zero-vector preservation of `Optimization.broydenTwoLoopTranspose`. -/
@[simp]
theorem broydenTwoLoopTranspose_zero (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenTwoLoopTranspose H₀ triples 0 = 0 := by
  classical
  rw [broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec, Matrix.mulVec_zero]

/-- Additivity of `Optimization.broydenTwoLoopTranspose` in the query vector `q`. -/
theorem broydenTwoLoopTranspose_add (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q₁ q₂ : ι → ℝ) :
    broydenTwoLoopTranspose H₀ triples (q₁ + q₂) =
      broydenTwoLoopTranspose H₀ triples q₁ + broydenTwoLoopTranspose H₀ triples q₂ := by
  classical
  simp only [broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec, Matrix.mulVec_add]

/-- Scalar homogeneity of `Optimization.broydenTwoLoopTranspose` in the query vector `q`. -/
theorem broydenTwoLoopTranspose_smul (H₀ : Matrix ι κ ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (a : ℝ) (q : ι → ℝ) :
    broydenTwoLoopTranspose H₀ triples (a • q) = a • broydenTwoLoopTranspose H₀ triples q := by
  classical
  simp only [broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec, Matrix.mulVec_smul]

end Linearity

section PushTriple

/-- Bounded-memory Broyden queue push: prepends `(p, s, y)` as the newest triple and retains at
most `M` triples, discarding the oldest triple when full. -/
@[expose] def broydenPushTriple {ι κ : Type*} (M : ℕ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) : List (ℝ × (κ → ℝ) × (ι → ℝ)) :=
  ((p, s, y) :: triples).take M

/-- Definitional unfolding of `Optimization.broydenPushTriple`. -/
theorem broydenPushTriple_def {ι κ : Type*} (M : ℕ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenPushTriple M p s y triples = ((p, s, y) :: triples).take M := rfl

@[simp]
theorem broydenPushTriple_zero {ι κ : Type*} (p : ℝ) (s : κ → ℝ) (y : ι → ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    broydenPushTriple 0 p s y triples = [] := rfl

/-- The history list returned by `Optimization.broydenPushTriple` has length at most `M`. -/
theorem length_broydenPushTriple_le {ι κ : Type*} (M : ℕ) (p : ℝ) (s : κ → ℝ) (y : ι → ℝ)
    (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) :
    (broydenPushTriple M p s y triples).length ≤ M := by
  rw [broydenPushTriple_def]
  exact List.length_take_le M ((p, s, y) :: triples)

/-- List invariants are preserved by `Optimization.broydenPushTriple`. -/
theorem forall_broydenPushTriple {ι κ : Type*}
    (P : ℝ × (κ → ℝ) × (ι → ℝ) → Prop) (M : ℕ) {p : ℝ} {s : κ → ℝ} {y : ι → ℝ}
    {triples : List (ℝ × (κ → ℝ) × (ι → ℝ))} (hp : P (p, s, y))
    (htriples : ∀ t ∈ triples, P t) :
    ∀ t ∈ broydenPushTriple M p s y triples, P t := by
  intro t ht
  have hmem := List.mem_of_mem_take ht
  rcases List.mem_cons.mp hmem with rfl | htail
  · exact hp
  · exact htriples t htail

end PushTriple

end TwoLoop

section L2OpNorm

open scoped Matrix.Norms.L2Operator

private lemma euclideanSpace_norm_sq_eq_dotProduct {κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℝ κ) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Exact Euclidean norm-square identity for the Broyden rank-one projector
`broydenProjector p s`:
`‖(1 - p • vecMulVec s s) *ᵥ x‖₂² = ‖x‖₂² - p * (2 - p * (s ⬝ᵥ s)) * (s ⬝ᵥ x)²`. -/
theorem euclideanSpace_norm_sq_broydenProjector_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : ℝ) (s : κ → ℝ) (x : EuclideanSpace ℝ κ) :
    ‖(EuclideanSpace.equiv κ ℝ).symm (broydenProjector p s *ᵥ x.ofLp)‖ ^ 2 =
      ‖x‖ ^ 2 - p * (2 - p * (s ⬝ᵥ s)) * (s ⬝ᵥ x.ofLp) ^ 2 := by
  rw [euclideanSpace_norm_sq_eq_dotProduct, euclideanSpace_norm_sq_eq_dotProduct]
  change (broydenProjector p s *ᵥ x.ofLp) ⬝ᵥ (broydenProjector p s *ᵥ x.ofLp) =
    x.ofLp ⬝ᵥ x.ofLp - p * (2 - p * (s ⬝ᵥ s)) * (s ⬝ᵥ x.ofLp) ^ 2
  rw [broydenProjector_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, dotProduct_comm x.ofLp s]
  ring

/-- Non-expansiveness of `Optimization.broydenProjector` on the extended range
`0 ≤ p` and `p * (s ⬝ᵥ s) ≤ 2`. -/
theorem l2_opNorm_broydenProjector_le_one_of_le_two {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : ℝ} {s : κ → ℝ} (hp0 : 0 ≤ p) (hps : p * (s ⬝ᵥ s) ≤ 2) :
    ‖broydenProjector p s‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖(EuclideanSpace.equiv κ ℝ).symm (broydenProjector p s *ᵥ x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [euclideanSpace_norm_sq_broydenProjector_mulVec]
  have hterm : 0 ≤ p * (2 - p * (s ⬝ᵥ s)) * (s ⬝ᵥ x.ofLp) ^ 2 :=
    mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hps)) (sq_nonneg _)
  linarith

/-- Non-expansiveness of `Optimization.broydenProjector`: when `0 ≤ p` and `p * (s ⬝ᵥ s) ≤ 1`,
`‖broydenProjector p s‖ ≤ 1` in the `ℓ²` operator norm. -/
theorem l2_opNorm_broydenProjector_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : ℝ} {s : κ → ℝ} (hp0 : 0 ≤ p) (hps : p * (s ⬝ᵥ s) ≤ 1) :
    ‖broydenProjector p s‖ ≤ 1 :=
  l2_opNorm_broydenProjector_le_one_of_le_two hp0 (by linarith)

/-- `ℓ²` operator-norm upper bound for the outer product `Matrix.vecMulVec y s`. -/
theorem l2_opNorm_vecMulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (y : ι → ℝ) (s : κ → ℝ) :
    ‖Matrix.vecMulVec y s‖ ≤ ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 s‖ := by
  rw [Matrix.l2_opNorm_def]
  set T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    (toEuclideanLin (n := κ) (m := ι) (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap
      (Matrix.vecMulVec y s)
  change ‖T‖ ≤ ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 s‖
  refine T.opNorm_le_bound (by positivity) fun x ↦ ?_
  have htx : T x = (s ⬝ᵥ x.ofLp) • WithLp.toLp 2 y := by
    ext i
    simp [T, Matrix.vecMulVec_mulVec, mul_comm]
  rw [htx, norm_smul, Real.norm_eq_abs]
  have hcs : |s ⬝ᵥ x.ofLp| ≤ ‖WithLp.toLp 2 s‖ * ‖x‖ := by
    have hinner : @inner ℝ (EuclideanSpace ℝ κ) _ (WithLp.toLp 2 s) x = s ⬝ᵥ x.ofLp := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [← hinner]
    exact abs_real_inner_le_norm (WithLp.toLp 2 s) x
  calc
    |s ⬝ᵥ x.ofLp| * ‖WithLp.toLp 2 y‖
      ≤ (‖WithLp.toLp 2 s‖ * ‖x‖) * ‖WithLp.toLp 2 y‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
    _ = ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 s‖ * ‖x‖ := by ring

/-- Exact `ℓ²` operator norm of the outer product `Matrix.vecMulVec y s`:
`‖Matrix.vecMulVec y s‖ = ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 s‖`. -/
theorem l2_opNorm_vecMulVec_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (y : ι → ℝ) (s : κ → ℝ) :
    ‖Matrix.vecMulVec y s‖ = ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 s‖ := by
  refine le_antisymm (l2_opNorm_vecMulVec_le y s) ?_
  by_cases hs : s = 0
  · subst hs
    have hzero : (WithLp.toLp 2 (0 : κ → ℝ) : EuclideanSpace ℝ κ) = 0 := rfl
    rw [hzero, norm_zero, mul_zero]
    exact norm_nonneg _
  · set x₀ : EuclideanSpace ℝ κ := WithLp.toLp 2 s
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ hs (congrArg WithLp.ofLp h)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    have hmul :
        WithLp.toLp 2 (Matrix.vecMulVec y s *ᵥ x₀.ofLp) =
          (‖x₀‖ ^ 2) • WithLp.toLp 2 y := by
      ext i
      have hss : s ⬝ᵥ s = ‖x₀‖ ^ 2 := (euclideanSpace_norm_sq_eq_dotProduct x₀).symm
      simp [x₀, Matrix.vecMulVec_mulVec, hss, mul_comm]
    have hle := Matrix.l2_opNorm_mulVec (Matrix.vecMulVec y s) x₀
    rw [hmul, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hle
    have hle' : (‖WithLp.toLp 2 y‖ * ‖x₀‖) * ‖x₀‖ ≤ ‖Matrix.vecMulVec y s‖ * ‖x₀‖ := by
      calc
        (‖WithLp.toLp 2 y‖ * ‖x₀‖) * ‖x₀‖ = ‖x₀‖ ^ 2 * ‖WithLp.toLp 2 y‖ := by ring
        _ ≤ ‖Matrix.vecMulVec y s‖ * ‖x₀‖ := hle
    exact le_of_mul_le_mul_right hle' hx₀_pos

/-- Non-expansiveness of the cumulative Broyden projection product
`Optimization.broydenProjectorProd` when `0 ≤ t.1` and `t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1` for every
triple `t ∈ triples`. -/
theorem l2_opNorm_broydenProjectorProd_le_one {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {triples : List (ℝ × (κ → ℝ) × (ι → ℝ))}
    (ht : ∀ t ∈ triples, 0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1) :
    ‖broydenProjectorProd triples‖ ≤ 1 := by
  induction triples with
  | nil =>
    rw [broydenProjectorProd_nil, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
  | cons t tail ih =>
    rw [broydenProjectorProd_cons]
    have htail : ‖broydenProjectorProd tail‖ ≤ 1 :=
      ih fun u hu ↦ ht u (List.mem_cons_of_mem t hu)
    have ht_mem := ht t List.mem_cons_self
    have hproj : ‖broydenProjector t.1 t.2.1‖ ≤ 1 :=
      l2_opNorm_broydenProjector_le_one ht_mem.1 ht_mem.2
    calc
      ‖broydenProjectorProd tail * broydenProjector t.1 t.2.1‖
        ≤ ‖broydenProjectorProd tail‖ * ‖broydenProjector t.1 t.2.1‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul htail hproj (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Contraction / non-expansiveness of limited-memory Broyden initialization differences in the
`ℓ²` operator norm: `‖broydenMatrix B₀ triples - broydenMatrix H₀ triples‖ ≤ ‖B₀ - H₀‖`. -/
theorem l2_opNorm_broydenMatrix_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B₀ H₀ : Matrix ι κ ℝ) {triples : List (ℝ × (κ → ℝ) × (ι → ℝ))}
    (ht : ∀ t ∈ triples, 0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1) :
    ‖broydenMatrix B₀ triples - broydenMatrix H₀ triples‖ ≤ ‖B₀ - H₀‖ := by
  rw [broydenMatrix_sub_eq]
  calc
    ‖(B₀ - H₀) * broydenProjectorProd triples‖
      ≤ ‖B₀ - H₀‖ * ‖broydenProjectorProd triples‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖B₀ - H₀‖ * 1 :=
        mul_le_mul_of_nonneg_left (l2_opNorm_broydenProjectorProd_le_one ht) (norm_nonneg _)
    _ = ‖B₀ - H₀‖ := mul_one _

/-- Linear operator-norm growth bound for limited-memory Broyden approximations:
`‖broydenMatrix H₀ triples‖ ≤ (triples.length + 1 : ℝ) * C` whenever `0 ≤ C`, `‖H₀‖ ≤ C`, and
every triple `t ∈ triples` satisfies `0 ≤ t.1`, `t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1`, and
`‖t.1 • Matrix.vecMulVec t.2.2 t.2.1‖ ≤ C`. -/
theorem l2_opNorm_broydenMatrix_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H₀ : Matrix ι κ ℝ} {triples : List (ℝ × (κ → ℝ) × (ι → ℝ))} {C : ℝ}
    (_hC : 0 ≤ C) (hH₀ : ‖H₀‖ ≤ C)
    (ht : ∀ t ∈ triples, 0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1 ∧
      ‖t.1 • Matrix.vecMulVec t.2.2 t.2.1‖ ≤ C) :
    ‖broydenMatrix H₀ triples‖ ≤ (triples.length + 1 : ℝ) * C := by
  induction triples with
  | nil => simpa using hH₀
  | cons t tail ih =>
    rw [broydenMatrix_cons, broydenUpdate_def]
    have ht_mem := ht t List.mem_cons_self
    have htail : ‖broydenMatrix H₀ tail‖ ≤ (tail.length + 1 : ℝ) * C :=
      ih fun u hu ↦ ht u (List.mem_cons_of_mem t hu)
    have hproj : ‖broydenProjector t.1 t.2.1‖ ≤ 1 :=
      l2_opNorm_broydenProjector_le_one ht_mem.1 ht_mem.2.1
    calc
      ‖broydenMatrix H₀ tail * broydenProjector t.1 t.2.1 +
          t.1 • Matrix.vecMulVec t.2.2 t.2.1‖
        ≤ ‖broydenMatrix H₀ tail * broydenProjector t.1 t.2.1‖ +
            ‖t.1 • Matrix.vecMulVec t.2.2 t.2.1‖ := norm_add_le _ _
      _ ≤ ‖broydenMatrix H₀ tail‖ * ‖broydenProjector t.1 t.2.1‖ + C :=
          add_le_add (Matrix.l2_opNorm_mul _ _) ht_mem.2.2
      _ ≤ ‖broydenMatrix H₀ tail‖ * 1 + C :=
          add_le_add
            (mul_le_mul_of_nonneg_left hproj (norm_nonneg (broydenMatrix H₀ tail))) le_rfl
      _ ≤ (tail.length + 1 : ℝ) * C + C := by linarith
      _ = ((t :: tail).length + 1 : ℝ) * C := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

end L2OpNorm

/-! ### Concrete Rectangular `Fin 2 × Fin 3` Witness and Sharpness Counterexample -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma finTwoThree_base_opNorm_le :
    ‖(!![(1 : ℝ), 0, 1; 0, 1, -1] : Matrix (Fin 2) (Fin 3) ℝ)‖ ≤ 3 := by
  set H₀ : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, -1]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, euclideanSpace_norm_sq_eq_dotProduct, euclideanSpace_norm_sq_eq_dotProduct]
  change (H₀ *ᵥ x.ofLp) ⬝ᵥ (H₀ *ᵥ x.ofLp) ≤ 3 ^ 2 * (x.ofLp ⬝ᵥ x.ofLp)
  simp only [H₀, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 2), sq_nonneg (x.ofLp 1 + x.ofLp 2),
    sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]

/-- Positive `Fin 2 × Fin 3` two-step rectangular Broyden witness: verifies exact agreement of
`broydenTwoLoopDirect` and `broydenTwoLoopTranspose` with both their explicit two-pass sweeps and
the dense iterated `broydenMatrix` and `(broydenMatrix)ᵀ` actions, the secant condition on the
most recent step, and the `ℓ²` operator-norm bound `‖broydenMatrix H₀ triples‖ ≤ 9`. -/
theorem exists_finTwoThree_broydenTwoLoop_witness :
    let H₀ : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, -1]
    let t₁ : ℝ × (Fin 3 → ℝ) × (Fin 2 → ℝ) := (1, ![1, 0, 0], ![2, 1])
    let t₂ : ℝ × (Fin 3 → ℝ) × (Fin 2 → ℝ) := (1 / 2, ![0, 1, 1], ![1, 3])
    let triples : List (ℝ × (Fin 3 → ℝ) × (Fin 2 → ℝ)) := [t₂, t₁]
    let q : Fin 3 → ℝ := ![1, 2, -1]
    let u : Fin 2 → ℝ := ![1, -2]
    (∀ t ∈ triples, 0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) = 1) ∧
      broydenTwoLoopDirect H₀ triples q = broydenDirectForwardSweep H₀ triples q ∧
      broydenTwoLoopDirect H₀ triples q = broydenMatrix H₀ triples *ᵥ q ∧
      broydenTwoLoopTranspose H₀ triples u = broydenTransposeForwardSweep H₀ triples u ∧
      broydenTwoLoopTranspose H₀ triples u = (broydenMatrix H₀ triples)ᵀ *ᵥ u ∧
      broydenMatrix H₀ triples *ᵥ t₂.2.1 = t₂.2.2 ∧
      ‖broydenMatrix H₀ triples‖ ≤ (triples.length + 1 : ℝ) * 3 := by
  intro H₀ t₁ t₂ triples q u
  have hsec : ∀ t ∈ triples, 0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) = 1 := by
    intro t ht
    simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      norm_num [t₁, t₂, dotProduct, Fin.sum_univ_three]
  have ht2 : t₂.1 * (t₂.2.1 ⬝ᵥ t₂.2.1) = 1 := (hsec t₂ List.mem_cons_self).2
  have hbound :
      ∀ t ∈ triples, 0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1 ∧
        ‖t.1 • Matrix.vecMulVec t.2.2 t.2.1‖ ≤ 3 := by
    intro t ht
    have hmem := hsec t ht
    refine ⟨hmem.1, le_of_eq hmem.2, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hmem.1, l2_opNorm_vecMulVec_eq]
    have hnn : 0 ≤ t.1 * (‖WithLp.toLp 2 t.2.2‖ * ‖WithLp.toLp 2 t.2.1‖) :=
      mul_nonneg hmem.1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine (sq_le_sq₀ hnn (by norm_num)).mp ?_
    rw [mul_pow, mul_pow, euclideanSpace_norm_sq_eq_dotProduct,
      euclideanSpace_norm_sq_eq_dotProduct]
    simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      norm_num [t₁, t₂, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  refine ⟨hsec, broydenTwoLoopDirect_eq_forwardSweep H₀ triples q,
    broydenTwoLoopDirect_eq_broydenMatrix_mulVec H₀ triples q,
    broydenTwoLoopTranspose_eq_forwardSweep H₀ triples u,
    broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec H₀ triples u,
    broydenMatrix_mulVec_head H₀ [t₁] ht2,
    l2_opNorm_broydenMatrix_le (by norm_num) finTwoThree_base_opNorm_le hbound⟩

/-- Sharpness of the `p * (s ⬝ᵥ s) ≤ 2` non-expansiveness threshold on `Fin 2`: whenever `2 < p`
and `s = ![1, 0]`, `2 < p * (s ⬝ᵥ s)` and `1 < ‖broydenProjector p s‖`. -/
theorem finTwo_broydenProjector_norm_gt_one_of_gt_two {p : ℝ} (hp : 2 < p) :
    let s : Fin 2 → ℝ := ![1, 0]
    2 < p * (s ⬝ᵥ s) ∧ 1 < ‖broydenProjector p s‖ := by
  intro s
  have hss : s ⬝ᵥ s = 1 := by norm_num [s, dotProduct, Fin.sum_univ_two]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 s
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by
    rw [euclideanSpace_norm_sq_eq_dotProduct]
    exact hss
  have hx₀ : ‖x₀‖ = 1 := (sq_eq_one_iff.mp hx₀_sq).resolve_right (by linarith [norm_nonneg x₀])
  have hmul :
      WithLp.toLp 2 (broydenProjector p s *ᵥ x₀.ofLp) =
        (1 - p) • x₀ := by
    ext i
    have hact : broydenProjector p s *ᵥ s = (1 - p) • s := by
      rw [broydenProjector_mulVec, hss, mul_one, sub_smul, one_smul]
    fin_cases i <;> simp [x₀, hact]
  have hle := Matrix.l2_opNorm_mulVec (broydenProjector p s) x₀
  rw [hmul, norm_smul, hx₀, mul_one, mul_one, Real.norm_of_nonpos (by linarith)] at hle
  rw [hss, mul_one]
  exact ⟨hp, by linarith⟩

/-- Concrete sharpness witness on `Fin 2` for `p * (s ⬝ᵥ s) > 2`: with `p = 3` and
`s = ![1, 0]`, we have `p * (s ⬝ᵥ s) = 3 > 2` and `‖broydenProjector p s‖ > 1`. -/
theorem exists_finTwo_broydenProjector_norm_gt_one :
    let p : ℝ := 3
    let s : Fin 2 → ℝ := ![1, 0]
    2 < p * (s ⬝ᵥ s) ∧ 1 < ‖broydenProjector p s‖ :=
  finTwo_broydenProjector_norm_gt_one_of_gt_two (by norm_num)

end Witnesses

end Optimization
