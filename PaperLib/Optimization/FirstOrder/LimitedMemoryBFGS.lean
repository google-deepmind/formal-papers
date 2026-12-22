module

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Limited-Memory BFGS Compact Representation, Uniform Spectral Bounds, and Shifted Woodbury

Matrix-theoretic foundations for Limited-Memory BFGS (L-BFGS) over arbitrary finite index types `ι`
(`[Fintype ι] [DecidableEq ι]`) and memory sizes `m : ℕ`:

1. **Recursive L-BFGS matrices**: initial scaling `Optimization.lbfgsInitScale`, primal and inverse
   recursive L-BFGS operators `Optimization.lbfgsPrimal` and `Optimization.lbfgsInv`, hereditary
   positive definiteness (`posDef_lbfgsPrimal`, `posDef_lbfgsInv`), and exact inverse duality
   (`inv_lbfgsPrimal`).
2. **Compact representation (Byrd–Nocedal–Schnabel)**: pair matrices `lbfgsMatS`, `lbfgsMatY`,
   `lbfgsMatL`, `lbfgsMatD`, compact factors `lbfgsCompactU` and `lbfgsCompactM`, compact L-BFGS
   matrix `lbfgsCompact`, invertibility of the `(2m) × (2m)` middle matrix (`isUnit_lbfgsCompactM`),
   and exact equivalence with the recursive formulation (`lbfgsCompact_eq_lbfgsPrimal`).
3. **Uniform spectral bounds (Byrd–Hansen–Nocedal–Singer)**: trace upper bound
   (`trace_lbfgsPrimal_le`), Rayleigh upper bound (`dotProduct_lbfgsPrimal_mulVec_le`), determinant
   lower bound (`det_lbfgsPrimal_ge`), two-sided Loewner bounds (`lbfgsPrimal_loewner_bounds`),
   memory-uniform Loewner bounds (`lbfgsPrimal_loewner_bounds_of_le`), and curvature bounds from
   Loewner-bounded secant operators (`curvature_bounds_of_loewner`).
4. **Shifted compact L-BFGS, Woodbury identities, and outer-product assembly**: shifted middle
   matrix `lbfgsShiftedJ`, shifted factorization (`lbfgsCompact_sub_smul_one`), Woodbury inversion
   of `B - α I` (`inv_lbfgsCompact_sub_smul_one`) and of `(B - α I)⁻¹ + D_j`
   (`inv_inv_lbfgsCompact_sub_add_diag`), rank-one outer-product assembly of `Sᵀ Y`, `Sᵀ S`, `Yᵀ Y`,
   and diagonal-weighted products (`lbfgsMatS_transpose_mul_lbfgsMatY`,
   `lbfgsMatS_transpose_mul_diagonal_mul_lbfgsMatY`), plus binary-mask coordinate splitting
   (`lbfgsMaskWeight`, `lbfgsMatS_transpose_mul_diagonal_mask_mul_lbfgsMatY`).
5. **Concrete `Fin 2` witnesses**: non-vacuity and sharpness witnesses verifying the compact-primal
   identity, positive definiteness, uniform Loewner bounds, and shifted Woodbury inversion.

## Main declarations

* `Optimization.lbfgsInitScale`, `Optimization.lbfgsPrimal`, `Optimization.lbfgsInv`,
  `Optimization.posDef_lbfgsPrimal`, `Optimization.posDef_lbfgsInv`, `Optimization.inv_lbfgsPrimal`.
* `Optimization.lbfgsMatS`, `Optimization.lbfgsMatY`, `Optimization.lbfgsMatL`,
  `Optimization.lbfgsMatD`, `Optimization.lbfgsCompactU`, `Optimization.lbfgsCompactM`,
  `Optimization.lbfgsCompact`, `Optimization.isUnit_lbfgsCompactM`,
  `Optimization.lbfgsCompact_eq_lbfgsPrimal`.
* `Optimization.trace_lbfgsPrimal_le`, `Optimization.dotProduct_lbfgsPrimal_mulVec_le`,
  `Optimization.det_lbfgsPrimal_ge`, `Optimization.lbfgsPrimal_loewner_bounds`,
  `Optimization.lbfgsPrimal_loewner_bounds_of_le`, `Optimization.curvature_bounds_of_loewner`.
* `Optimization.lbfgsShiftedJ`, `Optimization.lbfgsCompact_sub_smul_one`,
  `Optimization.inv_lbfgsCompact_sub_smul_one`, `Optimization.inv_inv_lbfgsCompact_sub_add_diag`,
  `Optimization.lbfgsMatS_transpose_mul_lbfgsMatY`,
  `Optimization.lbfgsMatS_transpose_mul_lbfgsMatS`,
  `Optimization.lbfgsMatY_transpose_mul_lbfgsMatY`,
  `Optimization.lbfgsMatS_transpose_mul_diagonal_mul_lbfgsMatY`,
  `Optimization.lbfgsMaskWeight`,
  `Optimization.lbfgsMatS_transpose_mul_diagonal_mask_mul_lbfgsMatY`.
* `Optimization.exists_finTwo_lbfgs_witness`.

## References

* Yongcun Song, Zimeng Wang, Xiaoming Yuan, Hangrui Yue, *A Single-Loop Stochastic Proximal
  Quasi-Newton Method for Large-Scale Nonsmooth Convex Optimization*, arXiv:2409.16971 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace Optimization

/-! ### 1. Recursive L-BFGS Matrices -/

section RecursiveLBFGS

variable {ι : Type*} [Fintype ι]

/-- Initial Barzilai–Borwein / L-BFGS Hessian scaling factor `σ₀ = (y ⬝ᵥ y) / (y ⬝ᵥ s)`. -/
noncomputable def lbfgsInitScale (s y : ι → ℝ) : ℝ :=
  (y ⬝ᵥ y) / (y ⬝ᵥ s)

/-- Definitional unfolding of `Optimization.lbfgsInitScale`. -/
theorem lbfgsInitScale_def (s y : ι → ℝ) :
    lbfgsInitScale s y = (y ⬝ᵥ y) / (y ⬝ᵥ s) := rfl

/-- Positivity of `Optimization.lbfgsInitScale` when `0 < y ⬝ᵥ s` and `y ≠ 0`. -/
theorem lbfgsInitScale_pos {s y : ι → ℝ} (hys : 0 < y ⬝ᵥ s) (hy : y ≠ 0) :
    0 < lbfgsInitScale s y := by
  have hyy : 0 < y ⬝ᵥ y := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := y)).mpr hy
  exact div_pos hyy hys

variable [DecidableEq ι]

/-- Recursive **primal L-BFGS Hessian approximation** `B_m` starting from `σ₀ • 1` and applying
`m` sequential primal BFGS updates `(s 0, y 0), …, (s (m - 1), y (m - 1))`. -/
noncomputable def lbfgsPrimal (σ₀ : ℝ) :
    ∀ {m : ℕ}, (Fin m → (ι → ℝ)) → (Fin m → (ι → ℝ)) → Matrix ι ι ℝ
  | 0, _, _ => σ₀ • 1
  | m + 1, s, y =>
      bfgsUpdate (lbfgsPrimal σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (s (Fin.last m)) (y (Fin.last m))

/-- Zero-memory base case of `Optimization.lbfgsPrimal`. -/
@[simp, grind =]
theorem lbfgsPrimal_zero (σ₀ : ℝ) (s y : Fin 0 → (ι → ℝ)) :
    lbfgsPrimal σ₀ s y = σ₀ • 1 := rfl

/-- One-step recursion equation of `Optimization.lbfgsPrimal`. -/
theorem lbfgsPrimal_succ (σ₀ : ℝ) {m : ℕ} (s y : Fin (m + 1) → (ι → ℝ)) :
    lbfgsPrimal σ₀ s y =
      bfgsUpdate (lbfgsPrimal σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (s (Fin.last m)) (y (Fin.last m)) := rfl

/-- Recursive **inverse L-BFGS Hessian approximation** `H_m` starting from `σ₀⁻¹ • 1` and applying
`m` sequential inverse BFGS updates `(s 0, y 0), …, (s (m - 1), y (m - 1))`. -/
noncomputable def lbfgsInv (σ₀ : ℝ) :
    ∀ {m : ℕ}, (Fin m → (ι → ℝ)) → (Fin m → (ι → ℝ)) → Matrix ι ι ℝ
  | 0, _, _ => σ₀⁻¹ • 1
  | m + 1, s, y =>
      bfgsInvUpdate (lbfgsInv σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (s (Fin.last m)) (y (Fin.last m))

/-- Zero-memory base case of `Optimization.lbfgsInv`. -/
@[simp, grind =]
theorem lbfgsInv_zero (σ₀ : ℝ) (s y : Fin 0 → (ι → ℝ)) :
    lbfgsInv σ₀ s y = σ₀⁻¹ • 1 := rfl

/-- One-step recursion equation of `Optimization.lbfgsInv`. -/
theorem lbfgsInv_succ (σ₀ : ℝ) {m : ℕ} (s y : Fin (m + 1) → (ι → ℝ)) :
    lbfgsInv σ₀ s y =
      bfgsInvUpdate (lbfgsInv σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (s (Fin.last m)) (y (Fin.last m)) := rfl

/-- **Hereditary positive definiteness** of `Optimization.lbfgsPrimal`. -/
theorem posDef_lbfgsPrimal {σ₀ : ℝ} (hσ : 0 < σ₀) :
    ∀ {m : ℕ} {s y : Fin m → (ι → ℝ)},
      (∀ j, s j ≠ 0) → (∀ j, 0 < y j ⬝ᵥ s j) → (lbfgsPrimal σ₀ s y).PosDef
  | 0, _, _, _, _ => (Matrix.PosDef.one (n := ι) (R := ℝ)).smul hσ
  | _ + 1, _, _, hs, hys =>
      posDef_bfgsUpdate
        (posDef_lbfgsPrimal hσ (fun j ↦ hs j.castSucc) (fun j ↦ hys j.castSucc))
        (hs (Fin.last _)) (hys (Fin.last _))

/-- **Hereditary positive definiteness** of `Optimization.lbfgsInv`. -/
theorem posDef_lbfgsInv {σ₀ : ℝ} (hσ : 0 < σ₀) :
    ∀ {m : ℕ} {s y : Fin m → (ι → ℝ)},
      (∀ j, 0 < y j ⬝ᵥ s j) → (lbfgsInv σ₀ s y).PosDef
  | 0, _, _, _ => (Matrix.PosDef.one (n := ι) (R := ℝ)).smul (inv_pos.mpr hσ)
  | _ + 1, _, _, hys =>
      posDef_bfgsInvUpdate
        (posDef_lbfgsInv hσ (fun j ↦ hys j.castSucc))
        (hys (Fin.last _))

/-- **Exact inverse duality** `(lbfgsPrimal σ₀ s y)⁻¹ = lbfgsInv σ₀ s y`. -/
theorem inv_lbfgsPrimal {σ₀ : ℝ} (hσ : 0 < σ₀) :
    ∀ {m : ℕ} {s y : Fin m → (ι → ℝ)},
      (∀ j, s j ≠ 0) → (∀ j, 0 < y j ⬝ᵥ s j) →
        (lbfgsPrimal σ₀ s y)⁻¹ = lbfgsInv σ₀ s y
  | 0, _, _, _, _ => by
      simp only [lbfgsPrimal_zero, lbfgsInv_zero]
      exact Matrix.inv_eq_right_inv (by simp [smul_smul, hσ.ne'])
  | _ + 1, s, y, hs, hys => by
      rw [lbfgsPrimal_succ, lbfgsInv_succ]
      have h1 := inv_bfgsUpdate
        (posDef_lbfgsPrimal hσ (fun j ↦ hs j.castSucc) (fun j ↦ hys j.castSucc))
        (hs (Fin.last _)) (hys (Fin.last _))
      have h2 := inv_lbfgsPrimal hσ (fun j ↦ hs j.castSucc) (fun j ↦ hys j.castSucc)
      change (bfgsUpdate (lbfgsPrimal σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
          (s (Fin.last _)) (y (Fin.last _)))⁻¹ =
        bfgsInvUpdate (lbfgsInv σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
          (s (Fin.last _)) (y (Fin.last _))
      exact h1.trans (congrArg (fun M ↦ bfgsInvUpdate M (s (Fin.last _)) (y (Fin.last _))) h2)

end RecursiveLBFGS

/-! ### 2. Compact L-BFGS Representation (Byrd–Nocedal–Schnabel) -/

section CompactLBFGS

variable {ι : Type*}

/-- Matrix `S : Matrix ι (Fin m) ℝ` whose `j`-th column is the step vector `s j`. -/
def lbfgsMatS {m : ℕ} (s : Fin m → (ι → ℝ)) : Matrix ι (Fin m) ℝ :=
  Matrix.of fun i j ↦ s j i

/-- Definitional unfolding of `Optimization.lbfgsMatS`. -/
theorem lbfgsMatS_def {m : ℕ} (s : Fin m → (ι → ℝ)) :
    lbfgsMatS s = Matrix.of fun i j ↦ s j i := rfl

@[simp, grind =]
theorem lbfgsMatS_apply {m : ℕ} (s : Fin m → (ι → ℝ)) (i : ι) (j : Fin m) :
    lbfgsMatS s i j = s j i := rfl

/-- Matrix `Y : Matrix ι (Fin m) ℝ` whose `j`-th column is the gradient-difference vector `y j`. -/
def lbfgsMatY {m : ℕ} (y : Fin m → (ι → ℝ)) : Matrix ι (Fin m) ℝ :=
  Matrix.of fun i j ↦ y j i

/-- Definitional unfolding of `Optimization.lbfgsMatY`. -/
theorem lbfgsMatY_def {m : ℕ} (y : Fin m → (ι → ℝ)) :
    lbfgsMatY y = Matrix.of fun i j ↦ y j i := rfl

@[simp, grind =]
theorem lbfgsMatY_apply {m : ℕ} (y : Fin m → (ι → ℝ)) (i : ι) (j : Fin m) :
    lbfgsMatY y i j = y j i := rfl

/-- Compact L-BFGS factor matrix `U = [σ₀ S, Y] : Matrix ι (Fin m ⊕ Fin m) ℝ`. -/
def lbfgsCompactU (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    Matrix ι (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromCols (σ₀ • lbfgsMatS s) (lbfgsMatY y)

/-- Definitional unfolding of `Optimization.lbfgsCompactU`. -/
theorem lbfgsCompactU_def (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    lbfgsCompactU σ₀ s y = Matrix.fromCols (σ₀ • lbfgsMatS s) (lbfgsMatY y) := rfl

variable [Fintype ι]

/-- Strictly lower-triangular curvature matrix `L` with entries `L_{i, j} = s i ⬝ᵥ y j` for `j < i`
and `0` otherwise. -/
def lbfgsMatL {m : ℕ} (s y : Fin m → (ι → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if j < i then s i ⬝ᵥ y j else 0

/-- Definitional unfolding of `Optimization.lbfgsMatL`. -/
theorem lbfgsMatL_def {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    lbfgsMatL s y = Matrix.of fun i j ↦ if j < i then s i ⬝ᵥ y j else 0 := rfl

@[simp, grind =]
theorem lbfgsMatL_apply {m : ℕ} (s y : Fin m → (ι → ℝ)) (i j : Fin m) :
    lbfgsMatL s y i j = if j < i then s i ⬝ᵥ y j else 0 := rfl

/-- Diagonal curvature matrix `D = diag(s j ⬝ᵥ y j)`. -/
def lbfgsMatD {m : ℕ} (s y : Fin m → (ι → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j ↦ s j ⬝ᵥ y j

/-- Definitional unfolding of `Optimization.lbfgsMatD`. -/
theorem lbfgsMatD_def {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    lbfgsMatD s y = Matrix.diagonal fun j ↦ s j ⬝ᵥ y j := rfl

@[simp, grind =]
theorem lbfgsMatD_apply {m : ℕ} (s y : Fin m → (ι → ℝ)) (i j : Fin m) :
    lbfgsMatD s y i j = if i = j then s i ⬝ᵥ y i else 0 := by
  simp [lbfgsMatD_def, Matrix.diagonal_apply]

/-- Compact L-BFGS middle matrix `M = [[σ₀ Sᵀ S, L], [Lᵀ, -D]]`. -/
def lbfgsCompactM (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (σ₀ • ((lbfgsMatS s)ᵀ * lbfgsMatS s)) (lbfgsMatL s y)
    (lbfgsMatL s y)ᵀ (-lbfgsMatD s y)

/-- Definitional unfolding of `Optimization.lbfgsCompactM`. -/
theorem lbfgsCompactM_def (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    lbfgsCompactM σ₀ s y =
      Matrix.fromBlocks (σ₀ • ((lbfgsMatS s)ᵀ * lbfgsMatS s)) (lbfgsMatL s y)
        (lbfgsMatL s y)ᵀ (-lbfgsMatD s y) := rfl

/-- Symmetry of the compact L-BFGS middle matrix `Optimization.lbfgsCompactM`. -/
theorem isSymm_lbfgsCompactM (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    (lbfgsCompactM σ₀ s y).IsSymm := by
  rw [IsSymm, lbfgsCompactM_def, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.transpose_neg, lbfgsMatD_def, Matrix.diagonal_transpose]

/-- Compact L-BFGS Hessian matrix `σ₀ I - U M⁻¹ Uᵀ` (Byrd–Nocedal–Schnabel). -/
noncomputable def lbfgsCompact [DecidableEq ι] (σ₀ : ℝ) {m : ℕ}
    (s y : Fin m → (ι → ℝ)) : Matrix ι ι ℝ :=
  σ₀ • 1 - lbfgsCompactU σ₀ s y * (lbfgsCompactM σ₀ s y)⁻¹ * (lbfgsCompactU σ₀ s y)ᵀ

/-- Definitional unfolding of `Optimization.lbfgsCompact`. -/
theorem lbfgsCompact_def [DecidableEq ι] (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    lbfgsCompact σ₀ s y =
      σ₀ • 1 - lbfgsCompactU σ₀ s y * (lbfgsCompactM σ₀ s y)⁻¹ * (lbfgsCompactU σ₀ s y)ᵀ := rfl

private lemma lbfgsCompactM_apply_inl_inl (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ))
    (a b : Fin m) :
    lbfgsCompactM σ₀ s y (Sum.inl a) (Sum.inl b) = σ₀ * (s a ⬝ᵥ s b) := by
  simp [lbfgsCompactM_def, Matrix.mul_apply, dotProduct]

private lemma lbfgsCompactM_apply_inl_inr (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ))
    (a b : Fin m) :
    lbfgsCompactM σ₀ s y (Sum.inl a) (Sum.inr b) = if b < a then s a ⬝ᵥ y b else 0 := by
  simp [lbfgsCompactM_def]

private lemma lbfgsCompactM_apply_inr_inl (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ))
    (a b : Fin m) :
    lbfgsCompactM σ₀ s y (Sum.inr a) (Sum.inl b) = if a < b then s b ⬝ᵥ y a else 0 := by
  simp [lbfgsCompactM_def]

private lemma lbfgsCompactM_apply_inr_inr (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ))
    (a b : Fin m) :
    lbfgsCompactM σ₀ s y (Sum.inr a) (Sum.inr b) = if a = b then -(s a ⬝ᵥ y a) else 0 := by
  simp only [lbfgsCompactM_def, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, lbfgsMatD_apply]
  split_ifs <;> ring

private def finSuccEquiv (m : ℕ) : Fin (m + 1) ≃ Fin m ⊕ Unit where
  toFun i := Fin.lastCases (Sum.inr ()) Sum.inl i
  invFun
    | Sum.inl j => j.castSucc
    | Sum.inr () => Fin.last m
  left_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv x := by
    rcases x with j | ⟨⟩ <;> simp

private def lbfgsBlockEquiv (m : ℕ) :
    Fin (m + 1) ⊕ Fin (m + 1) ≃ ((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Unit where
  toFun
    | Sum.inl i => match finSuccEquiv m i with
        | Sum.inl j => Sum.inl (Sum.inl (Sum.inl j))
        | Sum.inr () => Sum.inl (Sum.inr ())
    | Sum.inr i => match finSuccEquiv m i with
        | Sum.inl j => Sum.inl (Sum.inl (Sum.inr j))
        | Sum.inr () => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl (Sum.inl j)) => Sum.inl j.castSucc
    | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inr j.castSucc
    | Sum.inl (Sum.inr ()) => Sum.inl (Fin.last m)
    | Sum.inr () => Sum.inr (Fin.last m)
  left_inv x := by
    rcases x with i | i
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [finSuccEquiv]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [finSuccEquiv]
  right_inv x := by
    rcases x with (⟨j | j⟩ | ⟨⟩) | ⟨⟩ <;> simp [finSuccEquiv]

private lemma reindex_inv_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℝ) :
    (Matrix.reindex e e A)⁻¹ = Matrix.reindex e e A⁻¹ := by
  by_cases hA : IsUnit A
  · have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.coe_reindexRingEquiv, ← map_mul, Matrix.mul_nonsing_inv A hdet, map_one]
  · have hdet : ¬ IsUnit A.det := fun hd ↦ hA ((Matrix.isUnit_iff_isUnit_det A).mpr hd)
    have hdet' : ¬ IsUnit (Matrix.reindex e e A).det := by
      simpa [Matrix.det_reindex_self] using hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet',
      Matrix.nonsing_inv_apply_not_isUnit _ hdet]
    ext i j; simp

private lemma mul_inv_transpose_reindex {ι α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (U : Matrix ι α ℝ) (M : Matrix α α ℝ) :
    U * M⁻¹ * Uᵀ =
      Matrix.reindex (Equiv.refl ι) e U * (Matrix.reindex e e M)⁻¹ *
        (Matrix.reindex (Equiv.refl ι) e U)ᵀ := by
  rw [reindex_inv_eq]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Equiv.sum_comp e.symm]

private lemma lbfgsCompact_succ_step [DecidableEq ι] {σ₀ : ℝ} {m : ℕ}
    {s y : Fin (m + 1) → (ι → ℝ)}
    (hMm : IsUnit (lbfgsCompactM σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc)))
    (hBm_eq : lbfgsCompact σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc) =
      lbfgsPrimal σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
    (hBm_pd : (lbfgsPrimal σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc)).PosDef)
    (hs_last : s (Fin.last m) ≠ 0) (hys_last : 0 < y (Fin.last m) ⬝ᵥ s (Fin.last m)) :
    IsUnit (lbfgsCompactM σ₀ s y) ∧
      lbfgsCompact σ₀ s y = lbfgsPrimal σ₀ s y := by
  set s' : Fin m → (ι → ℝ) := s ∘ Fin.castSucc
  set y' : Fin m → (ι → ℝ) := y ∘ Fin.castSucc
  set sl : ι → ℝ := s (Fin.last m)
  set yl : ι → ℝ := y (Fin.last m)
  set Um : Matrix ι (Fin m ⊕ Fin m) ℝ := lbfgsCompactU σ₀ s' y'
  set Mm : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := lbfgsCompactM σ₀ s' y'
  set Bm : Matrix ι ι ℝ := lbfgsPrimal σ₀ s' y'
  set e := lbfgsBlockEquiv m
  set b : Matrix (Fin m ⊕ Fin m) Unit ℝ := Matrix.replicateCol Unit (Umᵀ *ᵥ sl)
  set c : Matrix Unit (Fin m ⊕ Fin m) ℝ := Matrix.replicateRow Unit (sl ᵥ* Um)
  set d₀ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ σ₀ * (sl ⬝ᵥ sl)
  set K : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) ((Fin m ⊕ Fin m) ⊕ Unit) ℝ :=
    Matrix.fromBlocks Mm b c d₀
  set negD : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ -(sl ⬝ᵥ yl)
  -- Reindexed `M_{m+1}` is block-diagonal `fromBlocks K 0 0 negD`.
  have hM_reindex :
      Matrix.reindex e e (lbfgsCompactM σ₀ s y) = Matrix.fromBlocks K 0 0 negD := by
    ext x₁ x₂
    rcases x₁ with (⟨a | a⟩ | ⟨⟩) | ⟨⟩ <;> rcases x₂ with (⟨b' | b'⟩ | ⟨⟩) | ⟨⟩ <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, lbfgsBlockEquiv,
        Equiv.coe_fn_symm_mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        K, Mm, b, c, d₀, negD, Um, s', y', sl, yl, Matrix.of_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        lbfgsCompactM_apply_inl_inl, lbfgsCompactM_apply_inl_inr,
        lbfgsCompactM_apply_inr_inl, lbfgsCompactM_apply_inr_inr,
        Function.comp_apply, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj,
        Fin.castSucc_lt_last, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, lt_irrefl,
        ↓reduceIte, not_lt.mpr (Fin.le_last _)]
    · simp only [mulVec, dotProduct, Matrix.transpose_apply, lbfgsCompactU_def,
        Matrix.fromCols_apply_inl, Matrix.smul_apply, lbfgsMatS_apply, smul_eq_mul,
        Function.comp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [mulVec, dotProduct, Matrix.transpose_apply, lbfgsCompactU_def,
        Matrix.fromCols_apply_inr, lbfgsMatY_apply, Function.comp_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · simp only [vecMul, dotProduct, lbfgsCompactU_def, Matrix.fromCols_apply_inl,
        Matrix.smul_apply, lbfgsMatS_apply, smul_eq_mul, Function.comp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [vecMul, dotProduct, lbfgsCompactU_def, Matrix.fromCols_apply_inr,
        lbfgsMatY_apply, Function.comp_apply]
  -- Reindexed `U_{m+1}` is `fromCols (fromCols Um (replicateCol Unit (σ₀ • sl)))
  -- (replicateCol Unit yl)`.
  set U₁ : Matrix ι ((Fin m ⊕ Fin m) ⊕ Unit) ℝ :=
    Matrix.fromCols Um (Matrix.replicateCol Unit (σ₀ • sl))
  set U₂ : Matrix ι Unit ℝ := Matrix.replicateCol Unit yl
  have hU_reindex :
      Matrix.reindex (Equiv.refl ι) e (lbfgsCompactU σ₀ s y) = Matrix.fromCols U₁ U₂ := by
    ext i x
    rcases x with (⟨j | j⟩ | ⟨⟩) | ⟨⟩ <;>
      simp [e, lbfgsBlockEquiv, lbfgsCompactU_def, U₁, U₂, Um, s', y', sl, yl]
  -- Schur complement of `Mm` inside `K` is the `1 × 1` matrix `[sl ⬝ᵥ (Bm *ᵥ sl)]`.
  set α : ℝ := sl ⬝ᵥ (Bm *ᵥ sl)
  have hα_pos : 0 < α := by simpa only [star_trivial] using hBm_pd.dotProduct_mulVec_pos hs_last
  have hMm_symm : Mm.IsSymm := isSymm_lbfgsCompactM σ₀ s' y'
  let _ : Invertible Mm := hMm.invertible
  have hMm_inv : ⅟Mm = Mm⁻¹ := invOf_eq_nonsing_inv Mm
  have hschur : d₀ - c * ⅟Mm * b = Matrix.of fun _ _ ↦ α := by
    rw [hMm_inv]
    ext ⟨⟩ ⟨⟩
    have hBm_quad : α = σ₀ * (sl ⬝ᵥ sl) - (sl ᵥ* Um) ⬝ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl)) := by
      have h1 : Bm = σ₀ • 1 - Um * Mm⁻¹ * Umᵀ := by rw [← hBm_eq, lbfgsCompact_def]
      calc α = sl ⬝ᵥ ((σ₀ • 1 - Um * Mm⁻¹ * Umᵀ) *ᵥ sl) := by rw [← h1]
        _ = σ₀ * (sl ⬝ᵥ sl) - sl ⬝ᵥ ((Um * Mm⁻¹ * Umᵀ) *ᵥ sl) := by
            rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        _ = σ₀ * (sl ⬝ᵥ sl) - (sl ᵥ* Um) ⬝ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl)) := by
            congr 1; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hcb : (c * Mm⁻¹ * b) () () = (sl ᵥ* Um) ⬝ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl)) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      calc ∑ k, c () k * (Mm⁻¹ * b) k ()
          = ∑ k, (sl ᵥ* Um) k * (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl)) k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hc_eq : c () k = (sl ᵥ* Um) k := rfl
            have hb_eq : (Mm⁻¹ * b) k () = (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl)) k := by
              simp only [b, Matrix.mul_apply, Matrix.replicateCol_apply, mulVec, dotProduct]
            rw [hc_eq, hb_eq]
        _ = (sl ᵥ* Um) ⬝ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl)) := rfl
    simp only [Matrix.sub_apply, d₀, Matrix.of_apply, hcb, hBm_quad]
  have hschur_unit : IsUnit (d₀ - c * ⅟Mm * b) := by
    rw [hschur]
    refine ⟨⟨Matrix.of fun _ _ ↦ α, Matrix.of fun _ _ ↦ α⁻¹, ?_, ?_⟩, rfl⟩ <;>
      (ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_cancel₀ hα_pos.ne', inv_mul_cancel₀ hα_pos.ne'])
  have hK_unit : IsUnit K :=
    (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := Mm) (B := b) (C := c) (D := d₀)).mpr
      hschur_unit
  have hnegD_unit : IsUnit negD := by
    have hne : sl ⬝ᵥ yl ≠ 0 := by rw [dotProduct_comm]; exact hys_last.ne'
    refine ⟨⟨negD, Matrix.of fun _ _ ↦ (-(sl ⬝ᵥ yl))⁻¹, ?_, ?_⟩, rfl⟩ <;>
      (ext ⟨⟩ ⟨⟩
       simp only [negD, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, Matrix.one_apply_eq]
       field_simp [hne])
  have hM_re_unit : IsUnit (Matrix.reindex e e (lbfgsCompactM σ₀ s y)) := by
    rw [hM_reindex, Matrix.isUnit_fromBlocks_zero₁₂]; exact ⟨hK_unit, hnegD_unit⟩
  have hM_unit : IsUnit (lbfgsCompactM σ₀ s y) := by
    have hring : IsUnit ((Matrix.reindexRingEquiv ℝ e) (lbfgsCompactM σ₀ s y)) ↔
        IsUnit (lbfgsCompactM σ₀ s y) :=
      MulEquiv.isUnit_map (Matrix.reindexRingEquiv ℝ e).toMulEquiv
    exact hring.mp (by simpa using hM_re_unit)
  refine ⟨hM_unit, ?_⟩
  -- Compute the block inverse of `fromBlocks K 0 0 negD` and of `K`.
  have hM_re_inv : (Matrix.reindex e e (lbfgsCompactM σ₀ s y))⁻¹ =
      Matrix.fromBlocks K⁻¹ 0 0 negD⁻¹ := by
    rw [hM_reindex]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.fromBlocks_multiply,
      Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK_unit),
      Matrix.mul_nonsing_inv negD ((Matrix.isUnit_iff_isUnit_det negD).mp hnegD_unit)]
    simp [Matrix.fromBlocks_one]
  let _ : Invertible (d₀ - c * ⅟Mm * b) := hschur_unit.invertible
  let _ : Invertible K := hK_unit.invertible
  have hK_inv : K⁻¹ =
      Matrix.fromBlocks (Mm⁻¹ + Mm⁻¹ * b * (d₀ - c * Mm⁻¹ * b)⁻¹ * c * Mm⁻¹)
        (-(Mm⁻¹ * b * (d₀ - c * Mm⁻¹ * b)⁻¹))
        (-((d₀ - c * Mm⁻¹ * b)⁻¹ * c * Mm⁻¹))
        (d₀ - c * Mm⁻¹ * b)⁻¹ := by
    rw [← invOf_eq_nonsing_inv K, Matrix.invOf_fromBlocks₁₁_eq Mm b c d₀,
      invOf_eq_nonsing_inv (d₀ - c * ⅟Mm * b), hMm_inv]
  have hschur_inv : (d₀ - c * Mm⁻¹ * b)⁻¹ = Matrix.of fun _ _ ↦ α⁻¹ := by
    rw [← hMm_inv, hschur]
    apply Matrix.inv_eq_right_inv
    ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_cancel₀ hα_pos.ne']
  have hnegD_inv : negD⁻¹ = Matrix.of fun _ _ ↦ -(1 / (yl ⬝ᵥ sl)) := by
    apply Matrix.inv_eq_right_inv
    ext ⟨⟩ ⟨⟩
    simp only [negD, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, Matrix.one_apply_eq,
      dotProduct_comm sl yl, one_div]
    field_simp [hys_last.ne']
  -- Evaluate `U_{m+1} * M_{m+1}⁻¹ * U_{m+1}ᵀ = U₁ * K⁻¹ * U₁ᵀ + U₂ * negD⁻¹ * U₂ᵀ`.
  have hquad_split :
      lbfgsCompactU σ₀ s y * (lbfgsCompactM σ₀ s y)⁻¹ * (lbfgsCompactU σ₀ s y)ᵀ =
        U₁ * K⁻¹ * U₁ᵀ + U₂ * negD⁻¹ * U₂ᵀ := by
    rw [mul_inv_transpose_reindex e, hU_reindex, hM_re_inv,
      Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add, Matrix.fromCols_mul_fromRows]
  -- Evaluate `U₂ * negD⁻¹ * U₂ᵀ = -(1 / (yl ⬝ᵥ sl)) • vecMulVec yl yl`.
  have hterm2 : U₂ * negD⁻¹ * U₂ᵀ = -(1 / (yl ⬝ᵥ sl)) • Matrix.vecMulVec yl yl := by
    rw [hnegD_inv]
    ext i j
    simp [U₂, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
  -- Evaluate `U₁ * K⁻¹ * U₁ᵀ = Um * Mm⁻¹ * Umᵀ + (1 / α) • vecMulVec (Bm *ᵥ sl) (Bm *ᵥ sl)`.
  have hBm_sl : Bm *ᵥ sl = σ₀ • sl - Um *ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl)) := by
    have h1 : Bm = σ₀ • 1 - Um * Mm⁻¹ * Umᵀ := by rw [← hBm_eq, lbfgsCompact_def]
    rw [h1, sub_mulVec, smul_mulVec, one_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec]
  have hUmb : Um * (Mm⁻¹ * b) = Matrix.replicateCol Unit (Um *ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl))) := by
    ext i ⟨⟩
    simp only [b, Matrix.mul_apply, Matrix.replicateCol_apply, mulVec, dotProduct]
  have hcMmUmT : c * Mm⁻¹ * Umᵀ = Matrix.replicateRow Unit (Um *ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl))) := by
    have hMm_inv_symm : Mm⁻¹.IsSymm := by rw [IsSymm, Matrix.transpose_nonsing_inv, hMm_symm.eq]
    ext ⟨⟩ j
    have hv : (sl ᵥ* Um) ᵥ* Mm⁻¹ = Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl) := by
      rw [← mulVec_transpose, hMm_inv_symm.eq, ← mulVec_transpose]
    have hv2 : ((sl ᵥ* Um) ᵥ* Mm⁻¹) ᵥ* Umᵀ = Um *ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl)) := by
      rw [hv, ← mulVec_transpose, Matrix.transpose_transpose]
    have hLHS : (c * Mm⁻¹ * Umᵀ) () j = (((sl ᵥ* Um) ᵥ* Mm⁻¹) ᵥ* Umᵀ) j := by
      simp only [c, Matrix.mul_apply, Matrix.replicateRow_apply, vecMul, dotProduct]
    rw [hLHS, hv2]; rfl
  have hterm1 :
      U₁ * K⁻¹ * U₁ᵀ =
        Um * Mm⁻¹ * Umᵀ + (1 / α) • Matrix.vecMulVec (Bm *ᵥ sl) (Bm *ᵥ sl) := by
    rw [hK_inv, hschur_inv]
    set Sinv : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ α⁻¹
    set p : ι → ℝ := Um *ᵥ (Mm⁻¹ *ᵥ (Umᵀ *ᵥ sl))
    set q : ι → ℝ := σ₀ • sl
    have h1 : U₁ * Matrix.fromBlocks (Mm⁻¹ + Mm⁻¹ * b * Sinv * c * Mm⁻¹)
          (-(Mm⁻¹ * b * Sinv)) (-(Sinv * c * Mm⁻¹)) Sinv * U₁ᵀ =
        Um * (Mm⁻¹ + Mm⁻¹ * b * Sinv * c * Mm⁻¹) * Umᵀ
        + Matrix.replicateCol Unit q * (-(Sinv * c * Mm⁻¹)) * Umᵀ
        + Um * (-(Mm⁻¹ * b * Sinv)) * (Matrix.replicateCol Unit q)ᵀ
        + Matrix.replicateCol Unit q * Sinv * (Matrix.replicateCol Unit q)ᵀ := by
      rw [show U₁ = Matrix.fromCols Um (Matrix.replicateCol Unit q) from rfl,
        Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [h1]
    have hA : Um * (Mm⁻¹ + Mm⁻¹ * b * Sinv * c * Mm⁻¹) * Umᵀ =
        Um * Mm⁻¹ * Umᵀ + α⁻¹ • Matrix.vecMulVec p p := by
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      have hassoc : Um * (Mm⁻¹ * b * Sinv * c * Mm⁻¹) * Umᵀ =
          (Um * (Mm⁻¹ * b)) * Sinv * (c * Mm⁻¹ * Umᵀ) := by simp only [Matrix.mul_assoc]
      rw [hassoc, hUmb, hcMmUmT]
      ext i j; simp [Sinv, p, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
    have hB : Matrix.replicateCol Unit q * (-(Sinv * c * Mm⁻¹)) * Umᵀ =
        -(α⁻¹ • Matrix.vecMulVec q p) := by
      have hassoc : Matrix.replicateCol Unit q * (-(Sinv * c * Mm⁻¹)) * Umᵀ =
          -(Matrix.replicateCol Unit q * Sinv * (c * Mm⁻¹ * Umᵀ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [hassoc, hcMmUmT]
      ext i j; simp [Sinv, p, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
    have hC : Um * (-(Mm⁻¹ * b * Sinv)) * (Matrix.replicateCol Unit q)ᵀ =
        -(α⁻¹ • Matrix.vecMulVec p q) := by
      have hassoc : Um * (-(Mm⁻¹ * b * Sinv)) * (Matrix.replicateCol Unit q)ᵀ =
          -((Um * (Mm⁻¹ * b)) * Sinv * (Matrix.replicateCol Unit q)ᵀ) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [hassoc, hUmb]
      ext i j; simp [Sinv, p, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
    have hD : Matrix.replicateCol Unit q * Sinv * (Matrix.replicateCol Unit q)ᵀ =
        α⁻¹ • Matrix.vecMulVec q q := by
      ext i j; simp [Sinv, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
    rw [hA, hB, hC, hD, hBm_sl]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, smul_eq_mul, one_div, q, p]
    ring
  rw [lbfgsCompact_def, hquad_split, hterm1, hterm2, lbfgsPrimal_succ, bfgsUpdate_def]
  change σ₀ • 1 - (Um * Mm⁻¹ * Umᵀ + (1 / α) • Matrix.vecMulVec (Bm *ᵥ sl) (Bm *ᵥ sl) +
    -(1 / (yl ⬝ᵥ sl)) • Matrix.vecMulVec yl yl) =
    Bm - (1 / α) • Matrix.vecMulVec (Bm *ᵥ sl) (Bm *ᵥ sl) +
      (1 / (yl ⬝ᵥ sl)) • Matrix.vecMulVec yl yl
  have hBm_unfold : Bm = σ₀ • 1 - Um * Mm⁻¹ * Umᵀ := by rw [← hBm_eq, lbfgsCompact_def]
  rw [hBm_unfold]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  ring

private theorem isUnit_and_lbfgsCompact_eq_lbfgsPrimal [DecidableEq ι] {σ₀ : ℝ} (hσ : 0 < σ₀) :
    ∀ {m : ℕ} {s y : Fin m → (ι → ℝ)},
      (∀ j, s j ≠ 0) → (∀ j, 0 < y j ⬝ᵥ s j) →
        IsUnit (lbfgsCompactM σ₀ s y) ∧ lbfgsCompact σ₀ s y = lbfgsPrimal σ₀ s y
  | 0, s, y, _, _ => by
      refine ⟨?_, ?_⟩
      · refine ⟨⟨lbfgsCompactM σ₀ s y, 1, ?_, ?_⟩, rfl⟩ <;> (ext (i | i) <;> exact Fin.elim0 i)
      · rw [lbfgsCompact_def, lbfgsPrimal_zero]
        ext i j; simp [Matrix.mul_apply]
  | _ + 1, s, y, hs, hys => by
      have ih := isUnit_and_lbfgsCompact_eq_lbfgsPrimal hσ
        (fun j ↦ hs j.castSucc) (fun j ↦ hys j.castSucc)
      exact lbfgsCompact_succ_step ih.1 ih.2
        (posDef_lbfgsPrimal hσ (fun j ↦ hs j.castSucc) (fun j ↦ hys j.castSucc))
        (hs (Fin.last _)) (hys (Fin.last _))

/-- **Invertibility of the compact L-BFGS middle matrix** `M_m` (Byrd–Nocedal–Schnabel). -/
theorem isUnit_lbfgsCompactM {σ₀ : ℝ} (hσ : 0 < σ₀) {m : ℕ}
    {s y : Fin m → (ι → ℝ)} (hs : ∀ j, s j ≠ 0) (hys : ∀ j, 0 < y j ⬝ᵥ s j) :
    IsUnit (lbfgsCompactM σ₀ s y) := by
  classical
  exact (isUnit_and_lbfgsCompact_eq_lbfgsPrimal hσ hs hys).1

/-- **Compact–recursive L-BFGS equivalence (Byrd–Nocedal–Schnabel)**:
`σ₀ I - U_m M_m⁻¹ U_mᵀ = lbfgsPrimal σ₀ s y`. -/
theorem lbfgsCompact_eq_lbfgsPrimal [DecidableEq ι] {σ₀ : ℝ} (hσ : 0 < σ₀) {m : ℕ}
    {s y : Fin m → (ι → ℝ)} (hs : ∀ j, s j ≠ 0) (hys : ∀ j, 0 < y j ⬝ᵥ s j) :
    lbfgsCompact σ₀ s y = lbfgsPrimal σ₀ s y :=
  (isUnit_and_lbfgsCompact_eq_lbfgsPrimal hσ hs hys).2

end CompactLBFGS

/-! ### 3. Byrd–Hansen–Nocedal–Singer Uniform Spectral Bounds -/

section UniformSpectralBounds

variable {ι : Type*} [Fintype ι]

private lemma quad_le_trace_mul_dotProduct_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : ι → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ A.trace * (x ⬝ᵥ x) := by
  classical
  have hH := hA.isHermitian
  have hsym := hH.isSymm
  have hmax_le : hsym.maxEigenvalue ≤ A.trace := by
    rw [Matrix.IsSymm.maxEigenvalue_def, hH.trace_eq_sum_eigenvalues]
    by_cases hne : Nonempty ι
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      simpa using Finset.single_le_sum (fun j _ ↦ (hA.eigenvalues_pos j).le) (Finset.mem_univ i)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp [Set.range_eq_empty]
  have hray := hsym.dotProduct_mulVec_le_maxEigenvalue_mul x
  have hxx : 0 ≤ x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_self_star_nonneg x
  exact hray.trans (mul_le_mul_of_nonneg_right hmax_le hxx)

private lemma loewner_le_smul_one_of_forall_quad [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)) : A ≤ c • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  have hc1 : (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]; exact Matrix.isSymm_one.smul c
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hc1.sub hA) fun x ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  linarith [h x]

private lemma smul_one_le_loewner_of_forall_quad [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) : c • (1 : Matrix ι ι ℝ) ≤ A := by
  rw [Matrix.le_iff]
  have hc1 : (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]; exact Matrix.isSymm_one.smul c
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.sub hc1) fun x ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  linarith [h x]

variable [DecidableEq ι]

/-- **Trace upper bound** for recursive primal L-BFGS (Byrd–Hansen–Nocedal–Singer):
`tr(B_m) ≤ (|ι| + m) L`. -/
theorem trace_lbfgsPrimal_le {σ₀ L : ℝ} (hσ0 : 0 < σ₀) (hσL : σ₀ ≤ L) :
    ∀ {m : ℕ} {s y : Fin m → (ι → ℝ)},
      (∀ j, s j ≠ 0) → (∀ j, 0 < y j ⬝ᵥ s j) →
      (∀ j, y j ⬝ᵥ y j ≤ L * (y j ⬝ᵥ s j)) →
      (lbfgsPrimal σ₀ s y).trace ≤ ((Fintype.card ι : ℝ) + m) * L
  | 0, _, _, _, _, _ => by
      simp only [lbfgsPrimal_zero, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Nat.cast_zero,
        add_zero]
      rw [mul_comm σ₀]
      exact mul_le_mul_of_nonneg_left hσL (Nat.cast_nonneg _)
  | m + 1, s, y, hs, hys, hyy => by
      have hpd := posDef_lbfgsPrimal hσ0 (fun j ↦ hs j.castSucc) (fun j ↦ hys j.castSucc)
      have ih := trace_lbfgsPrimal_le hσ0 hσL (fun j ↦ hs j.castSucc)
        (fun j ↦ hys j.castSucc) (fun j ↦ hyy j.castSucc)
      rw [lbfgsPrimal_succ, trace_bfgsUpdate]
      set B := lbfgsPrimal σ₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      set sl := s (Fin.last m)
      set yl := y (Fin.last m)
      have hden_pos : 0 < sl ⬝ᵥ (B *ᵥ sl) := by
        change (0 : ℝ) < s (Fin.last m) ⬝ᵥ
          (lbfgsPrimal σ₀ (fun j ↦ s j.castSucc) (fun j ↦ y j.castSucc) *ᵥ s (Fin.last m))
        simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (hs (Fin.last m))
      have hnum_nn : 0 ≤ (B *ᵥ sl) ⬝ᵥ (B *ᵥ sl) := by
        simpa only [star_trivial] using dotProduct_self_star_nonneg (B *ᵥ sl)
      have hneg_term : 0 ≤ (B *ᵥ sl) ⬝ᵥ (B *ᵥ sl) / (sl ⬝ᵥ (B *ᵥ sl)) :=
        div_nonneg hnum_nn hden_pos.le
      have hsec_le : (yl ⬝ᵥ yl) / (yl ⬝ᵥ sl) ≤ L :=
        (div_le_iff₀ (hys (Fin.last m))).mpr (hyy (Fin.last m))
      have hih : B.trace ≤ ((Fintype.card ι : ℝ) + m) * L := ih
      push_cast
      linarith

/-- **Rayleigh-quotient upper bound** for recursive primal L-BFGS:
`x ⬝ᵥ (B_m *ᵥ x) ≤ ((|ι| + m) L) * (x ⬝ᵥ x)`. -/
theorem dotProduct_lbfgsPrimal_mulVec_le {σ₀ L : ℝ} (hσ0 : 0 < σ₀) (hσL : σ₀ ≤ L)
    {m : ℕ} {s y : Fin m → (ι → ℝ)}
    (hs : ∀ j, s j ≠ 0) (hys : ∀ j, 0 < y j ⬝ᵥ s j)
    (hyy : ∀ j, y j ⬝ᵥ y j ≤ L * (y j ⬝ᵥ s j)) (x : ι → ℝ) :
    x ⬝ᵥ (lbfgsPrimal σ₀ s y *ᵥ x) ≤ (((Fintype.card ι : ℝ) + m) * L) * (x ⬝ᵥ x) := by
  have hpd := posDef_lbfgsPrimal hσ0 hs hys
  have htr := trace_lbfgsPrimal_le hσ0 hσL hs hys hyy
  have hxx : 0 ≤ x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_self_star_nonneg x
  exact (quad_le_trace_mul_dotProduct_of_posDef hpd x).trans (mul_le_mul_of_nonneg_right htr hxx)

private lemma det_lbfgsPrimal_ge_aux {μ σ₀ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hμσ : μ ≤ σ₀) (hσL : σ₀ ≤ L) (M : ℝ) :
    ∀ {m : ℕ} {s y : Fin m → (ι → ℝ)},
      ((Fintype.card ι : ℝ) + m) * L ≤ M → 0 < M →
      (∀ j, s j ≠ 0) →
      (∀ j, μ * (s j ⬝ᵥ s j) ≤ y j ⬝ᵥ s j) →
      (∀ j, y j ⬝ᵥ y j ≤ L * (y j ⬝ᵥ s j)) →
      μ ^ (Fintype.card ι + m) / M ^ m ≤ (lbfgsPrimal σ₀ s y).det
  | 0, _, _, _, _, _, _, _ => by
      simp only [lbfgsPrimal_zero, Matrix.det_smul, Matrix.det_one, mul_one, add_zero, pow_zero,
        div_one]
      exact pow_le_pow_left₀ hμ.le hμσ _
  | m + 1, s, y, hM, hMpos, hs, hcurv, hyy => by
      have hσ0 : 0 < σ₀ := hμ.trans_le hμσ
      have hys : ∀ j, 0 < y j ⬝ᵥ s j := fun j ↦ by
        have hss : 0 < s j ⬝ᵥ s j := by
          simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := s j)).mpr (hs j)
        exact (mul_pos hμ hss).trans_le (hcurv j)
      have hpd := posDef_lbfgsPrimal hσ0 (fun j ↦ hs j.castSucc) (fun j ↦ hys j.castSucc)
      have hM' : ((Fintype.card ι : ℝ) + m) * L ≤ M := by
        have hstep : ((Fintype.card ι : ℝ) + m) * L ≤ ((Fintype.card ι : ℝ) + (m + 1 : ℕ)) * L := by
          push_cast; nlinarith
        exact hstep.trans hM
      have ih := det_lbfgsPrimal_ge_aux hμ hL hμσ hσL M hM' hMpos
        (fun j ↦ hs j.castSucc) (fun j ↦ hcurv j.castSucc) (fun j ↦ hyy j.castSucc)
      have hdet_eq := det_bfgsUpdate hpd (hs (Fin.last m)) (hys (Fin.last m)).ne'
      change _ ≤ (bfgsUpdate (lbfgsPrimal σ₀ (fun j ↦ s j.castSucc) (fun j ↦ y j.castSucc))
        (s (Fin.last m)) (y (Fin.last m))).det
      rw [hdet_eq]
      set B := lbfgsPrimal σ₀ (fun j ↦ s j.castSucc) (fun j ↦ y j.castSucc)
      set sl := s (Fin.last m)
      set yl := y (Fin.last m)
      have hss : 0 < sl ⬝ᵥ sl := by
        simpa only [star_trivial] using
          (dotProduct_self_star_pos_iff (v := sl)).mpr (hs (Fin.last m))
      have hden_pos : 0 < sl ⬝ᵥ (B *ᵥ sl) := by
        simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (hs (Fin.last m))
      have hden_le : sl ⬝ᵥ (B *ᵥ sl) ≤ M * (sl ⬝ᵥ sl) := by
        have hq := dotProduct_lbfgsPrimal_mulVec_le hσ0 hσL (fun j ↦ hs j.castSucc)
          (fun j ↦ hys j.castSucc) (fun j ↦ hyy j.castSucc) sl
        exact hq.trans (mul_le_mul_of_nonneg_right hM' hss.le)
      have hratio : μ / M ≤ (yl ⬝ᵥ sl) / (sl ⬝ᵥ (B *ᵥ sl)) := by
        rw [div_le_div_iff₀ hMpos hden_pos]
        calc μ * (sl ⬝ᵥ (B *ᵥ sl)) ≤ μ * (M * (sl ⬝ᵥ sl)) :=
              mul_le_mul_of_nonneg_left hden_le hμ.le
          _ = M * (μ * (sl ⬝ᵥ sl)) := by ring
          _ ≤ M * (yl ⬝ᵥ sl) := mul_le_mul_of_nonneg_left (hcurv (Fin.last m)) hMpos.le
          _ = (yl ⬝ᵥ sl) * M := mul_comm _ _
      have hgoal : μ ^ (Fintype.card ι + (m + 1)) / M ^ (m + 1) =
          (μ / M) * (μ ^ (Fintype.card ι + m) / M ^ m) := by
        rw [show Fintype.card ι + (m + 1) = (Fintype.card ι + m) + 1 by omega, pow_succ, pow_succ]
        ring
      rw [hgoal]
      exact mul_le_mul hratio ih (div_nonneg (pow_nonneg hμ.le _) (pow_nonneg hMpos.le _))
        (div_nonneg (hys (Fin.last m)).le hden_pos.le)

/-- **Determinant lower bound** for recursive primal L-BFGS (Byrd–Hansen–Nocedal–Singer):
`μ ^ (|ι| + m) / ((|ι| + m) L) ^ m ≤ det(B_m)`. -/
theorem det_lbfgsPrimal_ge [Nonempty ι] {μ σ₀ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hμσ : μ ≤ σ₀) (hσL : σ₀ ≤ L) {m : ℕ} {s y : Fin m → (ι → ℝ)}
    (hs : ∀ j, s j ≠ 0) (hcurv : ∀ j, μ * (s j ⬝ᵥ s j) ≤ y j ⬝ᵥ s j)
    (hyy : ∀ j, y j ⬝ᵥ y j ≤ L * (y j ⬝ᵥ s j)) :
    μ ^ (Fintype.card ι + m) / (((Fintype.card ι : ℝ) + m) * L) ^ m ≤
      (lbfgsPrimal σ₀ s y).det := by
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact det_lbfgsPrimal_ge_aux hμ hL hμσ hσL (((Fintype.card ι : ℝ) + m) * L) le_rfl
    (mul_pos (by linarith) hL) hs hcurv hyy

private lemma minEigenvalue_ge_det_div_pow [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {M : ℝ} (hM : 0 < M) (hAtr : A.trace ≤ M) :
    A.det / M ^ (Fintype.card ι - 1) ≤ hA.isHermitian.isSymm.minEigenvalue := by
  have hH := hA.isHermitian
  have hsym := hH.isSymm
  rw [Matrix.IsSymm.minEigenvalue_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨i₀, rfl⟩
  rw [div_le_iff₀ (pow_pos hM _), hH.det_eq_prod_eigenvalues]
  have hsplit : ∏ i : ι, (hH.eigenvalues i : ℝ) =
      hH.eigenvalues i₀ * ∏ i ∈ Finset.univ.erase i₀, (hH.eigenvalues i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ hH.eigenvalues (Finset.mem_univ i₀)).symm
  change ∏ i : ι, (hH.eigenvalues i : ℝ) ≤ (hH.eigenvalues i₀ : ℝ) * M ^ (Fintype.card ι - 1)
  rw [hsplit]
  have hprod_le : ∏ i ∈ Finset.univ.erase i₀, hH.eigenvalues i ≤ M ^ (Fintype.card ι - 1) := by
    have hcard : (Finset.univ.erase i₀).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    calc ∏ i ∈ Finset.univ.erase i₀, hH.eigenvalues i
        ≤ ∏ _i ∈ Finset.univ.erase i₀, M := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ (hA.eigenvalues_pos i).le) (fun i _ ↦ ?_)
          have hle : hH.eigenvalues i ≤ ∑ j : ι, hH.eigenvalues j :=
            Finset.single_le_sum (fun j _ ↦ (hA.eigenvalues_pos j).le) (Finset.mem_univ i)
          exact hle.trans (by simpa [hH.trace_eq_sum_eigenvalues] using hAtr)
      _ = M ^ (Fintype.card ι - 1) := by rw [Finset.prod_const, hcard]
  exact mul_le_mul_of_nonneg_left hprod_le (hA.eigenvalues_pos i₀).le

/-- **Byrd–Hansen–Nocedal–Singer uniform Loewner spectral bounds**:
for `m₂ := (|ι| + m) L` and `m₁ := μ ^ (|ι| + m) / ((|ι| + m) L) ^ (|ι| + m - 1)`,
`0 < m₁ ≤ m₂` and `m₁ • 1 ≤ lbfgsPrimal σ₀ s y ≤ m₂ • 1`. -/
theorem lbfgsPrimal_loewner_bounds [Nonempty ι] {μ σ₀ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hμσ : μ ≤ σ₀) (hσL : σ₀ ≤ L) {m : ℕ} {s y : Fin m → (ι → ℝ)}
    (hs : ∀ j, s j ≠ 0) (hcurv : ∀ j, μ * (s j ⬝ᵥ s j) ≤ y j ⬝ᵥ s j)
    (hyy : ∀ j, y j ⬝ᵥ y j ≤ L * (y j ⬝ᵥ s j)) :
    let m₂ : ℝ := ((Fintype.card ι : ℝ) + m) * L
    let m₁ : ℝ := μ ^ (Fintype.card ι + m) / m₂ ^ (Fintype.card ι + m - 1)
    0 < m₁ ∧ m₁ ≤ m₂ ∧
      m₁ • (1 : Matrix ι ι ℝ) ≤ lbfgsPrimal σ₀ s y ∧
      lbfgsPrimal σ₀ s y ≤ m₂ • (1 : Matrix ι ι ℝ) := by
  intro m₂ m₁
  have hσ0 : 0 < σ₀ := hμ.trans_le hμσ
  have hd_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hd_posR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hd_pos
  have hm₂_pos : 0 < m₂ := mul_pos (by linarith) hL
  have hm₁_pos : 0 < m₁ := div_pos (pow_pos hμ _) (pow_pos hm₂_pos _)
  have hys : ∀ j, 0 < y j ⬝ᵥ s j := fun j ↦ by
    have hss : 0 < s j ⬝ᵥ s j := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := s j)).mpr (hs j)
    exact (mul_pos hμ hss).trans_le (hcurv j)
  have hpd := posDef_lbfgsPrimal hσ0 hs hys
  have htr := trace_lbfgsPrimal_le hσ0 hσL hs hys hyy
  have hdet := det_lbfgsPrimal_ge hμ hL hμσ hσL hs hcurv hyy
  have hmin := minEigenvalue_ge_det_div_pow hpd hm₂_pos htr
  have hlo_eig : m₁ ≤ hpd.isHermitian.isSymm.minEigenvalue := by
    have hpow : m₂ ^ m * m₂ ^ (Fintype.card ι - 1) = m₂ ^ (Fintype.card ι + m - 1) := by
      rw [← pow_add]; congr 1; omega
    have h1 : m₁ ≤ (lbfgsPrimal σ₀ s y).det / m₂ ^ (Fintype.card ι - 1) := by
      calc m₁ = (μ ^ (Fintype.card ι + m) / m₂ ^ m) / m₂ ^ (Fintype.card ι - 1) := by
            rw [div_div, hpow]
        _ ≤ (lbfgsPrimal σ₀ s y).det / m₂ ^ (Fintype.card ι - 1) :=
            div_le_div_of_nonneg_right hdet (pow_nonneg hm₂_pos.le _)
    exact h1.trans hmin
  have hlo : m₁ • (1 : Matrix ι ι ℝ) ≤ lbfgsPrimal σ₀ s y :=
    smul_one_le_loewner_of_forall_quad hpd.isHermitian fun x ↦ by
      have hxx : 0 ≤ x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_self_star_nonneg x
      exact (mul_le_mul_of_nonneg_right hlo_eig hxx).trans
        (hpd.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x)
  have hhi : lbfgsPrimal σ₀ s y ≤ m₂ • (1 : Matrix ι ι ℝ) :=
    loewner_le_smul_one_of_forall_quad hpd.isHermitian
      (dotProduct_lbfgsPrimal_mulVec_le hσ0 hσL hs hys hyy)
  have hm₁_le_m₂ : m₁ ≤ m₂ := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hle := hlo.trans hhi
    have hnn := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (Pi.single i₀ (1 : ℝ))
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, single_dotProduct, Pi.single_eq_same, mul_one] at hnn
    linarith
  exact ⟨hm₁_pos, hm₁_le_m₂, hlo, hhi⟩

/-- **Memory-uniform Byrd–Hansen–Nocedal–Singer bounds**: replacing `m` by any upper cap `l ≥ m`
gives positive constants independent of `m ≤ l`. -/
theorem lbfgsPrimal_loewner_bounds_of_le [Nonempty ι] {μ σ₀ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hμσ : μ ≤ σ₀) (hσL : σ₀ ≤ L) {m l : ℕ} (hml : m ≤ l) {s y : Fin m → (ι → ℝ)}
    (hs : ∀ j, s j ≠ 0) (hcurv : ∀ j, μ * (s j ⬝ᵥ s j) ≤ y j ⬝ᵥ s j)
    (hyy : ∀ j, y j ⬝ᵥ y j ≤ L * (y j ⬝ᵥ s j)) :
    let m₂ : ℝ := ((Fintype.card ι : ℝ) + l) * L
    let m₁ : ℝ := μ ^ (Fintype.card ι + l) / m₂ ^ (Fintype.card ι + l - 1)
    0 < m₁ ∧ m₁ ≤ m₂ ∧
      m₁ • (1 : Matrix ι ι ℝ) ≤ lbfgsPrimal σ₀ s y ∧
      lbfgsPrimal σ₀ s y ≤ m₂ • (1 : Matrix ι ι ℝ) := by
  intro m₂ m₁
  obtain ⟨hm₁_pos, hm₁_le_m₂, hlo, hhi⟩ := lbfgsPrimal_loewner_bounds hμ hL hμσ hσL hs hcurv hyy
  set m₂' : ℝ := ((Fintype.card ι : ℝ) + m) * L
  set m₁' : ℝ := μ ^ (Fintype.card ι + m) / m₂' ^ (Fintype.card ι + m - 1)
  have hd_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hd_ge_one : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr hd_pos
  have hm₂'_le : m₂' ≤ m₂ := by
    have hcast : (m : ℝ) ≤ l := Nat.cast_le.mpr hml
    exact mul_le_mul_of_nonneg_right (by linarith) hL.le
  have hm₂'_pos : 0 < m₂' := mul_pos (by linarith) hL
  have hm₂_pos : 0 < m₂ := hm₂'_pos.trans_le hm₂'_le
  have hμ_le_m₂ : μ ≤ m₂ := by
    have hμL : μ ≤ L := hμσ.trans hσL
    have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + l := by linarith [Nat.cast_nonneg (α := ℝ) l]
    nlinarith
  have hm₁_le_m₁' : m₁ ≤ m₁' := by
    have hstep1 : m₁ ≤ μ ^ (Fintype.card ι + m) / m₂ ^ (Fintype.card ι + m - 1) := by
      have hexp : Fintype.card ι + l = (Fintype.card ι + m) + (l - m) := by omega
      have hexp2 : Fintype.card ι + l - 1 = (Fintype.card ι + m - 1) + (l - m) := by omega
      have hm1_eq : m₁ = (μ ^ (Fintype.card ι + m) / m₂ ^ (Fintype.card ι + m - 1)) *
          (μ ^ (l - m) / m₂ ^ (l - m)) := by
        change μ ^ (Fintype.card ι + l) / m₂ ^ (Fintype.card ι + l - 1) = _
        have hnum : μ ^ (Fintype.card ι + l) = μ ^ (Fintype.card ι + m) * μ ^ (l - m) := by
          rw [hexp, pow_add]
        have hden : m₂ ^ (Fintype.card ι + l - 1) =
            m₂ ^ (Fintype.card ι + m - 1) * m₂ ^ (l - m) := by
          rw [hexp2, pow_add]
        rw [hnum, hden, mul_div_mul_comm]
      rw [hm1_eq]
      have hfac : μ ^ (l - m) / m₂ ^ (l - m) ≤ 1 :=
        (div_le_one (pow_pos hm₂_pos _)).mpr (pow_le_pow_left₀ hμ.le hμ_le_m₂ _)
      exact mul_le_of_le_one_right (div_nonneg (pow_nonneg hμ.le _) (pow_nonneg hm₂_pos.le _)) hfac
    have hstep2 : μ ^ (Fintype.card ι + m) / m₂ ^ (Fintype.card ι + m - 1) ≤ m₁' :=
      div_le_div_of_nonneg_left (pow_nonneg hμ.le _) (pow_pos hm₂'_pos _)
        (pow_le_pow_left₀ hm₂'_pos.le hm₂'_le _)
    exact hstep1.trans hstep2
  have hlo' : m₁ • (1 : Matrix ι ι ℝ) ≤ lbfgsPrimal σ₀ s y := by
    refine le_trans ?_ hlo
    rw [Matrix.le_iff, ← sub_smul]
    exact (Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef.smul (sub_nonneg.mpr hm₁_le_m₁')
  have hhi' : lbfgsPrimal σ₀ s y ≤ m₂ • (1 : Matrix ι ι ℝ) := by
    refine le_trans hhi ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact (Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef.smul (sub_nonneg.mpr hm₂'_le)
  exact ⟨div_pos (pow_pos hμ _) (pow_pos hm₂_pos _), hm₁_le_m₁'.trans (hm₁_le_m₂.trans hm₂'_le),
    hlo', hhi'⟩

/-- **Curvature bounds from a Loewner-bounded symmetric operator**: if `A` is symmetric with
`μ • 1 ≤ A ≤ L • 1` (`0 < μ`) and `s ≠ 0`, then `y := A *ᵥ s` satisfies
`μ (s ⬝ᵥ s) ≤ y ⬝ᵥ s`, `y ⬝ᵥ y ≤ L (y ⬝ᵥ s)`, and `μ ≤ lbfgsInitScale s y ≤ L`. -/
theorem curvature_bounds_of_loewner {A : Matrix ι ι ℝ} {μ L : ℝ} (hμ : 0 < μ)
    (hA_symm : A.IsSymm) (hlo : μ • (1 : Matrix ι ι ℝ) ≤ A) (hhi : A ≤ L • (1 : Matrix ι ι ℝ))
    {s : ι → ℝ} (hs : s ≠ 0) :
    let y : ι → ℝ := A *ᵥ s
    μ * (s ⬝ᵥ s) ≤ y ⬝ᵥ s ∧ y ⬝ᵥ y ≤ L * (y ⬝ᵥ s) ∧
      μ ≤ lbfgsInitScale s y ∧ lbfgsInitScale s y ≤ L := by
  intro y
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA_symm
  have hss_pos : 0 < s ⬝ᵥ s := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := s)).mpr hs
  have hys_ge : μ * (s ⬝ᵥ s) ≤ y ⬝ᵥ s := by
    have hnn := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg s
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hnn
    rw [dotProduct_comm y s]; linarith
  have hys_pos : 0 < y ⬝ᵥ s := (mul_pos hμ hss_pos).trans_le hys_ge
  have heig_bounds : ∀ i : ι, μ ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ L := fun i ↦ by
    let v : ι → ℝ := (hH.eigenvectorBasis i).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at this
      have hsq : ∑ j, (v j) ^ 2 = 1 := by
        have h1 : Real.sqrt (∑ j, ‖v j‖ ^ 2) = 1 := this
        have h2 := congrArg (· ^ 2) h1
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h2
        simpa [Real.norm_eq_abs, sq_abs] using h2
      simpa [dotProduct, sq] using hsq
    have hv_eig : A *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have hlo_v := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v
    have hhi_v := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv_eig, hv_norm, mul_one] at hlo_v hhi_v
    exact ⟨by linarith, by linarith⟩
  let b := hH.eigenvectorBasis
  let sx : EuclideanSpace ℝ ι := WithLp.toLp 2 s
  let yx : EuclideanSpace ℝ ι := WithLp.toLp 2 y
  have hrepr : ∀ i, b.repr yx i = hH.eigenvalues i * b.repr sx i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, yx, sx, y]
    rw [dotProduct_comm, ← hA_symm.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis,
      dotProduct_smul, smul_eq_mul]
  have hys_spec : y ⬝ᵥ s = ∑ i, hH.eigenvalues i * (b.repr sx i) ^ 2 := by
    calc y ⬝ᵥ s = inner ℝ sx yx := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
      _ = inner ℝ (b.repr sx) (b.repr yx) := (b.repr.inner_map_map _ _).symm
      _ = ∑ i, hH.eigenvalues i * (b.repr sx i) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hyy_spec : y ⬝ᵥ y = ∑ i, (hH.eigenvalues i) ^ 2 * (b.repr sx i) ^ 2 := by
    calc y ⬝ᵥ y = ∑ i, (y i) ^ 2 := by simp [dotProduct, sq]
      _ = ‖yx‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq yx).symm
      _ = ‖b.repr yx‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i, (b.repr yx i) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr yx)
      _ = ∑ i, (hH.eigenvalues i) ^ 2 * (b.repr sx i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hrepr i]; ring
  have hyy_le : y ⬝ᵥ y ≤ L * (y ⬝ᵥ s) := by
    rw [hyy_spec, hys_spec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hev := heig_bounds i
    have hev_pos : 0 < hH.eigenvalues i := hμ.trans_le hev.1
    have hsq : hH.eigenvalues i ^ 2 ≤ L * hH.eigenvalues i := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hev.2 hev_pos.le
    calc hH.eigenvalues i ^ 2 * (b.repr sx i) ^ 2
        ≤ (L * hH.eigenvalues i) * (b.repr sx i) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = L * (hH.eigenvalues i * (b.repr sx i) ^ 2) := by ring
  have hyy_ge : μ * (y ⬝ᵥ s) ≤ y ⬝ᵥ y := by
    rw [hyy_spec, hys_spec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hev := heig_bounds i
    have hev_pos : 0 < hH.eigenvalues i := hμ.trans_le hev.1
    have hsq : μ * hH.eigenvalues i ≤ hH.eigenvalues i ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hev.1 hev_pos.le
    calc μ * (hH.eigenvalues i * (b.repr sx i) ^ 2)
        = (μ * hH.eigenvalues i) * (b.repr sx i) ^ 2 := by ring
      _ ≤ hH.eigenvalues i ^ 2 * (b.repr sx i) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  exact ⟨hys_ge, hyy_le,
    (le_div_iff₀ hys_pos).mpr hyy_ge, (div_le_iff₀ hys_pos).mpr hyy_le⟩

end UniformSpectralBounds

/-! ### 4. Shifted Compact L-BFGS, Woodbury Identities, and Outer-Product Assembly -/

section ShiftedWoodbury

variable {ι : Type*} [Fintype ι]

/-- Shifted compact L-BFGS middle matrix `J = (σ₀ - α) • M_m`. -/
def lbfgsShiftedJ (σ₀ α : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (σ₀ - α) • lbfgsCompactM σ₀ s y

/-- Definitional unfolding of `Optimization.lbfgsShiftedJ`. -/
theorem lbfgsShiftedJ_def (σ₀ α : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    lbfgsShiftedJ σ₀ α s y = (σ₀ - α) • lbfgsCompactM σ₀ s y := rfl

section DecidableShifted

variable [DecidableEq ι]

private lemma isUnit_smul_real_iff {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix α α ℝ) : IsUnit (c • A) ↔ IsUnit A := by
  have h1 : c • A = (c • (1 : Matrix α α ℝ)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hcU : IsUnit (c • (1 : Matrix α α ℝ)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩, rfl⟩
  rw [h1, IsUnit.mul_iff]; exact and_iff_right hcU

private lemma inv_smul_real {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix α α ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · let _ : Invertible c := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul (A := A) c ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  · have hcA : ¬ IsUnit (c • A).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_smul_real_iff hc]
    rw [Matrix.nonsing_inv_apply_not_isUnit (c • A) hcA,
      Matrix.nonsing_inv_apply_not_isUnit A (by rwa [← Matrix.isUnit_iff_isUnit_det]), smul_zero]

/-- **Shifted compact L-BFGS factorization**: when `σ₀ ≠ α`,
`lbfgsCompact σ₀ s y - α • 1 = (σ₀ - α) • (1 - U J⁻¹ Uᵀ)` with `J = (σ₀ - α) • M`. -/
theorem lbfgsCompact_sub_smul_one {σ₀ α : ℝ} (hσα : σ₀ ≠ α) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    lbfgsCompact σ₀ s y - α • 1 =
      (σ₀ - α) • (1 - lbfgsCompactU σ₀ s y * (lbfgsShiftedJ σ₀ α s y)⁻¹ *
        (lbfgsCompactU σ₀ s y)ᵀ) := by
  have hne : σ₀ - α ≠ 0 := sub_ne_zero.mpr hσα
  rw [lbfgsCompact_def, lbfgsShiftedJ_def, inv_smul_real hne, smul_sub, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_smul]
  abel

/-- **First shifted Woodbury identity**: for `σ₀ ≠ α`, invertible `M`, and invertible
`B_α = lbfgsCompact σ₀ s y - α • 1`, the capacitance matrix `Uᵀ U - J` is invertible and
`B_α⁻¹ = (σ₀ - α)⁻¹ • (1 - U (Uᵀ U - J)⁻¹ Uᵀ)`. -/
theorem inv_lbfgsCompact_sub_smul_one {σ₀ α : ℝ} (hσα : σ₀ ≠ α) {m : ℕ}
    {s y : Fin m → (ι → ℝ)} (hM : IsUnit (lbfgsCompactM σ₀ s y))
    (hBα : IsUnit (lbfgsCompact σ₀ s y - α • 1)) :
    let U := lbfgsCompactU σ₀ s y
    let J := lbfgsShiftedJ σ₀ α s y
    IsUnit (Uᵀ * U - J) ∧
      (lbfgsCompact σ₀ s y - α • 1)⁻¹ =
        (σ₀ - α)⁻¹ • (1 - U * (Uᵀ * U - J)⁻¹ * Uᵀ) := by
  intro U J
  have hne : σ₀ - α ≠ 0 := sub_ne_zero.mpr hσα
  have hJ : IsUnit J := (isUnit_smul_real_iff hne _).mpr hM
  have hfac : lbfgsCompact σ₀ s y - α • 1 = (σ₀ - α) • (1 + U * (-J⁻¹) * Uᵀ) := by
    rw [lbfgsCompact_sub_smul_one hσα]
    congr 1
    change 1 - U * J⁻¹ * Uᵀ = 1 + U * (-J⁻¹) * Uᵀ
    simp only [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  have hinner : IsUnit ((1 : Matrix ι ι ℝ) + U * (-J⁻¹) * Uᵀ) := by
    rw [hfac, isUnit_smul_real_iff hne] at hBα; exact hBα
  have hA₃ : IsUnit (-J⁻¹) :=
    ((Matrix.isUnit_nonsing_inv_iff).mpr hJ).neg
  have hA₃_inv : (-J⁻¹)⁻¹ = -J := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hJ)]
  have hcap_eq : (-J⁻¹)⁻¹ + Uᵀ * (1 : Matrix ι ι ℝ)⁻¹ * U = Uᵀ * U - J := by
    rw [hA₃_inv, inv_one, Matrix.mul_one, sub_eq_add_neg, add_comm]
  have hcap : IsUnit (Uᵀ * U - J) := by
    rw [← hcap_eq]
    exact (Matrix.isUnit_add_mul_mul_iff U Uᵀ isUnit_one hA₃).mp hinner
  refine ⟨hcap, ?_⟩
  rw [hfac, inv_smul_real hne, Matrix.woodbury_inv_eq_sub_of_isUnit isUnit_one hA₃ hinner,
    hcap_eq, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- **Second shifted Woodbury identity** (`(B_α⁻¹ + D_j)⁻¹`): given `σ₀ ≠ α`, invertible `M`,
invertible `B_α = lbfgsCompact σ₀ s y - α • 1`, and any `D_j` such that
`C_inv := (σ₀ - α)⁻¹ • 1 + D_j` and `B_α⁻¹ + D_j` are invertible (with `C := C_inv⁻¹`),
the capacitance matrix `Uᵀ C U - (σ₀ - α) • (Uᵀ U - J)` is invertible and
`(B_α⁻¹ + D_j)⁻¹ = C - C U (Uᵀ C U - (σ₀ - α) • (Uᵀ U - J))⁻¹ Uᵀ C`. -/
theorem inv_inv_lbfgsCompact_sub_add_diag {σ₀ α : ℝ} (hσα : σ₀ ≠ α) {m : ℕ}
    {s y : Fin m → (ι → ℝ)} (hM : IsUnit (lbfgsCompactM σ₀ s y))
    (hBα : IsUnit (lbfgsCompact σ₀ s y - α • 1)) (D : Matrix ι ι ℝ)
    (hCinv : IsUnit ((σ₀ - α)⁻¹ • (1 : Matrix ι ι ℝ) + D))
    (hsum : IsUnit ((lbfgsCompact σ₀ s y - α • 1)⁻¹ + D)) :
    let U := lbfgsCompactU σ₀ s y
    let J := lbfgsShiftedJ σ₀ α s y
    let C := ((σ₀ - α)⁻¹ • (1 : Matrix ι ι ℝ) + D)⁻¹
    IsUnit (Uᵀ * C * U - (σ₀ - α) • (Uᵀ * U - J)) ∧
      ((lbfgsCompact σ₀ s y - α • 1)⁻¹ + D)⁻¹ =
        C - C * U * (Uᵀ * C * U - (σ₀ - α) • (Uᵀ * U - J))⁻¹ * Uᵀ * C := by
  intro U J C
  have hne : σ₀ - α ≠ 0 := sub_ne_zero.mpr hσα
  obtain ⟨hcap1, hBα_inv⟩ := inv_lbfgsCompact_sub_smul_one hσα hM hBα
  set K := Uᵀ * U - J
  set A₁ := (σ₀ - α)⁻¹ • (1 : Matrix ι ι ℝ) + D
  set A₃ := -(σ₀ - α)⁻¹ • K⁻¹
  have hsplit : (lbfgsCompact σ₀ s y - α • 1)⁻¹ + D = A₁ + U * A₃ * Uᵀ := by
    rw [hBα_inv, smul_sub]
    simp only [A₁, A₃, neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have hA₃_unit : IsUnit A₃ :=
    (isUnit_smul_real_iff (neg_ne_zero.mpr (inv_ne_zero hne)) K⁻¹).mpr
      ((Matrix.isUnit_nonsing_inv_iff).mpr hcap1)
  have hK_inv_inv : (K⁻¹)⁻¹ = K := by
    apply Matrix.inv_eq_right_inv
    exact Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).mp hcap1)
  have hA₃_inv : A₃⁻¹ = -((σ₀ - α) • K) := by
    rw [show A₃ = (-(σ₀ - α)⁻¹) • K⁻¹ from rfl,
      inv_smul_real (neg_ne_zero.mpr (inv_ne_zero hne)), inv_neg, inv_inv, hK_inv_inv, neg_smul]
  have hcap2_eq : A₃⁻¹ + Uᵀ * A₁⁻¹ * U = Uᵀ * C * U - (σ₀ - α) • K := by
    rw [hA₃_inv, sub_eq_add_neg, add_comm]; rfl
  have hcap2 : IsUnit (Uᵀ * C * U - (σ₀ - α) • K) := by
    rw [← hcap2_eq]
    exact (Matrix.isUnit_add_mul_mul_iff U Uᵀ hCinv hA₃_unit).mp (hsplit ▸ hsum)
  refine ⟨hcap2, ?_⟩
  rw [hsplit, Matrix.woodbury_inv_eq_sub_of_isUnit hCinv hA₃_unit (hsplit ▸ hsum), hcap2_eq]

end DecidableShifted

/-- Outer-product assembly for `Sᵀ Y`:
`(lbfgsMatS s)ᵀ * lbfgsMatY y = ∑ i : ι, vecMulVec (fun j ↦ s j i) (fun j ↦ y j i)`. -/
theorem lbfgsMatS_transpose_mul_lbfgsMatY {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    (lbfgsMatS s)ᵀ * lbfgsMatY y =
      ∑ i : ι, Matrix.vecMulVec (fun j ↦ s j i) (fun j ↦ y j i) := by
  ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Outer-product assembly for `Sᵀ S`. -/
theorem lbfgsMatS_transpose_mul_lbfgsMatS {m : ℕ} (s : Fin m → (ι → ℝ)) :
    (lbfgsMatS s)ᵀ * lbfgsMatS s =
      ∑ i : ι, Matrix.vecMulVec (fun j ↦ s j i) (fun j ↦ s j i) := by
  ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Outer-product assembly for `Yᵀ Y`. -/
theorem lbfgsMatY_transpose_mul_lbfgsMatY {m : ℕ} (y : Fin m → (ι → ℝ)) :
    (lbfgsMatY y)ᵀ * lbfgsMatY y =
      ∑ i : ι, Matrix.vecMulVec (fun j ↦ y j i) (fun j ↦ y j i) := by
  ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Weighted diagonal outer-product assembly:
`(lbfgsMatS s)ᵀ * diagonal c * lbfgsMatY y = ∑ i, c i • vecMulVec (s · i) (y · i)`. -/
theorem lbfgsMatS_transpose_mul_diagonal_mul_lbfgsMatY [DecidableEq ι] {m : ℕ}
    (s y : Fin m → (ι → ℝ)) (c : ι → ℝ) :
    (lbfgsMatS s)ᵀ * Matrix.diagonal c * lbfgsMatY y =
      ∑ i : ι, c i • Matrix.vecMulVec (fun j ↦ s j i) (fun j ↦ y j i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, lbfgsMatS_apply, lbfgsMatY_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end ShiftedWoodbury

section MaskWeights

/-- Binary-mask diagonal weight `c_i = ((σ₀ - α)⁻¹ + (if i ∈ I then α⁻¹ else 0))⁻¹` arising from
the shifted L-BFGS proximal active-set diagonal `D_j = diag(α⁻¹ · 1_{i ∈ I})`. -/
noncomputable def lbfgsMaskWeight {ι : Type*} [DecidableEq ι] (σ₀ α : ℝ)
    (I : Finset ι) (i : ι) : ℝ :=
  ((σ₀ - α)⁻¹ + if i ∈ I then α⁻¹ else 0)⁻¹

/-- Definitional unfolding of `Optimization.lbfgsMaskWeight`. -/
theorem lbfgsMaskWeight_def {ι : Type*} [DecidableEq ι] (σ₀ α : ℝ)
    (I : Finset ι) (i : ι) :
    lbfgsMaskWeight σ₀ α I i = ((σ₀ - α)⁻¹ + if i ∈ I then α⁻¹ else 0)⁻¹ := rfl

/-- Closed-form evaluation of `Optimization.lbfgsMaskWeight` on the active mask `I` and on `Iᶜ`. -/
theorem lbfgsMaskWeight_eq_ite {ι : Type*} [DecidableEq ι] {σ₀ α : ℝ} (hσ : σ₀ ≠ 0)
    (hα : α ≠ 0) (hσα : σ₀ ≠ α) (I : Finset ι) (i : ι) :
    lbfgsMaskWeight σ₀ α I i =
      if i ∈ I then α * (σ₀ - α) / σ₀ else σ₀ - α := by
  have hne : σ₀ - α ≠ 0 := sub_ne_zero.mpr hσα
  rw [lbfgsMaskWeight_def]
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    field_simp [hσ, hα, hne]; ring
  · simp only [hi, ↓reduceIte, add_zero, inv_inv]

/-- **Binary-mask split assembly**: splitting `Sᵀ diag(lbfgsMaskWeight σ₀ α I) Y` into the full sum
weighted by `σ₀ - α` minus the active-set `I` correction weighted by `(σ₀ - α)² / σ₀`. -/
theorem lbfgsMatS_transpose_mul_diagonal_mask_mul_lbfgsMatY {ι : Type*} [Fintype ι]
    [DecidableEq ι] {σ₀ α : ℝ} (hσ : σ₀ ≠ 0) (hα : α ≠ 0) (hσα : σ₀ ≠ α) {m : ℕ}
    (s y : Fin m → (ι → ℝ)) (I : Finset ι) :
    (lbfgsMatS s)ᵀ * Matrix.diagonal (lbfgsMaskWeight σ₀ α I) * lbfgsMatY y =
      (σ₀ - α) • ((lbfgsMatS s)ᵀ * lbfgsMatY y) -
        ((σ₀ - α) ^ 2 / σ₀) •
          ∑ i ∈ I, Matrix.vecMulVec (fun j ↦ s j i) (fun j ↦ y j i) := by
  rw [lbfgsMatS_transpose_mul_diagonal_mul_lbfgsMatY, lbfgsMatS_transpose_mul_lbfgsMatY,
    Finset.smul_sum, Finset.smul_sum]
  ext a b
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, lbfgsMaskWeight_eq_ite hσ hα hσα]
  rw [← Finset.sum_add_sum_compl I (fun i ↦ (if i ∈ I then α * (σ₀ - α) / σ₀ else σ₀ - α) *
        (s a i * y b i)),
    ← Finset.sum_add_sum_compl I (fun i ↦ (σ₀ - α) * (s a i * y b i))]
  have h1 : ∑ i ∈ I, (if i ∈ I then α * (σ₀ - α) / σ₀ else σ₀ - α) * (s a i * y b i) =
      ∑ i ∈ I, (α * (σ₀ - α) / σ₀) * (s a i * y b i) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have h2 : ∑ i ∈ Iᶜ, (if i ∈ I then α * (σ₀ - α) / σ₀ else σ₀ - α) * (s a i * y b i) =
      ∑ i ∈ Iᶜ, (σ₀ - α) * (s a i * y b i) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
  rw [h1, h2]
  have hdiff :
      ∑ i ∈ I, (σ₀ - α) * (s a i * y b i) - ∑ i ∈ I, (σ₀ - α) ^ 2 / σ₀ * (s a i * y b i) =
        ∑ i ∈ I, (α * (σ₀ - α) / σ₀) * (s a i * y b i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσ]; ring
  linarith

end MaskWeights

/-! ### 5. Concrete `Fin 2` Witness -/

section ConcreteWitness

/-- **Concrete `Fin 2`, `m = 1` L-BFGS witness**: with `σ₀ = 2`, `s 0 = ![1, 0]`, `y 0 = ![3, 0]`,
`μ = 1`, `L = 3`, and shift `α = 1`, the recursive and compact L-BFGS matrices both equal
`diag(3, 2)`, which is positive definite, satisfies the Byrd–Hansen–Nocedal–Singer Loewner bounds
with `m₁ = 1 / 81` and `m₂ = 9`, and satisfies the shifted Woodbury identity with exact inverse
`(B - 1)⁻¹ = diag(1 / 2, 1)`. -/
theorem exists_finTwo_lbfgs_witness :
    let s : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
    let y : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![3, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := lbfgsPrimal 2 s y
    B = Matrix.diagonal ![3, 2] ∧
      lbfgsCompact 2 s y = B ∧
      B.PosDef ∧
      (1 / 81 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B ∧
      B ≤ (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (lbfgsCompact 2 s y - (1 : ℝ) • 1)⁻¹ = Matrix.diagonal ![1 / 2, 1] ∧
      (lbfgsCompact 2 s y - (1 : ℝ) • 1)⁻¹ =
        (2 - (1 : ℝ))⁻¹ •
          (1 - lbfgsCompactU 2 s y *
            ((lbfgsCompactU 2 s y)ᵀ * lbfgsCompactU 2 s y - lbfgsShiftedJ 2 1 s y)⁻¹ *
            (lbfgsCompactU 2 s y)ᵀ) := by
  intro s y B
  have hs : ∀ j : Fin 1, s j ≠ 0 := fun _ h0 ↦ by have h := congr_fun h0 0; simp [s] at h
  have hss : ∀ j : Fin 1, s j ⬝ᵥ s j = 1 := fun _ ↦ by
    simp [s, dotProduct, Fin.sum_univ_two]
  have hys : ∀ j : Fin 1, y j ⬝ᵥ s j = 3 := fun _ ↦ by
    norm_num [s, y, dotProduct, Fin.sum_univ_two]
  have hyy : ∀ j : Fin 1, y j ⬝ᵥ y j = 9 := fun _ ↦ by
    norm_num [y, dotProduct, Fin.sum_univ_two]
  have hys_pos : ∀ j : Fin 1, 0 < y j ⬝ᵥ s j := fun j ↦ by rw [hys j]; norm_num
  have hB_eq : B = Matrix.diagonal ![3, 2] := by
    change bfgsUpdate ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![1, 0] ![3, 0] =
      Matrix.diagonal ![3, 2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bfgsUpdate_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hcomp : lbfgsCompact 2 s y = B :=
    lbfgsCompact_eq_lbfgsPrimal (by norm_num) hs hys_pos
  have hpd : B.PosDef := posDef_lbfgsPrimal (by norm_num) hs hys_pos
  have hbounds := lbfgsPrimal_loewner_bounds (μ := 1) (σ₀ := 2) (L := 3) (s := s) (y := y)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs
    (fun j ↦ by rw [hss j, hys j]; norm_num)
    (fun j ↦ by rw [hyy j, hys j]; norm_num)
  have hlo : (1 / 81 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B := by
    have h := hbounds.2.2.1
    change ((1 : ℝ) ^ (Fintype.card (Fin 2) + 1) /
      (((Fintype.card (Fin 2) : ℝ) + (1 : ℕ)) * 3) ^ (Fintype.card (Fin 2) + 1 - 1)) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B at h
    rw [Fintype.card_fin] at h
    norm_num at h
    exact h
  have hhi : B ≤ (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := hbounds.2.2.2
    change B ≤ (((Fintype.card (Fin 2) : ℝ) + (1 : ℕ)) * 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ) at h
    rw [Fintype.card_fin] at h
    norm_num at h
    exact h
  have hsub : lbfgsCompact 2 s y - (1 : ℝ) • 1 = Matrix.diagonal ![2, 1] := by
    rw [hcomp, hB_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hsub_inv : (lbfgsCompact 2 s y - (1 : ℝ) • 1)⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
    rw [hsub]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hsub_unit : IsUnit (lbfgsCompact 2 s y - (1 : ℝ) • 1) := by
    rw [hsub]
    exact (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num).isUnit
  have hM_unit : IsUnit (lbfgsCompactM 2 s y) :=
    isUnit_lbfgsCompactM (by norm_num) hs hys_pos
  have hwood := (inv_lbfgsCompact_sub_smul_one (σ₀ := 2) (α := 1) (by norm_num)
    hM_unit hsub_unit).2
  exact ⟨hB_eq, hcomp, hpd, hlo, hhi, hsub_inv, hwood⟩

end ConcreteWitness

end Optimization
