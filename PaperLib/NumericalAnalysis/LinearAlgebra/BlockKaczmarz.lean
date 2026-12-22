module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Regularized Block Kaczmarz Iteration and Accumulated-Error Theory

Over `RCLike` scalar fields (`ℝ` and `ℂ`), this module develops the block-row regularized
Kaczmarz iterative solver for consistent or noisy block linear systems `blocks j *ᵥ q = p j`
(`j : ι`, with finite linearly ordered block index `ι`):

1. **Block-row regularized Kaczmarz iteration (`Matrix.kaczmarzStack`, `Matrix.kaczmarzBlockStep`,
   `Matrix.kaczmarzCycleSweep`, `Matrix.kaczmarzIter`)**: stacks the block equations into
   `A : Matrix (Σ j, m j) n 𝕜`, defines the per-block Tikhonov-regularized projection update
   `q ↦ q + A_jᴴ *ᵥ ((γ I + A_j A_jᴴ)⁻¹ *ᵥ (p_j - A_j *ᵥ q))`, and bundles full cyclic sweeps
   in sorted `ι`-order (specializing to `Fin.foldl` over `Fin M`).
2. **Preconditioned splitting representation (`Matrix.kaczmarzDiag`, `Matrix.kaczmarzStrictLower`,
   `Matrix.kaczmarzPrecondInv`, `Matrix.kaczmarzStepMat`, `Matrix.kaczmarzErrorOp`,
   `Matrix.kaczmarzCycleSweep_eq`)**: decomposes `(γ : 𝕜) • 1 + A * Aᴴ = D_γ + L + Lᴴ`, proves
   positive definiteness of `D_γ` and invertibility of `D_γ + L` for `0 < γ`, and establishes the
   fixed-point affine equivalence `kaczmarzCycleSweep blocks γ p q₀ = B_γ *ᵥ q₀ + Aᴴ *ᵥ (M_γ *ᵥ p)`.
3. **Contractivity on `range Aᴴ` and accumulated data-error bounds (`Matrix.kaczmarzRangeProj`,
   `Matrix.kaczmarzProjErrorOp`, `Matrix.kaczmarzNormOp`)**: proves `B_γᴴ * B_γ = 1 - R_γᴴ * R_γ`
   for `R_γ = D_{2γ}^{1/2} * M_γ * A`, shows `0 ≤ σ_γ ≤ 1` and exact projected operator norm
   `‖B̃_γ‖ = √(1 - σ_γ^2)` when `A ≠ 0` (where `σ_γ = R_γ.minPosSingularValue`), and derives the
   geometric-sum accumulated perturbation bound on `e^k = q̃_γ^k - q_γ^k` together with linear
   (`2 ≤ k ≤ 2 σ_γ⁻²`) and saturated (`0 < σ_γ`) regimes.
4. **Domain-authentic and hypothesis-sharpness witnesses**: constructs a two-block full-row-rank
   non-diagonal system over `ℝ` (`m = 2`, distinct non-orthogonal rows) witnessing `0 < σ_γ < 1`
   and `‖B̃_γ‖ = √(1 - σ_γ^2) ∈ (0, 1)`, alongside negative witnesses showing failure of
   invertibility at `γ = 0` and breakdown of `‖B̃_γ‖ = √(1 - σ_γ^2)` when `A = 0`.

## Main declarations

- `Matrix.kaczmarzStack`, `Matrix.kaczmarzBlockStep`, `Matrix.kaczmarzListSweep`,
  `Matrix.kaczmarzCycleSweep`, `Matrix.kaczmarzIter`: block stacking and regularized Kaczmarz
  updates.
- `Matrix.kaczmarzDiag`, `Matrix.kaczmarzStrictLower`, `Matrix.kaczmarzPrecondInv`,
  `Matrix.kaczmarzStepMat`, `Matrix.kaczmarzErrorOp`, `Matrix.kaczmarzRangeProj`,
  `Matrix.kaczmarzProjErrorOp`, `Matrix.kaczmarzNormOp`: splitting operators and projected error
  propagator.
- `Matrix.posDef_kaczmarzDiag`, `Matrix.isUnit_kaczmarzDiag_add_kaczmarzStrictLower`,
  `Matrix.kaczmarzCycleSweep_eq`, `Matrix.kaczmarzIter_sub_eq`: well-posedness and affine iteration
  equivalence.
- `Matrix.minPosSingularValue_kaczmarzNormOp_le_one`, `Matrix.l2_opNorm_kaczmarzProjErrorOp_eq`,
  `Matrix.norm_kaczmarzIter_sub_le`, `Matrix.norm_kaczmarzIter_sub_le_saturating`,
  `Matrix.norm_kaczmarzIter_sub_le_linear`: spectral norm equality and accumulated-error bounds.
- `Matrix.exists_kaczmarz_two_block_contraction_fin_two`, `Matrix.not_isUnit_kaczmarz_zero_gamma`,
  `Matrix.l2_opNorm_kaczmarzProjErrorOp_zero_stack`: non-vacuity and sharpness witnesses.

## References

* Peijun Li, Ying Liang, Yuliang Wang, *A data-assisted two-stage method for the inverse random
  source problem*, arXiv:2303.16953 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

/-! ### 1. Stacked Block System and Regularized Block Kaczmarz Sweeps -/

section StackAndSweep

variable {𝕜 ι n : Type*} {m : ι → Type*}

/-- Stacks a family of row-block matrices `blocks j : Matrix (m j) n 𝕜` into a single matrix over
the dependent sum row index `Σ j, m j`. -/
def kaczmarzStack (blocks : ∀ j : ι, Matrix (m j) n 𝕜) : Matrix (Σ j, m j) n 𝕜 :=
  Matrix.of fun r c ↦ blocks r.1 r.2 c

/-- Definitional formula for `Matrix.kaczmarzStack`. -/
theorem kaczmarzStack_def (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    kaczmarzStack blocks = Matrix.of fun r c ↦ blocks r.1 r.2 c := rfl

/-- Entry evaluation of `Matrix.kaczmarzStack`. -/
@[simp, grind =]
theorem kaczmarzStack_apply (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (j : ι) (r : m j) (c : n) :
    kaczmarzStack blocks ⟨j, r⟩ c = blocks j r c := rfl

/-- Stacking the zero block family yields the zero matrix. -/
@[simp, grind =]
theorem kaczmarzStack_zero [Zero 𝕜] :
    kaczmarzStack (0 : ∀ j : ι, Matrix (m j) n 𝕜) = 0 := rfl

/-- A matrix formed by `Matrix.kaczmarzStack` vanishes iff every block vanishes. -/
theorem kaczmarzStack_eq_zero_iff [Zero 𝕜] {blocks : ∀ j : ι, Matrix (m j) n 𝕜} :
    kaczmarzStack blocks = 0 ↔ ∀ j, blocks j = 0 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · ext r c
    simpa using congrFun (congrFun h ⟨j, r⟩) c
  · ext ⟨j, r⟩ c
    simp [h j]

/-- Action of `kaczmarzStack blocks` on a vector `q : n → 𝕜` block by block. -/
@[simp]
theorem kaczmarzStack_mulVec [Fintype n] [NonUnitalNonAssocSemiring 𝕜]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (q : n → 𝕜) (j : ι) (r : m j) :
    (kaczmarzStack blocks *ᵥ q) ⟨j, r⟩ = (blocks j *ᵥ q) r := rfl

/-- Action of `(kaczmarzStack blocks)ᴴ` decomposes as the sum of conjugate-transposed block
actions. -/
theorem kaczmarzStack_conjTranspose_mulVec [Fintype ι] [∀ j, Fintype (m j)]
    [NonUnitalNonAssocSemiring 𝕜] [Star 𝕜]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (u : (Σ j, m j) → 𝕜) :
    (kaczmarzStack blocks)ᴴ *ᵥ u = ∑ j : ι, (blocks j)ᴴ *ᵥ (fun r ↦ u ⟨j, r⟩) := by
  ext c
  simp only [mulVec, dotProduct, Finset.sum_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    conjTranspose_apply, kaczmarzStack_apply]

/-- Block entry formula for the Gram matrix `A * Aᴴ` of `A = kaczmarzStack blocks`. -/
theorem kaczmarzStack_mul_conjTranspose_apply [Fintype n] [NonUnitalNonAssocSemiring 𝕜] [Star 𝕜]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (i j : ι) (r : m i) (s : m j) :
    (kaczmarzStack blocks * (kaczmarzStack blocks)ᴴ) ⟨i, r⟩ ⟨j, s⟩ =
      (blocks i * (blocks j)ᴴ) r s := by
  simp [Matrix.mul_apply, conjTranspose_apply]

variable [RCLike 𝕜] [Fintype n]

/-- Single regularized Kaczmarz projection step for block `A : Matrix p n 𝕜` at regularization
parameter `γ : ℝ` and target slice `pVec : p → 𝕜`:
`q + Aᴴ *ᵥ (((γ : 𝕜) • 1 + A * Aᴴ)⁻¹ *ᵥ (pVec - A *ᵥ q))`. -/
noncomputable def kaczmarzBlockStep {p : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix p n 𝕜) (γ : ℝ) (pVec : p → 𝕜) (q : n → 𝕜) : n → 𝕜 :=
  q + Aᴴ *ᵥ (((γ : 𝕜) • 1 + A * Aᴴ)⁻¹ *ᵥ (pVec - A *ᵥ q))

/-- Definitional formula for `Matrix.kaczmarzBlockStep`. -/
theorem kaczmarzBlockStep_def {p : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix p n 𝕜) (γ : ℝ) (pVec : p → 𝕜) (q : n → 𝕜) :
    kaczmarzBlockStep A γ pVec q =
      q + Aᴴ *ᵥ (((γ : 𝕜) • 1 + A * Aᴴ)⁻¹ *ᵥ (pVec - A *ᵥ q)) := rfl

/-- Applying `kaczmarzBlockStep` along an explicit block visitation list `order : List ι`. -/
noncomputable def kaczmarzListSweep [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜)
    (order : List ι) (q₀ : n → 𝕜) : n → 𝕜 :=
  order.foldl (fun q j ↦ kaczmarzBlockStep (blocks j) γ (p j) q) q₀

/-- Definitional formula for `Matrix.kaczmarzListSweep`. -/
theorem kaczmarzListSweep_def [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜)
    (order : List ι) (q₀ : n → 𝕜) :
    kaczmarzListSweep blocks γ p order q₀ =
      order.foldl (fun q j ↦ kaczmarzBlockStep (blocks j) γ (p j) q) q₀ := rfl

@[simp, grind =]
theorem kaczmarzListSweep_nil [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜) :
    kaczmarzListSweep blocks γ p [] q₀ = q₀ := rfl

@[simp, grind =]
theorem kaczmarzListSweep_concat [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜)
    (order : List ι) (j : ι) (q₀ : n → 𝕜) :
    kaczmarzListSweep blocks γ p (order ++ [j]) q₀ =
      kaczmarzBlockStep (blocks j) γ (p j) (kaczmarzListSweep blocks γ p order q₀) := by
  simp [kaczmarzListSweep_def]

/-- One full cyclic sweep of the regularized block Kaczmarz method in ascending index order on
`(Finset.univ : Finset ι).sort (· ≤ ·)`. -/
noncomputable def kaczmarzCycleSweep [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜)
    (q₀ : n → 𝕜) : n → 𝕜 :=
  kaczmarzListSweep blocks γ p (Finset.univ.sort (· ≤ ·)) q₀

/-- Definitional formula for `Matrix.kaczmarzCycleSweep`. -/
theorem kaczmarzCycleSweep_def [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜)
    (q₀ : n → 𝕜) :
    kaczmarzCycleSweep blocks γ p q₀ =
      kaczmarzListSweep blocks γ p (Finset.univ.sort (· ≤ ·)) q₀ := rfl

private lemma foldl_finRange_eq_fin_foldl {α : Type*} :
    ∀ (M : ℕ) (f : α → Fin M → α) (x : α),
      (List.finRange M).foldl f x = Fin.foldl M f x
  | 0, _, _ => rfl
  | M + 1, f, x => by
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map, Fin.foldl_succ]
    exact foldl_finRange_eq_fin_foldl M (fun y j ↦ f y j.succ) (f x 0)

/-- On `Fin M`, `kaczmarzCycleSweep` coincides with `Fin.foldl` from `0` to `M - 1`. -/
theorem kaczmarzCycleSweep_fin_eq_foldl {M : ℕ} {mFin : Fin M → Type*}
    [∀ j, Fintype (mFin j)] [∀ j, DecidableEq (mFin j)]
    (blocks : ∀ j : Fin M, Matrix (mFin j) n 𝕜) (γ : ℝ) (p : ∀ j : Fin M, mFin j → 𝕜)
    (q₀ : n → 𝕜) :
    kaczmarzCycleSweep blocks γ p q₀ =
      Fin.foldl M (fun q j ↦ kaczmarzBlockStep (blocks j) γ (p j) q) q₀ := by
  rw [kaczmarzCycleSweep_def, kaczmarzListSweep_def, Fin.sort_univ M, foldl_finRange_eq_fin_foldl]

/-- Iterates the full cyclic sweep `kaczmarzCycleSweep` starting from `q₀`. -/
noncomputable def kaczmarzIter [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜)
    (q₀ : n → 𝕜) : ℕ → (n → 𝕜)
  | 0 => q₀
  | k + 1 => kaczmarzCycleSweep blocks γ p (kaczmarzIter blocks γ p q₀ k)

/-- At step `0`, `kaczmarzIter` evaluates to the initial vector `q₀`. -/
@[simp, grind =]
theorem kaczmarzIter_zero [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜) :
    kaczmarzIter blocks γ p q₀ 0 = q₀ := rfl

/-- Recurrence relation `q^{k+1} = kaczmarzCycleSweep blocks γ p q^k`. -/
@[simp, grind =]
theorem kaczmarzIter_succ [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (p : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜)
    (k : ℕ) :
    kaczmarzIter blocks γ p q₀ (k + 1) =
      kaczmarzCycleSweep blocks γ p (kaczmarzIter blocks γ p q₀ k) := rfl

end StackAndSweep

/-! ### 2. Block Splitting Preconditioner, Error Operator, and Sweep Equivalence -/

section SplittingDefs

variable {𝕜 ι n : Type*} {m : ι → Type*} [RCLike 𝕜] [Fintype n]

/-- The block-diagonal regularized Gram matrix
`D_γ = blockDiagonal' (fun j ↦ (γ : 𝕜) • 1 + blocks j * (blocks j)ᴴ)`. -/
noncomputable def kaczmarzDiag [DecidableEq ι] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    Matrix (Σ j, m j) (Σ j, m j) 𝕜 :=
  Matrix.blockDiagonal' fun j ↦ (γ : 𝕜) • 1 + blocks j * (blocks j)ᴴ

/-- Definitional formula for `Matrix.kaczmarzDiag`. -/
theorem kaczmarzDiag_def [DecidableEq ι] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzDiag blocks γ =
      Matrix.blockDiagonal' fun j ↦ (γ : 𝕜) • 1 + blocks j * (blocks j)ᴴ := rfl

/-- The strictly block-lower part `L = blockLowerPart Sigma.fst (A * Aᴴ)` of `A * Aᴴ`. -/
def kaczmarzStrictLower [LinearOrder ι] (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    Matrix (Σ j, m j) (Σ j, m j) 𝕜 :=
  blockLowerPart Sigma.fst (kaczmarzStack blocks * (kaczmarzStack blocks)ᴴ)

/-- Definitional formula for `Matrix.kaczmarzStrictLower`. -/
theorem kaczmarzStrictLower_def [LinearOrder ι] (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    kaczmarzStrictLower blocks =
      blockLowerPart Sigma.fst (kaczmarzStack blocks * (kaczmarzStack blocks)ᴴ) := rfl

/-- The lower-triangular block Kaczmarz preconditioner inverse `M_γ = (D_γ + L)⁻¹`. -/
noncomputable def kaczmarzPrecondInv [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    Matrix (Σ j, m j) (Σ j, m j) 𝕜 :=
  (kaczmarzDiag blocks γ + kaczmarzStrictLower blocks)⁻¹

/-- Definitional formula for `Matrix.kaczmarzPrecondInv`. -/
theorem kaczmarzPrecondInv_def [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzPrecondInv blocks γ =
      (kaczmarzDiag blocks γ + kaczmarzStrictLower blocks)⁻¹ := rfl

/-- The Kaczmarz step operator `Q_γ = Aᴴ * M_γ * A`. -/
noncomputable def kaczmarzStepMat [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    Matrix n n 𝕜 :=
  (kaczmarzStack blocks)ᴴ * kaczmarzPrecondInv blocks γ * kaczmarzStack blocks

/-- Definitional formula for `Matrix.kaczmarzStepMat`. -/
theorem kaczmarzStepMat_def [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzStepMat blocks γ =
      (kaczmarzStack blocks)ᴴ * kaczmarzPrecondInv blocks γ * kaczmarzStack blocks := rfl

/-- The full-sweep error propagation matrix `B_γ = 1 - Q_γ`. -/
noncomputable def kaczmarzErrorOp [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [DecidableEq n]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    Matrix n n 𝕜 :=
  1 - kaczmarzStepMat blocks γ

/-- Definitional formula for `Matrix.kaczmarzErrorOp`. -/
theorem kaczmarzErrorOp_def [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [DecidableEq n]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzErrorOp blocks γ = 1 - kaczmarzStepMat blocks γ := rfl

/-- Orthogonal projection `P = 1 - A.nullSpaceProj = A.pinv * A` onto `range Aᴴ = (ker A)ᗮ`. -/
noncomputable def kaczmarzRangeProj [Fintype ι] [∀ j, Fintype (m j)] [DecidableEq n]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    Matrix n n 𝕜 :=
  1 - (kaczmarzStack blocks).nullSpaceProj

/-- Definitional formula for `Matrix.kaczmarzRangeProj`. -/
theorem kaczmarzRangeProj_def [Fintype ι] [∀ j, Fintype (m j)] [DecidableEq n]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    kaczmarzRangeProj blocks = 1 - (kaczmarzStack blocks).nullSpaceProj := rfl

/-- The projected error propagator `B̃_γ = B_γ * P`. -/
noncomputable def kaczmarzProjErrorOp [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [DecidableEq n]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    Matrix n n 𝕜 :=
  kaczmarzErrorOp blocks γ * kaczmarzRangeProj blocks

/-- Definitional formula for `Matrix.kaczmarzProjErrorOp`. -/
theorem kaczmarzProjErrorOp_def [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [DecidableEq n]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzProjErrorOp blocks γ = kaczmarzErrorOp blocks γ * kaczmarzRangeProj blocks := rfl

/-- The energy-norm contraction factor operator `R_γ = D_{2γ}^{1/2} * M_γ * A`. -/
noncomputable def kaczmarzNormOp [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    Matrix (Σ j, m j) n 𝕜 :=
  CFC.sqrt (kaczmarzDiag blocks (2 * γ)) * kaczmarzPrecondInv blocks γ * kaczmarzStack blocks

/-- Definitional formula for `Matrix.kaczmarzNormOp`. -/
theorem kaczmarzNormOp_def [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzNormOp blocks γ =
      CFC.sqrt (kaczmarzDiag blocks (2 * γ)) *
        kaczmarzPrecondInv blocks γ * kaczmarzStack blocks := rfl

end SplittingDefs

section SplittingAlgebra

variable {𝕜 ι n : Type*} {m : ι → Type*} [RCLike 𝕜] [Fintype n]

/-- Shifting the regularization parameter from `γ` to `2 * γ` adds `(γ : 𝕜) • 1` to
`kaczmarzDiag`. -/
theorem kaczmarzDiag_two_mul [DecidableEq ι] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzDiag blocks (2 * γ) = kaczmarzDiag blocks γ + (γ : 𝕜) • 1 := by
  classical
  ext ⟨i, r⟩ ⟨j, s⟩
  rcases eq_or_ne i j with rfl | hij
  · simp only [kaczmarzDiag_def, Matrix.blockDiagonal'_apply_eq, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    split_ifs <;> push_cast <;> ring
  · have hne : (⟨i, r⟩ : Σ k, m k) ≠ ⟨j, s⟩ := by simp [hij]
    simp [kaczmarzDiag_def, Matrix.blockDiagonal'_apply_ne, hij, Matrix.one_apply_ne hne]

/-- Hermitian splitting of the regularized Gram matrix:
`D_γ + L + Lᴴ = (γ : 𝕜) • 1 + A * Aᴴ`. -/
theorem kaczmarzDiag_add_strictLower_add_conjTranspose [LinearOrder ι] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzDiag blocks γ + kaczmarzStrictLower blocks + (kaczmarzStrictLower blocks)ᴴ =
      (γ : 𝕜) • 1 + kaczmarzStack blocks * (kaczmarzStack blocks)ᴴ := by
  classical
  set A := kaczmarzStack blocks
  have hAA : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  have hdiag : kaczmarzDiag blocks γ =
      (γ : 𝕜) • 1 + (A * Aᴴ).blockDiagonalPart Sigma.fst := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rcases eq_or_ne i j with rfl | hij
    · simp only [kaczmarzDiag_def, Matrix.blockDiagonal'_apply_eq, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, blockDiagonalPart_apply, smul_eq_mul, A,
        kaczmarzStack_mul_conjTranspose_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and, ↓reduceIte]
    · have hne : (⟨i, r⟩ : Σ k, m k) ≠ ⟨j, s⟩ := by simp [hij]
      simp [kaczmarzDiag_def, Matrix.blockDiagonal'_apply_ne, hij, Matrix.one_apply_ne hne,
        blockDiagonalPart_apply]
  have hlow : kaczmarzStrictLower blocks = blockLowerPart Sigma.fst (A * Aᴴ) := rfl
  have hupper : (kaczmarzStrictLower blocks)ᴴ = blockUpperPart Sigma.fst (A * Aᴴ) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    simp only [conjTranspose_apply, kaczmarzStrictLower_def, blockLowerPart_apply,
      blockUpperPart_apply]
    split_ifs with hlt
    · simpa [conjTranspose_apply] using congrFun (congrFun hAA.eq ⟨i, r⟩) ⟨j, s⟩
    · simp
  rw [hdiag, hupper, hlow]
  have htri := blockLowerPart_add_blockDiagonalPart_add_blockUpperPart Sigma.fst (A * Aᴴ)
  rw [show ((γ : 𝕜) • 1 + (A * Aᴴ).blockDiagonalPart Sigma.fst) +
        blockLowerPart Sigma.fst (A * Aᴴ) + blockUpperPart Sigma.fst (A * Aᴴ) =
      (γ : 𝕜) • 1 + (blockLowerPart Sigma.fst (A * Aᴴ) + (A * Aᴴ).blockDiagonalPart Sigma.fst +
        blockUpperPart Sigma.fst (A * Aᴴ)) by abel, htri]

/-- For `0 < γ`, the block-diagonal matrix `kaczmarzDiag blocks γ` is Hermitian positive
definite. -/
theorem posDef_kaczmarzDiag [Finite ι] [DecidableEq ι] [∀ j, Finite (m j)]
    [∀ j, DecidableEq (m j)] (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ) :
    (kaczmarzDiag blocks γ).PosDef := by
  classical
  have := Fintype.ofFinite ι
  have := fun j ↦ Fintype.ofFinite (m j)
  have hH : (kaczmarzDiag blocks γ).IsHermitian := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rcases eq_or_ne i j with rfl | hij
    · simp only [conjTranspose_apply, kaczmarzDiag_def, Matrix.blockDiagonal'_apply_eq]
      have hHi :
          ((γ : 𝕜) • (1 : Matrix (m i) (m i) 𝕜) + blocks i * (blocks i)ᴴ).IsHermitian := by
        rw [add_comm]
        exact (posDef_self_mul_conjTranspose_add_smul_one (blocks i) hγ).isHermitian
      simpa [conjTranspose_apply] using congrFun (congrFun hHi.eq r) s
    · simp [conjTranspose_apply, kaczmarzDiag_def, Matrix.blockDiagonal'_apply_ne, hij, hij.symm]
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hdot : star x ⬝ᵥ (kaczmarzDiag blocks γ *ᵥ x) =
      ∑ j : ι, star (fun r ↦ x ⟨j, r⟩) ⬝ᵥ
        (((γ : 𝕜) • (1 : Matrix (m j) (m j) 𝕜) + blocks j * (blocks j)ᴴ) *ᵥ
          (fun r ↦ x ⟨j, r⟩)) := by
    simp only [dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.mul_sum,
      kaczmarzDiag_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_eq_single j]
    · simp
    · intro k hk
      exact Finset.sum_eq_zero fun s _ ↦ by
        simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm]
  rw [hdot]
  obtain ⟨⟨j₀, r₀⟩, hjr⟩ := Function.ne_iff.mp hx
  have hj₀_ne : (fun r ↦ x ⟨j₀, r⟩) ≠ 0 := fun h0 ↦ hjr (congrFun h0 r₀)
  have hterm_pos : ∀ j : ι, 0 ≤ star (fun r ↦ x ⟨j, r⟩) ⬝ᵥ
      (((γ : 𝕜) • (1 : Matrix (m j) (m j) 𝕜) + blocks j * (blocks j)ᴴ) *ᵥ
        (fun r ↦ x ⟨j, r⟩)) := fun j ↦ by
    have hpd : ((γ : 𝕜) • (1 : Matrix (m j) (m j) 𝕜) + blocks j * (blocks j)ᴴ).PosDef := by
      rw [add_comm]
      exact posDef_self_mul_conjTranspose_add_smul_one (blocks j) hγ
    exact hpd.posSemidef.dotProduct_mulVec_nonneg _
  have hj₀_pos : 0 < star (fun r ↦ x ⟨j₀, r⟩) ⬝ᵥ
      (((γ : 𝕜) • (1 : Matrix (m j₀) (m j₀) 𝕜) + blocks j₀ * (blocks j₀)ᴴ) *ᵥ
        (fun r ↦ x ⟨j₀, r⟩)) := by
    have hpd : ((γ : 𝕜) • (1 : Matrix (m j₀) (m j₀) 𝕜) + blocks j₀ * (blocks j₀)ᴴ).PosDef := by
      rw [add_comm]
      exact posDef_self_mul_conjTranspose_add_smul_one (blocks j₀) hγ
    exact hpd.dotProduct_mulVec_pos hj₀_ne
  exact Finset.sum_pos' (fun j _ ↦ hterm_pos j) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩

private lemma kaczmarzDiag_add_strictLower_mulVec [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) (y : (Σ j, m j) → 𝕜) (i : ι) (r : m i) :
    ((kaczmarzDiag blocks γ + kaczmarzStrictLower blocks) *ᵥ y) ⟨i, r⟩ =
      (((γ : 𝕜) • (1 : Matrix (m i) (m i) 𝕜) + blocks i * (blocks i)ᴴ) *ᵥ
        (fun s ↦ y ⟨i, s⟩)) r +
      ∑ j ∈ Finset.univ.filter (· < i),
        ((blocks i * (blocks j)ᴴ) *ᵥ (fun s ↦ y ⟨j, s⟩)) r := by
  rw [Matrix.add_mulVec, Pi.add_apply]
  congr 1
  · simp only [mulVec, dotProduct, kaczmarzDiag_def, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro k hk
      exact Finset.sum_eq_zero fun s _ ↦ by
        simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm]
  · simp only [mulVec, dotProduct, kaczmarzStrictLower_def, ← Finset.univ_sigma_univ,
      Finset.sum_sigma, blockLowerPart_apply, kaczmarzStack_mul_conjTranspose_apply]
    have hite (j : ι) :
        (∑ s : m j, (if j < i then (blocks i * (blocks j)ᴴ) r s else 0) * y ⟨j, s⟩) =
          if j < i then ((blocks i * (blocks j)ᴴ) *ᵥ (fun s ↦ y ⟨j, s⟩)) r else 0 := by
      split_ifs
      · rfl
      · simp
    simp_rw [hite]
    rw [← Finset.sum_filter]
    rfl

/-- For `0 < γ`, the lower-triangular block operator `D_γ + L` is invertible (`IsUnit`). -/
theorem isUnit_kaczmarzDiag_add_kaczmarzStrictLower [Fintype ι] [LinearOrder ι]
    [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (kaczmarzDiag blocks γ + kaczmarzStrictLower blocks) := by
  let M := kaczmarzDiag blocks γ + kaczmarzStrictLower blocks
  have hinj : ∀ y : (Σ j, m j) → 𝕜, M *ᵥ y = 0 → y = 0 := by
    intro y hy
    have hy_blk : ∀ i : ι, (fun r : m i ↦ y ⟨i, r⟩) = 0 := by
      intro i
      refine @WellFoundedLT.induction ι _ _ (fun j ↦ (fun r : m j ↦ y ⟨j, r⟩) = 0) i
        fun j ih ↦ ?_
      have hj0 : (fun r ↦ (M *ᵥ y) ⟨j, r⟩) = 0 := funext fun r ↦ congrFun hy ⟨j, r⟩
      have hrow : (fun r ↦ (M *ᵥ y) ⟨j, r⟩) =
          ((γ : 𝕜) • (1 : Matrix (m j) (m j) 𝕜) + blocks j * (blocks j)ᴴ) *ᵥ
            (fun r ↦ y ⟨j, r⟩) := by
        ext r
        rw [kaczmarzDiag_add_strictLower_mulVec]
        have hsum0 : ∑ k ∈ Finset.univ.filter (· < j),
            ((blocks j * (blocks k)ᴴ) *ᵥ (fun s ↦ y ⟨k, s⟩)) r = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          rw [ih k hk.2, mulVec_zero, Pi.zero_apply]
        rw [hsum0, add_zero]
      have hmul0 : ((γ : 𝕜) • (1 : Matrix (m j) (m j) 𝕜) + blocks j * (blocks j)ᴴ) *ᵥ
          (fun r ↦ y ⟨j, r⟩) = 0 := by
        rw [← hrow]; exact hj0
      have hpd : ((γ : 𝕜) • (1 : Matrix (m j) (m j) 𝕜) + blocks j * (blocks j)ᴴ).PosDef := by
        rw [add_comm]
        exact posDef_self_mul_conjTranspose_add_smul_one (blocks j) hγ
      rw [← one_mulVec (fun r ↦ y ⟨j, r⟩),
        ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
        ← mulVec_mulVec, hmul0, mulVec_zero]
    ext ⟨j, r⟩
    exact congrFun (hy_blk j) r
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rw [← Matrix.det_mulVecLin] at hdet
  obtain ⟨y, hyker, hyne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hyker
  exact hyne (hinj y hyker)

section RangeProj

variable [Fintype ι] [∀ j, Fintype (m j)] [DecidableEq n]

/-- `kaczmarzRangeProj blocks` fixes `(kaczmarzStack blocks)ᴴ` on the left: `P * Aᴴ = Aᴴ`. -/
@[simp]
theorem kaczmarzRangeProj_mul_conjTranspose (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    kaczmarzRangeProj blocks * (kaczmarzStack blocks)ᴴ = (kaczmarzStack blocks)ᴴ := by
  rw [kaczmarzRangeProj_def, Matrix.sub_mul, Matrix.one_mul, nullSpaceProj_mul_conjTranspose,
    sub_zero]

/-- `kaczmarzRangeProj blocks` fixes `kaczmarzStack blocks` on the right: `A * P = A`. -/
@[simp]
theorem kaczmarzStack_mul_rangeProj (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    kaczmarzStack blocks * kaczmarzRangeProj blocks = kaczmarzStack blocks := by
  rw [kaczmarzRangeProj_def, Matrix.mul_sub, Matrix.mul_one, mul_nullSpaceProj_eq_zero, sub_zero]

/-- `kaczmarzRangeProj blocks` is Hermitian. -/
theorem isHermitian_kaczmarzRangeProj (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    (kaczmarzRangeProj blocks).IsHermitian := by
  rw [kaczmarzRangeProj_def]
  exact isHermitian_one.sub (isHermitian_nullSpaceProj _)

/-- `kaczmarzRangeProj blocks` is idempotent: `P * P = P`. -/
@[simp]
theorem kaczmarzRangeProj_mul_self (blocks : ∀ j : ι, Matrix (m j) n 𝕜) :
    kaczmarzRangeProj blocks * kaczmarzRangeProj blocks = kaczmarzRangeProj blocks := by
  rw [kaczmarzRangeProj_def]
  calc (1 - (kaczmarzStack blocks).nullSpaceProj) * (1 - (kaczmarzStack blocks).nullSpaceProj)
      = (1 - (kaczmarzStack blocks).nullSpaceProj) -
          (1 - (kaczmarzStack blocks).nullSpaceProj) * (kaczmarzStack blocks).nullSpaceProj := by
          rw [Matrix.mul_sub, Matrix.mul_one]
    _ = (1 - (kaczmarzStack blocks).nullSpaceProj) -
          ((kaczmarzStack blocks).nullSpaceProj -
            (kaczmarzStack blocks).nullSpaceProj * (kaczmarzStack blocks).nullSpaceProj) := by
          rw [Matrix.sub_mul, Matrix.one_mul]
    _ = 1 - (kaczmarzStack blocks).nullSpaceProj := by
          rw [nullSpaceProj_mul_self]
          abel

end RangeProj

section SplittingEquiv

variable [Fintype ι] [LinearOrder ι] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  [DecidableEq n]

/-- **Affine splitting equivalence of one regularized block Kaczmarz sweep**:
`kaczmarzCycleSweep blocks γ p q₀ = B_γ *ᵥ q₀ + Aᴴ *ᵥ (M_γ *ᵥ pStack)` for `0 < γ`. -/
theorem kaczmarzCycleSweep_eq (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (p : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜) :
    kaczmarzCycleSweep blocks γ p q₀ =
      kaczmarzErrorOp blocks γ *ᵥ q₀ +
        (kaczmarzStack blocks)ᴴ *ᵥ (kaczmarzPrecondInv blocks γ *ᵥ (fun r ↦ p r.1 r.2)) := by
  classical
  let A := kaczmarzStack blocks
  let M := kaczmarzDiag blocks γ + kaczmarzStrictLower blocks
  let pStack : (Σ j, m j) → 𝕜 := fun r ↦ p r.1 r.2
  let y : (Σ j, m j) → 𝕜 := kaczmarzPrecondInv blocks γ *ᵥ (pStack - A *ᵥ q₀)
  have hunit : IsUnit M := isUnit_kaczmarzDiag_add_kaczmarzStrictLower blocks hγ
  have hMy : M *ᵥ y = pStack - A *ᵥ q₀ := by
    dsimp [y, kaczmarzPrecondInv, M]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
      one_mulVec]
  have hstep : ∀ (a : ι),
      kaczmarzBlockStep (blocks a) γ (p a)
          (q₀ + ∑ j ∈ Finset.univ.filter (· < a), (blocks j)ᴴ *ᵥ (fun s ↦ y ⟨j, s⟩)) =
        q₀ + ∑ j ∈ insert a (Finset.univ.filter (· < a)),
          (blocks j)ᴴ *ᵥ (fun s ↦ y ⟨j, s⟩) := by
    intro a
    have ha_row : (fun r : m a ↦ (M *ᵥ y) ⟨a, r⟩) =
        fun r ↦ p a r - (blocks a *ᵥ q₀) r := by
      ext r
      simpa [pStack, A] using congrFun hMy ⟨a, r⟩
    have hD_eq : ((γ : 𝕜) • (1 : Matrix (m a) (m a) 𝕜) + blocks a * (blocks a)ᴴ) *ᵥ
        (fun s ↦ y ⟨a, s⟩) =
        p a - blocks a *ᵥ
          (q₀ + ∑ j ∈ Finset.univ.filter (· < a), (blocks j)ᴴ *ᵥ (fun s ↦ y ⟨j, s⟩)) := by
      ext r
      have h1 := congrFun ha_row r
      rw [kaczmarzDiag_add_strictLower_mulVec] at h1
      have hsum_eq : ∑ j ∈ Finset.univ.filter (· < a),
            ((blocks a * (blocks j)ᴴ) *ᵥ (fun s ↦ y ⟨j, s⟩)) r =
          (blocks a *ᵥ ∑ j ∈ Finset.univ.filter (· < a),
            (blocks j)ᴴ *ᵥ (fun s ↦ y ⟨j, s⟩)) r := by
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_mulVec]
      rw [hsum_eq] at h1
      rw [Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]
      linear_combination h1
    have hpd : ((γ : 𝕜) • (1 : Matrix (m a) (m a) 𝕜) + blocks a * (blocks a)ᴴ).PosDef := by
      rw [add_comm]
      exact posDef_self_mul_conjTranspose_add_smul_one (blocks a) hγ
    have hy_a : (fun s ↦ y ⟨a, s⟩) =
        ((γ : 𝕜) • (1 : Matrix (m a) (m a) 𝕜) + blocks a * (blocks a)ᴴ)⁻¹ *ᵥ
          (p a - blocks a *ᵥ
            (q₀ + ∑ j ∈ Finset.univ.filter (· < a), (blocks j)ᴴ *ᵥ (fun s ↦ y ⟨j, s⟩))) := by
      rw [← hD_eq, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), one_mulVec]
    rw [kaczmarzBlockStep_def, ← hy_a]
    have ha_not : a ∉ Finset.univ.filter (· < a) := by simp
    rw [Finset.sum_insert ha_not]
    abel
  have hfold : ∀ (l : List ι) (S : Finset ι),
      (∀ x : ι, x ∈ S ∨ x ∈ l) →
      (∀ s ∈ S, ∀ b ∈ l, s < b) →
      l.Pairwise (· < ·) →
      kaczmarzListSweep blocks γ p l (q₀ + ∑ j ∈ S, (blocks j)ᴴ *ᵥ (fun s ↦ y ⟨j, s⟩)) =
        q₀ + ∑ j ∈ S ∪ l.toFinset, (blocks j)ᴴ *ᵥ (fun s ↦ y ⟨j, s⟩) := by
    intro l
    induction l with
    | nil =>
      intro S _ _ _
      simp
    | cons a t ih =>
      intro S hcov hlt hpw
      rw [List.pairwise_cons] at hpw
      have hS_eq : S = Finset.univ.filter (· < a) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hx ↦ hlt x hx a List.mem_cons_self, fun hxa ↦ ?_⟩
        rcases hcov x with hxS | hxt
        · exact hxS
        · simp only [List.mem_cons] at hxt
          rcases hxt with rfl | hxt'
          · exact (lt_irrefl x hxa).elim
          · exact ((hxa.trans (hpw.1 x hxt')).ne rfl).elim
      have ih_app := ih (insert a S)
        (fun x ↦ by
          rcases hcov x with hxS | hxcons
          · exact Or.inl (Finset.mem_insert_of_mem hxS)
          · rcases List.mem_cons.mp hxcons with rfl | hxt
            · exact Or.inl (Finset.mem_insert_self _ S)
            · exact Or.inr hxt)
        (fun s hs b hb ↦ by
          rcases Finset.mem_insert.mp hs with rfl | hsS
          · exact hpw.1 b hb
          · exact hlt s hsS b (List.mem_cons_of_mem a hb))
        hpw.2
      rw [kaczmarzListSweep_def, List.foldl_cons, ← kaczmarzListSweep_def]
      rw [hS_eq, hstep a, ← hS_eq, ih_app]
      congr 2
      ext x
      simp [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
  have hmain := hfold (Finset.univ.sort (· ≤ ·)) ∅
    (fun x ↦ Or.inr ((Finset.mem_sort (α := ι) (· ≤ ·)).mpr (Finset.mem_univ x)))
    (fun _ hx ↦ (Finset.notMem_empty _ hx).elim)
    (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort Finset.univ))
  rw [Finset.empty_union, Finset.sort_toFinset, Finset.sum_empty, add_zero] at hmain
  rw [kaczmarzCycleSweep_def, hmain, ← kaczmarzStack_conjTranspose_mulVec]
  dsimp only [y, A, pStack]
  have hq₀ : (kaczmarzStack blocks)ᴴ *ᵥ
      (kaczmarzPrecondInv blocks γ *ᵥ -(kaczmarzStack blocks *ᵥ q₀)) =
      -((kaczmarzStack blocks)ᴴ * kaczmarzPrecondInv blocks γ * kaczmarzStack blocks) *ᵥ q₀ := by
    rw [mulVec_neg, mulVec_neg, neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [sub_eq_add_neg, mulVec_add, mulVec_add, hq₀, kaczmarzErrorOp_def, kaczmarzStepMat_def,
    sub_mulVec, one_mulVec, neg_mulVec]
  abel

/-- `kaczmarzRangeProj` commutes with `kaczmarzErrorOp`, yielding `B̃_γ = P * B_γ = B_γ * P`. -/
theorem kaczmarzRangeProj_mul_kaczmarzErrorOp (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ) :
    kaczmarzRangeProj blocks * kaczmarzErrorOp blocks γ = kaczmarzProjErrorOp blocks γ := by
  have hPQ : kaczmarzRangeProj blocks * kaczmarzStepMat blocks γ =
      kaczmarzStepMat blocks γ * kaczmarzRangeProj blocks := by
    rw [kaczmarzStepMat_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      kaczmarzRangeProj_mul_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, kaczmarzStack_mul_rangeProj, ← Matrix.mul_assoc]
  rw [kaczmarzProjErrorOp_def, kaczmarzErrorOp_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, hPQ]

/-- `(B_γ ^ i) * Aᴴ = (B̃_γ ^ i) * Aᴴ` for every `i : ℕ`. -/
theorem kaczmarzErrorOp_pow_mul_conjTranspose (blocks : ∀ j : ι, Matrix (m j) n 𝕜) (γ : ℝ)
    (i : ℕ) :
    kaczmarzErrorOp blocks γ ^ i * (kaczmarzStack blocks)ᴴ =
      kaczmarzProjErrorOp blocks γ ^ i * (kaczmarzStack blocks)ᴴ := by
  have hpow : ∀ j : ℕ,
      kaczmarzProjErrorOp blocks γ ^ (j + 1) =
        kaczmarzErrorOp blocks γ ^ (j + 1) * kaczmarzRangeProj blocks := by
    intro j
    induction j with
    | zero => simp [kaczmarzProjErrorOp_def]
    | succ j ih =>
      calc kaczmarzProjErrorOp blocks γ ^ (j + 1 + 1)
          = kaczmarzProjErrorOp blocks γ ^ (j + 1) * kaczmarzProjErrorOp blocks γ := by
              rw [pow_succ]
        _ = (kaczmarzErrorOp blocks γ ^ (j + 1) * kaczmarzRangeProj blocks) *
              (kaczmarzErrorOp blocks γ * kaczmarzRangeProj blocks) := by
              rw [ih, kaczmarzProjErrorOp_def]
        _ = kaczmarzErrorOp blocks γ ^ (j + 1) *
              (kaczmarzRangeProj blocks * kaczmarzErrorOp blocks γ) *
              kaczmarzRangeProj blocks := by simp only [Matrix.mul_assoc]
        _ = kaczmarzErrorOp blocks γ ^ (j + 1) * kaczmarzErrorOp blocks γ *
              kaczmarzRangeProj blocks * kaczmarzRangeProj blocks := by
              rw [kaczmarzRangeProj_mul_kaczmarzErrorOp, kaczmarzProjErrorOp_def]
              simp only [Matrix.mul_assoc]
        _ = kaczmarzErrorOp blocks γ ^ (j + 1 + 1) * kaczmarzRangeProj blocks := by
              simp only [pow_succ, Matrix.mul_assoc, kaczmarzRangeProj_mul_self]
  cases i with
  | zero => simp
  | succ j =>
    rw [hpow j, Matrix.mul_assoc, kaczmarzRangeProj_mul_conjTranspose]

/-- Accumulated difference formula using `kaczmarzErrorOp`:
`q̃^k - q^k = ∑ i < k, B_γ ^ i *ᵥ (Aᴴ *ᵥ (M_γ *ᵥ (p₁ - p₂)))`. -/
theorem kaczmarzIter_sub_eq_errorOp (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (p₁ p₂ : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜) (k : ℕ) :
    kaczmarzIter blocks γ p₁ q₀ k - kaczmarzIter blocks γ p₂ q₀ k =
      ∑ i ∈ Finset.range k,
        (kaczmarzErrorOp blocks γ ^ i) *ᵥ
          ((kaczmarzStack blocks)ᴴ *ᵥ
            (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2 - p₂ r.1 r.2)) := by
  set d := (kaczmarzStack blocks)ᴴ *ᵥ
    (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2 - p₂ r.1 r.2)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kaczmarzIter_succ, kaczmarzIter_succ,
      kaczmarzCycleSweep_eq blocks hγ p₁, kaczmarzCycleSweep_eq blocks hγ p₂]
    have hdiff_d : (kaczmarzStack blocks)ᴴ *ᵥ (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2) -
        (kaczmarzStack blocks)ᴴ *ᵥ (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₂ r.1 r.2) = d := by
      dsimp [d]
      rw [← mulVec_sub, ← mulVec_sub]
      rfl
    calc
      kaczmarzErrorOp blocks γ *ᵥ kaczmarzIter blocks γ p₁ q₀ k +
            (kaczmarzStack blocks)ᴴ *ᵥ (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2) -
          (kaczmarzErrorOp blocks γ *ᵥ kaczmarzIter blocks γ p₂ q₀ k +
            (kaczmarzStack blocks)ᴴ *ᵥ (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₂ r.1 r.2))
          = kaczmarzErrorOp blocks γ *ᵥ
              (kaczmarzIter blocks γ p₁ q₀ k - kaczmarzIter blocks γ p₂ q₀ k) + d := by
              rw [mulVec_sub, ← hdiff_d]; abel
      _ = kaczmarzErrorOp blocks γ *ᵥ (∑ i ∈ Finset.range k, (kaczmarzErrorOp blocks γ ^ i) *ᵥ d) +
            d := by rw [ih]
      _ = (∑ i ∈ Finset.range k, (kaczmarzErrorOp blocks γ ^ (i + 1)) *ᵥ d) +
            (kaczmarzErrorOp blocks γ ^ 0) *ᵥ d := by
              rw [mulVec_sum, pow_zero, one_mulVec]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mulVec_mulVec, ← pow_succ']
      _ = ∑ i ∈ Finset.range (k + 1), (kaczmarzErrorOp blocks γ ^ i) *ᵥ d := by
              rw [Finset.sum_range_succ']

/-- Accumulated difference formula projected onto `range Aᴴ`:
`q̃^k - q^k = ∑ i < k, B̃_γ ^ i *ᵥ (Aᴴ *ᵥ (M_γ *ᵥ (p₁ - p₂)))`. -/
theorem kaczmarzIter_sub_eq (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (p₁ p₂ : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜) (k : ℕ) :
    kaczmarzIter blocks γ p₁ q₀ k - kaczmarzIter blocks γ p₂ q₀ k =
      ∑ i ∈ Finset.range k,
        (kaczmarzProjErrorOp blocks γ ^ i) *ᵥ
          ((kaczmarzStack blocks)ᴴ *ᵥ
            (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2 - p₂ r.1 r.2)) := by
  rw [kaczmarzIter_sub_eq_errorOp blocks hγ p₁ p₂ q₀ k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_mulVec, kaczmarzErrorOp_pow_mul_conjTranspose, ← Matrix.mulVec_mulVec]

end SplittingEquiv

end SplittingAlgebra

/-! ### 3. Spectral Norm Identity and Accumulated Data-Error Bounds -/

section SpectralNormAndBounds

variable {𝕜 ι n : Type*} {m : ι → Type*} [RCLike 𝕜] [Fintype ι] [LinearOrder ι]
  [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [Fintype n] [DecidableEq n]

/-- Invertibility equivalence `ker R_γ = ker A` on Euclidean space for `0 < γ`. -/
theorem ker_kaczmarzNormOp (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ) :
    LinearMap.ker (kaczmarzNormOp blocks γ).toEuclideanLin =
      LinearMap.ker (kaczmarzStack blocks).toEuclideanLin := by
  have hD₂ : (kaczmarzDiag blocks (2 * γ)).PosDef := posDef_kaczmarzDiag blocks (by linarith)
  have hsqrt_unit : IsUnit (CFC.sqrt (kaczmarzDiag blocks (2 * γ))) :=
    hD₂.isStrictlyPositive.isUnit_cfcSqrt _
  have hM_unit : IsUnit (kaczmarzPrecondInv blocks γ) :=
    Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_kaczmarzDiag_add_kaczmarzStrictLower blocks hγ)
  have hprod_unit : IsUnit (CFC.sqrt (kaczmarzDiag blocks (2 * γ)) * kaczmarzPrecondInv blocks γ) :=
    hsqrt_unit.mul hM_unit
  ext x
  simp only [LinearMap.mem_ker, kaczmarzNormOp_def]
  constructor
  · intro hx
    have hx' : (CFC.sqrt (kaczmarzDiag blocks (2 * γ)) * kaczmarzPrecondInv blocks γ) *ᵥ
        ((kaczmarzStack blocks).mulVec x.ofLp) = 0 := by
      have h1 := congrArg WithLp.ofLp hx
      simpa [toEuclideanLin, toLpLin_apply, mulVec_mulVec, Matrix.mul_assoc] using h1
    have hmul : (kaczmarzStack blocks).mulVec x.ofLp = 0 := by
      rw [← one_mulVec ((kaczmarzStack blocks).mulVec x.ofLp),
        ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hprod_unit),
        ← mulVec_mulVec, hx', mulVec_zero]
    exact WithLp.ofLp_injective 2 (by simpa [toEuclideanLin, toLpLin_apply] using hmul)
  · intro hx
    have hx' : (kaczmarzStack blocks).mulVec x.ofLp = 0 := by
      simpa [toEuclideanLin, toLpLin_apply] using congrArg WithLp.ofLp hx
    have hmul : (CFC.sqrt (kaczmarzDiag blocks (2 * γ)) * kaczmarzPrecondInv blocks γ *
        kaczmarzStack blocks) *ᵥ x.ofLp = 0 := by
      rw [← mulVec_mulVec, hx', mulVec_zero]
    exact WithLp.ofLp_injective 2
      (by simpa [toEuclideanLin, toLpLin_apply, Matrix.mul_assoc] using hmul)

omit [DecidableEq n] in
private lemma kaczmarzNormOp_eq_zero_iff (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ}
    (hγ : 0 < γ) :
    kaczmarzNormOp blocks γ = 0 ↔ kaczmarzStack blocks = 0 := by
  classical
  have hker := ker_kaczmarzNormOp blocks hγ
  constructor
  · intro hR
    rw [hR, map_zero, LinearMap.ker_zero] at hker
    have hA_top : (kaczmarzStack blocks).toEuclideanLin = 0 :=
      LinearMap.ker_eq_top.mp hker.symm
    exact (Matrix.toEuclideanLin (m := Σ j, m j) (n := n) (𝕜 := 𝕜)).injective
      (by simpa using hA_top)
  · intro hA
    rw [kaczmarzNormOp_def, hA, Matrix.mul_zero]

/-- Gram identity for the full sweep error operator:
`B_γᴴ * B_γ = 1 - R_γᴴ * R_γ` whenever `0 < γ`. -/
theorem kaczmarzErrorOp_conjTranspose_mul_self
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ) :
    (kaczmarzErrorOp blocks γ)ᴴ * kaczmarzErrorOp blocks γ =
      1 - (kaczmarzNormOp blocks γ)ᴴ * kaczmarzNormOp blocks γ := by
  set A := kaczmarzStack blocks
  set D := kaczmarzDiag blocks γ
  set D₂ := kaczmarzDiag blocks (2 * γ)
  set L := kaczmarzStrictLower blocks
  set M := kaczmarzPrecondInv blocks γ
  set Q := kaczmarzStepMat blocks γ
  set B := kaczmarzErrorOp blocks γ
  set R := kaczmarzNormOp blocks γ
  have hunit : IsUnit (D + L) := isUnit_kaczmarzDiag_add_kaczmarzStrictLower blocks hγ
  have hdet : IsUnit (D + L).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hDL_mul_M : (D + L) * M = 1 := Matrix.mul_nonsing_inv _ hdet
  have hM_conj_DL_conj : Mᴴ * (D + L)ᴴ = 1 := by
    have := congrArg conjTranspose hDL_mul_M
    simpa [Matrix.conjTranspose_mul] using this
  have hD_herm : D.IsHermitian := (posDef_kaczmarzDiag blocks hγ).isHermitian
  have hD₂_psd : D₂.PosSemidef := (posDef_kaczmarzDiag blocks (by linarith)).posSemidef
  have hsqrt_herm : (CFC.sqrt D₂).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D₂)).isHermitian
  have hsqrt_sq : CFC.sqrt D₂ * CFC.sqrt D₂ = D₂ := CFC.sqrt_mul_sqrt_self D₂ hD₂_psd.nonneg
  have hR_gram : Rᴴ * R = Aᴴ * Mᴴ * D₂ * M * A := by
    dsimp only [R]
    rw [kaczmarzNormOp_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hsqrt_herm.eq]
    calc (Aᴴ * (Mᴴ * CFC.sqrt D₂)) * (CFC.sqrt D₂ * M * A)
        = Aᴴ * Mᴴ * (CFC.sqrt D₂ * CFC.sqrt D₂) * M * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * Mᴴ * D₂ * M * A := by rw [hsqrt_sq]
  have hAA : A * Aᴴ = (D + L) + (D + L)ᴴ - D₂ := by
    have h1 : D + L + Lᴴ = (γ : 𝕜) • 1 + A * Aᴴ :=
      kaczmarzDiag_add_strictLower_add_conjTranspose blocks γ
    have h2 : D₂ = D + (γ : 𝕜) • 1 := kaczmarzDiag_two_mul blocks γ
    calc A * Aᴴ
        = ((γ : 𝕜) • 1 + A * Aᴴ) - (γ : 𝕜) • 1 := (add_sub_cancel_left _ _).symm
      _ = (D + L + Lᴴ) - (γ : 𝕜) • 1 := by rw [← h1]
      _ = (D + L) + (D + L)ᴴ - D₂ := by
          rw [Matrix.conjTranspose_add, hD_herm.eq, h2]
          abel
  have hQ_gram : Qᴴ * Q = Qᴴ + Q - Rᴴ * R := by
    have hQ_conj : Qᴴ = Aᴴ * Mᴴ * A := by
      dsimp only [Q]
      rw [kaczmarzStepMat_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hQ_val : Q = Aᴴ * M * A := kaczmarzStepMat_def blocks γ
    calc Qᴴ * Q
        = (Aᴴ * Mᴴ * A) * (Aᴴ * M * A) := by rw [hQ_conj, hQ_val]
      _ = Aᴴ * Mᴴ * (A * Aᴴ) * M * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * Mᴴ * ((D + L) + (D + L)ᴴ - D₂) * M * A := by rw [hAA]
      _ = Aᴴ * (Mᴴ * ((D + L) * M)) * A + Aᴴ * ((Mᴴ * (D + L)ᴴ) * M) * A -
            (Aᴴ * Mᴴ * D₂ * M * A) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc]
      _ = Qᴴ + Q - Rᴴ * R := by
          rw [hDL_mul_M, hM_conj_DL_conj, Matrix.mul_one, Matrix.one_mul, ← hR_gram, ← hQ_conj,
            ← hQ_val]
  calc Bᴴ * B
      = (1 - Q)ᴴ * (1 - Q) := rfl
    _ = (1 - Qᴴ) * (1 - Q) := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    _ = 1 - Qᴴ - Q + Qᴴ * Q := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
    _ = 1 - Rᴴ * R := by rw [hQ_gram]; abel

/-- Gram identity for the projected error propagator:
`B̃_γᴴ * B̃_γ = P - R_γᴴ * R_γ` whenever `0 < γ`. -/
theorem kaczmarzProjErrorOp_conjTranspose_mul_self
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ) :
    (kaczmarzProjErrorOp blocks γ)ᴴ * kaczmarzProjErrorOp blocks γ =
      kaczmarzRangeProj blocks - (kaczmarzNormOp blocks γ)ᴴ * kaczmarzNormOp blocks γ := by
  set P := kaczmarzRangeProj blocks
  set B := kaczmarzErrorOp blocks γ
  set R := kaczmarzNormOp blocks γ
  have hPherm : Pᴴ = P := (isHermitian_kaczmarzRangeProj blocks).eq
  have hRP : R * P = R := by
    dsimp only [R, P]
    rw [kaczmarzNormOp_def, Matrix.mul_assoc, Matrix.mul_assoc, kaczmarzStack_mul_rangeProj,
      ← Matrix.mul_assoc]
  have hPRh : P * Rᴴ = Rᴴ := by
    have := congrArg conjTranspose hRP
    simpa [Matrix.conjTranspose_mul, hPherm] using this
  calc (B * P)ᴴ * (B * P)
      = Pᴴ * (Bᴴ * B) * P := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = P * (1 - Rᴴ * R) * P := by
        rw [hPherm, kaczmarzErrorOp_conjTranspose_mul_self blocks hγ]
    _ = P * P - P * Rᴴ * R * P := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
    _ = P - Rᴴ * R := by
        rw [kaczmarzRangeProj_mul_self, hPRh, Matrix.mul_assoc, hRP]

private lemma norm_sq_kaczmarzErrorOp_add_normOp (blocks : ∀ j : ι, Matrix (m j) n 𝕜)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace 𝕜 n) :
    ‖(kaczmarzErrorOp blocks γ).toEuclideanLin x‖ ^ 2 +
        ‖(kaczmarzNormOp blocks γ).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hB : ‖(kaczmarzErrorOp blocks γ).toEuclideanLin x‖ ^ 2 =
      RCLike.re ⟪x, ((kaczmarzErrorOp blocks γ)ᴴ *
        kaczmarzErrorOp blocks γ).toEuclideanLin x⟫_𝕜 := by
    have h1 := (kaczmarzErrorOp blocks γ).inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      inner_self_eq_norm_sq_to_K] at h1
    have hre := congrArg (RCLike.re (K := 𝕜)) h1
    simpa only [toEuclideanLin, ← RCLike.ofReal_pow, RCLike.ofReal_re] using hre
  have hR : ‖(kaczmarzNormOp blocks γ).toEuclideanLin x‖ ^ 2 =
      RCLike.re ⟪x, ((kaczmarzNormOp blocks γ)ᴴ * kaczmarzNormOp blocks γ).toEuclideanLin x⟫_𝕜 := by
    have h1 := (kaczmarzNormOp blocks γ).inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      inner_self_eq_norm_sq_to_K] at h1
    have hre := congrArg (RCLike.re (K := 𝕜)) h1
    simpa only [toEuclideanLin, ← RCLike.ofReal_pow, RCLike.ofReal_re] using hre
  rw [hB, hR, ← map_add, ← inner_add_right, ← LinearMap.add_apply, ← map_add,
    kaczmarzErrorOp_conjTranspose_mul_self blocks hγ, sub_add_cancel]
  simp [toEuclideanLin, toLpLin_one, inner_self_eq_norm_sq_to_K]

/-- Always `R_γ.minPosSingularValue ≤ 1` when `0 < γ`. -/
theorem minPosSingularValue_kaczmarzNormOp_le_one
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ) :
    (kaczmarzNormOp blocks γ).minPosSingularValue ≤ 1 := by
  set R := kaczmarzNormOp blocks γ
  rcases eq_or_ne R 0 with hR0 | hRne
  · rw [hR0, minPosSingularValue_zero]; norm_num
  · have hrank_pos : 0 < R.rank := by
      have hpos := R.minPosSingularValue_pos_iff.mpr hRne
      rw [minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
        ← R.rank_eq_finrank_range_toEuclideanLin] at hpos
      omega
    have hrank_le : R.rank ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
      rw [R.rank_eq_finrank_range_toEuclideanLin]
      exact R.toEuclideanLin.finrank_range_le
    let idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨R.rank - 1, by omega⟩
    let v := R.toEuclideanLin.rightSingularBasis idx
    have hv_norm : ‖v‖ = 1 := R.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hRv : ‖R.toEuclideanLin v‖ = R.minPosSingularValue := by
      rw [R.toEuclideanLin.norm_apply_rightSingularBasis, minPosSingularValue_def]
    have hsq := norm_sq_kaczmarzErrorOp_add_normOp blocks hγ v
    rw [hv_norm, one_pow, hRv] at hsq
    have hσ_sq : R.minPosSingularValue ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖(kaczmarzErrorOp blocks γ).toEuclideanLin v‖]
    nlinarith [R.minPosSingularValue_nonneg]

/-- **Exact spectral norm of the projected Kaczmarz error propagator**:
when `0 < γ` and `kaczmarzStack blocks ≠ 0`, `‖B̃_γ‖ = √(1 - σ_γ^2)` where
`σ_γ = (kaczmarzNormOp blocks γ).minPosSingularValue ∈ (0, 1]`. -/
theorem l2_opNorm_kaczmarzProjErrorOp_eq
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (hA : kaczmarzStack blocks ≠ 0) :
    ‖kaczmarzProjErrorOp blocks γ‖ =
      √(1 - (kaczmarzNormOp blocks γ).minPosSingularValue ^ 2) := by
  set A := kaczmarzStack blocks
  set P := kaczmarzRangeProj blocks
  set Btilde := kaczmarzProjErrorOp blocks γ
  set R := kaczmarzNormOp blocks γ
  set σ := R.minPosSingularValue
  have hRne : R ≠ 0 := mt (kaczmarzNormOp_eq_zero_iff blocks hγ).mp hA
  have hσ_pos : 0 < σ := R.minPosSingularValue_pos_iff.mpr hRne
  have hσ_le : σ ≤ 1 := minPosSingularValue_kaczmarzNormOp_le_one blocks hγ
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hBtilde_sq : ∀ x : EuclideanSpace 𝕜 n,
      ‖Btilde.toEuclideanLin x‖ ^ 2 = ‖P.toEuclideanLin x‖ ^ 2 - ‖R.toEuclideanLin x‖ ^ 2 := by
    intro x
    have h1 := Btilde.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      inner_self_eq_norm_sq_to_K] at h1
    have hP1 := P.inner_toEuclideanLin_toEuclideanLin 1 x
    have hP_id : Pᴴ * P = P := by
      rw [(isHermitian_kaczmarzRangeProj blocks).eq, kaczmarzRangeProj_mul_self]
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hP_id,
      inner_self_eq_norm_sq_to_K] at hP1
    have hR1 := R.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      inner_self_eq_norm_sq_to_K] at hR1
    have h2 : ((Btildeᴴ * Btilde).toEuclideanLin x) =
        P.toEuclideanLin x - (Rᴴ * R).toEuclideanLin x := by
      rw [kaczmarzProjErrorOp_conjTranspose_mul_self blocks hγ, map_sub, LinearMap.sub_apply]
    have hinner : ⟪x, (Btildeᴴ * Btilde).toEuclideanLin x⟫_𝕜 =
        ⟪x, P.toEuclideanLin x⟫_𝕜 - ⟪x, (Rᴴ * R).toEuclideanLin x⟫_𝕜 := by
      rw [h2, inner_sub_right]
    rw [← h1, ← hP1, ← hR1] at hinner
    have hre := congrArg (RCLike.re (K := 𝕜)) hinner
    simpa only [map_sub, ← RCLike.ofReal_pow, RCLike.ofReal_re] using hre
  have hP_orth_norm : ∀ x : EuclideanSpace 𝕜 n,
      P.toEuclideanLin x ∈ (LinearMap.ker R.toEuclideanLin)ᗮ ∧ ‖P.toEuclideanLin x‖ ≤ ‖x‖ := by
    intro x
    have hN_proj := A.toEuclideanLin_nullSpaceProj_eq_starProjection_ker
    have hx_split : x = A.nullSpaceProj.toEuclideanLin x + P.toEuclideanLin x := by
      dsimp only [P, A]
      rw [kaczmarzRangeProj_def, map_sub, LinearMap.sub_apply]
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      abel
    have hP_mem_orth : P.toEuclideanLin x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      have hPz : P.toEuclideanLin z = 0 := by
        dsimp only [P]
        rw [kaczmarzRangeProj_def, map_sub, LinearMap.sub_apply, hN_proj]
        simp only [ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff.mpr hz,
          toEuclideanLin, toLpLin_one, LinearMap.id_apply, sub_self]
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        (isHermitian_kaczmarzRangeProj blocks).eq, hPz, inner_zero_left]
    have hR_mem_orth : P.toEuclideanLin x ∈ (LinearMap.ker R.toEuclideanLin)ᗮ := by
      rwa [ker_kaczmarzNormOp blocks hγ]
    have hNP_orth : ⟪A.nullSpaceProj.toEuclideanLin x, P.toEuclideanLin x⟫_𝕜 = 0 := by
      have hN_mem : A.nullSpaceProj.toEuclideanLin x ∈ LinearMap.ker A.toEuclideanLin := by
        rw [hN_proj]
        exact (LinearMap.ker A.toEuclideanLin).starProjection_apply_mem x
      exact ((Submodule.mem_orthogonal _ _).mp hP_mem_orth) _ hN_mem
    have hpyth : ‖x‖ ^ 2 = ‖A.nullSpaceProj.toEuclideanLin x‖ ^ 2 + ‖P.toEuclideanLin x‖ ^ 2 := by
      conv_lhs => rw [hx_split]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hNP_orth, ← sq, ← sq]
    have hP_le : ‖P.toEuclideanLin x‖ ≤ ‖x‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by nlinarith [sq_nonneg ‖A.nullSpaceProj.toEuclideanLin x‖])
    exact ⟨hR_mem_orth, hP_le⟩
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    obtain ⟨hy_orth, hy_le⟩ := hP_orth_norm x
    have hRP_eq : R.toEuclideanLin (P.toEuclideanLin x) = R.toEuclideanLin x := by
      have hRP : R * P = R := by
        dsimp only [R, P]
        rw [kaczmarzNormOp_def, Matrix.mul_assoc, Matrix.mul_assoc, kaczmarzStack_mul_rangeProj,
          ← Matrix.mul_assoc]
      rw [← LinearMap.comp_apply, toEuclideanLin, ← toLpLin_mul_same, hRP]
    have hcoerc := R.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker hy_orth
    rw [hRP_eq] at hcoerc
    have hsq_le : ‖Btilde.toEuclideanLin x‖ ^ 2 ≤ (1 - σ ^ 2) * ‖x‖ ^ 2 := by
      rw [hBtilde_sq x]
      calc ‖P.toEuclideanLin x‖ ^ 2 - ‖R.toEuclideanLin x‖ ^ 2
          ≤ (1 - σ ^ 2) * ‖P.toEuclideanLin x‖ ^ 2 := by linarith
        _ ≤ (1 - σ ^ 2) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy_le) h1σ
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt h1σ]
    exact hsq_le
  · have hrank_pos : 0 < R.rank := by
      dsimp only [σ, R] at hσ_pos
      rw [minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
        ← R.rank_eq_finrank_range_toEuclideanLin] at hσ_pos
      omega
    have hrank_le : R.rank ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
      rw [R.rank_eq_finrank_range_toEuclideanLin]
      exact R.toEuclideanLin.finrank_range_le
    let idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨R.rank - 1, by omega⟩
    let v := R.toEuclideanLin.rightSingularBasis idx
    have hv_norm : ‖v‖ = 1 := R.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hRv : ‖R.toEuclideanLin v‖ = σ := by
      dsimp only [σ]
      rw [R.toEuclideanLin.norm_apply_rightSingularBasis, minPosSingularValue_def]
    have hv_orth_R : v ∈ (LinearMap.ker R.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [LinearMap.mem_ker] at hw
      have hinner := R.toEuclideanLin.inner_apply_rightSingularBasis idx w
      rw [hw, inner_zero_right] at hinner
      have hσ_val : R.toEuclideanLin.singularValues idx = σ := by
        dsimp only [σ]
        rw [minPosSingularValue_def]
      rw [hσ_val] at hinner
      have hσ2_ne : ((σ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
        exact_mod_cast (pow_ne_zero 2 hσ_pos.ne')
      rw [inner_eq_zero_symm]
      exact (mul_eq_zero.mp hinner.symm).resolve_left hσ2_ne
    have hv_orth_A : v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
      rwa [← ker_kaczmarzNormOp blocks hγ]
    have hPv : P.toEuclideanLin v = v := by
      dsimp only [P]
      rw [kaczmarzRangeProj_def, map_sub, LinearMap.sub_apply,
        A.toEuclideanLin_nullSpaceProj_eq_starProjection_ker]
      simp only [ContinuousLinearMap.coe_coe,
        (LinearMap.ker A.toEuclideanLin).starProjection_apply_eq_zero_iff.mpr hv_orth_A,
        toEuclideanLin, toLpLin_one, LinearMap.id_apply, sub_zero]
    have hBtilde_v : ‖Btilde.toEuclideanLin v‖ ^ 2 = 1 - σ ^ 2 := by
      rw [hBtilde_sq v, hPv, hv_norm, one_pow, hRv]
    have hle_op : ‖Btilde.toEuclideanLin v‖ ≤ ‖Btilde‖ := by
      have h1 := Btilde.l2_opNorm_mulVec v
      change ‖Btilde.toEuclideanLin v‖ ≤ ‖Btilde‖ * ‖v‖ at h1
      rwa [hv_norm, mul_one] at h1
    calc √(1 - σ ^ 2)
        = ‖Btilde.toEuclideanLin v‖ := by
            rw [← hBtilde_v, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ ‖Btilde‖ := hle_op

private lemma rpow_half_mul_nat {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (√a) ^ k = a ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  ring_nf

/-- **Accumulated perturbation estimate**: for `0 < γ` and `kaczmarzStack blocks ≠ 0`,
let `σ_γ = (kaczmarzNormOp blocks γ).minPosSingularValue ∈ (0, 1]`. Then for every `k : ℕ`,
`‖e^k‖₂ ≤ ((1 - (1 - σ_γ^2)^(k/2)) / (1 - (1 - σ_γ^2)^(1/2))) * ‖Aᴴ *ᵥ (M_γ *ᵥ (p₁ - p₂))‖₂`. -/
theorem norm_kaczmarzIter_sub_le
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (hA : kaczmarzStack blocks ≠ 0)
    (p₁ p₂ : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜) (k : ℕ) :
    let σ := (kaczmarzNormOp blocks γ).minPosSingularValue
    let δ := ‖WithLp.toLp 2 ((kaczmarzStack blocks)ᴴ *ᵥ
      (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2 - p₂ r.1 r.2))‖
    ‖WithLp.toLp 2 (kaczmarzIter blocks γ p₁ q₀ k - kaczmarzIter blocks γ p₂ q₀ k)‖ ≤
      ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) * δ := by
  intro σ δ
  set R := kaczmarzNormOp blocks γ
  set Btilde := kaczmarzProjErrorOp blocks γ
  set d := WithLp.toLp 2 ((kaczmarzStack blocks)ᴴ *ᵥ
    (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2 - p₂ r.1 r.2))
  have hRne : R ≠ 0 := mt (kaczmarzNormOp_eq_zero_iff blocks hγ).mp hA
  have hσ_pos : 0 < σ := R.minPosSingularValue_pos_iff.mpr hRne
  have hσ_le : σ ≤ 1 := minPosSingularValue_kaczmarzNormOp_le_one blocks hγ
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hnorm_B : ‖Btilde‖ = √(1 - σ ^ 2) :=
    l2_opNorm_kaczmarzProjErrorOp_eq blocks hγ hA
  have hB_lt_one : ‖Btilde‖ < 1 := by
    rw [hnorm_B, Real.sqrt_lt' one_pos, one_pow]
    nlinarith
  have hsum_vec : WithLp.toLp 2 (kaczmarzIter blocks γ p₁ q₀ k - kaczmarzIter blocks γ p₂ q₀ k) =
      ∑ i ∈ Finset.range k, (Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde ^ i) d := by
    have hsub := kaczmarzIter_sub_eq blocks hγ p₁ p₂ q₀ k
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sum]
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_pow (Matrix.toEuclideanCLM (𝕜 := 𝕜)) Btilde i, Matrix.toEuclideanCLM_apply]
    rfl
  have hpow_le : ∀ i : ℕ, ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde ^ i) d‖ ≤ ‖Btilde‖ ^ i * δ := by
    intro i
    induction i with
    | zero => simp [δ, d]
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      calc ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde)
              ((Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde ^ i) d)‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde‖ *
              ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde ^ i) d‖ :=
              (Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde).le_opNorm _
        _ ≤ ‖Btilde‖ * (‖Btilde‖ ^ i * δ) := by
              rw [l2_opNorm_toEuclideanCLM]
              exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = (‖Btilde‖ * ‖Btilde‖ ^ i) * δ := by ring
  have hle_sum : ‖WithLp.toLp 2
      (kaczmarzIter blocks γ p₁ q₀ k - kaczmarzIter blocks γ p₂ q₀ k)‖ ≤
      (∑ i ∈ Finset.range k, ‖Btilde‖ ^ i) * δ := by
    rw [hsum_vec]
    calc ‖∑ i ∈ Finset.range k, (Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde ^ i) d‖
        ≤ ∑ i ∈ Finset.range k, ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) Btilde ^ i) d‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k, ‖Btilde‖ ^ i * δ :=
          Finset.sum_le_sum fun i _ ↦ hpow_le i
      _ = (∑ i ∈ Finset.range k, ‖Btilde‖ ^ i) * δ := by rw [← Finset.sum_mul]
  have hgeom : ∑ i ∈ Finset.range k, ‖Btilde‖ ^ i =
      (1 - ‖Btilde‖ ^ k) / (1 - ‖Btilde‖) := by
    rw [geom_sum_eq hB_lt_one.ne k, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hgeom, hnorm_B, rpow_half_mul_nat h1σ k, Real.sqrt_eq_rpow] at hle_sum
  exact hle_sum

/-- **Uniform saturating bound**: for all `k : ℕ`,
`‖e^k‖₂ ≤ δ_γ / (1 - (1 - σ_γ^2)^(1/2))`. -/
theorem norm_kaczmarzIter_sub_le_saturating
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (hA : kaczmarzStack blocks ≠ 0)
    (p₁ p₂ : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜) (k : ℕ) :
    let σ := (kaczmarzNormOp blocks γ).minPosSingularValue
    let δ := ‖WithLp.toLp 2 ((kaczmarzStack blocks)ᴴ *ᵥ
      (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2 - p₂ r.1 r.2))‖
    ‖WithLp.toLp 2 (kaczmarzIter blocks γ p₁ q₀ k - kaczmarzIter blocks γ p₂ q₀ k)‖ ≤
      (1 / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) * δ := by
  intro σ δ
  set R := kaczmarzNormOp blocks γ
  have hRne : R ≠ 0 := mt (kaczmarzNormOp_eq_zero_iff blocks hγ).mp hA
  have hσ_pos : 0 < σ := R.minPosSingularValue_pos_iff.mpr hRne
  have hσ_le : σ ≤ 1 := minPosSingularValue_kaczmarzNormOp_le_one blocks hγ
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hdenom_pos : 0 < 1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, sub_pos, Real.sqrt_lt' one_pos, one_pow]
    nlinarith
  have hnum_le : 1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2) ≤ 1 := by
    linarith [Real.rpow_nonneg h1σ ((k : ℝ) / 2)]
  have hbase := norm_kaczmarzIter_sub_le blocks hγ hA p₁ p₂ q₀ k
  have hdiv : (1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) ≤
      1 / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) :=
    div_le_div_of_nonneg_right hnum_le hdenom_pos.le
  exact hbase.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

/-- **Linear growth regime**: for all `k ≥ 2`,
`‖e^k‖₂ ≤ (k * σ_γ^2 / (2 * (1 - (1 - σ_γ^2)^(1/2)))) * δ_γ`, and when `k ≤ 2 σ_γ⁻²` this bound
does not exceed the uniform saturating bound. -/
theorem norm_kaczmarzIter_sub_le_linear
    (blocks : ∀ j : ι, Matrix (m j) n 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (hA : kaczmarzStack blocks ≠ 0)
    (p₁ p₂ : ∀ j : ι, m j → 𝕜) (q₀ : n → 𝕜) {k : ℕ} (hk : 2 ≤ k) :
    let σ := (kaczmarzNormOp blocks γ).minPosSingularValue
    let δ := ‖WithLp.toLp 2 ((kaczmarzStack blocks)ᴴ *ᵥ
      (kaczmarzPrecondInv blocks γ *ᵥ fun r ↦ p₁ r.1 r.2 - p₂ r.1 r.2))‖
    ‖WithLp.toLp 2 (kaczmarzIter blocks γ p₁ q₀ k - kaczmarzIter blocks γ p₂ q₀ k)‖ ≤
      ((k : ℝ) * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * δ ∧
    ((k : ℝ) ≤ 2 / σ ^ 2 →
      ((k : ℝ) * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)))) * δ ≤
        (1 / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) * δ) := by
  intro σ δ
  set R := kaczmarzNormOp blocks γ
  have hRne : R ≠ 0 := mt (kaczmarzNormOp_eq_zero_iff blocks hγ).mp hA
  have hσ_pos : 0 < σ := R.minPosSingularValue_pos_iff.mpr hRne
  have hσ_le : σ ≤ 1 := minPosSingularValue_kaczmarzNormOp_le_one blocks hγ
  have hdenom_pos : 0 < 1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, sub_pos, Real.sqrt_lt' one_pos, one_pow]
    nlinarith
  have hs : -1 ≤ -(σ ^ 2) := by nlinarith
  have hp : (1 : ℝ) ≤ (k : ℝ) / 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs hp
  rw [← sub_eq_add_neg] at hbern
  have hnum_le : 1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2) ≤ (k : ℝ) * σ ^ 2 / 2 := by
    have : 1 - (k : ℝ) / 2 * σ ^ 2 ≤ (1 - σ ^ 2) ^ ((k : ℝ) / 2) := by linarith
    linarith
  refine ⟨?_, fun hk_le ↦ ?_⟩
  · have hbase := norm_kaczmarzIter_sub_le blocks hγ hA p₁ p₂ q₀ k
    have hdiv : (1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) ≤
        (k : ℝ) * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hnum_le hdenom_pos.le
    exact hbase.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))
  · have hmul : (k : ℝ) * σ ^ 2 ≤ 2 := (le_div_iff₀ (sq_pos_of_pos hσ_pos)).mp hk_le
    have hcoeff : (k : ℝ) * σ ^ 2 / (2 * (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ≤
        1 / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2)) := by
      rw [div_le_div_iff₀ (by positivity) hdenom_pos]
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

end SpectralNormAndBounds

/-! ### 4. Domain-Authentic Two-Block Contraction and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Domain-authentic two-block non-diagonal witness**: for `A₀ = (1, 0)`, `A₁ = (1, 1)`, and
`γ = 1` over `ℝ`, `A` has full rank, `L ≠ 0`, `0 < σ_1 < 1`, and `0 < ‖B̃_1‖ = √(1 - σ_1^2) < 1`. -/
theorem exists_kaczmarz_two_block_contraction_fin_two :
    ∃ (blocks : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ),
      kaczmarzStack blocks ≠ 0 ∧
      kaczmarzStrictLower blocks ≠ 0 ∧
      0 < (kaczmarzNormOp blocks 1).minPosSingularValue ∧
      (kaczmarzNormOp blocks 1).minPosSingularValue < 1 ∧
      0 < ‖kaczmarzProjErrorOp blocks 1‖ ∧
      ‖kaczmarzProjErrorOp blocks 1‖ =
        √(1 - (kaczmarzNormOp blocks 1).minPosSingularValue ^ 2) ∧
      ‖kaczmarzProjErrorOp blocks 1‖ < 1 := by
  let blocks : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ := fun i ↦
    if i = 0 then Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    else Matrix.of fun _ _ ↦ (1 : ℝ)
  have hAne : kaczmarzStack blocks ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 ⟨0, 0⟩) 0
    simp [blocks] at this
  have hLne : kaczmarzStrictLower blocks ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 ⟨1, 0⟩) ⟨0, 0⟩
    simp [kaczmarzStrictLower_def, blockLowerPart_apply, Matrix.mul_apply, blocks] at this
  have hnorm_eq : ‖kaczmarzProjErrorOp blocks 1‖ =
      √(1 - (kaczmarzNormOp blocks 1).minPosSingularValue ^ 2) :=
    l2_opNorm_kaczmarzProjErrorOp_eq blocks one_pos hAne
  have hRne : kaczmarzNormOp blocks 1 ≠ 0 :=
    mt (kaczmarzNormOp_eq_zero_iff blocks one_pos).mp hAne
  have hσ_pos : 0 < (kaczmarzNormOp blocks 1).minPosSingularValue :=
    (kaczmarzNormOp blocks 1).minPosSingularValue_pos_iff.mpr hRne
  have hB_lt_one : ‖kaczmarzProjErrorOp blocks 1‖ < 1 := by
    rw [hnorm_eq, Real.sqrt_lt' one_pos, one_pow]
    nlinarith [sq_pos_of_pos hσ_pos]
  let e₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let y : (Σ _ : Fin 2, Fin 1) → ℝ := fun r ↦ if r.1 = 0 then (1 / 2 : ℝ) else (1 / 6 : ℝ)
  have hMy : (kaczmarzDiag blocks 1 + kaczmarzStrictLower blocks) *ᵥ y =
      kaczmarzStack blocks *ᵥ e₀ := by
    ext ⟨i, r⟩
    rw [kaczmarzDiag_add_strictLower_mulVec]
    fin_cases i <;> fin_cases r
    · dsimp only
      rw [Finset.sum_filter]
      simp [blocks, e₀, y, mulVec, dotProduct, Matrix.mul_apply]
      norm_num
    · dsimp only
      rw [Finset.sum_filter]
      simp [blocks, e₀, y, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  have hunitM : IsUnit (kaczmarzDiag blocks 1 + kaczmarzStrictLower blocks) :=
    isUnit_kaczmarzDiag_add_kaczmarzStrictLower blocks one_pos
  have hy_eq : kaczmarzPrecondInv blocks 1 *ᵥ (kaczmarzStack blocks *ᵥ e₀) = y := by
    rw [← hMy, kaczmarzPrecondInv_def, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitM), one_mulVec]
  have hB_pos : 0 < ‖kaczmarzProjErrorOp blocks 1‖ := by
    have hinj : ∀ v : Fin 2 → ℝ, kaczmarzStack blocks *ᵥ v = 0 → v = 0 := by
      intro v hv
      have h0 : v 0 = 0 := by
        simpa [mulVec, dotProduct, Fin.sum_univ_two, blocks] using congrFun hv ⟨0, 0⟩
      have h1 : v 0 + v 1 = 0 := by
        simpa [mulVec, dotProduct, Fin.sum_univ_two, blocks] using congrFun hv ⟨1, 0⟩
      have h1' : v 1 = 0 := by linarith
      ext j
      fin_cases j
      · exact h0
      · exact h1'
    have hkerE : LinearMap.ker (kaczmarzStack blocks).toEuclideanLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      apply WithLp.ofLp_injective 2
      exact hinj v.ofLp (by simpa [toEuclideanLin, toLpLin_apply] using congrArg WithLp.ofLp hv)
    have hP0 : (kaczmarzStack blocks).nullSpaceProj = 0 := by
      have hlin := (kaczmarzStack blocks).toEuclideanLin_nullSpaceProj_eq_starProjection_ker
      rw [hkerE, Submodule.starProjection_bot] at hlin
      exact (Matrix.toEuclideanLin (m := Fin 2) (n := Fin 2) (𝕜 := ℝ)).injective
        (by simpa using hlin)
    have hR1 : kaczmarzRangeProj blocks = 1 := by
      rw [kaczmarzRangeProj_def, hP0, sub_zero]
    have hB_e0 : (kaczmarzProjErrorOp blocks 1 *ᵥ e₀) 0 = 1 / 3 := by
      rw [kaczmarzProjErrorOp_def, hR1, Matrix.mul_one, kaczmarzErrorOp_def,
        kaczmarzStepMat_def, sub_mulVec, one_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec, hy_eq, Pi.sub_apply, kaczmarzStack_conjTranspose_mulVec]
      simp [mulVec, dotProduct, blocks, e₀, y, Fin.sum_univ_two]
      norm_num
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 e₀
    have hv_apply : (kaczmarzProjErrorOp blocks 1).toEuclideanLin v =
        WithLp.toLp 2 (kaczmarzProjErrorOp blocks 1 *ᵥ e₀) := rfl
    have hne0 : (kaczmarzProjErrorOp blocks 1).toEuclideanLin v ≠ 0 := by
      intro h0
      have h00 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
      rw [hv_apply] at h00
      change (kaczmarzProjErrorOp blocks 1 *ᵥ e₀) 0 = 0 at h00
      linarith [hB_e0]
    have hnorm_v_pos : 0 < ‖(kaczmarzProjErrorOp blocks 1).toEuclideanLin v‖ :=
      norm_pos_iff.mpr hne0
    have hle := (kaczmarzProjErrorOp blocks 1).l2_opNorm_mulVec v
    change ‖(kaczmarzProjErrorOp blocks 1).toEuclideanLin v‖ ≤
        ‖kaczmarzProjErrorOp blocks 1‖ * ‖v‖ at hle
    rcases (norm_nonneg (kaczmarzProjErrorOp blocks 1)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul] at hle
      linarith
    · exact hpos
  have hσ_lt_one : (kaczmarzNormOp blocks 1).minPosSingularValue < 1 := by
    have hpos_sq : 0 < 1 - (kaczmarzNormOp blocks 1).minPosSingularValue ^ 2 := by
      rw [← Real.sqrt_pos, ← hnorm_eq]
      exact hB_pos
    nlinarith [hσ_pos]
  exact ⟨blocks, hAne, hLne, hσ_pos, hσ_lt_one, hB_pos, hnorm_eq, hB_lt_one⟩

/-- **Sharpness of `0 < γ`**: when `γ = 0`, `kaczmarzDiag blocks 0 + kaczmarzStrictLower blocks`
can fail to be invertible even for a nonzero block family. -/
theorem not_isUnit_kaczmarz_zero_gamma :
    ∃ (blocks : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ),
      kaczmarzStack blocks ≠ 0 ∧
      ¬ IsUnit (kaczmarzDiag blocks 0 + kaczmarzStrictLower blocks) := by
  let blocks : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ := fun i ↦
    if i = 0 then 0 else Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  have hAne : kaczmarzStack blocks ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 ⟨1, 0⟩) 0
    simp [blocks] at this
  refine ⟨blocks, hAne, fun hunit ↦ ?_⟩
  let v : (Σ _ : Fin 2, Fin 1) → ℝ := fun r ↦ if r.1 = 0 then 1 else 0
  have hMv : (kaczmarzDiag blocks 0 + kaczmarzStrictLower blocks) *ᵥ v = 0 := by
    ext ⟨i, r⟩
    rw [kaczmarzDiag_add_strictLower_mulVec]
    fin_cases i <;> fin_cases r
    · dsimp only
      rw [Finset.sum_filter, Fin.sum_univ_two]
      simp [blocks, v, mulVec, dotProduct]
    · dsimp only
      rw [Finset.sum_filter, Fin.sum_univ_two]
      simp [blocks, v, mulVec, dotProduct]
  have hv0 : v = 0 := by
    rw [← one_mulVec v, ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      ← mulVec_mulVec, hMv, mulVec_zero]
  have := congrFun hv0 ⟨0, 0⟩
  simp [v] at this

/-- **Sharpness of `kaczmarzStack blocks ≠ 0`**: when `blocks = 0` (`A = 0`) and `0 < γ`,
`‖B̃_γ‖ = 0 ≠ 1 = √(1 - σ_γ^2)`. -/
theorem l2_opNorm_kaczmarzProjErrorOp_zero_stack :
    ∃ (blocks : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ),
      kaczmarzStack blocks = 0 ∧
      ‖kaczmarzProjErrorOp blocks 1‖ = 0 ∧
      (kaczmarzNormOp blocks 1).minPosSingularValue = 0 ∧
      ‖kaczmarzProjErrorOp blocks 1‖ ≠
        √(1 - (kaczmarzNormOp blocks 1).minPosSingularValue ^ 2) := by
  let blocks : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := 0
  have hA0 : kaczmarzStack blocks = 0 := kaczmarzStack_zero
  have hP0 : kaczmarzRangeProj blocks = 0 := by
    rw [kaczmarzRangeProj_def, hA0, nullSpaceProj_zero, sub_self]
  have hB0 : kaczmarzProjErrorOp blocks 1 = 0 := by
    rw [kaczmarzProjErrorOp_def, hP0, Matrix.mul_zero]
  have hR0 : kaczmarzNormOp blocks 1 = 0 := by
    rw [kaczmarzNormOp_def, hA0, Matrix.mul_zero]
  refine ⟨blocks, hA0, ?_, ?_, ?_⟩
  · rw [hB0, norm_zero]
  · rw [hR0, minPosSingularValue_zero]
  · rw [hB0, norm_zero, hR0, minPosSingularValue_zero]
    norm_num

end Witnesses

end Matrix
