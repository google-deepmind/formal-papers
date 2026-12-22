module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Data.Matrix.Scaling.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Doubly Centered Tangent Projection and First-Order Softmax Expansion

This module develops the orthogonal projection onto the subspace of zero-marginal real matrices and
the first-order Fréchet and Taylor expansion of the Sinkhorn row-then-column softmax operator at
the origin:

1. **Doubly centered tangent projection and zero-marginal subspace**: `Matrix.doublyCenteredProj`
   defined by `consensusProjMatrix ι * Y * consensusProjMatrix κ`, entrywise and consensus-matrix
   formulas, linearity, transpose equivariance, idempotence, zero-marginal characterization
   `doublyCenteredProj Y = Y ↔ HasMarginals Y 0 0`, invariance under row/column shifts, and
   `Matrix.zeroMarginalsSubmodule`.
2. **Frobenius orthogonality and spectral contraction bounds**: trace self-adjointness of
   `Matrix.doublyCenteredProj`, Frobenius inner-product orthogonality, unique orthogonal-projection
   characterization onto `Matrix.zeroMarginalsSubmodule`, Pythagorean norm splitting, Frobenius norm
   contraction, and rank-controlled spectral norm bounds.
3. **Row/column softmax and first-order Taylor expansion of `colSoftmax ∘ rowSoftmax`**:
   `Matrix.rowSoftmax` and `Matrix.colSoftmax`, transpose duality, uniform evaluation at `0`,
   strict positivity, row/column stochasticity, shift invariances, Fréchet derivatives of
   `Finset.univ.softmax` at `0`, `rowSoftmax` at `0`, `colSoftmax` at `completeConsensus ι`, and
   the first-order Fréchet and little-o Taylor expansion of `colSoftmax ∘ rowSoftmax` at `0`.

## Main declarations

- `Matrix.doublyCenteredProj`, `Matrix.doublyCenteredProj_def`, `Matrix.doublyCenteredProj_apply`,
  `Matrix.doublyCenteredProj_eq_sub`, `Matrix.doublyCenteredProj_zero`,
  `Matrix.doublyCenteredProj_add`, `Matrix.doublyCenteredProj_neg`,
  `Matrix.doublyCenteredProj_sub`, `Matrix.doublyCenteredProj_smul`,
  `Matrix.doublyCenteredProj_transpose`, `Matrix.doublyCenteredProjLinearMap`,
  `Matrix.doublyCenteredProjLinearMap_apply`, `Matrix.doublyCenteredProjCLM`,
  `Matrix.doublyCenteredProjCLM_apply`, `Matrix.doublyCenteredProj_idem`,
  `Matrix.hasMarginals_doublyCenteredProj`, `Matrix.doublyCenteredProj_eq_self_iff`,
  `Matrix.doublyCenteredProj_completeConsensus`, `Matrix.doublyCenteredProj_add_row_col`,
  `Matrix.doublyCenteredProj_mul_completeConsensus`,
  `Matrix.completeConsensus_mul_doublyCenteredProj`, `Matrix.zeroMarginalsSubmodule`,
  `Matrix.zeroMarginalsSubmodule_def`, `Matrix.mem_zeroMarginalsSubmodule_iff`,
  `Matrix.doublyCenteredProj_mem_zeroMarginalsSubmodule`.
- `Matrix.trace_transpose_doublyCenteredProj_mul`,
  `Matrix.frobenius_inner_doublyCenteredProj_left`,
  `Matrix.frobenius_inner_doublyCenteredProj_sub_self`,
  `Matrix.eq_doublyCenteredProj_iff_mem_and_trace_orthogonal`,
  `Matrix.matrixFrobNorm_sq_eq_doublyCenteredProj_add`,
  `Matrix.matrixFrobNorm_doublyCenteredProj_le`,
  `Matrix.exists_contraction_factor_doublyCenteredProj`,
  `Matrix.exists_strict_contraction_factor_doublyCenteredProj`,
  `Matrix.l2_opNorm_doublyCenteredProj_le_sqrt_rank_mul`.
- `Matrix.rowSoftmax`, `Matrix.rowSoftmax_def`, `Matrix.rowSoftmax_apply`,
  `Matrix.colSoftmax`, `Matrix.colSoftmax_def`, `Matrix.colSoftmax_apply`,
  `Matrix.colSoftmax_eq_transpose_rowSoftmax_transpose`, `Matrix.rowSoftmax_zero`,
  `Matrix.colSoftmax_zero`, `Matrix.rowSoftmax_pos`, `Matrix.colSoftmax_pos`,
  `Matrix.sum_rowSoftmax`, `Matrix.sum_colSoftmax`, `Matrix.rowSoftmax_add_row`,
  `Matrix.colSoftmax_add_col`, `Matrix.hasFDerivAt_softmax_zero`,
  `Matrix.hasFDerivAt_rowSoftmax_zero`, `Matrix.colSoftmax_completeConsensus_add`,
  `Matrix.hasFDerivAt_colSoftmax_completeConsensus`,
  `Matrix.hasFDerivAt_colSoftmax_comp_rowSoftmax_zero`,
  `Matrix.isLittleO_colSoftmax_comp_rowSoftmax_zero`.

## References

* Michela Lapenna, Rita Fioresi, Bahman Gharesifard, *Sinkhorn doubly stochastic attention rank
  decay analysis*, arXiv:2604.07925 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Filter Real Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Doubly Centered Tangent Projection and Zero-Marginal Subspace -/

section DoublyCenteredProj

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The doubly centered projection `Π_ι * Y * Π_κ` subtracting row means, column means, and
adding back the grand mean of `Y : Matrix ι κ ℝ`. -/
noncomputable def doublyCenteredProj (Y : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  consensusProjMatrix ι * Y * consensusProjMatrix κ

/-- Definitional expansion of `Matrix.doublyCenteredProj`. -/
theorem doublyCenteredProj_def (Y : Matrix ι κ ℝ) :
    doublyCenteredProj Y = consensusProjMatrix ι * Y * consensusProjMatrix κ :=
  rfl

/-- Entrywise formula for `Matrix.doublyCenteredProj`. -/
@[simp, grind =]
theorem doublyCenteredProj_apply (Y : Matrix ι κ ℝ) (i : ι) (j : κ) :
    doublyCenteredProj Y i j =
      Y i j - (Fintype.card ι : ℝ)⁻¹ * ∑ i', Y i' j -
        (Fintype.card κ : ℝ)⁻¹ * ∑ j', Y i j' +
        ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹) * ∑ i', ∑ j', Y i' j' := by
  rw [doublyCenteredProj_def]
  simp only [Matrix.mul_apply, consensusProjMatrix_apply, sub_mul, mul_sub, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  ring

/-- Consensus-matrix subtraction expansion of `Matrix.doublyCenteredProj`. -/
theorem doublyCenteredProj_eq_sub (Y : Matrix ι κ ℝ) :
    doublyCenteredProj Y =
      Y - completeConsensus ι * Y - Y * completeConsensus κ +
        completeConsensus ι * Y * completeConsensus κ := by
  have hι : consensusProjMatrix ι = 1 - completeConsensus ι := by
    rw [completeConsensus_eq_one_sub_consensusProjMatrix, sub_sub_cancel]
  have hκ : consensusProjMatrix κ = 1 - completeConsensus κ := by
    rw [completeConsensus_eq_one_sub_consensusProjMatrix, sub_sub_cancel]
  simp only [doublyCenteredProj_def, hι, hκ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one]
  abel

/-- `Matrix.doublyCenteredProj` sends `0` to `0`. -/
@[simp]
theorem doublyCenteredProj_zero : doublyCenteredProj (0 : Matrix ι κ ℝ) = 0 := by
  simp [doublyCenteredProj_def]

/-- Additivity of `Matrix.doublyCenteredProj`. -/
theorem doublyCenteredProj_add (Y₁ Y₂ : Matrix ι κ ℝ) :
    doublyCenteredProj (Y₁ + Y₂) = doublyCenteredProj Y₁ + doublyCenteredProj Y₂ := by
  simp only [doublyCenteredProj_def, Matrix.mul_add, Matrix.add_mul]

/-- Negation equivariance of `Matrix.doublyCenteredProj`. -/
@[simp]
theorem doublyCenteredProj_neg (Y : Matrix ι κ ℝ) :
    doublyCenteredProj (-Y) = -doublyCenteredProj Y := by
  simp only [doublyCenteredProj_def, Matrix.mul_neg, Matrix.neg_mul]

/-- Subtraction linearity of `Matrix.doublyCenteredProj`. -/
theorem doublyCenteredProj_sub (Y₁ Y₂ : Matrix ι κ ℝ) :
    doublyCenteredProj (Y₁ - Y₂) = doublyCenteredProj Y₁ - doublyCenteredProj Y₂ := by
  simp only [doublyCenteredProj_def, Matrix.mul_sub, Matrix.sub_mul]

/-- Scalar homogeneity of `Matrix.doublyCenteredProj`. -/
@[simp]
theorem doublyCenteredProj_smul (c : ℝ) (Y : Matrix ι κ ℝ) :
    doublyCenteredProj (c • Y) = c • doublyCenteredProj Y := by
  simp only [doublyCenteredProj_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Transpose equivariance of `Matrix.doublyCenteredProj`. -/
theorem doublyCenteredProj_transpose (Y : Matrix ι κ ℝ) :
    (doublyCenteredProj Y)ᵀ = doublyCenteredProj Yᵀ := by
  simp only [doublyCenteredProj_def, transpose_mul, transpose_consensusProjMatrix,
    Matrix.mul_assoc]

end DoublyCenteredProj

/-- Bundled `ℝ`-linear map `Y ↦ doublyCenteredProj Y`. -/
noncomputable def doublyCenteredProjLinearMap (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : Matrix ι κ ℝ →ₗ[ℝ] Matrix ι κ ℝ where
  toFun := doublyCenteredProj
  map_add' := doublyCenteredProj_add
  map_smul' := doublyCenteredProj_smul

/-- `@[simp]` evaluation of `Matrix.doublyCenteredProjLinearMap`. -/
@[simp]
theorem doublyCenteredProjLinearMap_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Y : Matrix ι κ ℝ) :
    doublyCenteredProjLinearMap ι κ Y = doublyCenteredProj Y :=
  rfl

/-- Bundled continuous `ℝ`-linear map `Y ↦ doublyCenteredProj Y` on square matrices. -/
noncomputable def doublyCenteredProjCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  (doublyCenteredProjLinearMap ι ι).toContinuousLinearMap

/-- `@[simp]` evaluation of `Matrix.doublyCenteredProjCLM`. -/
@[simp]
theorem doublyCenteredProjCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℝ) :
    doublyCenteredProjCLM ι Y = doublyCenteredProj Y :=
  rfl

section DoublyCenteredProjProps

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Idempotence of `Matrix.doublyCenteredProj`. -/
@[simp]
theorem doublyCenteredProj_idem (Y : Matrix ι κ ℝ) :
    doublyCenteredProj (doublyCenteredProj Y) = doublyCenteredProj Y := by
  rw [doublyCenteredProj_def, doublyCenteredProj_def]
  calc
    consensusProjMatrix ι * (consensusProjMatrix ι * Y * consensusProjMatrix κ) *
        consensusProjMatrix κ
      = (consensusProjMatrix ι * consensusProjMatrix ι) * Y *
          (consensusProjMatrix κ * consensusProjMatrix κ) := by
          simp only [Matrix.mul_assoc]
    _ = consensusProjMatrix ι * Y * consensusProjMatrix κ := by
          rw [consensusProjMatrix_mul_self, consensusProjMatrix_mul_self]

/-- Every doubly centered projection has zero row and column marginals. -/
theorem hasMarginals_doublyCenteredProj (Y : Matrix ι κ ℝ) :
    HasMarginals (doublyCenteredProj Y) 0 0 := by
  rw [hasMarginals_def]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · cases isEmpty_or_nonempty κ with
    | inl _ => simp
    | inr _ =>
      have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [doublyCenteredProj_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      field_simp [hκ]
      ring
  · cases isEmpty_or_nonempty ι with
    | inl _ => simp
    | inr _ =>
      have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [doublyCenteredProj_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply]
      field_simp [hι]
      ring

/-- Fixed-point characterization: `doublyCenteredProj Y = Y` if and only if `HasMarginals Y 0 0`. -/
theorem doublyCenteredProj_eq_self_iff (Y : Matrix ι κ ℝ) :
    doublyCenteredProj Y = Y ↔ HasMarginals Y 0 0 := by
  refine ⟨fun h ↦ h ▸ hasMarginals_doublyCenteredProj Y, fun hY ↦ ?_⟩
  rw [hasMarginals_def] at hY
  have h1 : completeConsensus ι * Y = 0 := by
    ext i j
    simp [Matrix.mul_apply, completeConsensus_apply, ← Finset.mul_sum, hY.2 j]
  have h2 : Y * completeConsensus κ = 0 := by
    ext i j
    simp [Matrix.mul_apply, completeConsensus_apply, ← Finset.sum_mul, hY.1 i]
  rw [doublyCenteredProj_eq_sub, h1, h2, Matrix.zero_mul, sub_zero, sub_zero, add_zero]

private lemma consensusProjMatrix_mul_completeConsensus {α : Type*} [Fintype α] [DecidableEq α] :
    consensusProjMatrix α * completeConsensus α = 0 := by
  ext i j
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  simp only [Matrix.mul_apply, consensusProjMatrix_apply, completeConsensus_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.zero_apply]
  field_simp [hne]
  ring

private lemma completeConsensus_mul_consensusProjMatrix {α : Type*} [Fintype α] [DecidableEq α] :
    completeConsensus α * consensusProjMatrix α = 0 := by
  apply transpose_injective
  rw [transpose_mul, transpose_consensusProjMatrix, transpose_completeConsensus, transpose_zero]
  exact consensusProjMatrix_mul_completeConsensus

/-- Adding a rank-one row-plus-column shift `r i + c j` does not change `doublyCenteredProj Y`. -/
@[simp]
theorem doublyCenteredProj_add_row_col (Y : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) :
    doublyCenteredProj (Y + Matrix.of fun i j ↦ r i + c j) = doublyCenteredProj Y := by
  rw [doublyCenteredProj_add]
  have hzero : doublyCenteredProj (Matrix.of fun i j ↦ r i + c j) = 0 := by
    ext i j
    have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
    simp only [doublyCenteredProj_apply, Matrix.of_apply, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Matrix.zero_apply]
    field_simp [hι, hκ]
    ring
  rw [hzero, add_zero]

/-- Right multiplication of `doublyCenteredProj Y` by `completeConsensus κ` vanishes. -/
theorem doublyCenteredProj_mul_completeConsensus (Y : Matrix ι κ ℝ) :
    doublyCenteredProj Y * completeConsensus κ = 0 := by
  rw [doublyCenteredProj_def, Matrix.mul_assoc, consensusProjMatrix_mul_completeConsensus,
    Matrix.mul_zero]

/-- Left multiplication of `doublyCenteredProj Y` by `completeConsensus ι` vanishes. -/
theorem completeConsensus_mul_doublyCenteredProj (Y : Matrix ι κ ℝ) :
    completeConsensus ι * doublyCenteredProj Y = 0 := by
  rw [doublyCenteredProj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    completeConsensus_mul_consensusProjMatrix, Matrix.zero_mul, Matrix.zero_mul]

end DoublyCenteredProjProps

/-- `Matrix.doublyCenteredProj` annihilates `completeConsensus ι`. -/
@[simp]
theorem doublyCenteredProj_completeConsensus {ι : Type*} [Fintype ι] [DecidableEq ι] :
    doublyCenteredProj (completeConsensus ι) = 0 := by
  rw [doublyCenteredProj_def, consensusProjMatrix_mul_completeConsensus, Matrix.zero_mul]

section ZeroMarginalsSubmodule

/-- The subspace of `Matrix ι κ ℝ` consisting of matrices with zero row and column marginals. -/
def zeroMarginalsSubmodule (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Submodule ℝ (Matrix ι κ ℝ) where
  carrier := {H : Matrix ι κ ℝ | HasMarginals H 0 0}
  zero_mem' := (hasMarginals_def _ _ _).2 ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' {A B} hA hB := by
    change HasMarginals (A + B) 0 0
    simpa using hA.add hB
  smul_mem' c {A} hA := by
    change HasMarginals (c • A) 0 0
    simpa using hA.smul c

/-- Definitional expansion of `Matrix.zeroMarginalsSubmodule`. -/
theorem zeroMarginalsSubmodule_def (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (zeroMarginalsSubmodule ι κ : Set (Matrix ι κ ℝ)) =
      {H : Matrix ι κ ℝ | HasMarginals H 0 0} :=
  rfl

/-- Membership characterization for `Matrix.zeroMarginalsSubmodule`. -/
@[simp, grind =]
theorem mem_zeroMarginalsSubmodule_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : Matrix ι κ ℝ} :
    H ∈ zeroMarginalsSubmodule ι κ ↔ HasMarginals H 0 0 :=
  Iff.rfl

/-- Every doubly centered projection lies in `Matrix.zeroMarginalsSubmodule`. -/
theorem doublyCenteredProj_mem_zeroMarginalsSubmodule {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Y : Matrix ι κ ℝ) :
    doublyCenteredProj Y ∈ zeroMarginalsSubmodule ι κ :=
  hasMarginals_doublyCenteredProj Y

end ZeroMarginalsSubmodule

/-! ### 2. Frobenius Orthogonality and Norm Bounds for `doublyCenteredProj` -/

section OrthogonalityAndNorms

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Self-adjointness of `doublyCenteredProj` with respect to the trace pairing `(Aᵀ * B).trace`. -/
theorem trace_transpose_doublyCenteredProj_mul (A B : Matrix ι κ ℝ) :
    ((doublyCenteredProj A)ᵀ * B).trace = (Aᵀ * doublyCenteredProj B).trace := by
  rw [doublyCenteredProj_def, doublyCenteredProj_def, transpose_mul, transpose_mul,
    transpose_consensusProjMatrix, transpose_consensusProjMatrix]
  calc
    (consensusProjMatrix κ * (Aᵀ * consensusProjMatrix ι) * B).trace
      = (consensusProjMatrix κ * (Aᵀ * (consensusProjMatrix ι * B))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((Aᵀ * (consensusProjMatrix ι * B)) * consensusProjMatrix κ).trace :=
          trace_mul_comm _ _
    _ = (Aᵀ * (consensusProjMatrix ι * B * consensusProjMatrix κ)).trace := by
          simp only [Matrix.mul_assoc]

/-- Scoped `Matrix.Norms.Frobenius` inner-product self-adjointness of `doublyCenteredProj`. -/
theorem frobenius_inner_doublyCenteredProj_left (A B : Matrix ι κ ℝ) :
    (open scoped Matrix.Norms.Frobenius in ⟪doublyCenteredProj A, B⟫_ℝ) =
      (open scoped Matrix.Norms.Frobenius in ⟪A, doublyCenteredProj B⟫_ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  simp only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  exact trace_transpose_doublyCenteredProj_mul A B

/-- Frobenius orthogonality between `doublyCenteredProj Y` and its residual
`Y - doublyCenteredProj Y`. -/
theorem frobenius_inner_doublyCenteredProj_sub_self (Y : Matrix ι κ ℝ) :
    (open scoped Matrix.Norms.Frobenius in
      ⟪doublyCenteredProj Y, Y - doublyCenteredProj Y⟫_ℝ) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [inner_sub_right, ← frobenius_inner_doublyCenteredProj_left, doublyCenteredProj_idem, sub_self]

/-- Orthogonal-projection characterization of `doublyCenteredProj` onto
`Matrix.zeroMarginalsSubmodule`: `P = doublyCenteredProj Y` is the unique element of
`zeroMarginalsSubmodule ι κ` such that `Y - P` is trace-orthogonal to all zero-marginal
matrices. -/
theorem eq_doublyCenteredProj_iff_mem_and_trace_orthogonal {Y P : Matrix ι κ ℝ} :
    P = doublyCenteredProj Y ↔
      P ∈ zeroMarginalsSubmodule ι κ ∧
        ∀ Z ∈ zeroMarginalsSubmodule ι κ, ((Y - P)ᵀ * Z).trace = 0 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨doublyCenteredProj_mem_zeroMarginalsSubmodule Y, fun Z hZ ↦ ?_⟩
    have hZeq : doublyCenteredProj Z = Z := (doublyCenteredProj_eq_self_iff Z).mpr hZ
    rw [transpose_sub, Matrix.sub_mul, trace_sub, trace_transpose_doublyCenteredProj_mul, hZeq,
      sub_self]
  · rintro ⟨hP, horth⟩
    set D : Matrix ι κ ℝ := P - doublyCenteredProj Y
    have hD_mem : D ∈ zeroMarginalsSubmodule ι κ :=
      (zeroMarginalsSubmodule ι κ).sub_mem hP (doublyCenteredProj_mem_zeroMarginalsSubmodule Y)
    have hZ : ((Y - P)ᵀ * D).trace = 0 := horth D hD_mem
    have hY : ((Y - doublyCenteredProj Y)ᵀ * D).trace = 0 := by
      have hDeq : doublyCenteredProj D = D := (doublyCenteredProj_eq_self_iff D).mpr hD_mem
      rw [transpose_sub, Matrix.sub_mul, trace_sub, trace_transpose_doublyCenteredProj_mul, hDeq,
        sub_self]
    have hDD : (Dᵀ * D).trace = 0 := by
      have hid : Y - P = (Y - doublyCenteredProj Y) - D := by
        simp only [D, sub_sub_sub_cancel_right]
      rw [hid, transpose_sub, Matrix.sub_mul, trace_sub, hY, zero_sub, neg_eq_zero] at hZ
      exact hZ
    have hfrob : matrixFrobNorm D ^ 2 = 0 := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul D).trans (congrArg RCLike.re hDD)
    have hD0 : D = 0 := matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hfrob)
    exact sub_eq_zero.mp hD0

/-- Pythagorean Frobenius norm identity for `doublyCenteredProj`. -/
theorem matrixFrobNorm_sq_eq_doublyCenteredProj_add (Y : Matrix ι κ ℝ) :
    matrixFrobNorm Y ^ 2 =
      matrixFrobNorm (doublyCenteredProj Y) ^ 2 +
        matrixFrobNorm (Y - doublyCenteredProj Y) ^ 2 := by
  have horth : (open scoped Matrix.Norms.Frobenius in
      ⟪doublyCenteredProj Y, Y - doublyCenteredProj Y⟫_ℝ) = 0 :=
    frobenius_inner_doublyCenteredProj_sub_self Y
  open scoped Matrix.Norms.Frobenius in
  simp_rw [matrixFrobNorm_eq_frobenius_norm]
  have hsplit : Y = doublyCenteredProj Y + (Y - doublyCenteredProj Y) := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Frobenius contraction bound `matrixFrobNorm (doublyCenteredProj Y) ≤ matrixFrobNorm Y`. -/
theorem matrixFrobNorm_doublyCenteredProj_le (Y : Matrix ι κ ℝ) :
    matrixFrobNorm (doublyCenteredProj Y) ≤ matrixFrobNorm Y := by
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq_eq_doublyCenteredProj_add Y]
  linarith [sq_nonneg (matrixFrobNorm (Y - doublyCenteredProj Y))]

/-- Existence of a unit contraction factor relating `‖doublyCenteredProj Y‖`,
`matrixFrobNorm (doublyCenteredProj Y)`, and `Real.sqrt Y.rank * ‖Y‖`. -/
theorem exists_contraction_factor_doublyCenteredProj (Y : Matrix ι κ ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      ‖doublyCenteredProj Y‖ ≤ matrixFrobNorm (doublyCenteredProj Y) ∧
      matrixFrobNorm (doublyCenteredProj Y) ≤ lam * Real.sqrt Y.rank * ‖Y‖ := by
  refine ⟨1, zero_lt_one, le_rfl, l2_opNorm_le_matrixFrobNorm _, ?_⟩
  rw [one_mul]
  exact (matrixFrobNorm_doublyCenteredProj_le Y).trans (matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm Y)

/-- Existence of a strict contraction factor `lam ∈ (0, 1)` whenever `Y` does not already have
zero row and column marginals (`¬ HasMarginals Y 0 0`). -/
theorem exists_strict_contraction_factor_doublyCenteredProj {Y : Matrix ι κ ℝ}
    (hY : ¬ HasMarginals Y 0 0) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ‖doublyCenteredProj Y‖ ≤ matrixFrobNorm (doublyCenteredProj Y) ∧
      matrixFrobNorm (doublyCenteredProj Y) ≤ lam * Real.sqrt Y.rank * ‖Y‖ := by
  have hQne : doublyCenteredProj Y ≠ Y := (doublyCenteredProj_eq_self_iff Y).not.mpr hY
  have hdiff_ne : Y - doublyCenteredProj Y ≠ 0 := sub_ne_zero.mpr hQne.symm
  have hdiff_pos : 0 < matrixFrobNorm (Y - doublyCenteredProj Y) :=
    lt_of_le_of_ne (matrixFrobNorm_nonneg _) (Ne.symm (matrixFrobNorm_eq_zero_iff.not.mpr hdiff_ne))
  have hsq : matrixFrobNorm (doublyCenteredProj Y) ^ 2 < matrixFrobNorm Y ^ 2 := by
    rw [matrixFrobNorm_sq_eq_doublyCenteredProj_add Y]
    linarith [sq_pos_iff.mpr hdiff_pos.ne']
  have hFrob_lt : matrixFrobNorm (doublyCenteredProj Y) < matrixFrobNorm Y :=
    lt_of_pow_lt_pow_left₀ 2 (matrixFrobNorm_nonneg Y) hsq
  have hden_pos : 0 < Real.sqrt Y.rank * ‖Y‖ :=
    lt_of_le_of_lt (matrixFrobNorm_nonneg _)
      (hFrob_lt.trans_le (matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm Y))
  let r : ℝ := matrixFrobNorm (doublyCenteredProj Y) / (Real.sqrt Y.rank * ‖Y‖)
  have hr_lt : r < 1 := (div_lt_one hden_pos).mpr
    (hFrob_lt.trans_le (matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm Y))
  refine ⟨max (1 / 2) r, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) hr_lt, l2_opNorm_le_matrixFrobNorm _, ?_⟩
  calc matrixFrobNorm (doublyCenteredProj Y)
      = r * (Real.sqrt Y.rank * ‖Y‖) := (div_mul_cancel₀ _ hden_pos.ne').symm
    _ ≤ max (1 / 2) r * (Real.sqrt Y.rank * ‖Y‖) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le
    _ = max (1 / 2) r * Real.sqrt Y.rank * ‖Y‖ := by ring

/-- Euclidean spectral norm bound `‖doublyCenteredProj Y‖ ≤ Real.sqrt Y.rank * ‖Y‖`. -/
theorem l2_opNorm_doublyCenteredProj_le_sqrt_rank_mul (Y : Matrix ι κ ℝ) :
    ‖doublyCenteredProj Y‖ ≤ Real.sqrt Y.rank * ‖Y‖ := by
  obtain ⟨lam, _, hlam, h1, h2⟩ := exists_contraction_factor_doublyCenteredProj Y
  refine h1.trans (h2.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hlam) (norm_nonneg Y)

end OrthogonalityAndNorms

/-! ### 3. Row/Column Softmax and First-Order Taylor Expansion of `colSoftmax ∘ rowSoftmax` -/

section RowColSoftmax

/-- Row-wise softmax normalization `rowSoftmax Y i j = Finset.univ.softmax (Y i) j`. -/
noncomputable def rowSoftmax {ι κ : Type*} [Fintype κ] (Y : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Finset.univ.softmax (Y i) j

/-- Column-wise softmax normalization `colSoftmax Y i j = Finset.univ.softmax (fun k ↦ Y k j) i`. -/
noncomputable def colSoftmax {ι κ : Type*} [Fintype ι] (Y : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Finset.univ.softmax (fun k ↦ Y k j) i

/-- Definitional expansion of `Matrix.rowSoftmax`. -/
theorem rowSoftmax_def {ι κ : Type*} [Fintype κ] (Y : Matrix ι κ ℝ) :
    rowSoftmax Y = Matrix.of fun i j ↦ Finset.univ.softmax (Y i) j :=
  rfl

/-- Entrywise formula for `Matrix.rowSoftmax`. -/
@[simp, grind =]
theorem rowSoftmax_apply {ι κ : Type*} [Fintype κ] (Y : Matrix ι κ ℝ) (i : ι) (j : κ) :
    rowSoftmax Y i j = Finset.univ.softmax (Y i) j :=
  rfl

/-- Definitional expansion of `Matrix.colSoftmax`. -/
theorem colSoftmax_def {ι κ : Type*} [Fintype ι] (Y : Matrix ι κ ℝ) :
    colSoftmax Y = Matrix.of fun i j ↦ Finset.univ.softmax (fun k ↦ Y k j) i :=
  rfl

/-- Entrywise formula for `Matrix.colSoftmax`. -/
@[simp, grind =]
theorem colSoftmax_apply {ι κ : Type*} [Fintype ι] (Y : Matrix ι κ ℝ) (i : ι) (j : κ) :
    colSoftmax Y i j = Finset.univ.softmax (fun k ↦ Y k j) i :=
  rfl

/-- Transpose duality between `Matrix.colSoftmax` and `Matrix.rowSoftmax`. -/
theorem colSoftmax_eq_transpose_rowSoftmax_transpose {ι κ : Type*} [Fintype ι]
    (Y : Matrix ι κ ℝ) :
    colSoftmax Y = (rowSoftmax Yᵀ)ᵀ := by
  ext i j
  rfl

/-- At the zero matrix, `Matrix.rowSoftmax 0` is the uniform matrix with entries
`(Fintype.card κ : ℝ)⁻¹`. -/
theorem rowSoftmax_zero {ι κ : Type*} [Fintype κ] :
    rowSoftmax (0 : Matrix ι κ ℝ) = Matrix.of fun _ _ ↦ (Fintype.card κ : ℝ)⁻¹ := by
  ext i j
  have hj : (Finset.univ : Finset κ).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [rowSoftmax_apply, Matrix.of_apply]
  exact Finset.softmax_const hj (0 : ℝ) j

/-- At the zero matrix, `Matrix.colSoftmax 0` is the uniform matrix with entries
`(Fintype.card ι : ℝ)⁻¹`. -/
theorem colSoftmax_zero {ι κ : Type*} [Fintype ι] :
    colSoftmax (0 : Matrix ι κ ℝ) = Matrix.of fun _ _ ↦ (Fintype.card ι : ℝ)⁻¹ := by
  ext i j
  have hi : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [colSoftmax_apply, Matrix.of_apply]
  exact Finset.softmax_const hi (0 : ℝ) i

/-- Every entry of `rowSoftmax Y` is strictly positive when `κ` is nonempty. -/
theorem rowSoftmax_pos {ι κ : Type*} [Fintype κ] [Nonempty κ] (Y : Matrix ι κ ℝ)
    (i : ι) (j : κ) : 0 < rowSoftmax Y i j :=
  Finset.softmax_pos Finset.univ_nonempty (Y i) j

/-- Every entry of `colSoftmax Y` is strictly positive when `ι` is nonempty. -/
theorem colSoftmax_pos {ι κ : Type*} [Fintype ι] [Nonempty ι] (Y : Matrix ι κ ℝ)
    (i : ι) (j : κ) : 0 < colSoftmax Y i j :=
  Finset.softmax_pos Finset.univ_nonempty (fun k ↦ Y k j) i

/-- Each row of `rowSoftmax Y` sums to `1` when `κ` is nonempty. -/
theorem sum_rowSoftmax {ι κ : Type*} [Fintype κ] [Nonempty κ] (Y : Matrix ι κ ℝ) (i : ι) :
    ∑ j : κ, rowSoftmax Y i j = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (Y i)

/-- Each column of `colSoftmax Y` sums to `1` when `ι` is nonempty. -/
theorem sum_colSoftmax {ι κ : Type*} [Fintype ι] [Nonempty ι] (Y : Matrix ι κ ℝ) (j : κ) :
    ∑ i : ι, colSoftmax Y i j = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (fun k ↦ Y k j)

/-- Row-shift invariance of `Matrix.rowSoftmax`. -/
@[simp]
theorem rowSoftmax_add_row {ι κ : Type*} [Fintype κ] (Y : Matrix ι κ ℝ) (r : ι → ℝ) :
    rowSoftmax (Y + Matrix.of fun i _ ↦ r i) = rowSoftmax Y := by
  ext i j
  have hrow : ((Y + Matrix.of fun i _ ↦ r i : Matrix ι κ ℝ) i) = fun j' ↦ Y i j' + r i := by
    ext j'
    simp
  rw [rowSoftmax_apply, hrow, Finset.softmax_add_const, rowSoftmax_apply]

/-- Column-shift invariance of `Matrix.colSoftmax`. -/
@[simp]
theorem colSoftmax_add_col {ι κ : Type*} [Fintype ι] (Y : Matrix ι κ ℝ) (c : κ → ℝ) :
    colSoftmax (Y + Matrix.of fun _ j ↦ c j) = colSoftmax Y := by
  ext i j
  have hcol : (fun k ↦ (Y + Matrix.of fun _ j' ↦ c j' : Matrix ι κ ℝ) k j) =
      fun k ↦ Y k j + c j := by
    ext k
    simp
  rw [colSoftmax_apply, hcol, Finset.softmax_add_const, colSoftmax_apply]

end RowColSoftmax

section SoftmaxTaylor

private noncomputable def rowEvalCLM {ι : Type*} [Fintype ι] (i : ι) :
    Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ Y i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def transposeCLM {ι : Type*} [Fintype ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap

/-- First-order Fréchet derivative of `Finset.univ.softmax : (ι → ℝ) → (ι → ℝ)` at `0`. -/
theorem hasFDerivAt_softmax_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasFDerivAt (fun x : ι → ℝ ↦ Finset.univ.softmax x)
      ((Fintype.card ι : ℝ)⁻¹ • (consensusProjMatrix ι).mulVecLin.toContinuousLinearMap) 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : ι → ℝ ↦
        Finset.univ.softmax (0 + h) - Finset.univ.softmax 0 -
          ((Fintype.card ι : ℝ)⁻¹ •
            (consensusProjMatrix ι).mulVecLin.toContinuousLinearMap) h) = 0 := by
      ext h i
      exact isEmptyElim i
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  | inr _ =>
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hpi : HasFDerivAt (fun x : ι → ℝ ↦ Finset.univ.softmax x)
        (ContinuousLinearMap.pi fun i ↦
          (Fintype.card ι : ℝ)⁻¹ •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i -
              (Fintype.card ι : ℝ)⁻¹ •
                ∑ j : ι, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)) 0 := by
      rw [hasFDerivAt_pi]
      intro i
      have hnum : HasFDerivAt (fun x : ι → ℝ ↦ Real.exp (x i))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) 0 := by
        simpa using
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
            (x := (0 : ι → ℝ))).exp
      have hden_j : ∀ j : ι, HasFDerivAt (fun x : ι → ℝ ↦ Real.exp (x j))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) 0 := fun j ↦ by
        simpa using
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt
            (x := (0 : ι → ℝ))).exp
      have hden : HasFDerivAt (fun x : ι → ℝ ↦ ∑ j : ι, Real.exp (x j))
          (∑ j : ι, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) 0 :=
        (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hden_j j).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by simp)
      have hden0 : (∑ j : ι, Real.exp ((0 : ι → ℝ) j)) ≠ 0 :=
        (Finset.sum_exp_pos Finset.univ Finset.univ_nonempty _).ne'
      have hmul : HasFDerivAt (fun x : ι → ℝ ↦ Finset.univ.softmax x i) _ 0 :=
        hnum.mul ((hasDerivAt_inv hden0).comp_hasFDerivAt 0 hden)
      refine hmul.congr_fderiv ?_
      ext w
      simp only [Pi.zero_apply, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, add_apply, smul_apply, ContinuousLinearMap.proj_apply, FunLike.coe_sum,
        Finset.sum_apply, sub_apply, smul_eq_mul, one_mul]
      ring
    refine hpi.congr_fderiv ?_
    ext v i
    simp only [ContinuousLinearMap.pi_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    change (Fintype.card ι : ℝ)⁻¹ * (v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j) =
      (Fintype.card ι : ℝ)⁻¹ * (consensusProjMatrix ι *ᵥ v) i
    rw [consensusProjMatrix_mulVec_apply, div_eq_inv_mul]

/-- First-order Fréchet derivative of `rowSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ` at `0`. -/
theorem hasFDerivAt_rowSoftmax_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasFDerivAt (rowSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ)
      ((Fintype.card ι : ℝ)⁻¹ •
        (LinearMap.mulRight ℝ (consensusProjMatrix ι)).toContinuousLinearMap) 0 := by
  have hpi : HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ fun i ↦ rowSoftmax Y i)
      (ContinuousLinearMap.pi fun i ↦
        ((Fintype.card ι : ℝ)⁻¹ •
          (consensusProjMatrix ι).mulVecLin.toContinuousLinearMap).comp (rowEvalCLM i)) 0 := by
    rw [hasFDerivAt_pi]
    intro i
    have hcomp : (fun Y : Matrix ι ι ℝ ↦ rowSoftmax Y i) =
        (fun x : ι → ℝ ↦ Finset.univ.softmax x) ∘ (rowEvalCLM i) := rfl
    rw [hcomp]
    exact hasFDerivAt_softmax_zero.comp 0
      (by simpa [rowEvalCLM] using (rowEvalCLM i).hasFDerivAt)
  refine hpi.congr_fderiv ?_
  ext V i j
  change (Fintype.card ι : ℝ)⁻¹ * (consensusProjMatrix ι *ᵥ V i) j =
    (Fintype.card ι : ℝ)⁻¹ * (V * consensusProjMatrix ι) i j
  simp only [mulVec, dotProduct, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (V i k), ← transpose_apply (consensusProjMatrix ι) j k,
    transpose_consensusProjMatrix]

/-- Adding `completeConsensus ι` leaves `colSoftmax` invariant. -/
theorem colSoftmax_completeConsensus_add {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) :
    colSoftmax (completeConsensus ι + H) = colSoftmax H := by
  ext i j
  have hcol : (fun k ↦ (completeConsensus ι + H) k j) =
      fun k ↦ H k j + (Fintype.card ι : ℝ)⁻¹ :=
    funext fun k ↦ add_comm _ _
  rw [colSoftmax_apply, hcol, Finset.softmax_add_const, colSoftmax_apply]

/-- First-order Fréchet derivative of `colSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ` at
`completeConsensus ι`. -/
theorem hasFDerivAt_colSoftmax_completeConsensus {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasFDerivAt (colSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ)
      ((Fintype.card ι : ℝ)⁻¹ •
        (LinearMap.mulLeft ℝ (consensusProjMatrix ι)).toContinuousLinearMap)
      (completeConsensus ι) := by
  have hzero : HasFDerivAt (colSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (transposeCLM.comp (((Fintype.card ι : ℝ)⁻¹ •
        (LinearMap.mulRight ℝ (consensusProjMatrix ι)).toContinuousLinearMap).comp
        transposeCLM)) 0 := by
    have hcomp : (colSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ) =
        transposeCLM ∘ rowSoftmax ∘ transposeCLM := by
      ext Y i j
      exact congrFun (congrFun (colSoftmax_eq_transpose_rowSoftmax_transpose Y) i) j
    rw [hcomp]
    refine transposeCLM.hasFDerivAt.comp 0 ?_
    exact hasFDerivAt_rowSoftmax_zero.comp 0
      (by simpa [transposeCLM] using transposeCLM.hasFDerivAt)
  have hid : HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ Y - completeConsensus ι)
      (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) (completeConsensus ι) :=
    (hasFDerivAt_id (completeConsensus ι)).sub_const (completeConsensus ι)
  have hzero' : HasFDerivAt (colSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (transposeCLM.comp (((Fintype.card ι : ℝ)⁻¹ •
        (LinearMap.mulRight ℝ (consensusProjMatrix ι)).toContinuousLinearMap).comp
        transposeCLM))
      (completeConsensus ι - completeConsensus ι) := by
    simpa only [sub_self] using hzero
  have hshift : HasFDerivAt (colSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (transposeCLM.comp (((Fintype.card ι : ℝ)⁻¹ •
        (LinearMap.mulRight ℝ (consensusProjMatrix ι)).toContinuousLinearMap).comp
        transposeCLM))
      (completeConsensus ι) := by
    refine (HasFDerivAt.comp (f := fun Y : Matrix ι ι ℝ ↦ Y - completeConsensus ι)
      (completeConsensus ι) hzero' hid).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun Y ↦ ?_)
    have hY : Y = completeConsensus ι + (Y - completeConsensus ι) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hY, colSoftmax_completeConsensus_add]
    rfl
  refine hshift.congr_fderiv ?_
  ext W i j
  change ((Fintype.card ι : ℝ)⁻¹ • (Wᵀ * consensusProjMatrix ι))ᵀ i j =
    ((Fintype.card ι : ℝ)⁻¹ • (consensusProjMatrix ι * W)) i j
  rw [transpose_smul, transpose_mul, transpose_consensusProjMatrix, transpose_transpose]

/-- First-order Fréchet derivative of `colSoftmax ∘ rowSoftmax` at `0`. -/
theorem hasFDerivAt_colSoftmax_comp_rowSoftmax_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ colSoftmax (rowSoftmax Y))
      (((Fintype.card ι : ℝ)⁻¹ ^ 2) • doublyCenteredProjCLM ι) 0 := by
  have hrow0 : rowSoftmax (0 : Matrix ι ι ℝ) = completeConsensus ι := by
    ext i j
    rw [rowSoftmax_zero, Matrix.of_apply, completeConsensus_apply]
  have hcol : HasFDerivAt (colSoftmax : Matrix ι ι ℝ → Matrix ι ι ℝ)
      ((Fintype.card ι : ℝ)⁻¹ •
        (LinearMap.mulLeft ℝ (consensusProjMatrix ι)).toContinuousLinearMap)
      (rowSoftmax 0) :=
    hrow0 ▸ hasFDerivAt_colSoftmax_completeConsensus
  refine (hcol.comp 0 hasFDerivAt_rowSoftmax_zero).congr_fderiv ?_
  ext Y i j
  change ((Fintype.card ι : ℝ)⁻¹ •
      (consensusProjMatrix ι * ((Fintype.card ι : ℝ)⁻¹ • (Y * consensusProjMatrix ι)))) i j =
    (((Fintype.card ι : ℝ)⁻¹ ^ 2) • doublyCenteredProj Y) i j
  rw [Matrix.mul_smul, smul_smul, doublyCenteredProj_def, Matrix.mul_assoc, sq]

/-- First-order Taylor expansion of `t ↦ colSoftmax (rowSoftmax (t • X))` at `t = 0`. -/
theorem isLittleO_colSoftmax_comp_rowSoftmax_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) :
    (fun t : ℝ ↦
      colSoftmax (rowSoftmax (t • X)) -
        (completeConsensus ι + (t / (Fintype.card ι : ℝ) ^ 2) • doublyCenteredProj X)) =o[𝓝 0]
      id := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have h0fderiv : HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ colSoftmax (rowSoftmax Y))
      (((Fintype.card ι : ℝ)⁻¹ ^ 2) • doublyCenteredProjCLM ι) ((0 : ℝ) • X) := by
    simpa only [zero_smul] using hasFDerivAt_colSoftmax_comp_rowSoftmax_zero
  have hcomp := h0fderiv.comp_hasDerivAt 0 hline
  have hlo := hasDerivAt_iff_isLittleO_nhds_zero.mp hcomp
  have h0 : colSoftmax (rowSoftmax ((0 : ℝ) • X)) = completeConsensus ι := by
    have hrow0 : rowSoftmax (0 : Matrix ι ι ℝ) = completeConsensus ι := by
      ext i j
      rw [rowSoftmax_zero, Matrix.of_apply, completeConsensus_apply]
    rw [zero_smul, hrow0]
    calc colSoftmax (completeConsensus ι)
        = colSoftmax (completeConsensus ι + (0 : Matrix ι ι ℝ)) := by rw [add_zero]
      _ = colSoftmax (0 : Matrix ι ι ℝ) := colSoftmax_completeConsensus_add 0
      _ = completeConsensus ι := by
          ext i j
          rw [colSoftmax_zero, Matrix.of_apply, completeConsensus_apply]
  refine hlo.congr_left fun t ↦ ?_
  simp only [Function.comp_apply, zero_add, h0, smul_apply, doublyCenteredProjCLM_apply, smul_smul,
    div_eq_mul_inv, inv_pow, sub_sub]

end SoftmaxTaylor

end Matrix
