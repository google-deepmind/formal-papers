/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Block Operators and Multicomponent Additive Splitting on Hilbert Spaces

Reusable block-operator decomposition and multicomponent additive splitting theory on finite
`L²` direct sums `PiLp 2 H` and finite-dimensional real Hilbert spaces, following Samarskii and
Vabishchevich. All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Block operators on `PiLp 2 H`: coordinate orthogonal projectors `NumericalAnalysis.coordProjOp`,
   entry projections `NumericalAnalysis.blockEntry`, block matrix assembly
   `NumericalAnalysis.blockMatrixOp`, self-adjointness characterization
   `NumericalAnalysis.isSelfAdjoint_blockMatrixOp_iff`, diagonal extraction
   `NumericalAnalysis.diagBlockOp`, strict lower/upper triangular parts
   `NumericalAnalysis.strictLowerBlockOp` / `NumericalAnalysis.strictUpperBlockOp`,
   alternating-triangular splittings `NumericalAnalysis.lowerHalfTriangOp` /
   `NumericalAnalysis.upperHalfTriangOp`, and row/column splittings
   `NumericalAnalysis.rowSplitOp` / `NumericalAnalysis.colSplitOp`.
2. Multicomponent additive splittings: `A^{1/2}` / `A^{-1/2}` symmetrization
   `NumericalAnalysis.symmSplitOp`, intertwining for row and column splittings, componentwise
   splitting schemes `NumericalAnalysis.IsComponentwiseSplittingScheme`, and additive-averaged
   regularized schemes `NumericalAnalysis.IsRegularizedAdditiveScheme` with stability for
   `σ ≥ p / 2`.

## Main definitions

- `NumericalAnalysis.singleCLM`: continuous linear coordinate inclusion `H i →L[ℝ] PiLp 2 H`.
- `NumericalAnalysis.coordProjOp`: coordinate orthogonal projector onto the `i`-th summand of
  `PiLp 2 H`.
- `NumericalAnalysis.blockEntry`: the `(i, j)`-block operator entry `H j →L[ℝ] H i` of an operator
  on `PiLp 2 H`.
- `NumericalAnalysis.rowSplitOp`, `NumericalAnalysis.colSplitOp`: row- and column-splitting
  summands `coordProjOp H i ∘L A` and `A ∘L coordProjOp H i`.
- `NumericalAnalysis.blockMatrixOp`: assembly of a block operator on `PiLp 2 H` from entry
  operators.
- `NumericalAnalysis.diagBlockOp`, `NumericalAnalysis.strictLowerBlockOp`,
  `NumericalAnalysis.strictUpperBlockOp`: diagonal, strict lower-triangular, and strict
  upper-triangular parts of a block operator.
- `NumericalAnalysis.lowerHalfTriangOp`, `NumericalAnalysis.upperHalfTriangOp`: alternating
  triangular summands `L + (1 / 2) • D` and `(1 / 2) • D + U`.
- `NumericalAnalysis.IsComponentwiseSplittingScheme`: sequential substep predicate for
  componentwise splitting schemes.
- `NumericalAnalysis.IsRegularizedAdditiveStep`, `NumericalAnalysis.IsRegularizedAdditiveScheme`,
  `NumericalAnalysis.regularizedAuxSubstep`: regularized additive operator-difference scheme and
  its auxiliary additive-averaged substeps.
- `NumericalAnalysis.symmSplitOp`: square-root symmetrization `CFC.sqrt A ∘L R ∘L CFC.sqrt A`.

## Main results

- `NumericalAnalysis.sum_coordProjOp_eq_one`, `NumericalAnalysis.coordProjOp_nonneg`,
  `NumericalAnalysis.blockMatrixOp_blockEntry`, `NumericalAnalysis.sum_rowSplitOp_eq`,
  `NumericalAnalysis.sum_colSplitOp_eq`: resolution of the identity and block reconstruction.
- `NumericalAnalysis.isSelfAdjoint_blockMatrixOp_iff`, `NumericalAnalysis.IsPosDefOp.diagBlockOp`,
  `NumericalAnalysis.eq_strictLower_add_diag_add_strictUpper`,
  `NumericalAnalysis.lowerHalfTriangOp_add_upperHalfTriangOp`,
  `NumericalAnalysis.lowerHalfTriangOp_adjoint_of_isSelfAdjoint`: adjoints and triangular
  decompositions.
- `NumericalAnalysis.componentwiseSplitting_stability`: unconditional stability of componentwise
  splitting for `σ ≥ 1 / 2`.
- `NumericalAnalysis.regularizedAdditiveStep_eq_average`,
  `NumericalAnalysis.isRegularizedAdditiveStep_rowSplit_iff`,
  `NumericalAnalysis.isRegularizedAdditiveStep_colSplit_iff`,
  `NumericalAnalysis.regularizedAdditive_stability`: additive-averaged representation,
  `A^{1/2}` / `A^{-1/2}` symmetrization equivalence, and unconditional stability for `σ ≥ p / 2`.

## References

- P. N. Vabishchevich, *Additive Operator-Difference Schemes: Splitting Schemes*, Walter de Gruyter,
  Berlin, 2013, doi:10.1515/9783110321463.
- W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer-Verlag, Berlin, 2003,
  doi:10.1007/978-3-662-09017-6.
* Petr N. Vabishchevich, *Decoupling technology for systems of evolutionary equations*,
  arXiv:2408.13553 (2024) (source licensed under CC BY 4.0).

## Tags

block operator, additive splitting, componentwise splitting, alternating triangular, Hilbert space
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### Block Operators on Finite Hilbert Direct Sums `PiLp 2 H` -/

section BlockOperators

variable {ι : Type*} (H : ι → Type*)
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Continuous linear inclusion of `H i` into `PiLp 2 H` by placing `v` at coordinate `i` and `0`
elsewhere. -/
@[expose] def singleCLM (i : ι) : H i →L[ℝ] PiLp 2 H := by
  classical
  exact
    { toFun := PiLp.single 2 i
      map_add' := fun _ _ ↦ PiLp.single_add 2 i
      map_smul' := fun c x ↦ by
        simp_rw [← PiLp.toLp_single, Pi.single_smul, WithLp.toLp_smul]
        rfl
      cont := by
        refine (PiLp.continuousLinearEquiv 2 ℝ H).symm.continuous.comp (continuous_pi fun k ↦ ?_)
        by_cases hki : k = i
        · subst hki
          simp only [Pi.single_eq_same]
          exact continuous_id'
        · simpa [PiLp.toLp_single, hki] using
            (continuous_const : Continuous fun _ : H i ↦ (0 : H k)) }

@[simp, grind =]
theorem singleCLM_apply [inst : DecidableEq ι] (i : ι) (v : H i) :
    singleCLM H i v = PiLp.single 2 i v := by
  ext k
  change (@Pi.single ι H _ (@Classical.decEq ι) i v) k = (@Pi.single ι H _ inst i v) k
  rw [Subsingleton.elim (@Classical.decEq ι) inst]

/-- Coordinate orthogonal projector `R_i = diag(0, ..., I_i, ..., 0)` onto the `i`-th summand of
`PiLp 2 H`. -/
@[expose] def coordProjOp (i : ι) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  (singleCLM H i).comp (PiLp.proj 2 H i)

/-- Definitional unfolding of `coordProjOp`. -/
theorem coordProjOp_def (i : ι) :
    coordProjOp H i = (singleCLM H i).comp (PiLp.proj 2 H i) := rfl

@[simp, grind =]
theorem coordProjOp_apply [DecidableEq ι] (i : ι) (x : PiLp 2 H) :
    coordProjOp H i x = PiLp.single 2 i (x i) :=
  singleCLM_apply H i (x i)

@[simp, grind =]
theorem coordProjOp_apply_same (i : ι) (x : PiLp 2 H) :
    (coordProjOp H i x) i = x i := by
  classical
  simp

@[simp, grind =]
theorem coordProjOp_apply_ne {i j : ι} (hij : j ≠ i) (x : PiLp 2 H) :
    (coordProjOp H i x) j = 0 := by
  classical
  simp [hij]

@[simp]
theorem coordProjOp_comp_ne {i j : ι} (hij : i ≠ j) :
    coordProjOp H i ∘L coordProjOp H j = 0 := by
  classical
  ext x k
  simp only [comp_apply, coordProjOp_apply, zero_apply, PiLp.zero_apply]
  by_cases hki : k = i
  · subst hki; simp [hij]
  · simp [hki]

@[simp]
theorem coordProjOp_comp_self (i : ι) :
    coordProjOp H i ∘L coordProjOp H i = coordProjOp H i := by
  classical
  ext x k
  simp

variable {H}

/-- The `(i, j)`-block operator entry `H j →L[ℝ] H i` of `A : PiLp 2 H →L[ℝ] PiLp 2 H`. -/
@[expose] def blockEntry (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i j : ι) : H j →L[ℝ] H i :=
  (PiLp.proj 2 H i).comp (A.comp (singleCLM H j))

/-- Definitional unfolding of `blockEntry`. -/
theorem blockEntry_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i j : ι) :
    blockEntry A i j = (PiLp.proj 2 H i).comp (A.comp (singleCLM H j)) := rfl

@[simp, grind =]
theorem blockEntry_apply [DecidableEq ι] (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i j : ι) (v : H j) :
    blockEntry A i j v = (A (PiLp.single 2 j v)) i := by
  simp [blockEntry]

/-- Row-splitting summand `coordProjOp H i ∘L A` of `A`. -/
@[expose] def rowSplitOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i : ι) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  coordProjOp H i ∘L A

/-- Definitional unfolding of `rowSplitOp`. -/
theorem rowSplitOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i : ι) :
    rowSplitOp A i = coordProjOp H i ∘L A := rfl

@[simp, grind =]
theorem rowSplitOp_apply [DecidableEq ι] (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i : ι) (x : PiLp 2 H) :
    rowSplitOp A i x = PiLp.single 2 i ((A x) i) := by
  simp [rowSplitOp]

/-- Column-splitting summand `A ∘L coordProjOp H i` of `A`. -/
@[expose] def colSplitOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i : ι) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  A ∘L coordProjOp H i

/-- Definitional unfolding of `colSplitOp`. -/
theorem colSplitOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i : ι) :
    colSplitOp A i = A ∘L coordProjOp H i := rfl

@[simp, grind =]
theorem colSplitOp_apply (A : PiLp 2 H →L[ℝ] PiLp 2 H) (i : ι) (x : PiLp 2 H) (j : ι) :
    (colSplitOp A i x) j = blockEntry A j i (x i) := by
  classical
  simp [colSplitOp]

section FintypeBlock

variable [Fintype ι] (H)

/-- Sum of coordinate projectors is the identity operator `1 : PiLp 2 H →L[ℝ] PiLp 2 H`. -/
@[simp]
theorem sum_coordProjOp_eq_one : ∑ i : ι, coordProjOp H i = 1 := by
  classical
  ext x j
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, coordProjOp_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Inner product with `coordProjOp H i` on the left reduces to the `i`-th coordinate inner
product. -/
theorem inner_coordProjOp_left (i : ι) (x y : PiLp 2 H) :
    ⟪coordProjOp H i x, y⟫_ℝ = ⟪x i, y i⟫_ℝ := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Each coordinate projector `coordProjOp H i` is symmetric. -/
theorem coordProjOp_isSymmetric (i : ι) : (coordProjOp H i).IsSymmetric := fun x y ↦ by
  change ⟪coordProjOp H i x, y⟫_ℝ = ⟪x, coordProjOp H i y⟫_ℝ
  rw [inner_coordProjOp_left H i x y, real_inner_comm,
    ← inner_coordProjOp_left H i y x, real_inner_comm]

/-- Each coordinate projector `coordProjOp H i` is positive semidefinite (`0 ≤ coordProjOp H i`). -/
theorem coordProjOp_nonneg (i : ι) : 0 ≤ coordProjOp H i := by
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨coordProjOp_isSymmetric H i, fun x ↦ ?_⟩
  change 0 ≤ ⟪coordProjOp H i x, x⟫_ℝ
  rw [inner_coordProjOp_left H i x x]
  exact real_inner_self_nonneg

@[simp]
theorem coordProjOp_adjoint [∀ i, FiniteDimensional ℝ (H i)] (i : ι) :
    (coordProjOp H i).adjoint = coordProjOp H i :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (coordProjOp_isSymmetric H i)

variable {H}

/-- Every vector `x : PiLp 2 H` decomposes as `∑ j, PiLp.single 2 j (x j)`. -/
theorem sum_single_eq_self [DecidableEq ι] (x : PiLp 2 H) :
    ∑ j : ι, PiLp.single 2 j (x j) = x := by
  have h := DFunLike.congr_fun (sum_coordProjOp_eq_one H) x
  simpa only [sum_apply, coordProjOp_apply, one_apply_eq_self] using h

/-- Coordinate evaluation `(A x) i` expands as the finite sum `∑ j, blockEntry A i j (x j)`. -/
theorem apply_eq_sum_blockEntry (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) (i : ι) :
    (A x) i = ∑ j : ι, blockEntry A i j (x j) := by
  classical
  conv_lhs => rw [← sum_single_eq_self x]
  simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, blockEntry_apply]

/-- Assembles a block operator `PiLp 2 H →L[ℝ] PiLp 2 H` from entry operators
`M i j : H j →L[ℝ] H i`. -/
@[expose] def blockMatrixOp (M : ∀ i j, H j →L[ℝ] H i) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  ∑ i : ι, ∑ j : ι, singleCLM H i ∘L M i j ∘L PiLp.proj 2 H j

/-- Definitional unfolding of `blockMatrixOp`. -/
theorem blockMatrixOp_def (M : ∀ i j, H j →L[ℝ] H i) :
    blockMatrixOp M = ∑ i : ι, ∑ j : ι, singleCLM H i ∘L M i j ∘L PiLp.proj 2 H j := rfl

@[simp, grind =]
theorem blockMatrixOp_apply (M : ∀ i j, H j →L[ℝ] H i) (x : PiLp 2 H) (k : ι) :
    (blockMatrixOp M x) k = ∑ j : ι, M k j (x j) := by
  classical
  simp only [blockMatrixOp, sum_apply, WithLp.ofLp_sum, Finset.sum_apply, comp_apply,
    singleCLM_apply, PiLp.proj_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hik.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

@[simp, grind =]
theorem blockEntry_blockMatrixOp (M : ∀ i j, H j →L[ℝ] H i) (i j : ι) :
    blockEntry (blockMatrixOp M) i j = M i j := by
  classical
  ext v
  simp only [blockEntry_apply, blockMatrixOp_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp, grind =]
theorem blockMatrixOp_blockEntry (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    blockMatrixOp (blockEntry A) = A := by
  ext x i
  rw [blockMatrixOp_apply, apply_eq_sum_blockEntry]

/-- Double-sum block expansion of the inner product `⟪A x, y⟫_ℝ`. -/
theorem inner_apply_eq_sum_blockEntry (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x y : PiLp 2 H) :
    ⟪A x, y⟫_ℝ = ∑ i : ι, ∑ j : ι, ⟪blockEntry A i j (x j), y i⟫_ℝ := by
  simp only [PiLp.inner_apply, apply_eq_sum_blockEntry A x, sum_inner]

/-- Diagonal part `D = diag(A_{11}, ..., A_{pp})` of a block operator `A`. -/
@[expose] def diagBlockOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  ∑ i : ι, coordProjOp H i ∘L A ∘L coordProjOp H i

/-- Definitional unfolding of `diagBlockOp`. -/
theorem diagBlockOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    diagBlockOp A = ∑ i : ι, coordProjOp H i ∘L A ∘L coordProjOp H i := rfl

@[simp, grind =]
theorem diagBlockOp_apply (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) (i : ι) :
    (diagBlockOp A x) i = blockEntry A i i (x i) := by
  classical
  simp only [diagBlockOp, sum_apply, WithLp.ofLp_sum, Finset.sum_apply, comp_apply,
    coordProjOp_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Inner product expansion for the diagonal block part `diagBlockOp A`. -/
theorem inner_diagBlockOp_apply (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x y : PiLp 2 H) :
    ⟪diagBlockOp A x, y⟫_ℝ = ∑ i : ι, ⟪blockEntry A i i (x i), y i⟫_ℝ := by
  simp [PiLp.inner_apply]

@[simp]
theorem sum_rowSplitOp_eq (A : PiLp 2 H →L[ℝ] PiLp 2 H) : ∑ i : ι, rowSplitOp A i = A := by
  simp only [rowSplitOp_def, ← mul_def, ← Finset.sum_mul, sum_coordProjOp_eq_one, one_mul]

@[simp]
theorem sum_colSplitOp_eq (A : PiLp 2 H →L[ℝ] PiLp 2 H) : ∑ i : ι, colSplitOp A i = A := by
  simp only [colSplitOp_def, ← mul_def, ← Finset.mul_sum, sum_coordProjOp_eq_one, mul_one]

section FiniteDimDiag

variable [∀ i, FiniteDimensional ℝ (H i)]

@[simp]
theorem singleCLM_adjoint (i : ι) : (singleCLM H i).adjoint = PiLp.proj 2 H i := by
  classical
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro y v
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [real_inner_comm]
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The adjoint of `PiLp.proj 2 H i` is the coordinate inclusion `singleCLM H i`. -/
theorem proj_adjoint (i : ι) : (PiLp.proj 2 H i).adjoint = singleCLM H i := by
  rw [← singleCLM_adjoint, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem blockMatrixOp_adjoint (M : ∀ i j, H j →L[ℝ] H i) :
    (blockMatrixOp M).adjoint = blockMatrixOp (fun i j ↦ (M j i).adjoint) := by
  rw [blockMatrixOp_def, blockMatrixOp_def, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [adjoint_comp, proj_adjoint, singleCLM_adjoint, comp_assoc]

/-- Self-adjointness of a block operator `blockMatrixOp M` holds iff `M i j = (M j i).adjoint`
for all block indices `i, j`. -/
theorem isSelfAdjoint_blockMatrixOp_iff (M : ∀ i j, H j →L[ℝ] H i) :
    IsSelfAdjoint (blockMatrixOp M) ↔ ∀ i j : ι, M i j = (M j i).adjoint := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', blockMatrixOp_adjoint]
  constructor
  · intro h i j
    have hij := congrArg (fun T ↦ blockEntry T i j) h
    simpa only [blockEntry_blockMatrixOp] using hij.symm
  · intro h
    ext x i
    simp only [blockMatrixOp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h i j]

@[simp]
theorem diagBlockOp_adjoint (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    (diagBlockOp A).adjoint = diagBlockOp A.adjoint := by
  simp [diagBlockOp_def, map_sum, comp_assoc]

/-- The diagonal part `diagBlockOp A` of a self-adjoint block operator is self-adjoint. -/
theorem diagBlockOp_isSelfAdjoint {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (diagBlockOp A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', diagBlockOp_adjoint, hA.adjoint_eq]

/-- The diagonal part `diagBlockOp A` of a positive-definite block operator is positive
definite. -/
theorem IsPosDefOp.diagBlockOp {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) :
    IsPosDefOp (diagBlockOp A) := by
  classical
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (diagBlockOp_isSelfAdjoint hA.isSelfAdjoint), fun x hx ↦ ?_⟩
  rw [inner_diagBlockOp_apply]
  have hex : ∃ i : ι, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsingle_ne : PiLp.single 2 i₀ (x i₀) ≠ 0 := fun hzero ↦
    hi₀ (by simpa using congrArg (fun z : PiLp 2 H ↦ z i₀) hzero)
  have hdiag_inner : ∀ i : ι,
      ⟪A (PiLp.single 2 i (x i)), PiLp.single 2 i (x i)⟫_ℝ = ⟪blockEntry A i i (x i), x i⟫_ℝ := by
    intro i
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpos_i₀ : 0 < ⟪blockEntry A i₀ i₀ (x i₀), x i₀⟫_ℝ := by
    rw [← hdiag_inner i₀]
    exact hA.inner_pos hsingle_ne
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
  rw [← hdiag_inner i]
  exact hA.inner_nonneg _

end FiniteDimDiag

section TriangularOperators

variable [LinearOrder ι]

/-- Strict lower-triangular part `L` of a block operator `A : PiLp 2 H →L[ℝ] PiLp 2 H`. -/
@[expose] def strictLowerBlockOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  ∑ i : ι, ∑ j : ι, if j < i then coordProjOp H i ∘L A ∘L coordProjOp H j else 0

/-- Definitional unfolding of `strictLowerBlockOp`. -/
theorem strictLowerBlockOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    strictLowerBlockOp A =
      ∑ i : ι, ∑ j : ι, if j < i then coordProjOp H i ∘L A ∘L coordProjOp H j else 0 := rfl

@[simp, grind =]
theorem strictLowerBlockOp_apply (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) (i : ι) :
    (strictLowerBlockOp A x) i = ∑ j ∈ Finset.univ.filter (· < i), blockEntry A i j (x j) := by
  simp only [strictLowerBlockOp, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  · intro k _ hki
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs <;> simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Strict upper-triangular part `U` of a block operator `A : PiLp 2 H →L[ℝ] PiLp 2 H`. -/
@[expose] def strictUpperBlockOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  ∑ i : ι, ∑ j : ι, if i < j then coordProjOp H i ∘L A ∘L coordProjOp H j else 0

/-- Definitional unfolding of `strictUpperBlockOp`. -/
theorem strictUpperBlockOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    strictUpperBlockOp A =
      ∑ i : ι, ∑ j : ι, if i < j then coordProjOp H i ∘L A ∘L coordProjOp H j else 0 := rfl

@[simp, grind =]
theorem strictUpperBlockOp_apply (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) (i : ι) :
    (strictUpperBlockOp A x) i = ∑ j ∈ Finset.univ.filter (i < ·), blockEntry A i j (x j) := by
  simp only [strictUpperBlockOp, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  · intro k _ hki
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs <;> simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Canonical decomposition `A = strictLowerBlockOp A + diagBlockOp A + strictUpperBlockOp A`. -/
theorem eq_strictLower_add_diag_add_strictUpper (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    A = strictLowerBlockOp A + diagBlockOp A + strictUpperBlockOp A := by
  have hA : A = ∑ i : ι, ∑ j : ι, coordProjOp H i ∘L A ∘L coordProjOp H j := by
    calc A = (1 : PiLp 2 H →L[ℝ] PiLp 2 H) * A * 1 := by simp
      _ = (∑ i : ι, coordProjOp H i) * A * (∑ j : ι, coordProjOp H j) := by
        rw [sum_coordProjOp_eq_one]
      _ = ∑ i : ι, ∑ j : ι, coordProjOp H i ∘L A ∘L coordProjOp H j := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rfl
  have hdiag : diagBlockOp A =
      ∑ i : ι, ∑ j : ι, if j = i then coordProjOp H i ∘L A ∘L coordProjOp H j else 0 := by
    rw [diagBlockOp_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    symm
    simp
  rw [strictLowerBlockOp_def, hdiag, strictUpperBlockOp_def]
  simp only [← Finset.sum_add_distrib]
  nth_rw 1 [hA]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [hlt, hlt.ne, hlt.not_gt]
  · simp
  · simp [hgt, hgt.ne', hgt.not_gt]

/-- Lower alternating-triangular summand `A₁ = L + (1 / 2) • D`. -/
@[expose] def lowerHalfTriangOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  strictLowerBlockOp A + (1 / 2 : ℝ) • diagBlockOp A

/-- Definitional unfolding of `lowerHalfTriangOp`. -/
theorem lowerHalfTriangOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    lowerHalfTriangOp A = strictLowerBlockOp A + (1 / 2 : ℝ) • diagBlockOp A := rfl

/-- Upper alternating-triangular summand `A₂ = (1 / 2) • D + U`. -/
@[expose] def upperHalfTriangOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  (1 / 2 : ℝ) • diagBlockOp A + strictUpperBlockOp A

/-- Definitional unfolding of `upperHalfTriangOp`. -/
theorem upperHalfTriangOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    upperHalfTriangOp A = (1 / 2 : ℝ) • diagBlockOp A + strictUpperBlockOp A := rfl

@[simp]
theorem lowerHalfTriangOp_add_upperHalfTriangOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    lowerHalfTriangOp A + upperHalfTriangOp A = A := by
  have h1 : lowerHalfTriangOp A + upperHalfTriangOp A =
      strictLowerBlockOp A + ((1 / 2 : ℝ) • diagBlockOp A + (1 / 2 : ℝ) • diagBlockOp A) +
        strictUpperBlockOp A := by
    rw [lowerHalfTriangOp_def, upperHalfTriangOp_def]
    abel
  have hhalf : (1 / 2 : ℝ) • diagBlockOp A + (1 / 2 : ℝ) • diagBlockOp A = diagBlockOp A := by
    rw [← add_smul (1 / 2 : ℝ) (1 / 2 : ℝ) (diagBlockOp A)]
    norm_num
  rw [h1, hhalf, ← eq_strictLower_add_diag_add_strictUpper]

section FiniteDimTriangular

variable [∀ i, FiniteDimensional ℝ (H i)]

@[simp]
theorem strictLowerBlockOp_adjoint (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    (strictLowerBlockOp A).adjoint = strictUpperBlockOp A.adjoint := by
  rw [strictLowerBlockOp_def, strictUpperBlockOp_def]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · simp [comp_assoc]
  · simp

/-- For self-adjoint `A`, the adjoint of `strictLowerBlockOp A` is `strictUpperBlockOp A`. -/
theorem strictLowerBlockOp_adjoint_of_isSelfAdjoint {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : IsSelfAdjoint A) :
    (strictLowerBlockOp A).adjoint = strictUpperBlockOp A := by
  rw [strictLowerBlockOp_adjoint, hA.adjoint_eq]

/-- For self-adjoint `A`, the adjoint of `lowerHalfTriangOp A` is `upperHalfTriangOp A`. -/
theorem lowerHalfTriangOp_adjoint_of_isSelfAdjoint {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : IsSelfAdjoint A) :
    (lowerHalfTriangOp A).adjoint = upperHalfTriangOp A := by
  rw [lowerHalfTriangOp_def, upperHalfTriangOp_def, map_add, map_smul,
    strictLowerBlockOp_adjoint_of_isSelfAdjoint hA, diagBlockOp_adjoint, hA.adjoint_eq]
  abel

end FiniteDimTriangular

end TriangularOperators

end FintypeBlock

end BlockOperators

/-! ### Symmetrization, Componentwise Splitting, and Regularized Additive Schemes -/

section MulticomponentSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Componentwise splitting scheme across `p` operators `A_comp : Fin p → (E →L[ℝ] E)` with time
step `τ` and weight `σ`, indexed by total substep `m = n * p + α` so that `w (n * p)` is the
full-step state `w^n`. -/
@[expose] def IsComponentwiseSplittingScheme {p : ℕ} (A_comp : Fin p → (E →L[ℝ] E))
    (τ σ : ℝ) (w : ℕ → E) : Prop :=
  ∀ (n : ℕ) (α : Fin p),
    IsWeightedTwoLevelStep 1 (A_comp α) τ σ (w (n * p + α.val)) (w (n * p + α.val + 1))

/-- Equivalence characterization of `IsComponentwiseSplittingScheme`. -/
theorem isComponentwiseSplittingScheme_def {p : ℕ} (A_comp : Fin p → (E →L[ℝ] E))
    (τ σ : ℝ) (w : ℕ → E) :
    IsComponentwiseSplittingScheme A_comp τ σ w ↔
      ∀ (n : ℕ) (α : Fin p),
        IsWeightedTwoLevelStep 1 (A_comp α) τ σ (w (n * p + α.val)) (w (n * p + α.val + 1)) :=
            Iff.rfl

/-- Single full-step norm contraction `‖w ((n + 1) * p)‖ ≤ ‖w (n * p)‖` for the componentwise
splitting scheme. -/
theorem componentwiseSplitting_step_norm_le {p : ℕ} (A_comp : Fin p → (E →L[ℝ] E))
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ) (hA : ∀ α : Fin p, 0 ≤ A_comp α)
    {w : ℕ → E} (hw : IsComponentwiseSplittingScheme A_comp τ σ w) (n : ℕ) :
    ‖w ((n + 1) * p)‖ ≤ ‖w (n * p)‖ := by
  have hsub : ∀ k ≤ p, ‖w (n * p + k)‖ ≤ ‖w (n * p)‖ := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < p := Nat.lt_of_succ_le hk
      have hstep :=
        weightedTwoLevelStep_deformedNorm_le hτ isPosDefOp_one (hA ⟨m, hm⟩) hσ (hw n ⟨m, hm⟩)
      simp only [deformedNorm_one] at hstep
      exact hstep.trans (ih hm.le)
  have hp := hsub p le_rfl
  rwa [Nat.succ_mul]

/-- **Componentwise Splitting Unconditional Stability Theorem**: under `0 < τ`, `1 / 2 ≤ σ`, and
`∀ α : Fin p, 0 ≤ A_comp α`, any solution `w` of `IsComponentwiseSplittingScheme A_comp τ σ w`
satisfies `‖w (n * p)‖ ≤ ‖w 0‖` for all `n : ℕ`. -/
theorem componentwiseSplitting_stability {p : ℕ} (A_comp : Fin p → (E →L[ℝ] E))
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ) (hA : ∀ α : Fin p, 0 ≤ A_comp α)
    {w : ℕ → E} (hw : IsComponentwiseSplittingScheme A_comp τ σ w) (n : ℕ) :
    ‖w (n * p)‖ ≤ ‖w 0‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    exact (componentwiseSplitting_step_norm_le A_comp hτ hσ hA hw k).trans ih

/-- Single step of the regularized additive operator-difference scheme
`τ⁻¹ • (wNext - wPrev) + ∑ α, Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev) = 0`. -/
@[expose] def IsRegularizedAdditiveStep {p : ℕ} (A_comp : Fin p → (E →L[ℝ] E))
    (τ σ : ℝ) (wPrev wNext : E) : Prop :=
  τ⁻¹ • (wNext - wPrev) +
    ∑ α : Fin p, Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev) = 0

/-- Definitional unfolding of `IsRegularizedAdditiveStep`. -/
theorem isRegularizedAdditiveStep_def {p : ℕ} {A_comp : Fin p → (E →L[ℝ] E)}
    {τ σ : ℝ} {wPrev wNext : E} :
    IsRegularizedAdditiveStep A_comp τ σ wPrev wNext ↔
      τ⁻¹ • (wNext - wPrev) +
        ∑ α : Fin p, Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev) = 0 := Iff.rfl

@[simp, grind =]
theorem isRegularizedAdditiveStep_iff {p : ℕ} {A_comp : Fin p → (E →L[ℝ] E)}
    {τ σ : ℝ} {wPrev wNext : E} :
    IsRegularizedAdditiveStep A_comp τ σ wPrev wNext ↔
      τ⁻¹ • (wNext - wPrev) +
        ∑ α : Fin p, Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev) = 0 := Iff.rfl

/-- Trajectory predicate for the regularized additive scheme
`τ⁻¹ • (w (n + 1) - w n) + ∑ α, Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α (w n)) = 0`. -/
@[expose] def IsRegularizedAdditiveScheme {p : ℕ} (A_comp : Fin p → (E →L[ℝ] E))
    (τ σ : ℝ) (w : ℕ → E) : Prop :=
  ∀ n : ℕ, IsRegularizedAdditiveStep A_comp τ σ (w n) (w (n + 1))

/-- Definitional unfolding of `IsRegularizedAdditiveScheme`. -/
theorem isRegularizedAdditiveScheme_def {p : ℕ} {A_comp : Fin p → (E →L[ℝ] E)}
    {τ σ : ℝ} {w : ℕ → E} :
    IsRegularizedAdditiveScheme A_comp τ σ w ↔
      ∀ n : ℕ, IsRegularizedAdditiveStep A_comp τ σ (w n) (w (n + 1)) := Iff.rfl

/-- Auxiliary substep `w_α^{n+1}` in the additive-averaged representation of the regularized scheme:
`wAux α = wPrev - (p * τ) • Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev)`. -/
@[expose] def regularizedAuxSubstep {p : ℕ} (A_comp : Fin p → (E →L[ℝ] E))
    (τ σ : ℝ) (wPrev : E) (α : Fin p) : E :=
  wPrev - ((p : ℝ) * τ) • Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev)

/-- Definitional unfolding of `regularizedAuxSubstep`. -/
theorem regularizedAuxSubstep_def {p : ℕ} (A_comp : Fin p → (E →L[ℝ] E))
    (τ σ : ℝ) (wPrev : E) (α : Fin p) :
    regularizedAuxSubstep A_comp τ σ wPrev α =
      wPrev - ((p : ℝ) * τ) • Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev) := rfl

/-- Additive-averaged characterization of the regularized scheme: `IsRegularizedAdditiveStep`
holds iff `wNext` equals the arithmetic mean `(p : ℝ)⁻¹ • ∑ α, regularizedAuxSubstep ... α`. -/
theorem regularizedAdditiveStep_eq_average {p : ℕ} (hp : 0 < p)
    (A_comp : Fin p → (E →L[ℝ] E)) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) (wPrev wNext : E) :
    IsRegularizedAdditiveStep A_comp τ σ wPrev wNext ↔
      wNext = (p : ℝ)⁻¹ • ∑ α : Fin p, regularizedAuxSubstep A_comp τ σ wPrev α := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [isRegularizedAdditiveStep_iff]
  set S : E := ∑ α : Fin p, Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev)
  have hsum :
      ∑ α : Fin p, regularizedAuxSubstep A_comp τ σ wPrev α =
        (p : ℝ) • wPrev - ((p : ℝ) * τ) • S := by
    simp only [regularizedAuxSubstep_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, ← Finset.smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℝ p wPrev]
  have havg :
      (p : ℝ)⁻¹ • ((p : ℝ) • wPrev - ((p : ℝ) * τ) • S) = wPrev - τ • S := by
    have hp1 : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ hp_ne
    have hp2 : (p : ℝ)⁻¹ * ((p : ℝ) * τ) = τ := by field_simp
    rw [smul_sub, smul_smul, hp1, one_smul, smul_smul, hp2]
  rw [hsum, havg]
  constructor
  · intro h
    have h1 : τ • (τ⁻¹ • (wNext - wPrev) + S) = τ • (0 : E) := congrArg (τ • ·) h
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul, smul_zero] at h1
    have hsub : wNext - wPrev = - (τ • S) := eq_neg_of_add_eq_zero_left h1
    rw [sub_eq_iff_eq_add.mp hsub, neg_add_eq_sub]
  · intro h
    rw [h, sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hτ, one_smul, neg_add_cancel]

private lemma isRegularizedAdditiveStep_iff_of_intertwine {p : ℕ}
    {S : E →L[ℝ] E} (hSinj : Function.Injective S)
    {A_comp B_comp : Fin p → (E →L[ℝ] E)} {τ σ : ℝ} {yPrev yNext : E}
    (hinter : ∀ α : Fin p,
      S (Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α yPrev)) =
        Ring.inverse (1 + (σ * τ) • B_comp α) (B_comp α (S yPrev))) :
    IsRegularizedAdditiveStep A_comp τ σ yPrev yNext ↔
      IsRegularizedAdditiveStep B_comp τ σ (S yPrev) (S yNext) := by
  simp only [isRegularizedAdditiveStep_iff]
  have hmap :
      S (τ⁻¹ • (yNext - yPrev) +
          ∑ α : Fin p, Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α yPrev)) =
        τ⁻¹ • (S yNext - S yPrev) +
          ∑ α : Fin p, Ring.inverse (1 + (σ * τ) • B_comp α) (B_comp α (S yPrev)) := by
    simp only [map_add, map_smul, map_sub, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun α _ ↦ hinter α
  exact ⟨fun h ↦ by rw [← hmap, h, map_zero],
    fun h ↦ hSinj (hmap.trans (h.trans (map_zero _).symm))⟩

section CompleteSymm

variable [CompleteSpace E]

/-- Symmetrized component operator `A^{1/2} R_α A^{1/2}` associated with a positive-definite
operator `A` and an operator summand `R_α`. -/
@[expose] def symmSplitOp (A R : E →L[ℝ] E) : E →L[ℝ] E :=
  CFC.sqrt A ∘L R ∘L CFC.sqrt A

/-- Definitional unfolding of `symmSplitOp`. -/
theorem symmSplitOp_def (A R : E →L[ℝ] E) :
    symmSplitOp A R = CFC.sqrt A ∘L R ∘L CFC.sqrt A := rfl

/-- Conjugation by `CFC.sqrt A` preserves operator nonnegativity. -/
theorem symmSplitOp_nonneg (A : E →L[ℝ] E) {R : E →L[ℝ] E} (hR : 0 ≤ R) :
    0 ≤ symmSplitOp A R := by
  have hRpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hR
  have hconj : (CFC.sqrt A ∘L R ∘L (CFC.sqrt A).adjoint).IsPositive :=
    hRpos.conj_adjoint (CFC.sqrt A)
  rw [ContinuousLinearMap.adjoint_cfcSqrt A] at hconj
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hconj

/-- If `∑ α, R α = 1` and `0 ≤ A`, then `∑ α, symmSplitOp A (R α) = A`. -/
theorem sum_symmSplitOp_eq {ι : Type*} [Fintype ι] {A : E →L[ℝ] E} (hA : 0 ≤ A)
    {R : ι → (E →L[ℝ] E)} (hsum : ∑ α : ι, R α = 1) :
    ∑ α : ι, symmSplitOp A (R α) = A := by
  have hmul : ∑ α : ι, CFC.sqrt A * R α * CFC.sqrt A = A := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    exact ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hA
  simpa only [symmSplitOp_def, ← mul_def, mul_assoc] using hmul

/-- Intertwining identity `CFC.sqrt A ∘L (R ∘L A) = symmSplitOp A R ∘L CFC.sqrt A` for
`0 ≤ A`. -/
theorem cfcSqrt_comp_rowSplit {A : E →L[ℝ] E} (hA : 0 ≤ A) (R : E →L[ℝ] E) :
    CFC.sqrt A ∘L (R ∘L A) = symmSplitOp A R ∘L CFC.sqrt A := by
  calc CFC.sqrt A ∘L (R ∘L A)
      = CFC.sqrt A ∘L (R ∘L (CFC.sqrt A ∘L CFC.sqrt A)) := by
        rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hA]
    _ = symmSplitOp A R ∘L CFC.sqrt A := by
        simp only [symmSplitOp_def, comp_assoc]

end CompleteSymm

section FiniteDimRegularized

variable [FiniteDimensional ℝ E]

/-- Intertwining identity `A.invSqrt ∘L (A ∘L R) = symmSplitOp A R ∘L A.invSqrt` for positive
definite `A`. -/
theorem invSqrt_comp_colSplit {A : E →L[ℝ] E} (hA : IsPosDefOp A) (R : E →L[ℝ] E) :
    A.invSqrt ∘L (A ∘L R) = symmSplitOp A R ∘L A.invSqrt := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hsp := hA.isStrictlyPositive
  have h1 : (1 : E →L[ℝ] E) ∘L (CFC.sqrt A ∘L R) = CFC.sqrt A ∘L R := by rw [← mul_def, one_mul]
  have h2 : R ∘L (1 : E →L[ℝ] E) = R := by rw [← mul_def, mul_one]
  calc A.invSqrt ∘L (A ∘L R)
      = A.invSqrt ∘L ((CFC.sqrt A ∘L CFC.sqrt A) ∘L R) := by
        rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hA.nonneg]
    _ = (A.invSqrt ∘L CFC.sqrt A) ∘L (CFC.sqrt A ∘L R) := by
        simp only [comp_assoc]
    _ = CFC.sqrt A ∘L R := by
        rw [ContinuousLinearMap.invSqrt_comp_cfcSqrt hsp, h1]
    _ = CFC.sqrt A ∘L R ∘L (CFC.sqrt A ∘L A.invSqrt) := by
        rw [ContinuousLinearMap.cfcSqrt_comp_invSqrt hsp, h2]
    _ = symmSplitOp A R ∘L A.invSqrt := by
        simp only [symmSplitOp_def, comp_assoc]

/-- Invertibility of `1 + c • A` for `0 ≤ A` and `0 ≤ c` in finite dimension. -/
theorem isUnit_one_add_smul {A : E →L[ℝ] E} (hA : 0 ≤ A) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 + c • A) := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  exact (isPosDefOp_one.add_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hApos.smul_of_nonneg hc))).isUnit

private lemma map_ringInverse_of_intertwine {S X Y : E →L[ℝ] E} (hS : IsUnit S)
    (hY : 0 ≤ Y) (hinter : S ∘L X = Y ∘L S) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    S (Ring.inverse (1 + c • X) (X x)) =
      Ring.inverse ((1 : E →L[ℝ] E) + c • Y) (Y (S x)) := by
  set M₁ : E →L[ℝ] E := 1 + c • X
  set M₂ : E →L[ℝ] E := 1 + c • Y
  have hM₂_unit : IsUnit M₂ := isUnit_one_add_smul hY hc
  have hinterM : S ∘L M₁ = M₂ ∘L S := by
    ext y
    have hxy : S (X y) = Y (S y) := DFunLike.congr_fun hinter y
    simp only [M₁, M₂, comp_apply, add_apply, one_apply_eq_self, smul_apply, map_add,
      map_smul, hxy]
  obtain ⟨uS, huS⟩ := hS
  obtain ⟨u₂, hu₂⟩ := hM₂_unit
  have hM₁_unit : IsUnit M₁ := by
    refine ⟨uS⁻¹ * u₂ * uS, ?_⟩
    have hmul : (uS : E →L[ℝ] E) * M₁ = (u₂ : E →L[ℝ] E) * (uS : E →L[ℝ] E) := by
      simpa only [huS, hu₂, mul_def] using hinterM
    calc (↑(uS⁻¹ * u₂ * uS) : E →L[ℝ] E)
        = ↑uS⁻¹ * (↑u₂ * ↑uS) := by simp [mul_assoc]
      _ = ↑uS⁻¹ * (↑uS * M₁) := by rw [hmul]
      _ = M₁ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  obtain ⟨u₁, hu₁⟩ := hM₁_unit
  refine (isUnit_iff_bijective.mp ⟨u₂, hu₂⟩).injective ?_
  have hL : M₂ (S (Ring.inverse M₁ (X x))) = Y (S x) := by
    have h1 : M₂ (S (Ring.inverse M₁ (X x))) = S (M₁ (Ring.inverse M₁ (X x))) :=
      (DFunLike.congr_fun hinterM _).symm
    have h2 : M₁ (Ring.inverse M₁ (X x)) = X x := by
      rw [← hu₁, Ring.inverse_unit u₁]
      exact DFunLike.congr_fun u₁.mul_inv _
    rw [h1, h2, ← comp_apply, hinter, comp_apply]
  have hR' : M₂ (Ring.inverse M₂ (Y (S x))) = Y (S x) := by
    rw [← hu₂, Ring.inverse_unit u₂]
    exact DFunLike.congr_fun u₂.mul_inv _
  exact hL.trans hR'.symm

/-- `CFC.sqrt A` intertwines the regularized row-splitting resolvent term
`Ring.inverse (1 + c • (R ∘L A)) ((R ∘L A) x)` with its symmetrized counterpart. -/
theorem cfcSqrt_apply_ringInverse_rowSplit {A : E →L[ℝ] E} (hA : IsPosDefOp A)
    {R : E →L[ℝ] E} (hR : 0 ≤ R) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    CFC.sqrt A (Ring.inverse (1 + c • (R ∘L A)) ((R ∘L A) x)) =
      Ring.inverse ((1 : E →L[ℝ] E) + c • symmSplitOp A R)
        (symmSplitOp A R (CFC.sqrt A x)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact map_ringInverse_of_intertwine hA.cfcSqrt_isPosDefOp.isUnit
    (symmSplitOp_nonneg A hR) (cfcSqrt_comp_rowSplit hA.nonneg R) hc x

/-- `A.invSqrt` intertwines the regularized column-splitting resolvent term
`Ring.inverse (1 + c • (A ∘L R)) ((A ∘L R) x)` with its symmetrized counterpart. -/
theorem invSqrt_apply_ringInverse_colSplit {A : E →L[ℝ] E} (hA : IsPosDefOp A)
    {R : E →L[ℝ] E} (hR : 0 ≤ R) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    A.invSqrt (Ring.inverse (1 + c • (A ∘L R)) ((A ∘L R) x)) =
      Ring.inverse ((1 : E →L[ℝ] E) + c • symmSplitOp A R)
        (symmSplitOp A R (A.invSqrt x)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact map_ringInverse_of_intertwine hA.invSqrt_isPosDefOp.isUnit
    (symmSplitOp_nonneg A hR) (invSqrt_comp_colSplit hA R) hc x

/-- Equivalence between a regularized row-splitting step and its `A^{1/2}`-symmetrized
counterpart. -/
theorem isRegularizedAdditiveStep_rowSplit_iff {p : ℕ} {A : E →L[ℝ] E} (hA : IsPosDefOp A)
    {R : Fin p → (E →L[ℝ] E)} (hR : ∀ α, 0 ≤ R α) {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (yPrev yNext : E) :
    IsRegularizedAdditiveStep (fun α ↦ R α ∘L A) τ σ yPrev yNext ↔
      IsRegularizedAdditiveStep (fun α ↦ symmSplitOp A (R α)) τ σ
        (CFC.sqrt A yPrev) (CFC.sqrt A yNext) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact isRegularizedAdditiveStep_iff_of_intertwine hA.cfcSqrt_isPosDefOp.injective fun α ↦
    cfcSqrt_apply_ringInverse_rowSplit hA (hR α) (mul_nonneg hσ hτ) yPrev

/-- Equivalence between a regularized column-splitting step and its `A^{-1/2}`-symmetrized
counterpart. -/
theorem isRegularizedAdditiveStep_colSplit_iff {p : ℕ} {A : E →L[ℝ] E} (hA : IsPosDefOp A)
    {R : Fin p → (E →L[ℝ] E)} (hR : ∀ α, 0 ≤ R α) {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (yPrev yNext : E) :
    IsRegularizedAdditiveStep (fun α ↦ A ∘L R α) τ σ yPrev yNext ↔
      IsRegularizedAdditiveStep (fun α ↦ symmSplitOp A (R α)) τ σ
        (A.invSqrt yPrev) (A.invSqrt yNext) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact isRegularizedAdditiveStep_iff_of_intertwine hA.invSqrt_isPosDefOp.injective fun α ↦
    invSqrt_apply_ringInverse_colSplit hA (hR α) (mul_nonneg hσ hτ) yPrev

/-- Each auxiliary substep `regularizedAuxSubstep` satisfies a weighted two-level step with
time step `p * τ` and weight `σ / p`. -/
theorem regularizedAuxSubstep_isWeightedTwoLevelStep {p : ℕ} (hp : 0 < p)
    (A_comp : Fin p → (E →L[ℝ] E)) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (hA : ∀ α : Fin p, 0 ≤ A_comp α) (wPrev : E) (α : Fin p) :
    IsWeightedTwoLevelStep 1 (A_comp α) ((p : ℝ) * τ) (σ / p) wPrev
      (regularizedAuxSubstep A_comp τ σ wPrev α) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpτ_pos : (0 : ℝ) < (p : ℝ) * τ := mul_pos hp_pos hτ
  obtain ⟨u, hu⟩ := isUnit_one_add_smul (hA α) (mul_nonneg hσ hτ.le)
  have hprod : (σ / p) * ((p : ℝ) * τ) = σ * τ := by field_simp
  rw [isWeightedTwoLevelStep_iff_isTwoLevelStep hpτ_pos.ne' (σ / p), isTwoLevelStep_iff,
    regularizedAuxSubstep_def, sub_sub_cancel_left, hprod, map_neg, map_smul]
  have hmul :
      (1 + (σ * τ) • A_comp α) (Ring.inverse (1 + (σ * τ) • A_comp α) (A_comp α wPrev)) =
        A_comp α wPrev := by
    rw [← hu, Ring.inverse_unit u]
    exact DFunLike.congr_fun u.mul_inv (A_comp α wPrev)
  rw [hmul, smul_neg, smul_smul, inv_mul_cancel₀ hpτ_pos.ne', one_smul, neg_add_cancel]

/-- Norm contraction `‖regularizedAuxSubstep ... α‖ ≤ ‖wPrev‖` for each auxiliary substep when
`σ ≥ p / 2`. -/
theorem norm_regularizedAuxSubstep_le {p : ℕ} (hp : 0 < p)
    (A_comp : Fin p → (E →L[ℝ] E)) {τ σ : ℝ} (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ)
    (hA : ∀ α : Fin p, 0 ≤ A_comp α) (wPrev : E) (α : Fin p) :
    ‖regularizedAuxSubstep A_comp τ σ wPrev α‖ ≤ ‖wPrev‖ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hσ0 : 0 ≤ σ := by linarith
  have hσdiv : 1 / 2 ≤ σ / p := by rw [le_div_iff₀ hp_pos]; linarith
  have hstep := regularizedAuxSubstep_isWeightedTwoLevelStep hp A_comp hτ hσ0 hA wPrev α
  have hnorm := weightedTwoLevelStep_deformedNorm_le (mul_pos hp_pos hτ) isPosDefOp_one
    (hA α) hσdiv hstep
  simpa only [deformedNorm_one] using hnorm

/-- Single-step norm contraction `‖wNext‖ ≤ ‖wPrev‖` for the regularized additive scheme under
`0 < p`, `0 < τ`, `(p : ℝ) / 2 ≤ σ`, and `∀ α, 0 ≤ A_comp α`. -/
theorem regularizedAdditiveStep_norm_le {p : ℕ} (hp : 0 < p)
    (A_comp : Fin p → (E →L[ℝ] E)) {τ σ : ℝ} (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ)
    (hA : ∀ α : Fin p, 0 ≤ A_comp α) {wPrev wNext : E}
    (hstep : IsRegularizedAdditiveStep A_comp τ σ wPrev wNext) :
    ‖wNext‖ ≤ ‖wPrev‖ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [(regularizedAdditiveStep_eq_average hp A_comp hτ.ne' σ wPrev wNext).mp hstep]
  calc ‖(p : ℝ)⁻¹ • ∑ α : Fin p, regularizedAuxSubstep A_comp τ σ wPrev α‖
      = (p : ℝ)⁻¹ * ‖∑ α : Fin p, regularizedAuxSubstep A_comp τ σ wPrev α‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le)]
    _ ≤ (p : ℝ)⁻¹ * ∑ α : Fin p, ‖regularizedAuxSubstep A_comp τ σ wPrev α‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (p : ℝ)⁻¹ * ∑ _α : Fin p, ‖wPrev‖ := by
        gcongr with α
        exact norm_regularizedAuxSubstep_le hp A_comp hτ hσ hA wPrev α
    _ = ‖wPrev‖ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hp_pos.ne', one_mul]

/-- **Regularized Additive Operator-Difference Scheme Stability Theorem**: under `0 < p`, `0 < τ`,
`(p : ℝ) / 2 ≤ σ`, and `∀ α : Fin p, 0 ≤ A_comp α`, any solution `w : ℕ → E` of
`IsRegularizedAdditiveScheme A_comp τ σ w` satisfies `‖w n‖ ≤ ‖w 0‖` for all `n : ℕ`. -/
theorem regularizedAdditive_stability {p : ℕ} (hp : 0 < p)
    (A_comp : Fin p → (E →L[ℝ] E)) {τ σ : ℝ} (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ)
    (hA : ∀ α : Fin p, 0 ≤ A_comp α) {w : ℕ → E}
    (hw : IsRegularizedAdditiveScheme A_comp τ σ w) (n : ℕ) :
    ‖w n‖ ≤ ‖w 0‖ := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact (regularizedAdditiveStep_norm_le hp A_comp hτ hσ hA (hw k)).trans ih

end FiniteDimRegularized

end MulticomponentSplitting

end NumericalAnalysis
