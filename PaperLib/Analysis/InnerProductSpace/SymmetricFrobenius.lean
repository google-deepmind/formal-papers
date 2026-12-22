module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
public import TauCeti.Analysis.InnerProductSpace.Trace.Free

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

/-!
# The Frobenius Euclidean Space of Real Symmetric Endomorphisms

This module equips the vector space `InnerProductSpace.SymmetricFrobenius A` of bounded symmetric
(self-adjoint) linear endomorphisms on a real inner product space `A` with its algebraic, Loewner
partial-order, and finite-dimensional Frobenius (Hilbert--Schmidt) inner-product structures under
standard Lean axioms:
$$\langle M, N \rangle_{\mathrm{F}} = \mathrm{tr}(M N).$$

On a finite-dimensional real inner product space `A`, `SymmetricFrobenius A` is a complete
finite-dimensional real Euclidean space in which:
* the symmetrization projection `symmPartCLM` sends $T \mapsto \tfrac{1}{2}(T + T^*)$ continuously
  onto `SymmetricFrobenius A`;
* the rank-one self-outer-product map `rankOneSelf` ($a \mapsto a \otimes a^*$) is smooth
  ($C^\infty$ and real-analytic) and represents evaluation of quadratic forms via
  $\langle M, a \otimes a^* \rangle_{\mathrm{F}} = \langle M a, a \rangle$;
* the trace functional `traceCLM` is represented by the identity operator
  `SymmetricFrobenius.id A`;
* congruence `conjCLM L` ($M \mapsto L^* M L$) is a continuous positive linear map satisfying
  $(\mathrm{conj}_L)^* = \mathrm{conj}_{L^*}$, preserving trace under isometric subspace inclusion
  and annihilating operators supported in the kernel of a target symmetric endomorphism;
* the Frobenius inner product of two positive semidefinite operators is nonnegative (Fejér's trace
  theorem);
* along any differentiable curve $M: \mathbb{R} \to (A \to_L A)$ of positive operators, the
  compression of the derivative $M'(t)$ to $\ker M(t)$ vanishes identically.

## Main declarations

* `InnerProductSpace.SymmetricFrobenius`: bundled symmetric continuous linear endomorphisms on a
  real inner product space `A`, with `Module ℝ`, `PartialOrder`, and (when
  `[FiniteDimensional ℝ A]`) Frobenius `NormedAddCommGroup`, `InnerProductSpace ℝ`, and
  `FiniteDimensional ℝ` instances.
* `InnerProductSpace.SymmetricFrobenius.inner_eq_sum_orthonormalBasis`,
  `InnerProductSpace.SymmetricFrobenius.norm_sq_eq_sum_orthonormalBasis`: orthonormal-basis
  expansions of the Frobenius inner product and squared norm.
* `InnerProductSpace.SymmetricFrobenius.toCLMCLM`,
  `InnerProductSpace.SymmetricFrobenius.symmPartCLM`,
  `InnerProductSpace.SymmetricFrobenius.rankOneSelf`,
  `InnerProductSpace.SymmetricFrobenius.traceCLM`,
  `InnerProductSpace.SymmetricFrobenius.conjCLM`: continuous linear inclusion, symmetrization,
  smooth rank-one quadratic-form representers, trace functional, and congruence operators.
* `InnerProductSpace.SymmetricFrobenius.inner_nonneg_of_isPositive`: Fejér's nonnegativity theorem
  for the Frobenius inner product of positive semidefinite endomorphisms.
* `Submodule.adjoint_orthogonalProjection_eq_subtypeL`,
  `InnerProductSpace.SymmetricFrobenius.traceCLM_conjCLM_orthogonalProjection`,
  `InnerProductSpace.SymmetricFrobenius.inner_conjCLM_orthogonalProjection_eq_zero_of_le_ker`:
  orthogonal projection adjoint identity, trace preservation, and kernel orthogonality.
* `ContinuousLinearMap.inner_deriv_eq_zero_of_isPositive_of_mem_ker`,
  `ContinuousLinearMap.orthogonalProjection_comp_deriv_comp_subtypeL_eq_zero`: vanishing of the
  kernel compression of the derivative of a nonnegative operator curve.
* `ContinuousLinearMap.exists_indefinite_curve_kernel_compression_deriv_ne_zero_finTwo`,
  `InnerProductSpace.SymmetricFrobenius.inner_rankOneSelf_finTwo_benchmark`,
  `InnerProductSpace.SymmetricFrobenius.exists_inner_neg_of_not_isPositive_finTwo`: concrete
  sharpness and benchmark witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* module scope (cf. R. Bhatia, *Matrix Analysis*, Springer, 1997;
  R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013).
* `InnerProductSpace.SymmetricFrobenius`,
  `InnerProductSpace.SymmetricFrobenius.isSelfAdjoint_toCLM`,
  `InnerProductSpace.SymmetricFrobenius.ofIsSelfAdjoint`,
  `InnerProductSpace.SymmetricFrobenius.toCLMLinear`,
  `InnerProductSpace.SymmetricFrobenius.id`,
  `InnerProductSpace.SymmetricFrobenius.IsPositive`.
* `InnerProductSpace.SymmetricFrobenius.inner_def`,
  `InnerProductSpace.SymmetricFrobenius.inner_eq_sum_orthonormalBasis`,
  `InnerProductSpace.SymmetricFrobenius.norm_sq_eq_sum_orthonormalBasis`.
* `InnerProductSpace.SymmetricFrobenius.toCLMCLM`,
  `InnerProductSpace.SymmetricFrobenius.symmPartCLM`,
  `InnerProductSpace.SymmetricFrobenius.rankOneSelf`,
  `InnerProductSpace.SymmetricFrobenius.traceCLM`,
  `InnerProductSpace.SymmetricFrobenius.conjCLM`.
*
  `InnerProductSpace.SymmetricFrobenius.symmPartCLM_of_isSelfAdjoint`,
  `InnerProductSpace.SymmetricFrobenius.isPositive_rankOneSelf`,
  `InnerProductSpace.SymmetricFrobenius.contDiff_rankOneSelf`,
  `InnerProductSpace.SymmetricFrobenius.inner_rankOneSelf`,
  `InnerProductSpace.SymmetricFrobenius.rankOneSelf_inner`,
  `InnerProductSpace.SymmetricFrobenius.norm_rankOneSelf`,
  `InnerProductSpace.SymmetricFrobenius.traceCLM_apply`,
  `InnerProductSpace.SymmetricFrobenius.traceCLM_rankOneSelf`.
*
  `InnerProductSpace.SymmetricFrobenius.adjoint_conjCLM`,
  `InnerProductSpace.SymmetricFrobenius.conjCLM_comp`,
  `InnerProductSpace.SymmetricFrobenius.conjCLM_adjoint_rankOneSelf`,
  `InnerProductSpace.SymmetricFrobenius.IsPositive.conjCLM`,
  `InnerProductSpace.SymmetricFrobenius.inner_nonneg_of_isPositive`,
  `Submodule.adjoint_orthogonalProjection_eq_subtypeL`,
  `InnerProductSpace.SymmetricFrobenius.traceCLM_conjCLM_orthogonalProjection`,
  `InnerProductSpace.SymmetricFrobenius.inner_conjCLM_orthogonalProjection_eq_zero_of_le_ker`.
*
  `ContinuousLinearMap.inner_deriv_eq_zero_of_isPositive_of_mem_ker`,
  `ContinuousLinearMap.orthogonalProjection_comp_deriv_comp_subtypeL_eq_zero`.
*
  `ContinuousLinearMap.exists_indefinite_curve_kernel_compression_deriv_ne_zero_finTwo`,
  `InnerProductSpace.SymmetricFrobenius.inner_rankOneSelf_finTwo_benchmark`,
  `InnerProductSpace.SymmetricFrobenius.exists_inner_neg_of_not_isPositive_finTwo`.

## References

* Raphaël Berthier, *The Multiple Timescales of Gradient Descent on the Edge of Stability: A
  Perturbative Derivation of the Central Flow*, arXiv:2609.01034 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

universe u v w

open Finset Module
open scoped InnerProduct InnerProductSpace

namespace InnerProductSpace

/-- The real vector space of bounded symmetric (self-adjoint) linear endomorphisms on a real inner
product space `A`. When `A` is finite-dimensional, `SymmetricFrobenius A` carries the Frobenius
inner product `⟪M, N⟫_ℝ = tr(M N)`. -/
@[ext]
structure SymmetricFrobenius (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] :
    Type u where
  /-- The underlying continuous linear endomorphism on `A`. -/
  toCLM : A →L[ℝ] A
  /-- The underlying continuous linear endomorphism is symmetric with respect to the inner product
  on `A`. -/
  isSymmetric_toCLM : (toCLM : A →ₗ[ℝ] A).IsSymmetric

namespace SymmetricFrobenius

section AlgebraicAndOrder

variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- On a complete real inner product space, the underlying continuous linear endomorphism of an
element of `SymmetricFrobenius A` is self-adjoint (`M.toCLM.adjoint = M.toCLM`). -/
theorem isSelfAdjoint_toCLM [CompleteSpace A] (M : SymmetricFrobenius A) :
    IsSelfAdjoint M.toCLM :=
  M.isSymmetric_toCLM.isSelfAdjoint

/-- Bundles a self-adjoint continuous linear endomorphism on a complete real inner product space
into `SymmetricFrobenius A`. -/
def ofIsSelfAdjoint [CompleteSpace A] (T : A →L[ℝ] A) (hT : IsSelfAdjoint T) :
    SymmetricFrobenius A :=
  ⟨T, hT.isSymmetric⟩

theorem ofIsSelfAdjoint_def [CompleteSpace A] (T : A →L[ℝ] A) (hT : IsSelfAdjoint T) :
    ofIsSelfAdjoint T hT = ⟨T, hT.isSymmetric⟩ := by
  rfl

@[simp]
theorem toCLM_ofIsSelfAdjoint [CompleteSpace A] (T : A →L[ℝ] A) (hT : IsSelfAdjoint T) :
    (ofIsSelfAdjoint T hT).toCLM = T := by
  rfl

@[simp]
theorem toCLM_inj {M N : SymmetricFrobenius A} : M.toCLM = N.toCLM ↔ M = N :=
  ⟨SymmetricFrobenius.ext, congrArg toCLM⟩

/-- The zero symmetric endomorphism. -/
instance : Zero (SymmetricFrobenius A) :=
  ⟨⟨0, LinearMap.IsSymmetric.zero⟩⟩

/-- Pointwise sum of symmetric endomorphisms. -/
instance : Add (SymmetricFrobenius A) :=
  ⟨fun M N ↦ ⟨M.toCLM + N.toCLM, M.isSymmetric_toCLM.add N.isSymmetric_toCLM⟩⟩

/-- Pointwise negation of a symmetric endomorphism. -/
instance : Neg (SymmetricFrobenius A) :=
  ⟨fun M ↦ ⟨-M.toCLM, by
    simpa [neg_one_smul] using M.isSymmetric_toCLM.smul (c := (-1 : ℝ)) (by simp)⟩⟩

/-- Pointwise difference of symmetric endomorphisms. -/
instance : Sub (SymmetricFrobenius A) :=
  ⟨fun M N ↦ ⟨M.toCLM - N.toCLM, M.isSymmetric_toCLM.sub N.isSymmetric_toCLM⟩⟩

/-- Real scalar multiplication on symmetric endomorphisms. -/
instance : SMul ℝ (SymmetricFrobenius A) :=
  ⟨fun c M ↦ ⟨c • M.toCLM, M.isSymmetric_toCLM.smul (by simp)⟩⟩

/-- Natural-number scalar multiplication on symmetric endomorphisms. -/
instance : SMul ℕ (SymmetricFrobenius A) :=
  ⟨fun n M ↦ ⟨n • M.toCLM, by
    intro x y
    change ⟪(n • M.toCLM) x, y⟫_ℝ = ⟪x, (n • M.toCLM) y⟫_ℝ
    rw [smul_apply, smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact congrArg ((n : ℝ) * ·) (M.isSymmetric_toCLM x y)⟩⟩

/-- Integer scalar multiplication on symmetric endomorphisms. -/
instance : SMul ℤ (SymmetricFrobenius A) :=
  ⟨fun n M ↦ ⟨n • M.toCLM, by
    intro x y
    change ⟪(n • M.toCLM) x, y⟫_ℝ = ⟪x, (n • M.toCLM) y⟫_ℝ
    rw [smul_apply, smul_apply, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact congrArg ((n : ℝ) * ·) (M.isSymmetric_toCLM x y)⟩⟩

@[simp]
theorem toCLM_zero : (0 : SymmetricFrobenius A).toCLM = 0 := by
  rfl

@[simp]
theorem toCLM_add (M N : SymmetricFrobenius A) : (M + N).toCLM = M.toCLM + N.toCLM := by
  rfl

@[simp]
theorem toCLM_neg (M : SymmetricFrobenius A) : (-M).toCLM = -M.toCLM := by
  rfl

@[simp]
theorem toCLM_sub (M N : SymmetricFrobenius A) : (M - N).toCLM = M.toCLM - N.toCLM := by
  rfl

@[simp]
theorem toCLM_smul (c : ℝ) (M : SymmetricFrobenius A) : (c • M).toCLM = c • M.toCLM := by
  rfl

@[simp]
theorem toCLM_nsmul (n : ℕ) (M : SymmetricFrobenius A) : (n • M).toCLM = n • M.toCLM := by
  rfl

@[simp]
theorem toCLM_zsmul (n : ℤ) (M : SymmetricFrobenius A) : (n • M).toCLM = n • M.toCLM := by
  rfl

/-- Additive commutative group structure on `SymmetricFrobenius A`. -/
instance : AddCommGroup (SymmetricFrobenius A) :=
  Function.Injective.addCommGroup toCLM (fun _ _ ↦ SymmetricFrobenius.ext)
    toCLM_zero toCLM_add toCLM_neg toCLM_sub (fun M n ↦ toCLM_nsmul n M)
    (fun M n ↦ toCLM_zsmul n M)

/-- Real vector space structure on `SymmetricFrobenius A`. -/
instance : Module ℝ (SymmetricFrobenius A) :=
  Function.Injective.module ℝ ⟨⟨toCLM, toCLM_zero⟩, toCLM_add⟩
    (fun _ _ ↦ SymmetricFrobenius.ext) toCLM_smul

/-- Linear embedding of `SymmetricFrobenius A` into `A →L[ℝ] A`. -/
def toCLMLinear : SymmetricFrobenius A →ₗ[ℝ] (A →L[ℝ] A) where
  toFun := toCLM
  map_add' := toCLM_add
  map_smul' := toCLM_smul

theorem toCLMLinear_def :
    (toCLMLinear : SymmetricFrobenius A →ₗ[ℝ] (A →L[ℝ] A)) =
      { toFun := toCLM, map_add' := toCLM_add, map_smul' := toCLM_smul } := by
  rfl

@[simp]
theorem toCLMLinear_apply (M : SymmetricFrobenius A) : toCLMLinear M = M.toCLM := by
  rfl

@[simp]
theorem toCLM_sum {ι : Type*} (s : Finset ι) (f : ι → SymmetricFrobenius A) :
    (∑ i ∈ s, f i).toCLM = ∑ i ∈ s, (f i).toCLM :=
  map_sum (toCLMLinear (A := A)) f s

end AlgebraicAndOrder

section Identity

/-- The identity operator bundled as an element of `SymmetricFrobenius A`. -/
def id (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] : SymmetricFrobenius A :=
  ⟨ContinuousLinearMap.id ℝ A, LinearMap.IsSymmetric.id⟩

theorem id_def (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] :
    SymmetricFrobenius.id A = ⟨ContinuousLinearMap.id ℝ A, LinearMap.IsSymmetric.id⟩ := by
  rfl

@[simp]
theorem toCLM_id {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] :
    (SymmetricFrobenius.id A).toCLM = ContinuousLinearMap.id ℝ A := by
  rfl

end Identity

section OrderAndRankOne

variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- A symmetric endomorphism `M` is positive semidefinite (`M.IsPositive`) if its underlying
continuous linear map is positive (`∀ x, 0 ≤ ⟪M.toCLM x, x⟫_ℝ`). -/
def IsPositive (M : SymmetricFrobenius A) : Prop :=
  M.toCLM.IsPositive

theorem isPositive_def : IsPositive (A := A) = fun M ↦ M.toCLM.IsPositive := by
  rfl

@[simp]
theorem isPositive_iff (M : SymmetricFrobenius A) : M.IsPositive ↔ M.toCLM.IsPositive := by
  rfl

/-- A symmetric endomorphism `M` is positive semidefinite if and only if its quadratic form is
nonnegative everywhere. -/
theorem isPositive_iff_forall_inner_nonneg (M : SymmetricFrobenius A) :
    M.IsPositive ↔ ∀ x : A, 0 ≤ ⟪M.toCLM x, x⟫_ℝ := by
  simp [ContinuousLinearMap.isPositive_iff, M.isSymmetric_toCLM]

/-- The zero symmetric endomorphism is positive semidefinite. -/
theorem isPositive_zero : (0 : SymmetricFrobenius A).IsPositive := by
  simp

/-- The identity symmetric endomorphism is positive semidefinite. -/
theorem isPositive_id : (SymmetricFrobenius.id A).IsPositive := by
  simp

/-- The sum of two positive semidefinite symmetric endomorphisms is positive semidefinite. -/
theorem IsPositive.add {M N : SymmetricFrobenius A} (hM : M.IsPositive) (hN : N.IsPositive) :
    (M + N).IsPositive :=
  ContinuousLinearMap.IsPositive.add hM hN

/-- Scaling a positive semidefinite symmetric endomorphism by a nonnegative real scalar preserves
positivity. -/
theorem IsPositive.smul_of_nonneg {M : SymmetricFrobenius A} (hM : M.IsPositive) {c : ℝ}
    (hc : 0 ≤ c) : (c • M).IsPositive :=
  ContinuousLinearMap.IsPositive.smul_of_nonneg hM hc

/-- Loewner partial order on `SymmetricFrobenius A`, induced from `A →L[ℝ] A` via
`M ≤ N ↔ M.toCLM ≤ N.toCLM`. -/
instance : PartialOrder (SymmetricFrobenius A) :=
  PartialOrder.lift toCLM fun _ _ ↦ SymmetricFrobenius.ext

/-- Characterization of the Loewner order on `SymmetricFrobenius A` via the underlying operators. -/
theorem le_iff_toCLM_le {M N : SymmetricFrobenius A} : M ≤ N ↔ M.toCLM ≤ N.toCLM := by
  rfl

/-- Nonnegativity in the Loewner partial order on `SymmetricFrobenius A` coincides with
`SymmetricFrobenius.IsPositive`. -/
theorem nonneg_iff_isPositive {M : SymmetricFrobenius A} : 0 ≤ M ↔ M.IsPositive := by
  rw [le_iff_toCLM_le, toCLM_zero, ContinuousLinearMap.nonneg_iff_isPositive, isPositive_iff]

/-- The symmetric rank-one self-outer-product `a ⊗ a*` (`x ↦ ⟪a, x⟫_ℝ • a`). -/
def rankOneSelf (a : A) : SymmetricFrobenius A :=
  ⟨InnerProductSpace.rankOne ℝ a a, InnerProductSpace.isSymmetric_rankOne_self a⟩

theorem rankOneSelf_def (a : A) :
    rankOneSelf a =
      ⟨InnerProductSpace.rankOne ℝ a a, InnerProductSpace.isSymmetric_rankOne_self a⟩ := by
  rfl

@[simp]
theorem toCLM_rankOneSelf (a : A) :
    (rankOneSelf a).toCLM = InnerProductSpace.rankOne ℝ a a := by
  rfl

/-- Every rank-one self-outer-product `rankOneSelf a` is positive semidefinite. -/
theorem isPositive_rankOneSelf (a : A) : (rankOneSelf a).IsPositive :=
  InnerProductSpace.isPositive_rankOne_self a

end OrderAndRankOne

/-! ### Finite-dimensional Frobenius Euclidean structure -/

section FrobeniusInnerProduct

variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

private lemma adjoint_toLinearMap_eq (M : SymmetricFrobenius A) :
    LinearMap.adjoint M.toCLM.toLinearMap = M.toCLM.toLinearMap := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  exact (M.isSymmetric_toCLM x y).symm

omit [FiniteDimensional ℝ A] in
private lemma trace_comp_eq_sum_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ A)
    (M N : SymmetricFrobenius A) :
    LinearMap.trace ℝ A (M.toCLM.toLinearMap ∘ₗ N.toCLM.toLinearMap) =
      ∑ i, ⟪M.toCLM (b i), N.toCLM (b i)⟫_ℝ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  exact (M.isSymmetric_toCLM (b i) (N.toCLM (b i))).symm

private lemma trace_self_eq_sum_norm_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ A)
    (M : SymmetricFrobenius A) :
    LinearMap.trace ℝ A (M.toCLM.toLinearMap ∘ₗ M.toCLM.toLinearMap) =
      ∑ i, ‖M.toCLM (b i)‖ ^ 2 := by
  have hadj := adjoint_toLinearMap_eq M
  simpa [hadj] using LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq M.toCLM.toLinearMap b

/-- Pre-inner-product core equipping `SymmetricFrobenius A` with `⟪M, N⟫_ℝ = tr(M N)`. -/
@[instance_reducible]
def frobeniusCore : InnerProductSpace.Core ℝ (SymmetricFrobenius A) where
  inner M N := LinearMap.trace ℝ A (M.toCLM.toLinearMap ∘ₗ N.toCLM.toLinearMap)
  conj_inner_symm M N := by
    simp only [RCLike.conj_to_real]
    exact LinearMap.trace_comp_comm' M.toCLM.toLinearMap N.toCLM.toLinearMap
  re_inner_nonneg M := by
    change 0 ≤ LinearMap.trace ℝ A (M.toCLM.toLinearMap ∘ₗ M.toCLM.toLinearMap)
    rw [trace_self_eq_sum_norm_sq (stdOrthonormalBasis ℝ A) M]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  add_left M N P := by
    simp [LinearMap.add_comp]
  smul_left M N r := by
    simp [LinearMap.smul_comp]
  definite M hM := by
    let b := stdOrthonormalBasis ℝ A
    rw [trace_self_eq_sum_norm_sq b M,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hM
    ext x
    rw [toCLM_zero, zero_apply, ← b.sum_repr x, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 : M.toCLM (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hM i hi))
    simp [hi0]

/-- Frobenius (Hilbert--Schmidt) normed additive group structure on `SymmetricFrobenius A` when
`A` is finite-dimensional. -/
instance : NormedAddCommGroup (SymmetricFrobenius A) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SymmetricFrobenius A) _ _ _
    (frobeniusCore (A := A))

/-- Frobenius inner product space structure `⟪M, N⟫_ℝ = tr(M N)` on `SymmetricFrobenius A` when
`A` is finite-dimensional. -/
instance : InnerProductSpace ℝ (SymmetricFrobenius A) :=
  InnerProductSpace.ofCore (frobeniusCore (A := A)).toCore

/-- Explicit formula for the Frobenius inner product on `SymmetricFrobenius A`:
`⟪M, N⟫_ℝ = tr(M N)`. -/
theorem inner_def (M N : SymmetricFrobenius A) :
    ⟪M, N⟫_ℝ = LinearMap.trace ℝ A (M.toCLM.toLinearMap ∘ₗ N.toCLM.toLinearMap) := by
  rfl

/-- Expansion of the Frobenius inner product of symmetric endomorphisms along any orthonormal
basis of `A`. -/
theorem inner_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ A)
    (M N : SymmetricFrobenius A) :
    ⟪M, N⟫_ℝ = ∑ i, ⟪M.toCLM (b i), N.toCLM (b i)⟫_ℝ :=
  trace_comp_eq_sum_inner b M N

/-- Expansion of the squared Frobenius norm of a symmetric endomorphism along any orthonormal
basis of `A`. -/
theorem norm_sq_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ A)
    (M : SymmetricFrobenius A) :
    ‖M‖ ^ 2 = ∑ i, ‖M.toCLM (b i)‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_def, trace_self_eq_sum_norm_sq b M]

/-- When `A` is finite-dimensional over `ℝ`, `SymmetricFrobenius A` is finite-dimensional over `ℝ`
(and hence complete). -/
instance : FiniteDimensional ℝ (SymmetricFrobenius A) :=
  FiniteDimensional.of_injective (toCLMLinear (A := A)) fun _ _ ↦ SymmetricFrobenius.ext

/-! ### Continuous linear operators, rank-one outer products, trace, and congruence -/

/-- Continuous linear inclusion of `SymmetricFrobenius A` into `A →L[ℝ] A`. -/
def toCLMCLM : SymmetricFrobenius A →L[ℝ] (A →L[ℝ] A) :=
  (toCLMLinear (A := A)).toContinuousLinearMap

theorem toCLMCLM_def :
    (toCLMCLM : SymmetricFrobenius A →L[ℝ] (A →L[ℝ] A)) =
      (toCLMLinear (A := A)).toContinuousLinearMap := by
  rfl

@[simp]
theorem toCLMCLM_apply (M : SymmetricFrobenius A) : toCLMCLM M = M.toCLM := by
  rfl

/-- Linear symmetrization map sending `T : A →L[ℝ] A` to `(2⁻¹ : ℝ) • (T + T.adjoint)` in
`SymmetricFrobenius A`. -/
def symmPartLinear : (A →L[ℝ] A) →ₗ[ℝ] SymmetricFrobenius A where
  toFun T := ofIsSelfAdjoint ((2⁻¹ : ℝ) • (T + T.adjoint)) <| by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [add_comm]
  map_add' S T := by
    ext x
    simp only [toCLM_ofIsSelfAdjoint, toCLM_add, map_add, smul_add]
    abel_nf
  map_smul' c T := by
    ext x
    simp [toCLM_ofIsSelfAdjoint, smul_comm c (2⁻¹ : ℝ)]

@[simp]
theorem toCLM_symmPartLinear_apply (T : A →L[ℝ] A) :
    (symmPartLinear T).toCLM = (2⁻¹ : ℝ) • (T + T.adjoint) := by
  rfl

/-- Continuous linear symmetrization map sending `T : A →L[ℝ] A` to `(2⁻¹ : ℝ) • (T + T.adjoint)`
in `SymmetricFrobenius A`. -/
def symmPartCLM : (A →L[ℝ] A) →L[ℝ] SymmetricFrobenius A :=
  (symmPartLinear (A := A)).toContinuousLinearMap

theorem symmPartCLM_def :
    (symmPartCLM : (A →L[ℝ] A) →L[ℝ] SymmetricFrobenius A) =
      (symmPartLinear (A := A)).toContinuousLinearMap := by
  rfl

@[simp]
theorem toCLM_symmPartCLM_apply (T : A →L[ℝ] A) :
    (symmPartCLM T).toCLM = (2⁻¹ : ℝ) • (T + T.adjoint) := by
  rfl

/-- Symmetrizing an already self-adjoint continuous linear operator leaves it unchanged. -/
theorem symmPartCLM_of_isSelfAdjoint {T : A →L[ℝ] A} (hT : IsSelfAdjoint T) :
    (symmPartCLM T).toCLM = T := by
  rw [toCLM_symmPartCLM_apply, hT.adjoint_eq, ← two_smul ℝ T, smul_smul]
  norm_num

@[simp]
theorem symmPartCLM_toCLM (M : SymmetricFrobenius A) : symmPartCLM M.toCLM = M := by
  ext x
  rw [symmPartCLM_of_isSelfAdjoint M.isSelfAdjoint_toCLM]

/-- The rank-one self-outer-product map `a ↦ rankOneSelf a` is smooth of arbitrary order `n`
(including `n = ⊤`, i.e. real-analytic) on a finite-dimensional real inner product space `A`. -/
theorem contDiff_rankOneSelf {n : WithTop ℕ∞} : ContDiff ℝ n (rankOneSelf (A := A)) := by
  have hEq : (rankOneSelf (A := A)) =
      fun a : A ↦ symmPartCLM (InnerProductSpace.rankOne ℝ a a) := by
    funext a
    rw [← toCLM_rankOneSelf, symmPartCLM_toCLM]
  rw [hEq]
  exact (symmPartCLM (A := A)).contDiff.comp
    (InnerProductSpace.rankOne ℝ (E := A) (F := A)).contDiff_apply_self

/-- Representing property of `rankOneSelf` on the right of the Frobenius inner product:
`⟪M, rankOneSelf a⟫_ℝ = ⟪M.toCLM a, a⟫_ℝ`. -/
@[simp]
theorem inner_rankOneSelf (M : SymmetricFrobenius A) (a : A) :
    ⟪M, rankOneSelf a⟫_ℝ = ⟪M.toCLM a, a⟫_ℝ := by
  rw [inner_def, toCLM_rankOneSelf]
  exact (InnerProductSpace.trace_mul_rankOne M.toCLM a a).trans (real_inner_comm _ _)

/-- Representing property of `rankOneSelf` on the left of the Frobenius inner product:
`⟪rankOneSelf a, M⟫_ℝ = ⟪M.toCLM a, a⟫_ℝ`. -/
@[simp]
theorem rankOneSelf_inner (a : A) (M : SymmetricFrobenius A) :
    ⟪rankOneSelf a, M⟫_ℝ = ⟪M.toCLM a, a⟫_ℝ := by
  rw [real_inner_comm, inner_rankOneSelf]

/-- The Frobenius norm of `rankOneSelf a` equals `‖a‖ ^ 2`. -/
theorem norm_rankOneSelf (a : A) : ‖rankOneSelf a‖ = ‖a‖ ^ 2 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_rankOneSelf, toCLM_rankOneSelf,
    InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, ← sq, Real.sqrt_sq (sq_nonneg ‖a‖)]

/-- The continuous linear trace functional on `SymmetricFrobenius A`, defined as the Frobenius
inner product against `SymmetricFrobenius.id A`. -/
def traceCLM : SymmetricFrobenius A →L[ℝ] ℝ :=
  innerSL ℝ (SymmetricFrobenius.id A)

theorem traceCLM_def :
    (traceCLM : SymmetricFrobenius A →L[ℝ] ℝ) = innerSL ℝ (SymmetricFrobenius.id A) := by
  rfl

@[simp]
theorem traceCLM_apply (M : SymmetricFrobenius A) :
    traceCLM M = LinearMap.trace ℝ A M.toCLM.toLinearMap := by
  rw [traceCLM_def, innerSL_apply_apply, inner_def, toCLM_id]
  simp

/-- Evaluating `traceCLM` on `rankOneSelf a` yields `‖a‖ ^ 2`. -/
theorem traceCLM_rankOneSelf (a : A) : traceCLM (rankOneSelf a) = ‖a‖ ^ 2 := by
  rw [traceCLM_def, innerSL_apply_apply, inner_rankOneSelf, toCLM_id, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]

end FrobeniusInnerProduct

/-! ### Congruence operators, Fejér nonnegativity, and subspace projections -/

section CongruenceAndFejer

variable {A : Type u} {B : Type v} {C : Type w}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]

/-- Linear congruence map sending `M : SymmetricFrobenius A` to `L.adjoint ∘L M.toCLM ∘L L` in
`SymmetricFrobenius B`. -/
def conjLinear (L : B →L[ℝ] A) : SymmetricFrobenius A →ₗ[ℝ] SymmetricFrobenius B where
  toFun M := ofIsSelfAdjoint (L.adjoint ∘L M.toCLM ∘L L) (M.isSelfAdjoint_toCLM.adjoint_conj L)
  map_add' M N := by
    ext b
    simp
  map_smul' c M := by
    ext b
    simp

@[simp]
theorem toCLM_conjLinear_apply (L : B →L[ℝ] A) (M : SymmetricFrobenius A) :
    (conjLinear L M).toCLM = L.adjoint ∘L M.toCLM ∘L L := by
  rfl

/-- Continuous linear congruence operator sending `M : SymmetricFrobenius A` to
`L.adjoint ∘L M.toCLM ∘L L` in `SymmetricFrobenius B`. -/
def conjCLM (L : B →L[ℝ] A) : SymmetricFrobenius A →L[ℝ] SymmetricFrobenius B :=
  (conjLinear L).toContinuousLinearMap

theorem conjCLM_def (L : B →L[ℝ] A) :
    conjCLM L = (conjLinear L).toContinuousLinearMap := by
  rfl

@[simp]
theorem toCLM_conjCLM_apply (L : B →L[ℝ] A) (M : SymmetricFrobenius A) :
    (conjCLM L M).toCLM = L.adjoint ∘L M.toCLM ∘L L := by
  rfl

/-- The Frobenius adjoint of congruence by `L` is congruence by `L.adjoint`:
`(conjCLM L).adjoint = conjCLM L.adjoint`. -/
theorem adjoint_conjCLM (L : B →L[ℝ] A) : (conjCLM L).adjoint = conjCLM L.adjoint := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro N M
  rw [inner_def, inner_def, toCLM_conjCLM_apply, toCLM_conjCLM_apply,
    ContinuousLinearMap.adjoint_adjoint]
  simp only [ContinuousLinearMap.toLinearMap_comp]
  have hcomp :
      (L.toLinearMap ∘ₗ N.toCLM.toLinearMap ∘ₗ L.adjoint.toLinearMap) ∘ₗ M.toCLM.toLinearMap =
        L.toLinearMap ∘ₗ (N.toCLM.toLinearMap ∘ₗ L.adjoint.toLinearMap ∘ₗ M.toCLM.toLinearMap) := by
    ext x
    rfl
  rw [hcomp, LinearMap.trace_comp_comm']
  rfl

/-- Contravariant functoriality of `conjCLM` with respect to operator composition. -/
theorem conjCLM_comp (L₁ : B →L[ℝ] A) (L₂ : C →L[ℝ] B) :
    conjCLM (L₁ ∘L L₂) = (conjCLM L₂).comp (conjCLM L₁) := by
  ext M x
  simp [ContinuousLinearMap.comp_assoc]

/-- Pushing forward a rank-one self-outer-product along `conjCLM L.adjoint` maps `rankOneSelf b`
to `rankOneSelf (L b)`. -/
@[simp]
theorem conjCLM_adjoint_rankOneSelf (L : B →L[ℝ] A) (b : B) :
    conjCLM L.adjoint (rankOneSelf b) = rankOneSelf (L b) := by
  ext a
  simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Congruence by any continuous linear map preserves positive semidefiniteness. -/
theorem IsPositive.conjCLM {M : SymmetricFrobenius A} (hM : M.IsPositive) (L : B →L[ℝ] A) :
    (SymmetricFrobenius.conjCLM L M).IsPositive := by
  rw [isPositive_iff, toCLM_conjCLM_apply]
  exact ContinuousLinearMap.IsPositive.adjoint_conj hM L

/-- **Fejér's trace theorem**: the Frobenius inner product of two positive semidefinite symmetric
endomorphisms on a finite-dimensional real inner product space is nonnegative. -/
theorem inner_nonneg_of_isPositive {M N : SymmetricFrobenius A} (hM : M.IsPositive)
    (hN : N.IsPositive) : 0 ≤ ⟪M, N⟫_ℝ := by
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hN
  have hN_sum : N = ∑ i : Fin m, rankOneSelf (u i) := by
    ext x
    simp [hu]
  rw [hN_sum, inner_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [inner_rankOneSelf]
    exact hM.inner_nonneg_left (u i)

end CongruenceAndFejer

end SymmetricFrobenius

end InnerProductSpace

/-! ### Orthogonal projection adjoint, trace preservation, and kernel complementarity -/

namespace Submodule

/-- On a complete real inner product space `E`, the adjoint of the orthogonal projection onto a
subspace `U` admitting an orthogonal projection is the isometric subspace inclusion `U.subtypeL`. -/
theorem adjoint_orthogonalProjection_eq_subtypeL {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] :
    have : CompleteSpace U := U.completeSpace_coe_of_hasOrthogonalProjection
    U.orthogonalProjectionOnto.adjoint = U.subtypeL :=
  have : CompleteSpace U := U.completeSpace_coe_of_hasOrthogonalProjection
  U.adjoint_orthogonalProjectionOnto

end Submodule

namespace InnerProductSpace.SymmetricFrobenius

section SubspaceProjection

variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- Embedding a symmetric endomorphism `N` on a subspace `U ≤ A` into `SymmetricFrobenius A` via
congruence by `U.orthogonalProjectionOnto` preserves the trace. -/
theorem traceCLM_conjCLM_orthogonalProjection (U : Submodule ℝ A) (N : SymmetricFrobenius U) :
    traceCLM (conjCLM U.orthogonalProjectionOnto N) = traceCLM N := by
  rw [traceCLM_def, traceCLM_def, innerSL_apply_apply, innerSL_apply_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_conjCLM,
    U.adjoint_orthogonalProjectionOnto]
  have hid : conjCLM U.subtypeL (SymmetricFrobenius.id A) = SymmetricFrobenius.id U := by
    ext u
    simp [U.adjoint_subtypeL]
  rw [hid]

/-- If `U` lies in the kernel of a symmetric endomorphism `T` on `A`, then any symmetric
endomorphism on `U` embedded via `conjCLM U.orthogonalProjectionOnto` is Frobenius-orthogonal to
`T`. -/
theorem inner_conjCLM_orthogonalProjection_eq_zero_of_le_ker {T : SymmetricFrobenius A}
    {U : Submodule ℝ A} (hU : U ≤ LinearMap.ker T.toCLM.toLinearMap) (N : SymmetricFrobenius U) :
    ⟪conjCLM U.orthogonalProjectionOnto N, T⟫_ℝ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_conjCLM,
    U.adjoint_orthogonalProjectionOnto]
  have hzero : conjCLM U.subtypeL T = 0 := by
    ext u
    have hu : T.toCLM u = 0 := hU u.property
    simp [hu]
  rw [hzero, inner_zero_right]

end SubspaceProjection

end InnerProductSpace.SymmetricFrobenius

/-! ### Loewner kernel derivative vanishing -/

namespace ContinuousLinearMap

section LoewnerKernelDeriv

private lemma hasDerivAt_inner_apply {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {M : ℝ → A →L[ℝ] A} {M' : A →L[ℝ] A} {t : ℝ} (hderiv : HasDerivAt M M' t) (x y : A) :
    HasDerivAt (fun s : ℝ ↦ ⟪M s x, y⟫_ℝ) ⟪M' x, y⟫_ℝ t := by
  let L : (A →L[ℝ] A) →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ A x)
  have hL : HasDerivAt (L ∘ M) (L M') t := L.hasFDerivAt.comp_hasDerivAt t hderiv
  simpa [L, Function.comp_def, real_inner_comm] using hL

/-- Along any differentiable curve `M : ℝ → A →L[ℝ] A` of positive operators on a real inner
product space `A`, the bilinear form `⟪M' u, v⟫_ℝ` of the derivative `M'` at `t` vanishes for all
`u, v ∈ ker (M t)`. -/
theorem inner_deriv_eq_zero_of_isPositive_of_mem_ker {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] {M : ℝ → A →L[ℝ] A} {M' : A →L[ℝ] A} {t : ℝ}
    (hpos : ∀ s : ℝ, (M s).IsPositive) (hderiv : HasDerivAt M M' t)
    {u v : A} (hu : u ∈ LinearMap.ker (M t).toLinearMap)
    (hv : v ∈ LinearMap.ker (M t).toLinearMap) :
    ⟪M' u, v⟫_ℝ = 0 := by
  have hdiag : ∀ w ∈ LinearMap.ker (M t).toLinearMap, ⟪M' w, w⟫_ℝ = 0 := by
    intro w hw
    have hw0 : M t w = 0 := hw
    have hmin : IsLocalMin (fun s : ℝ ↦ ⟪M s w, w⟫_ℝ) t := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      simp only [hw0, inner_zero_left]
      exact (hpos s).inner_nonneg_left w
    exact hmin.hasDerivAt_eq_zero (hasDerivAt_inner_apply hderiv w w)
  have hsymm : ⟪M' v, u⟫_ℝ = ⟪M' u, v⟫_ℝ := by
    have hd₁ := hasDerivAt_inner_apply hderiv v u
    have hd₂ : HasDerivAt (fun s : ℝ ↦ ⟪M s v, u⟫_ℝ) ⟪M' u, v⟫_ℝ t := by
      have hfun : (fun s : ℝ ↦ ⟪M s v, u⟫_ℝ) = fun s : ℝ ↦ ⟪M s u, v⟫_ℝ := by
        funext s
        rw [(hpos s).inner_left_eq_inner_right, real_inner_comm]
      rw [hfun]
      exact hasDerivAt_inner_apply hderiv u v
    exact hd₁.unique hd₂
  have huv : u + v ∈ LinearMap.ker (M t).toLinearMap := Submodule.add_mem _ hu hv
  have hsum := hdiag (u + v) huv
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hdiag u hu, hdiag v hv,
    hsymm] at hsum
  linarith

/-- Along any differentiable curve `M : ℝ → A →L[ℝ] A` of positive operators on a complete real
inner product space `A`, compressing the derivative `M'` at `t` to `ker (M t)` yields zero:
`P_{ker (M t)} ∘L M' ∘L ι_{ker (M t)} = 0`. -/
theorem orthogonalProjection_comp_deriv_comp_subtypeL_eq_zero {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [CompleteSpace A] {M : ℝ → A →L[ℝ] A} {M' : A →L[ℝ] A} {t : ℝ}
    (hpos : ∀ s : ℝ, (M s).IsPositive) (hderiv : HasDerivAt M M' t) :
    have : (LinearMap.ker (M t).toLinearMap).HasOrthogonalProjection :=
      Submodule.hasOrthogonalProjection_iff_isClosed.mpr (M t).isClosed_ker
    (LinearMap.ker (M t).toLinearMap).orthogonalProjectionOnto ∘L M' ∘L
        (LinearMap.ker (M t).toLinearMap).subtypeL = 0 := by
  have : (LinearMap.ker (M t).toLinearMap).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_isClosed.mpr (M t).isClosed_ker
  set K := LinearMap.ker (M t).toLinearMap
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [zero_apply, inner_zero_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, K.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.subtypeL_apply]
  exact inner_deriv_eq_zero_of_isPositive_of_mem_ker hpos hderiv u.property v.property

end LoewnerKernelDeriv

/-! ### Sharpness and benchmark witnesses on `ℝ²` -/

/-- **Sharpness of global positivity in Loewner kernel derivative vanishing**: the linear curve
`M s = s • id` on `EuclideanSpace ℝ (Fin 2)` satisfies `M 0 = 0` (`ker (M 0) = ⊤`) and
`HasDerivAt M id 0`, fails positivity for `s < 0`, and has nonzero kernel compression derivative at
`t = 0`. -/
theorem exists_indefinite_curve_kernel_compression_deriv_ne_zero_finTwo :
    ∃ (M : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (M' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      M 0 = 0 ∧
      HasDerivAt M M' 0 ∧
      (¬ ∀ s : ℝ, (M s).IsPositive) ∧
      (LinearMap.ker (M 0).toLinearMap).orthogonalProjectionOnto ∘L M' ∘L
          (LinearMap.ker (M 0).toLinearMap).subtypeL ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let I : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀_self : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  refine ⟨fun s ↦ s • I, I, zero_smul ℝ I, ?_, ?_, ?_⟩
  · let f : ℝ →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I
    have hf : HasDerivAt (fun s : ℝ ↦ f s) (f 1) 0 := f.hasDerivAt
    simpa [f] using hf
  · intro hpos
    have h := (hpos (-1)).inner_nonneg_left e₀
    have he₀ : ⟪((-1 : ℝ) • I) e₀, e₀⟫_ℝ = -1 := by
      rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real, he₀_self]
      norm_num
    linarith
  · intro hzero
    have he₀_ker : e₀ ∈ LinearMap.ker ((0 : ℝ) • I).toLinearMap := by simp
    let u : LinearMap.ker ((0 : ℝ) • I).toLinearMap := ⟨e₀, he₀_ker⟩
    have hu := congrArg (fun T ↦ ⟪T u, u⟫_ℝ) hzero
    simp only [zero_apply, inner_zero_left, ContinuousLinearMap.comp_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, Submodule.subtypeL_apply, I] at hu
    have he₀_norm : ⟪(ContinuousLinearMap.id ℝ E) e₀, e₀⟫_ℝ = 1 := by
      rw [ContinuousLinearMap.id_apply, he₀_self]
    exact one_ne_zero (he₀_norm.symm.trans hu)

end ContinuousLinearMap

namespace InnerProductSpace.SymmetricFrobenius

/-- Concrete rank-one Frobenius inner-product, norm, and trace benchmark on
`EuclideanSpace ℝ (Fin 2)`: for `v = !₂[1, 2]` and `w = !₂[3, -1]`,
`⟪rankOneSelf v, rankOneSelf w⟫_ℝ = 1`, `traceCLM (rankOneSelf v) = 5`, and
`‖rankOneSelf v‖ = 5`. -/
theorem inner_rankOneSelf_finTwo_benchmark :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 2]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), -1]
    ⟪rankOneSelf v, rankOneSelf w⟫_ℝ = 1 ∧
      traceCLM (rankOneSelf v) = 5 ∧
      ‖rankOneSelf v‖ = 5 := by
  intro v w
  have hvw : ⟪v, w⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [v, w]
    norm_num
  have hvv : ‖v‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [v]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_rankOneSelf, toCLM_rankOneSelf, InnerProductSpace.rankOne_apply, inner_smul_left,
      RCLike.conj_to_real, hvw]
    norm_num
  · rw [traceCLM_rankOneSelf, hvv]
  · rw [norm_rankOneSelf, hvv]

/-- **Sharpness of Fejér nonnegativity**: on `EuclideanSpace ℝ (Fin 2)`, there exist a positive
semidefinite operator `M` and an indefinite symmetric operator `N` (`¬ N.IsPositive`) with strictly
negative Frobenius inner product `⟪M, N⟫_ℝ = -1 < 0`. -/
theorem exists_inner_neg_of_not_isPositive_finTwo :
    ∃ M N : SymmetricFrobenius (EuclideanSpace ℝ (Fin 2)),
      M.IsPositive ∧ ¬ N.IsPositive ∧ ⟪M, N⟫_ℝ < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let M := rankOneSelf e₀
  let N := rankOneSelf e₁ - rankOneSelf e₀
  refine ⟨M, N, isPositive_rankOneSelf e₀, ?_, ?_⟩
  · rw [isPositive_iff_forall_inner_nonneg]
    push Not
    refine ⟨e₀, ?_⟩
    simp [N, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
  · have hMN : ⟪M, N⟫_ℝ = -1 := by
      rw [show N = rankOneSelf e₁ - rankOneSelf e₀ from rfl, inner_sub_right]
      rw [show M = rankOneSelf e₀ from rfl, inner_rankOneSelf, inner_rankOneSelf]
      simp [e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    linarith

end InnerProductSpace.SymmetricFrobenius

end
