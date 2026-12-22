module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Positive Square Roots and Heinz–Kato Antitonicity for Strictly Positive Operators

This module develops the functional calculus of unbounded self-adjoint operators with a strict
positive lower bound over an `RCLike` scalar field under standard Lean axioms. Given a
self-adjoint partial linear operator `A : H →ₗ.[𝕜] H` satisfying `A.HasLowerBound α` with
`0 < α`, we construct its bounded nonnegative inverse `posDefInv A`, its bounded inverse square
root `posDefInvSqrt A := CFC.sqrt (posDefInv A)`, and its unbounded positive self-adjoint square
root `posDefSqrt A`. We further establish closed-graph relative boundedness `compPosDefInv`, the
Heinz–Kato domain and form-norm monotonicity theorem, Kato's Loewner antitonicity of bounded
inverses (Theorem VI.2.21), and domain/lower-bound formulas for finite sums of partial linear
operators.

## Main declarations

* `LinearPMap.posDefInv`: bounded inverse `-A.resolvent 0 : H →L[𝕜] H` of a strictly positive
  self-adjoint operator `A`.
* `LinearPMap.posDefInvSqrt`: bounded inverse square root `CFC.sqrt (posDefInv A) : H →L[𝕜] H`.
* `LinearPMap.posDefSqrt`: unbounded positive self-adjoint square root `A^{1/2} : H →ₗ.[𝕜] H`
  with domain `LinearMap.range (posDefInvSqrt A).toLinearMap`, together with
  `LinearPMap.domain_core_posDefSqrt`.
* `LinearPMap.compPosDefInv`: bounded composition `B A⁻¹ : H →L[𝕜] H` for closed `B` with
  `A.domain ≤ B.domain`, proved via the closed graph theorem.
* `LinearPMap.posDefSqrt_domain_le_of_form_le`, `LinearPMap.norm_posDefSqrt_le_of_form_le`, and
  `LinearPMap.posDefInv_antitone`: Heinz–Kato monotonicity and Kato inverse antitonicity.
* `LinearPMap.finset_sum_domain`, `LinearPMap.hasLowerBound_finset_sum`: domains and lower
  bounds for finite sums of partial linear operators.
* `ContinuousLinearMap.invSqrt_comp_self`, `ContinuousLinearMap.ringInverse_antitone`, and
  `ContinuousLinearMap.norm_invSqrt_le_of_le`: bounded Loewner inverse and form-norm antitonicity.

## References

* Nana Dikhaminjia, Jemal Rogava, Mikheil Tsiklauri, *Parallel Type Decomposition Scheme for
  Quasi-Linear Abstract Hyperbolic Equation*, arXiv:2202.12381 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

/-! ### 1. Bounded inverse `posDefInv` of a strictly positive self-adjoint operator -/

section PosDefInv

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bounded inverse candidate `-A.resolvent 0` associated with a partial linear operator `A`.
When `A` is self-adjoint with strict positive lower bound `0 < α`, this is the bounded
nonnegative self-adjoint inverse `A⁻¹ : H →L[𝕜] H`. -/
noncomputable def posDefInv (A : H →ₗ.[𝕜] H) : H →L[𝕜] H :=
  -A.resolvent 0

theorem posDefInv_def (A : H →ₗ.[𝕜] H) : posDefInv A = -A.resolvent 0 := by rfl

variable [CompleteSpace H]

/-- Zero belongs to the continuous resolvent set of any self-adjoint operator with strict positive
lower bound `0 < α`. -/
theorem posDefZero_mem_resolventSet {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    (0 : 𝕜) ∈ A.continuousResolventSet := by
  simpa using hA.ofReal_mem_continuousResolventSet_of_lt
    (fun x ↦ by rw [inner_re_symm]; exact hA_lb.le_re_inner x) hα

/-- `posDefInv A` maps every vector of `H` into `A.domain`. -/
theorem posDefInv_mem_domain {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (x : H) :
    posDefInv A x ∈ A.domain := by
  change -(A.resolvent 0 x) ∈ A.domain
  exact A.domain.neg_mem (resolvent_mem_domain (posDefZero_mem_resolventSet hA hA_lb hα) x)

/-- Right-inverse identity `A (posDefInv A x) = x` on all of `H`. -/
theorem apply_posDefInv {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (x : H) :
    A ⟨posDefInv A x, posDefInv_mem_domain hA hA_lb hα x⟩ = x := by
  have h0 := posDefZero_mem_resolventSet hA hA_lb hα
  have hmem : A.resolvent 0 x ∈ A.domain := resolvent_mem_domain h0 x
  have heq : (⟨posDefInv A x, posDefInv_mem_domain hA hA_lb hα x⟩ : A.domain) =
      -⟨A.resolvent 0 x, hmem⟩ := by
    ext
    simp [posDefInv_def]
  rw [heq, map_neg, apply_resolvent h0 x, zero_smul, zero_sub, neg_neg]

/-- Left-inverse identity `posDefInv A (A u) = u` for every `u : A.domain`. -/
theorem posDefInv_apply_self {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (u : A.domain) :
    posDefInv A (A u) = (u : H) := by
  have h0 := posDefZero_mem_resolventSet hA hA_lb hα
  have h := resolvent_smul_sub_apply h0 u
  rw [zero_smul, zero_sub, (A.resolvent 0).map_neg] at h
  change -(A.resolvent 0 (A u)) = (u : H)
  exact h

/-- `posDefInv A` is injective whenever `A` is self-adjoint with strict positive lower bound. -/
theorem posDefInv_injective {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    Function.Injective (posDefInv A) := by
  intro x y hxy
  have hx := apply_posDefInv hA hA_lb hα x
  have hy := apply_posDefInv hA hA_lb hα y
  rw [← hx, ← hy]
  congr 1
  exact Subtype.ext hxy

/-- The linear range of `posDefInv A` equals `A.domain`. -/
theorem range_posDefInv {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    LinearMap.range (posDefInv A).toLinearMap = A.domain := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact posDefInv_mem_domain hA hA_lb hα y
  · intro hx
    exact ⟨A ⟨x, hx⟩, posDefInv_apply_self hA hA_lb hα ⟨x, hx⟩⟩

/-- `posDefInv A` is a self-adjoint bounded linear operator. -/
theorem isSelfAdjoint_posDefInv {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    IsSelfAdjoint (posDefInv A) := by
  rw [posDefInv_def]
  exact (hA.isSelfAdjoint_resolvent (posDefZero_mem_resolventSet hA hA_lb hα) (by simp)).neg

/-- `posDefInv A` is nonnegative in the Loewner order on `H →L[𝕜] H`. -/
theorem posDefInv_nonneg {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    0 ≤ posDefInv A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_posDefInv hA hA_lb hα)), fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  set u : A.domain := ⟨posDefInv A x, posDefInv_mem_domain hA hA_lb hα x⟩
  have hAu : A u = x := apply_posDefInv hA hA_lb hα x
  have hre : RCLike.re ⟪posDefInv A x, x⟫_𝕜 = RCLike.re ⟪(u : H), A u⟫_𝕜 := by
    change RCLike.re ⟪(u : H), x⟫_𝕜 = RCLike.re ⟪(u : H), A u⟫_𝕜
    rw [hAu]
  rw [hre]
  exact (hA_lb.isNonnegative hα.le).re_inner_nonneg u

/-- Operator-norm bound `‖posDefInv A‖ ≤ α⁻¹` from strict lower bound `0 < α`. -/
theorem norm_posDefInv_le {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    ‖posDefInv A‖ ≤ α⁻¹ := by
  rw [posDefInv_def, norm_neg]
  refine hA.norm_resolvent_le_of_norm_le hα fun x ↦ ?_
  simpa [zero_smul, norm_neg] using hA_lb.mul_norm_le_norm_sub_smul 0 x

/-- Loewner upper bound `posDefInv A ≤ α⁻¹ • 1`. -/
theorem posDefInv_le_inv_smul_one [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {A : H →ₗ.[𝕜] H} {α : ℝ} (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    posDefInv A ≤ α⁻¹ • (1 : H →L[𝕜] H) :=
  (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
    (posDefInv_nonneg hA hA_lb hα) (inv_nonneg.mpr hα.le)).mp
    (norm_posDefInv_le hA hA_lb hα)

end PosDefInv

/-! ### 2. Bounded inverse square root `posDefInvSqrt` -/

section PosDefInvSqrt

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- Bounded inverse square root `CFC.sqrt (posDefInv A) : H →L[𝕜] H`. When `A` is self-adjoint
with strict positive lower bound `0 < α`, this is `A^{-1/2}`. -/
noncomputable def posDefInvSqrt (A : H →ₗ.[𝕜] H) : H →L[𝕜] H :=
  CFC.sqrt (posDefInv A)

theorem posDefInvSqrt_def (A : H →ₗ.[𝕜] H) :
    posDefInvSqrt A = CFC.sqrt (posDefInv A) := by rfl

/-- `posDefInvSqrt A` is nonnegative in the Loewner order. -/
theorem posDefInvSqrt_nonneg (A : H →ₗ.[𝕜] H) :
    0 ≤ posDefInvSqrt A := by
  rw [posDefInvSqrt_def]
  exact CFC.sqrt_nonneg (posDefInv A)

/-- `posDefInvSqrt A` is a self-adjoint bounded operator. -/
theorem isSelfAdjoint_posDefInvSqrt (A : H →ₗ.[𝕜] H) :
    IsSelfAdjoint (posDefInvSqrt A) :=
  (posDefInvSqrt_nonneg A).isSelfAdjoint

/-- Algebraic square identity `(posDefInvSqrt A)² = posDefInv A`. -/
theorem posDefInvSqrt_comp_posDefInvSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    posDefInvSqrt A ∘L posDefInvSqrt A = posDefInv A := by
  rw [posDefInvSqrt_def]
  exact ContinuousLinearMap.cfcSqrt_comp_cfcSqrt (posDefInv_nonneg hA hA_lb hα)

/-- Pointwise square identity `posDefInvSqrt A (posDefInvSqrt A x) = posDefInv A x`. -/
theorem posDefInvSqrt_apply_posDefInvSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (x : H) :
    posDefInvSqrt A (posDefInvSqrt A x) = posDefInv A x :=
  DFunLike.congr_fun (posDefInvSqrt_comp_posDefInvSqrt hA hA_lb hα) x

/-- Loewner upper bound `posDefInvSqrt A ≤ (Real.sqrt α)⁻¹ • 1`. -/
theorem posDefInvSqrt_le_inv_sqrt_smul_one {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    posDefInvSqrt A ≤ (Real.sqrt α)⁻¹ • (1 : H →L[𝕜] H) := by
  rw [posDefInvSqrt_def, ← Real.sqrt_inv]
  exact ContinuousLinearMap.cfcSqrt_le_sqrt_smul_one (posDefInv_le_inv_smul_one hA hA_lb hα)

/-- Operator-norm bound `‖posDefInvSqrt A‖ ≤ (Real.sqrt α)⁻¹`. -/
theorem norm_posDefInvSqrt_le {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    ‖posDefInvSqrt A‖ ≤ (Real.sqrt α)⁻¹ := by
  rw [posDefInvSqrt_def, ← Real.sqrt_inv]
  exact ContinuousLinearMap.opNorm_cfcSqrt_le (posDefInv_le_inv_smul_one hA hA_lb hα)

/-- `posDefInvSqrt A` is injective whenever `A` is self-adjoint with strict positive lower
bound. -/
theorem posDefInvSqrt_injective {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    Function.Injective (posDefInvSqrt A) := by
  intro x y hxy
  apply posDefInv_injective hA hA_lb hα
  rw [← posDefInvSqrt_apply_posDefInvSqrt hA hA_lb hα x,
    ← posDefInvSqrt_apply_posDefInvSqrt hA hA_lb hα y, hxy]

/-- `A.domain` is contained in the range of `posDefInvSqrt A`. -/
theorem domain_le_range_posDefInvSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    A.domain ≤ LinearMap.range (posDefInvSqrt A).toLinearMap := by
  intro x hx
  refine ⟨posDefInvSqrt A (A ⟨x, hx⟩), ?_⟩
  change posDefInvSqrt A (posDefInvSqrt A (A ⟨x, hx⟩)) = x
  rw [posDefInvSqrt_apply_posDefInvSqrt hA hA_lb hα, posDefInv_apply_self hA hA_lb hα]

/-- `posDefInvSqrt A` has dense range in `H`. -/
theorem denseRange_posDefInvSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    DenseRange (posDefInvSqrt A) := by
  refine hA.dense_domain.mono ?_
  intro x hx
  rcases domain_le_range_posDefInvSqrt hA hA_lb hα hx with ⟨y, rfl⟩
  exact ⟨y, rfl⟩

end PosDefInvSqrt

/-! ### 3. Unbounded positive square root `posDefSqrt` -/

section PosDefSqrt

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

private noncomputable def posDefSqrtLinear (A : H →ₗ.[𝕜] H) :
    LinearMap.range (posDefInvSqrt A).toLinearMap →ₗ[𝕜] H := by
  let L := (posDefInvSqrt A).toLinearMap
  have hproj : Module.Projective 𝕜 (LinearMap.range L) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace 𝕜 (LinearMap.range L))
  exact Classical.choose
    (LinearMap.exists_rightInverse_of_surjective L.rangeRestrict L.range_rangeRestrict)

private lemma posDefInvSqrt_posDefSqrtLinear (A : H →ₗ.[𝕜] H)
    (u : LinearMap.range (posDefInvSqrt A).toLinearMap) :
    posDefInvSqrt A (posDefSqrtLinear A u) = (u : H) := by
  let L := (posDefInvSqrt A).toLinearMap
  have hproj : Module.Projective 𝕜 (LinearMap.range L) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace 𝕜 (LinearMap.range L))
  have hspec := Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective L.rangeRestrict L.range_rangeRestrict)
  have hu : L.rangeRestrict (posDefSqrtLinear A u) = u :=
    LinearMap.congr_fun hspec u
  exact congrArg Subtype.val hu

/-- Unbounded positive square root `A^{1/2} : H →ₗ.[𝕜] H` of a strictly positive self-adjoint
operator `A`, defined with domain `LinearMap.range (posDefInvSqrt A).toLinearMap` as the inverse
of `posDefInvSqrt A` onto its range. -/
noncomputable def posDefSqrt (A : H →ₗ.[𝕜] H) : H →ₗ.[𝕜] H where
  domain := LinearMap.range (posDefInvSqrt A).toLinearMap
  toFun := posDefSqrtLinear A

@[simp]
theorem posDefSqrt_domain (A : H →ₗ.[𝕜] H) :
    (posDefSqrt A).domain = LinearMap.range (posDefInvSqrt A).toLinearMap := by rfl

theorem mem_posDefSqrt_domain_iff (A : H →ₗ.[𝕜] H) (x : H) :
    x ∈ (posDefSqrt A).domain ↔ ∃ y : H, posDefInvSqrt A y = x := by
  rw [posDefSqrt_domain]
  rfl

/-- Every value `posDefInvSqrt A y` belongs to `(posDefSqrt A).domain`. -/
theorem posDefInvSqrt_mem_posDefSqrt_domain (A : H →ₗ.[𝕜] H) (y : H) :
    posDefInvSqrt A y ∈ (posDefSqrt A).domain :=
  ⟨y, rfl⟩

@[simp]
theorem posDefInvSqrt_posDefSqrt (A : H →ₗ.[𝕜] H) (u : (posDefSqrt A).domain) :
    posDefInvSqrt A (posDefSqrt A u) = (u : H) :=
  posDefInvSqrt_posDefSqrtLinear A u

/-- `posDefSqrt A` is formally symmetric on its domain. -/
theorem isFormalAdjoint_posDefSqrt (A : H →ₗ.[𝕜] H) :
    (posDefSqrt A).IsFormalAdjoint (posDefSqrt A) := by
  intro u v
  have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_posDefInvSqrt A)
  calc ⟪posDefSqrt A u, (v : H)⟫_𝕜
      = ⟪posDefSqrt A u, posDefInvSqrt A (posDefSqrt A v)⟫_𝕜 := by
          rw [posDefInvSqrt_posDefSqrt]
    _ = ⟪posDefInvSqrt A (posDefSqrt A u), posDefSqrt A v⟫_𝕜 :=
          (hsa (posDefSqrt A u) (posDefSqrt A v)).symm
    _ = ⟪(u : H), posDefSqrt A v⟫_𝕜 := by
          rw [posDefInvSqrt_posDefSqrt]

/-- Left-inverse identity `posDefSqrt A ⟨posDefInvSqrt A y, _⟩ = y` when `posDefInvSqrt A` is
injective (in particular for strictly positive self-adjoint `A`). -/
theorem posDefSqrt_posDefInvSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (y : H) :
    posDefSqrt A ⟨posDefInvSqrt A y, posDefInvSqrt_mem_posDefSqrt_domain A y⟩ = y := by
  apply posDefInvSqrt_injective hA hA_lb hα
  exact posDefInvSqrt_posDefSqrt A ⟨posDefInvSqrt A y, posDefInvSqrt_mem_posDefSqrt_domain A y⟩

/-- Characterization `posDefSqrt A u = y ↔ (u : H) = posDefInvSqrt A y`. -/
theorem posDefSqrt_eq_iff {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (u : (posDefSqrt A).domain) (y : H) :
    posDefSqrt A u = y ↔ (u : H) = posDefInvSqrt A y := by
  constructor
  · rintro rfl
    exact (posDefInvSqrt_posDefSqrt A u).symm
  · intro hu
    apply posDefInvSqrt_injective hA hA_lb hα
    rw [posDefInvSqrt_posDefSqrt, hu]

/-- `posDefSqrt A` is surjective onto `H`. -/
theorem posDefSqrt_surjective {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    Function.Surjective (posDefSqrt A) :=
  fun y ↦ ⟨⟨posDefInvSqrt A y, posDefInvSqrt_mem_posDefSqrt_domain A y⟩,
    posDefSqrt_posDefInvSqrt hA hA_lb hα y⟩

/-- `posDefSqrt A` is a self-adjoint unbounded operator on `H`. -/
theorem isSelfAdjoint_posDefSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    IsSelfAdjoint (posDefSqrt A) := by
  refine isSelfAdjoint_of_surjective_sub_smul (isFormalAdjoint_posDefSqrt A) (μ := 0) ?_
  intro y
  obtain ⟨u, hu⟩ := posDefSqrt_surjective hA hA_lb hα y
  exact ⟨u, by simpa using hu⟩

private lemma sqrt_smul_posDefInv_le_posDefInvSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    Real.sqrt α • posDefInv A ≤ posDefInvSqrt A := by
  have hB_sa : IsSelfAdjoint (posDefInv A) := isSelfAdjoint_posDefInv hA hA_lb hα
  have hB_nn : 0 ≤ posDefInv A := posDefInv_nonneg hA hA_lb hα
  have hB_le : posDefInv A ≤ α⁻¹ • (1 : H →L[𝕜] H) := posDefInv_le_inv_smul_one hA hA_lb hα
  have hspec : _root_.spectrum ℝ (posDefInv A) ⊆ Set.Icc 0 α⁻¹ :=
    (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hB_sa 0 α⁻¹).mp
      ⟨by simpa using hB_nn, hB_le⟩
  have hmono : cfc (fun t : ℝ ↦ Real.sqrt α * t) (posDefInv A) ≤
      cfc Real.sqrt (posDefInv A) := by
    refine cfc_mono fun t ht ↦ ?_
    rcases hspec ht with ⟨ht0, ht1⟩
    calc Real.sqrt α * t
        = Real.sqrt α * (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht0]
      _ ≤ Real.sqrt α * (Real.sqrt α⁻¹ * Real.sqrt t) := by
          gcongr
      _ = (Real.sqrt α * Real.sqrt α⁻¹) * Real.sqrt t := by ring
      _ = 1 * Real.sqrt t := by
          rw [← Real.sqrt_mul hα.le, mul_inv_cancel₀ hα.ne', Real.sqrt_one]
      _ = Real.sqrt t := one_mul _
  have hleft : cfc (fun t : ℝ ↦ Real.sqrt α * t) (posDefInv A) = Real.sqrt α • posDefInv A := by
    rw [cfc_const_mul (Real.sqrt α) (fun t : ℝ ↦ t) (posDefInv A), cfc_id' ℝ (posDefInv A)]
  have hright : cfc Real.sqrt (posDefInv A) = posDefInvSqrt A := by
    rw [posDefInvSqrt_def, CFC.sqrt_eq_real_sqrt (posDefInv A) hB_nn, cfcₙ_eq_cfc]
  rwa [hleft, hright] at hmono

/-- `posDefSqrt A` has strict lower bound `Real.sqrt α`. -/
theorem hasLowerBound_posDefSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    (posDefSqrt A).HasLowerBound (Real.sqrt α) := by
  rw [hasLowerBound_def]
  intro u
  set y : H := posDefSqrt A u
  have hu : (u : H) = posDefInvSqrt A y := (posDefInvSqrt_posDefSqrt A u).symm
  have hle := sqrt_smul_posDefInv_le_posDefInvSqrt hA hA_lb hα
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def] at hle
  have hy := hle.2 y
  rw [ContinuousLinearMap.reApplyInnerSelf_apply] at hy
  change 0 ≤ RCLike.reLm ⟪posDefInvSqrt A y - (Real.sqrt α • posDefInv A) y, y⟫_𝕜 at hy
  rw [inner_sub_left, RCLike.reLm.map_sub, sub_nonneg] at hy
  have hnorm : ‖(u : H)‖ ^ 2 = RCLike.re ⟪posDefInv A y, y⟫_𝕜 := by
    have hsaB := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_posDefInv hA hA_lb hα)
    have hinner : ⟪y, posDefInv A y⟫_𝕜 = ⟪(u : H), (u : H)⟫_𝕜 := by
      rw [hu, posDefInvSqrt_def]
      exact ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt (posDefInv_nonneg hA hA_lb hα) y y
    calc ‖(u : H)‖ ^ 2
        = RCLike.re ⟪(u : H), (u : H)⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) (u : H)).symm
      _ = RCLike.re ⟪y, posDefInv A y⟫_𝕜 := by rw [hinner]
      _ = RCLike.re ⟪posDefInv A y, y⟫_𝕜 := congrArg RCLike.re (hsaB y y).symm
  have hsmul_eq : (Real.sqrt α • posDefInv A) y = (Real.sqrt α : 𝕜) • posDefInv A y := by
    rw [Algebra.smul_def]
    change (algebraMap ℝ (H →L[𝕜] H) (Real.sqrt α) * posDefInv A) y = _
    rw [IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H), ← Algebra.smul_def,
      RCLike.algebraMap_eq_ofReal]
    rfl
  have hlhs : RCLike.re ⟪(Real.sqrt α • posDefInv A) y, y⟫_𝕜 =
      Real.sqrt α * ‖(u : H)‖ ^ 2 := by
    rw [hsmul_eq, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, ← hnorm]
  have hrhs : RCLike.re ⟪posDefInvSqrt A y, y⟫_𝕜 = RCLike.re ⟪(u : H), posDefSqrt A u⟫_𝕜 := by
    rw [← hu]
  change RCLike.re ⟪(Real.sqrt α • posDefInv A) y, y⟫_𝕜 ≤ RCLike.re ⟪posDefInvSqrt A y, y⟫_𝕜 at hy
  rwa [hlhs, hrhs] at hy

/-- `posDefSqrt A` is nonnegative. -/
theorem isNonnegative_posDefSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    (posDefSqrt A).IsNonnegative :=
  (hasLowerBound_posDefSqrt hA hA_lb hα).isNonnegative (Real.sqrt_nonneg α)

/-- The bounded inverse of `posDefSqrt A` equals `posDefInvSqrt A`. -/
theorem posDefInv_posDefSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    posDefInv (posDefSqrt A) = posDefInvSqrt A := by
  have hres : IsResolventAt (posDefSqrt A) 0 (-posDefInvSqrt A) :=
    { mem_domain := fun y ↦ by
        change -(posDefInvSqrt A y) ∈ (posDefSqrt A).domain
        rw [← (posDefInvSqrt A).map_neg y]
        exact posDefInvSqrt_mem_posDefSqrt_domain A (-y)
      smul_sub_apply := fun y ↦ by
        have heq : (⟨(-posDefInvSqrt A) y,
            by change -(posDefInvSqrt A y) ∈ (posDefSqrt A).domain
               rw [← (posDefInvSqrt A).map_neg y]
               exact posDefInvSqrt_mem_posDefSqrt_domain A (-y)⟩ :
            (posDefSqrt A).domain) =
            -⟨posDefInvSqrt A y, posDefInvSqrt_mem_posDefSqrt_domain A y⟩ := by
          ext; simp
        rw [zero_smul, zero_sub, heq, map_neg, neg_neg,
          posDefSqrt_posDefInvSqrt hA hA_lb hα y]
      apply_smul_sub := fun u ↦ by
        rw [zero_smul, zero_sub]
        change (-posDefInvSqrt A) (-(posDefSqrt A u)) = (u : H)
        rw [ContinuousLinearMap.map_neg]
        change -(-(posDefInvSqrt A (posDefSqrt A u))) = (u : H)
        rw [neg_neg, posDefInvSqrt_posDefSqrt] }
  rw [posDefInv_def, resolvent_eq_of_isResolventAt hres, neg_neg]

/-- `A.domain` is a submodule of `(posDefSqrt A).domain`. -/
theorem domain_le_posDefSqrt_domain {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    A.domain ≤ (posDefSqrt A).domain :=
  domain_le_range_posDefInvSqrt hA hA_lb hα

/-- On `A.domain`, `posDefSqrt A u = posDefInvSqrt A (A u)`. -/
theorem posDefSqrt_of_mem_domain {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (u : A.domain) :
    posDefSqrt A ⟨(u : H), domain_le_posDefSqrt_domain hA hA_lb hα u.property⟩ =
      posDefInvSqrt A (A u) := by
  rw [posDefSqrt_eq_iff hA hA_lb hα]
  change (u : H) = posDefInvSqrt A (posDefInvSqrt A (A u))
  rw [posDefInvSqrt_apply_posDefInvSqrt hA hA_lb hα, posDefInv_apply_self hA hA_lb hα]

/-- For `u : A.domain`, `posDefSqrt A u` again belongs to `(posDefSqrt A).domain`. -/
theorem posDefSqrt_mem_posDefSqrt_domain_of_mem_domain {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (u : A.domain) :
    posDefSqrt A ⟨(u : H), domain_le_posDefSqrt_domain hA hA_lb hα u.property⟩ ∈
      (posDefSqrt A).domain := by
  rw [posDefSqrt_of_mem_domain hA hA_lb hα u]
  exact posDefInvSqrt_mem_posDefSqrt_domain A (A u)

/-- Iterated square-root identity `A^{1/2} (A^{1/2} u) = A u` for every `u : A.domain`. -/
theorem posDefSqrt_posDefSqrt_of_mem_domain {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (u : A.domain) :
    posDefSqrt A ⟨posDefSqrt A ⟨(u : H), domain_le_posDefSqrt_domain hA hA_lb hα u.property⟩,
      posDefSqrt_mem_posDefSqrt_domain_of_mem_domain hA hA_lb hα u⟩ = A u := by
  rw [posDefSqrt_eq_iff hA hA_lb hα]
  exact posDefSqrt_of_mem_domain hA hA_lb hα u

/-- Exact domain characterization `(posDefSqrt A)² = A`: `x ∈ A.domain` if and only if
`x ∈ (posDefSqrt A).domain` and `posDefSqrt A ⟨x, hx⟩ ∈ (posDefSqrt A).domain`. -/
theorem mem_domain_iff_posDefSqrt_mem_domain {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (x : H) :
    x ∈ A.domain ↔
      ∃ hx : x ∈ (posDefSqrt A).domain, posDefSqrt A ⟨x, hx⟩ ∈ (posDefSqrt A).domain := by
  constructor
  · intro hx
    exact ⟨domain_le_posDefSqrt_domain hA hA_lb hα hx,
      posDefSqrt_mem_posDefSqrt_domain_of_mem_domain hA hA_lb hα ⟨x, hx⟩⟩
  · rintro ⟨hx, hx2⟩
    rcases hx2 with ⟨z, hz⟩
    change posDefInvSqrt A z = posDefSqrt A ⟨x, hx⟩ at hz
    have hxz : x = posDefInv A z := by
      calc x = posDefInvSqrt A (posDefSqrt A ⟨x, hx⟩) := (posDefInvSqrt_posDefSqrt A ⟨x, hx⟩).symm
        _ = posDefInvSqrt A (posDefInvSqrt A z) := by rw [← hz]
        _ = posDefInv A z := posDefInvSqrt_apply_posDefInvSqrt hA hA_lb hα z
    rw [hxz]
    exact posDefInv_mem_domain hA hA_lb hα z

/-- Form identity `⟪v, A u⟫ = ⟪A^{1/2} v, A^{1/2} u⟫` for `u : A.domain` and
`v : (posDefSqrt A).domain`. -/
theorem inner_posDefSqrt_eq_inner {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (v : (posDefSqrt A).domain) (u : A.domain) :
    ⟪posDefSqrt A v,
      posDefSqrt A ⟨(u : H), domain_le_posDefSqrt_domain hA hA_lb hα u.property⟩⟫_𝕜 =
      ⟪(v : H), A u⟫_𝕜 := by
  have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_posDefInvSqrt A)
  rw [posDefSqrt_of_mem_domain hA hA_lb hα u]
  have hvp : ⟪posDefSqrt A v, posDefInvSqrt A (A u)⟫_𝕜 =
      ⟪posDefInvSqrt A (posDefSqrt A v), A u⟫_𝕜 :=
    (hsa (posDefSqrt A v) (A u)).symm
  rw [posDefInvSqrt_posDefSqrt] at hvp
  exact hvp

/-- Energy-norm identity `‖posDefSqrt A u‖ ^ 2 = re ⟪u, A u⟫` for every `u : A.domain`. -/
theorem norm_posDefSqrt_sq_eq_re_inner {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) (u : A.domain) :
    ‖posDefSqrt A ⟨(u : H), domain_le_posDefSqrt_domain hA hA_lb hα u.property⟩‖ ^ 2 =
      RCLike.re ⟪(u : H), A u⟫_𝕜 := by
  set u' : (posDefSqrt A).domain := ⟨(u : H), domain_le_posDefSqrt_domain hA hA_lb hα u.property⟩
  have hinner := inner_posDefSqrt_eq_inner hA hA_lb hα u' u
  have hre : RCLike.re ⟪posDefSqrt A u', posDefSqrt A u'⟫_𝕜 = ‖posDefSqrt A u'‖ ^ 2 := by
    rw [inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [← hre, hinner]

/-- `A.domain` is an operator core for `posDefSqrt A`: every `u : (posDefSqrt A).domain` is
approximated simultaneously in `H` and in graph norm `‖posDefSqrt A (·)‖` by a sequence in
`A.domain`. -/
theorem domain_core_posDefSqrt {A : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (u : (posDefSqrt A).domain) :
    ∃ seq : ℕ → A.domain,
      Filter.Tendsto (fun n ↦ (seq n : H)) Filter.atTop (nhds (u : H)) ∧
      Filter.Tendsto
        (fun n ↦ posDefSqrt A ⟨(seq n : H), domain_le_posDefSqrt_domain hA hA_lb hα
            (seq n).property⟩)
        Filter.atTop (nhds (posDefSqrt A u)) := by
  have hdense := denseRange_posDefInvSqrt hA hA_lb hα
  have hy_cl : posDefSqrt A u ∈ _root_.closure (Set.range (posDefInvSqrt A)) := by
    rw [hdense.closure_range]
    exact Set.mem_univ _
  obtain ⟨z, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hy_cl
  obtain ⟨x, hx⟩ : ∃ x : ℕ → H, ∀ n, posDefInvSqrt A (x n) = z n := by
    choose x hx using fun n ↦ hz_mem n
    exact ⟨x, hx⟩
  refine ⟨fun n ↦ ⟨posDefInv A (x n), posDefInv_mem_domain hA hA_lb hα (x n)⟩, ?_, ?_⟩
  · have hlim := ((posDefInvSqrt A).continuous.tendsto (posDefSqrt A u)).comp hz_tend
    rw [posDefInvSqrt_posDefSqrt A u] at hlim
    refine hlim.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp
    rw [← hx n, posDefInvSqrt_apply_posDefInvSqrt hA hA_lb hα (x n)]
  · refine hz_tend.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp
    have heq : (⟨posDefInv A (x n),
        domain_le_posDefSqrt_domain hA hA_lb hα
          (posDefInv_mem_domain hA hA_lb hα (x n))⟩ : (posDefSqrt A).domain) =
        ⟨posDefInvSqrt A (posDefInvSqrt A (x n)),
          posDefInvSqrt_mem_posDefSqrt_domain A (posDefInvSqrt A (x n))⟩ := by
      ext
      exact (posDefInvSqrt_apply_posDefInvSqrt hA hA_lb hα (x n)).symm
    rw [heq, posDefSqrt_posDefInvSqrt hA hA_lb hα (posDefInvSqrt A (x n)), hx n]

end PosDefSqrt

/-! ### 4. Closed-Graph Relative Boundedness `compPosDefInv` -/

section ClosedGraph

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private noncomputable def compPosDefInvLinear {A B : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hdom : A.domain ≤ B.domain) : H →ₗ[𝕜] H where
  toFun x := B ⟨posDefInv A x, hdom (posDefInv_mem_domain hA hA_lb hα x)⟩
  map_add' x y := by
    have heq : (⟨posDefInv A (x + y), hdom (posDefInv_mem_domain hA hA_lb hα (x + y))⟩ :
        B.domain) =
        ⟨posDefInv A x, hdom (posDefInv_mem_domain hA hA_lb hα x)⟩ +
          ⟨posDefInv A y, hdom (posDefInv_mem_domain hA hA_lb hα y)⟩ := by
      ext; simp
    rw [heq, map_add]
  map_smul' r x := by
    have heq : (⟨posDefInv A (r • x), hdom (posDefInv_mem_domain hA hA_lb hα (r • x))⟩ :
        B.domain) =
        r • ⟨posDefInv A x, hdom (posDefInv_mem_domain hA hA_lb hα x)⟩ := by
      ext; simp
    rw [heq, map_smul, RingHom.id_apply]

/-- Bounded composition `B A⁻¹ : H →L[𝕜] H` whenever `A` is self-adjoint with strict positive
lower bound, `B` is closed, and `A.domain ≤ B.domain`, constructed via the closed graph theorem. -/
noncomputable def compPosDefInv {A B : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB_cl : B.IsClosed) (hdom : A.domain ≤ B.domain) : H →L[𝕜] H :=
  { toLinearMap := compPosDefInvLinear hA hA_lb hα hdom
    cont := by
      let L := compPosDefInvLinear hA hA_lb hα hdom
      refine LinearMap.continuous_of_seq_closed_graph (g := L) fun u x y hux huy ↦ ?_
      have hAu : Filter.Tendsto (fun n ↦ posDefInv A (u n)) Filter.atTop (nhds (posDefInv A x)) :=
        ((posDefInv A).continuous.tendsto x).comp hux
      have hmem : ∀ n, (posDefInv A (u n), L (u n)) ∈ (B.graph : Set (H × H)) := fun n ↦
        (LinearPMap.mem_graph_iff B).mpr
          ⟨⟨posDefInv A (u n), hdom (posDefInv_mem_domain hA hA_lb hα (u n))⟩, rfl, rfl⟩
      have hlim_mem : (posDefInv A x, y) ∈ (B.graph : Set (H × H)) :=
        hB_cl.mem_of_tendsto (hAu.prodMk_nhds huy) (Filter.Eventually.of_forall hmem)
      obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff B).mp hlim_mem
      dsimp only at hw1 hw2
      have hw_eq : w = ⟨posDefInv A x, hdom (posDefInv_mem_domain hA hA_lb hα x)⟩ :=
        Subtype.ext hw1
      rw [← hw2, hw_eq]
      rfl }

@[simp]
theorem compPosDefInv_apply {A B : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB_cl : B.IsClosed) (hdom : A.domain ≤ B.domain) (x : H) :
    compPosDefInv hA hA_lb hα hB_cl hdom x =
      B ⟨posDefInv A x, hdom (posDefInv_mem_domain hA hA_lb hα x)⟩ := by
  rfl

/-- Evaluation identity `(B A⁻¹)(A u) = B u` on `u : A.domain`. -/
theorem compPosDefInv_apply_self {A B : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB_cl : B.IsClosed) (hdom : A.domain ≤ B.domain) (u : A.domain) :
    compPosDefInv hA hA_lb hα hB_cl hdom (A u) = B ⟨(u : H), hdom u.property⟩ := by
  rw [compPosDefInv_apply]
  congr 1
  ext
  exact posDefInv_apply_self hA hA_lb hα u

/-- Relative operator bound `‖B u‖ ≤ ‖B A⁻¹‖ * ‖A u‖` for every `u : A.domain`. -/
theorem norm_apply_le_norm_compPosDefInv {A B : H →ₗ.[𝕜] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB_cl : B.IsClosed) (hdom : A.domain ≤ B.domain) (u : A.domain) :
    ‖B ⟨(u : H), hdom u.property⟩‖ ≤ ‖compPosDefInv hA hA_lb hα hB_cl hdom‖ * ‖A u‖ := by
  rw [← compPosDefInv_apply_self hA hA_lb hα hB_cl hdom u]
  exact ContinuousLinearMap.le_opNorm _ (A u)

end ClosedGraph

/-! ### 5. Heinz–Kato Monotonicity and Kato Theorem VI.2.21 Inverse Antitonicity -/

section Monotonicity

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

private lemma posDefSqrt_mem_and_norm_le_of_form_le {A B : H →ₗ.[𝕜] H} {α β : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB : IsSelfAdjoint B) (hB_lb : B.HasLowerBound β) (hβ : 0 < β)
    (hdom : A.domain ≤ B.domain)
    (hle : ∀ u : A.domain, RCLike.re ⟪(u : H), B ⟨(u : H), hdom u.property⟩⟫_𝕜 ≤
      RCLike.re ⟪(u : H), A u⟫_𝕜)
    (u : (posDefSqrt A).domain) :
    ∃ hu : (u : H) ∈ (posDefSqrt B).domain,
      ‖posDefSqrt B ⟨(u : H), hu⟩‖ ≤ ‖posDefSqrt A u‖ := by
  obtain ⟨seq, hseq_u, hseq_A⟩ := domain_core_posDefSqrt hA hA_lb hα u
  let a : ℕ → H := fun n ↦
    posDefSqrt A ⟨(seq n : H), domain_le_posDefSqrt_domain hA hA_lb hα (seq n).property⟩
  let b : ℕ → H := fun n ↦
    posDefSqrt B ⟨(seq n : H), domain_le_posDefSqrt_domain hB hB_lb hβ (hdom (seq n).property)⟩
  have hnorm_diff : ∀ m n, ‖b m - b n‖ ≤ ‖a m - a n‖ := by
    intro m n
    let d : A.domain := seq m - seq n
    have hbd : b m - b n =
        posDefSqrt B ⟨(d : H), domain_le_posDefSqrt_domain hB hB_lb hβ (hdom d.property)⟩ := by
      have hsub : (⟨(seq m : H), domain_le_posDefSqrt_domain hB hB_lb hβ (hdom (seq m).property)⟩ :
          (posDefSqrt B).domain) -
          ⟨(seq n : H), domain_le_posDefSqrt_domain hB hB_lb hβ (hdom (seq n).property)⟩ =
          ⟨(d : H), domain_le_posDefSqrt_domain hB hB_lb hβ (hdom d.property)⟩ := by ext; rfl
      rw [← hsub, map_sub]
    have had : a m - a n =
        posDefSqrt A ⟨(d : H), domain_le_posDefSqrt_domain hA hA_lb hα d.property⟩ := by
      have hsub : (⟨(seq m : H), domain_le_posDefSqrt_domain hA hA_lb hα (seq m).property⟩ :
          (posDefSqrt A).domain) -
          ⟨(seq n : H), domain_le_posDefSqrt_domain hA hA_lb hα (seq n).property⟩ =
          ⟨(d : H), domain_le_posDefSqrt_domain hA hA_lb hα d.property⟩ := by ext; rfl
      rw [← hsub, map_sub]
    rw [hbd, had, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_posDefSqrt_sq_eq_re_inner hB hB_lb hβ ⟨(d : H), hdom d.property⟩,
      norm_posDefSqrt_sq_eq_re_inner hA hA_lb hα d]
    exact hle d
  have hbcauchy : CauchySeq b := by
    have hacauchy : CauchySeq a := hseq_A.cauchySeq
    rw [Metric.cauchySeq_iff] at hacauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hacauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist
    exact (hnorm_diff m n).trans_lt hdist
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hbcauchy
  have hmem : ∀ n, ((seq n : H), b n) ∈ ((posDefSqrt B).graph : Set (H × H)) := fun n ↦
    (LinearPMap.mem_graph_iff (posDefSqrt B)).mpr
      ⟨⟨(seq n : H), domain_le_posDefSqrt_domain hB hB_lb hβ (hdom (seq n).property)⟩, rfl, rfl⟩
  have hcl : (posDefSqrt B).IsClosed := (isSelfAdjoint_posDefSqrt hB hB_lb hβ).isClosed
  have hlim_mem : ((u : H), y) ∈ ((posDefSqrt B).graph : Set (H × H)) :=
    hcl.mem_of_tendsto (hseq_u.prodMk_nhds hy) (Filter.Eventually.of_forall hmem)
  obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff (posDefSqrt B)).mp hlim_mem
  have huB : (u : H) ∈ (posDefSqrt B).domain := by
    change ((u : H), y).1 ∈ (posDefSqrt B).domain
    rw [← hw1]
    exact w.property
  have hBw : posDefSqrt B ⟨(u : H), huB⟩ = y := by
    have hw_eq : w = ⟨(u : H), huB⟩ := Subtype.ext hw1
    rw [← hw_eq]
    exact hw2
  have hnorm_le : ∀ n, ‖b n‖ ≤ ‖a n‖ := fun n ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    dsimp [a, b]
    rw [norm_posDefSqrt_sq_eq_re_inner hB hB_lb hβ ⟨(seq n : H), hdom (seq n).property⟩,
      norm_posDefSqrt_sq_eq_re_inner hA hA_lb hα (seq n)]
    exact hle (seq n)
  refine ⟨huB, ?_⟩
  rw [hBw]
  exact le_of_tendsto_of_tendsto hy.norm hseq_A.norm (Filter.Eventually.of_forall hnorm_le)

/-- **Heinz–Kato domain monotonicity**: if `A` and `B` are strictly positive self-adjoint
operators with `A.domain ≤ B.domain` and `re ⟪u, B u⟫ ≤ re ⟪u, A u⟫` on `A.domain`, then
`D(A^{1/2}) ≤ D(B^{1/2})`. -/
theorem posDefSqrt_domain_le_of_form_le {A B : H →ₗ.[𝕜] H} {α β : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB : IsSelfAdjoint B) (hB_lb : B.HasLowerBound β) (hβ : 0 < β)
    (hdom : A.domain ≤ B.domain)
    (hle : ∀ u : A.domain, RCLike.re ⟪(u : H), B ⟨(u : H), hdom u.property⟩⟫_𝕜 ≤
      RCLike.re ⟪(u : H), A u⟫_𝕜) :
    (posDefSqrt A).domain ≤ (posDefSqrt B).domain := fun x hx ↦
  (posDefSqrt_mem_and_norm_le_of_form_le hA hA_lb hα hB hB_lb hβ hdom hle ⟨x, hx⟩).1

/-- **Heinz–Kato form-norm inequality**: `‖B^{1/2} u‖ ≤ ‖A^{1/2} u‖` for every
`u ∈ D(A^{1/2})`. -/
theorem norm_posDefSqrt_le_of_form_le {A B : H →ₗ.[𝕜] H} {α β : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB : IsSelfAdjoint B) (hB_lb : B.HasLowerBound β) (hβ : 0 < β)
    (hdom : A.domain ≤ B.domain)
    (hle : ∀ u : A.domain, RCLike.re ⟪(u : H), B ⟨(u : H), hdom u.property⟩⟫_𝕜 ≤
      RCLike.re ⟪(u : H), A u⟫_𝕜)
    (u : (posDefSqrt A).domain) :
    ‖posDefSqrt B ⟨(u : H),
      posDefSqrt_domain_le_of_form_le hA hA_lb hα hB hB_lb hβ hdom hle u.property⟩‖ ≤
      ‖posDefSqrt A u‖ :=
  (posDefSqrt_mem_and_norm_le_of_form_le hA hA_lb hα hB hB_lb hβ hdom hle u).2

/-- **Kato Theorem VI.2.21 (unbounded inverse antitonicity)**: if `A` and `B` are strictly positive
self-adjoint operators with `A.domain ≤ B.domain` and `re ⟪u, B u⟫ ≤ re ⟪u, A u⟫` on
`A.domain`, then `posDefInv A ≤ posDefInv B`. -/
theorem posDefInv_antitone {A B : H →ₗ.[𝕜] H} {α β : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (hB : IsSelfAdjoint B) (hB_lb : B.HasLowerBound β) (hβ : 0 < β)
    (hdom : A.domain ≤ B.domain)
    (hle : ∀ u : A.domain, RCLike.re ⟪(u : H), B ⟨(u : H), hdom u.property⟩⟫_𝕜 ≤
      RCLike.re ⟪(u : H), A u⟫_𝕜) :
    posDefInv A ≤ posDefInv B := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    ((isSelfAdjoint_posDefInv hB hB_lb hβ).sub (isSelfAdjoint_posDefInv hA hA_lb hα)),
    fun f ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, _root_.sub_apply]
  change 0 ≤ RCLike.reLm ⟪posDefInv B f - posDefInv A f, f⟫_𝕜
  rw [inner_sub_left, RCLike.reLm.map_sub, sub_nonneg]
  set u : B.domain := ⟨posDefInv B f, posDefInv_mem_domain hB hB_lb hβ f⟩
  set v : A.domain := ⟨posDefInv A f, posDefInv_mem_domain hA hA_lb hα f⟩
  set u' : (posDefSqrt B).domain := ⟨(u : H), domain_le_posDefSqrt_domain hB hB_lb hβ u.property⟩
  set v' : (posDefSqrt B).domain :=
    ⟨(v : H), domain_le_posDefSqrt_domain hB hB_lb hβ (hdom v.property)⟩
  have hBu : B u = f := apply_posDefInv hB hB_lb hβ f
  have hAv : A v = f := apply_posDefInv hA hA_lb hα f
  have hvf_nn : α * ‖(v : H)‖ ^ 2 ≤ RCLike.re ⟪(v : H), f⟫_𝕜 := by
    rw [← hAv]
    exact hA_lb.le_re_inner v
  by_cases hv0 : (v : H) = 0
  · have hf0 : f = 0 := by
      have hv_sub : v = 0 := Subtype.ext hv0
      rw [← hAv, hv_sub, map_zero]
    simp [hf0]
  · have hvf_pos : 0 < RCLike.re ⟪(v : H), f⟫_𝕜 := by
      have hv_pos : 0 < ‖(v : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      linarith [mul_pos hα hv_pos]
    have hcs : RCLike.re ⟪(v : H), f⟫_𝕜 ^ 2 ≤
        RCLike.re ⟪(v : H), f⟫_𝕜 * RCLike.re ⟪(u : H), f⟫_𝕜 := by
      have hvBu : ⟪(v : H), f⟫_𝕜 = ⟪posDefSqrt B v', posDefSqrt B u'⟫_𝕜 := by
        rw [← hBu]
        exact (inner_posDefSqrt_eq_inner hB hB_lb hβ v' u).symm
      have hBv_sq : ‖posDefSqrt B v'‖ ^ 2 ≤ RCLike.re ⟪(v : H), f⟫_𝕜 := by
        rw [norm_posDefSqrt_sq_eq_re_inner hB hB_lb hβ ⟨(v : H), hdom v.property⟩, ← hAv]
        exact hle v
      have hBu_sq : ‖posDefSqrt B u'‖ ^ 2 = RCLike.re ⟪(u : H), f⟫_𝕜 := by
        rw [norm_posDefSqrt_sq_eq_re_inner hB hB_lb hβ u, hBu]
      have hre_le : |RCLike.re ⟪posDefSqrt B v', posDefSqrt B u'⟫_𝕜| ≤
          ‖posDefSqrt B v'‖ * ‖posDefSqrt B u'‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have hsq_le : RCLike.re ⟪(v : H), f⟫_𝕜 ^ 2 ≤
          ‖posDefSqrt B v'‖ ^ 2 * ‖posDefSqrt B u'‖ ^ 2 := by
        rw [hvBu, ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      have hu_nn : 0 ≤ RCLike.re ⟪(u : H), f⟫_𝕜 := by
        rw [← hBu]
        exact (hB_lb.isNonnegative hβ.le).re_inner_nonneg u
      calc RCLike.re ⟪(v : H), f⟫_𝕜 ^ 2
          ≤ ‖posDefSqrt B v'‖ ^ 2 * ‖posDefSqrt B u'‖ ^ 2 := hsq_le
        _ = ‖posDefSqrt B v'‖ ^ 2 * RCLike.re ⟪(u : H), f⟫_𝕜 := by rw [hBu_sq]
        _ ≤ RCLike.re ⟪(v : H), f⟫_𝕜 * RCLike.re ⟪(u : H), f⟫_𝕜 :=
            mul_le_mul_of_nonneg_right hBv_sq hu_nn
    exact (by nlinarith : RCLike.re ⟪(v : H), f⟫_𝕜 ≤ RCLike.re ⟪(u : H), f⟫_𝕜)

end Monotonicity

/-! ### 6. Finite-Sum Domains and Lower Bounds -/

section FinsetSum

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Domain of a finite sum of partial linear operators is the infimum of their domains. -/
theorem finset_sum_domain {ι : Type*} (s : Finset ι) (A : ι → H →ₗ.[𝕜] H) :
    (∑ j ∈ s, A j).domain = ⨅ j ∈ s, (A j).domain := by
  classical
  induction s using Finset.induction with
  | empty => simp [LinearPMap.zero_domain]
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, LinearPMap.add_domain, ih, Finset.iInf_insert]

/-- Membership characterization for the domain of a finite sum of partial linear operators. -/
theorem mem_finset_sum_domain_iff {ι : Type*} (s : Finset ι) (A : ι → H →ₗ.[𝕜] H) (x : H) :
    x ∈ (∑ j ∈ s, A j).domain ↔ ∀ j ∈ s, x ∈ (A j).domain := by
  rw [finset_sum_domain]
  simp [Submodule.mem_iInf]

private lemma congr_apply {T S : H →ₗ.[𝕜] H} (h : T = S) (u : T.domain) :
    T u = S ⟨(u : H), h ▸ u.property⟩ := by
  subst h; rfl

/-- Evaluation formula for a finite sum of partial linear operators on its joint domain. -/
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (A : ι → H →ₗ.[𝕜] H)
    (u : (∑ j ∈ s, A j).domain) :
    (∑ j ∈ s, A j) u =
      ∑ j ∈ s.attach, A j.val ⟨(u : H), (mem_finset_sum_domain_iff s A
          (u : H)).mp u.property j.val j.property⟩ := by
  classical
  revert u
  induction s using Finset.induction with
  | empty =>
    intro u
    rw [congr_apply Finset.sum_empty u]
    change (0 : H →ₗ.[𝕜] H) ⟨(u : H), _⟩ = 0
    simp
  | @insert j s hjs ih =>
    intro u
    have hu_mem := (mem_finset_sum_domain_iff (insert j s) A (u : H)).mp u.property
    have huj : (u : H) ∈ (A j).domain := hu_mem j (Finset.mem_insert_self j s)
    have hus : (u : H) ∈ (∑ i ∈ s, A i).domain :=
      (mem_finset_sum_domain_iff s A (u : H)).mpr fun i hi ↦ hu_mem i (Finset.mem_insert_of_mem hi)
    have heq : (∑ i ∈ insert j s, A i) u =
        A j ⟨(u : H), huj⟩ + (∑ i ∈ s, A i) ⟨(u : H), hus⟩ := by
      rw [congr_apply (Finset.sum_insert hjs) u]
      exact LinearPMap.add_apply (A j) (∑ i ∈ s, A i) ⟨(u : H), ⟨huj, hus⟩⟩
    let g : ι → H := fun i ↦ if hi : i ∈ insert j s then A i ⟨(u : H), hu_mem i hi⟩ else 0
    have hsum_ins :
        (∑ i ∈ (insert j s).attach,
          A i.val ⟨(u : H), (mem_finset_sum_domain_iff (insert j s) A
              (u : H)).mp u.property i.val i.property⟩) =
          ∑ i ∈ insert j s, g i := by
      rw [← Finset.sum_attach (insert j s) g]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact absurd i.property h
    have hsum_s :
        (∑ i ∈ s.attach,
          A i.val ⟨(u : H), (mem_finset_sum_domain_iff s A (u : H)).mp hus i.val i.property⟩) =
          ∑ i ∈ s, g i := by
      rw [← Finset.sum_attach s g]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact absurd (Finset.mem_insert_of_mem i.property) h
    have hsg : ∑ i ∈ insert j s, g i = g j + ∑ i ∈ s, g i := Finset.sum_insert hjs
    have hgj : A j ⟨(u : H), huj⟩ = g j := by
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact absurd (Finset.mem_insert_self j s) h
    rw [heq, ih ⟨(u : H), hus⟩, hsum_ins, hsum_s, hsg, hgj]

/-- Lower bounds add over finite sums of partial linear operators. -/
theorem hasLowerBound_finset_sum {ι : Type*} (s : Finset ι) (A : ι → H →ₗ.[𝕜] H)
    (α : ι → ℝ) (hA_lb : ∀ j ∈ s, (A j).HasLowerBound (α j)) :
    (∑ j ∈ s, A j).HasLowerBound (∑ j ∈ s, α j) := by
  intro u
  rw [finset_sum_apply, ← Finset.sum_attach s α, Finset.sum_mul, inner_sum, map_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact hA_lb j.val j.property ⟨(u : H), (mem_finset_sum_domain_iff s A
      (u : H)).mp u.property j.val j.property⟩

/-- Formal adjointness is preserved by finite sums of partial linear operators. -/
theorem isFormalAdjoint_finset_sum {ι : Type*} (s : Finset ι) (A B : ι → H →ₗ.[𝕜] H)
    (hAB : ∀ j ∈ s, (A j).IsFormalAdjoint (B j)) :
    (∑ j ∈ s, A j).IsFormalAdjoint (∑ j ∈ s, B j) := by
  intro u v
  rw [finset_sum_apply, finset_sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact hAB j.val j.property
    ⟨(u : H), (mem_finset_sum_domain_iff s A (u : H)).mp u.property j.val j.property⟩
    ⟨(v : H), (mem_finset_sum_domain_iff s B (v : H)).mp v.property j.val j.property⟩

end FinsetSum

end LinearPMap

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- For strictly positive `S`, `invSqrt S ∘L S = CFC.sqrt S`. -/
@[simp]
theorem invSqrt_comp_self {S : H →L[𝕜] H} (hS : IsStrictlyPositive S) :
    invSqrt S ∘L S = CFC.sqrt S := by
  calc invSqrt S ∘L S
      = invSqrt S ∘L (CFC.sqrt S ∘L CFC.sqrt S) := by rw [cfcSqrt_comp_cfcSqrt hS.nonneg]
    _ = (invSqrt S ∘L CFC.sqrt S) ∘L CFC.sqrt S := (comp_assoc _ _ _).symm
    _ = CFC.sqrt S := by rw [invSqrt_comp_cfcSqrt hS, ← mul_def, one_mul]

/-- **Kato–Loewner bounded inverse antitonicity**: if `S, T : H →L[𝕜] H` are strictly positive
and `S ≤ T`, then `Ring.inverse T ≤ Ring.inverse S`. -/
theorem ringInverse_antitone {S T : H →L[𝕜] H} (hS : IsStrictlyPositive S)
    (hT : IsStrictlyPositive T) (hST : S ≤ T) :
    Ring.inverse T ≤ Ring.inverse S := by
  have hsa_inv : ∀ {X : H →L[𝕜] H}, IsStrictlyPositive X → IsSelfAdjoint (Ring.inverse X) := by
    intro X hX
    rw [← invSqrt_comp_invSqrt_eq_inv hX, isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hs : ∀ a b : H, ⟪invSqrt X a, b⟫_𝕜 = ⟪a, invSqrt X b⟫_𝕜 :=
      isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_invSqrt X)
    change ⟪invSqrt X (invSqrt X x), y⟫_𝕜 = ⟪x, invSqrt X (invSqrt X y)⟫_𝕜
    rw [hs (invSqrt X x) y, hs x (invSqrt X y)]
  rw [le_def, isPositive_def]
  refine ⟨isSelfAdjoint_iff_isSymmetric.mp ((hsa_inv hS).sub (hsa_inv hT)), fun f ↦ ?_⟩
  rw [reApplyInnerSelf_apply, _root_.sub_apply]
  change 0 ≤ RCLike.reLm ⟪Ring.inverse S f - Ring.inverse T f, f⟫_𝕜
  rw [inner_sub_left, RCLike.reLm.map_sub, sub_nonneg]
  set u := Ring.inverse S f
  set v := Ring.inverse T f
  have hSu : S u = f := by
    simpa [mul_def] using DFunLike.congr_fun (Ring.mul_inverse_cancel S hS.isUnit) f
  have hTv : T v = f := by
    simpa [mul_def] using DFunLike.congr_fun (Ring.mul_inverse_cancel T hT.isUnit) f
  by_cases hv0 : v = 0
  · have hf0 : f = 0 := by rw [← hTv, hv0, map_zero]
    simp [u, v, hf0]
  · have hvf_pos : 0 < RCLike.re ⟪v, f⟫_𝕜 := by
      have hsq_ne : CFC.sqrt T v ≠ 0 := by
        intro h0
        apply hv0
        rw [← invSqrt_apply_cfcSqrt hT v, h0, map_zero]
      have hre_eq : RCLike.re ⟪v, f⟫_𝕜 = ‖CFC.sqrt T v‖ ^ 2 := by
        rw [← hTv, inner_apply_eq_inner_cfcSqrt hT.nonneg v v,
          inner_self_eq_norm_sq (𝕜 := 𝕜)]
      rw [hre_eq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hsq_ne)
    have hST_form : ∀ x : H, RCLike.re ⟪x, S x⟫_𝕜 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
      intro x
      have hpos := ((le_def.mp hST) |> isPositive_def.mp).2 x
      rw [reApplyInnerSelf_apply, _root_.sub_apply] at hpos
      change 0 ≤ RCLike.reLm ⟪T x - S x, x⟫_𝕜 at hpos
      rw [inner_sub_left, RCLike.reLm.map_sub, sub_nonneg] at hpos
      change RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 at hpos
      rwa [inner_re_symm (S x) x, inner_re_symm (T x) x] at hpos
    have hu_nn : 0 ≤ RCLike.re ⟪u, f⟫_𝕜 := by
      have h0 := (hS.nonneg |> nonneg_iff_isPositive.mp |> isPositive_def.mp).2 u
      rw [reApplyInnerSelf_apply] at h0
      rw [← hSu, inner_re_symm u (S u)]
      exact h0
    have hcs : RCLike.re ⟪v, f⟫_𝕜 ^ 2 ≤ RCLike.re ⟪v, f⟫_𝕜 * RCLike.re ⟪u, f⟫_𝕜 := by
      have hvSu : ⟪v, f⟫_𝕜 = ⟪CFC.sqrt S v, CFC.sqrt S u⟫_𝕜 := by
        rw [← hSu, inner_apply_eq_inner_cfcSqrt hS.nonneg]
      have hre_le : |RCLike.re ⟪CFC.sqrt S v, CFC.sqrt S u⟫_𝕜| ≤ ‖CFC.sqrt S v‖ * ‖CFC.sqrt S u‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have hsq_le : RCLike.re ⟪v, f⟫_𝕜 ^ 2 ≤ ‖CFC.sqrt S v‖ ^ 2 * ‖CFC.sqrt S u‖ ^ 2 := by
        rw [hvSu, ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      have hSv_sq : ‖CFC.sqrt S v‖ ^ 2 ≤ RCLike.re ⟪v, f⟫_𝕜 := by
        have hcomp : RCLike.re ⟪v, (CFC.sqrt S ∘L CFC.sqrt S) v⟫_𝕜 = ‖CFC.sqrt S v‖ ^ 2 := by
          have h1 : ⟪v, (CFC.sqrt S ∘L CFC.sqrt S) v⟫_𝕜 = ⟪CFC.sqrt S v, CFC.sqrt S v⟫_𝕜 := by
            have ha := (CFC.sqrt_nonneg S).isSelfAdjoint.adjoint_eq
            calc ⟪v, (CFC.sqrt S ∘L CFC.sqrt S) v⟫_𝕜
                = ⟪(CFC.sqrt S).adjoint v, CFC.sqrt S v⟫_𝕜 :=
                    (adjoint_inner_left (CFC.sqrt S) (CFC.sqrt S v) v).symm
              _ = ⟪CFC.sqrt S v, CFC.sqrt S v⟫_𝕜 := by rw [ha]
          rw [h1, inner_self_eq_norm_sq (𝕜 := 𝕜)]
        rw [← hcomp, cfcSqrt_comp_cfcSqrt hS.nonneg]
        simpa [hTv] using hST_form v
      have hSu_sq : ‖CFC.sqrt S u‖ ^ 2 = RCLike.re ⟪u, f⟫_𝕜 := by
        have h1 : ⟪u, (CFC.sqrt S ∘L CFC.sqrt S) u⟫_𝕜 = ⟪CFC.sqrt S u, CFC.sqrt S u⟫_𝕜 := by
          have ha := (CFC.sqrt_nonneg S).isSelfAdjoint.adjoint_eq
          calc ⟪u, (CFC.sqrt S ∘L CFC.sqrt S) u⟫_𝕜
              = ⟪(CFC.sqrt S).adjoint u, CFC.sqrt S u⟫_𝕜 :=
                  (adjoint_inner_left (CFC.sqrt S) (CFC.sqrt S u) u).symm
            _ = ⟪CFC.sqrt S u, CFC.sqrt S u⟫_𝕜 := by rw [ha]
        have hcomp : RCLike.re ⟪u, (CFC.sqrt S ∘L CFC.sqrt S) u⟫_𝕜 = ‖CFC.sqrt S u‖ ^ 2 := by
          rw [h1, inner_self_eq_norm_sq (𝕜 := 𝕜)]
        rw [← hcomp, cfcSqrt_comp_cfcSqrt hS.nonneg, hSu]
      calc RCLike.re ⟪v, f⟫_𝕜 ^ 2
          ≤ ‖CFC.sqrt S v‖ ^ 2 * ‖CFC.sqrt S u‖ ^ 2 := hsq_le
        _ = ‖CFC.sqrt S v‖ ^ 2 * RCLike.re ⟪u, f⟫_𝕜 := by rw [hSu_sq]
        _ ≤ RCLike.re ⟪v, f⟫_𝕜 * RCLike.re ⟪u, f⟫_𝕜 :=
            mul_le_mul_of_nonneg_right hSv_sq hu_nn
    change RCLike.re ⟪v, f⟫_𝕜 ≤ RCLike.re ⟪u, f⟫_𝕜
    nlinarith

/-- Form-norm antitonicity of `invSqrt`: if `0 < S ≤ T`, then `‖invSqrt T x‖ ≤ ‖invSqrt S x‖`. -/
theorem norm_invSqrt_le_of_le {S T : H →L[𝕜] H} (hS : IsStrictlyPositive S)
    (hT : IsStrictlyPositive T) (hST : S ≤ T) (x : H) :
    ‖invSqrt T x‖ ≤ ‖invSqrt S x‖ := by
  have hsq : ∀ (R : H →L[𝕜] H), IsSelfAdjoint R → RCLike.re ⟪x, (R ∘L R) x⟫_𝕜 = ‖R x‖ ^ 2 := by
    intro R hR
    have h1 : ⟪x, (R ∘L R) x⟫_𝕜 = ⟪R x, R x⟫_𝕜 := by
      calc ⟪x, (R ∘L R) x⟫_𝕜
          = ⟪R.adjoint x, R x⟫_𝕜 := (adjoint_inner_left R (R x) x).symm
        _ = ⟪R x, R x⟫_𝕜 := by rw [hR.adjoint_eq]
    rw [h1, inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← hsq _ (isSelfAdjoint_invSqrt T), ← hsq _ (isSelfAdjoint_invSqrt S),
    invSqrt_comp_invSqrt_eq_inv hT, invSqrt_comp_invSqrt_eq_inv hS]
  have hle := ((le_def.mp (ringInverse_antitone hS hT hST)) |> isPositive_def.mp).2 x
  rw [reApplyInnerSelf_apply, _root_.sub_apply] at hle
  change 0 ≤ RCLike.reLm ⟪Ring.inverse S x - Ring.inverse T x, x⟫_𝕜 at hle
  rw [inner_sub_left, RCLike.reLm.map_sub, sub_nonneg] at hle
  change RCLike.re ⟪Ring.inverse T x, x⟫_𝕜 ≤ RCLike.re ⟪Ring.inverse S x, x⟫_𝕜 at hle
  rwa [inner_re_symm (Ring.inverse T x) x, inner_re_symm (Ring.inverse S x) x] at hle

end ContinuousLinearMap
end
