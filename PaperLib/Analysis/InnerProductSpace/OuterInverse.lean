module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.Normed.LeftInverseBootstrap
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Bounded Outer Inverses, Normal-Gram Pseudoinverses, and Local Lipschitz Regularity

This module develops bounded outer (`{2}`), left, and right inverse theory for continuous linear
maps, normal-Gram operator representations of injective Moore–Penrose pseudoinverses, local
uniform boundedness and Lipschitz regularity of moving Moore–Penrose pseudoinverses
`q ↦ (fderiv ℝ Ψ q).moorePenrose`, and outer-inverse / Moore–Penrose decompositions under
composition `N = F ∘ Ψ`.

## Main declarations

* Left, right, and outer inverses: `IsLeftInverse`, `isLeftInverse_def`, `isLeftInverse_iff`,
  `IsRightInverse`, `isRightInverse_def`, `isRightInverse_iff`, `IsOuterInverse`,
  `isOuterInverse_def`, `isOuterInverse_iff`, `IsLeftInverse.isOuterInverse`,
  `IsRightInverse.isOuterInverse`, `IsOuterInverse.comp_left_idempotent`,
  `IsOuterInverse.comp_right_idempotent`, `IsOuterInverse.isLeftInverse_of_surjective`,
  `IsOuterInverse.isRightInverse_of_injective`, `IsOuterInverse.comp_of_isLeftInverse`,
  `IsOuterInverse.comp_of_isRightInverse`, `IsLeftInverse.perturbedLeftInverse`,
  `isOuterInverse_of_isMoorePenroseInverse`, `isOuterInverse_moorePenrose`,
  `isLeftInverse_moorePenrose_of_injective`, `isRightInverse_moorePenrose_of_surjective`.
* Normal Gram operator: `normalGram`, `normalGram_def`, `normalGram_apply`,
  `isSelfAdjoint_normalGram`, `adjoint_normalGram`, `inner_normalGram_self`,
  `re_inner_normalGram_nonneg`, `inner_normalGram_nonneg`, `opNorm_normalGram`,
  `ker_normalGram_eq_ker`, `normalGram_injective_iff`,
  `range_normalGram_eq_orthogonal_ker_of_isClosed_range`, `exists_pos_mul_norm_le_of_injective`,
  `isClosed_range_of_finiteDimensional`, `exists_pos_mul_norm_sq_le_re_inner_normalGram`,
  `exists_pos_mul_norm_sq_le_inner_normalGram`, `isInvertible_normalGram_of_coercive`,
  `norm_normalGram_inverse_le_of_coercive`, `isInvertible_normalGram_of_injective`.
* Normal-Gram Moore–Penrose formula and local Lipschitz regularity:
  `norm_moorePenrose_le_of_forall_mul_norm_le`, `moorePenrose_eq_normalGram_inverse_comp_adjoint`,
  `moorePenrose_eq_normalGram_inverse_comp_adjoint_of_finiteDimensional`,
  `norm_moorePenrose_sub_moorePenrose_le`,
  `exists_closedBall_moorePenrose_lipschitz_of_lipschitzOn`,
  `exists_closedBall_moorePenrose_lipschitz_of_locallyLipschitz`,
  `exists_closedBall_fderiv_moorePenrose_lipschitz`,
  `exists_closedBall_fderiv_lipschitz_and_moorePenrose_lipschitz`,
  `exists_closedBall_fderiv_moorePenrose_lipschitz_of_contDiffOn`.
* Outer-inverse decomposition under composition: `rangeInv`, `outerInverseCompRangeInv`,
  `isClosed_range_comp_of_injective_of_isClosed_range`, `isClosed_range_comp_equiv`,
  `isOuterInverse_comp_equiv`, `isLeftInverse_comp_equiv_of_injective`,
  `moorePenrose_comp_eq_moorePenrose_comp_moorePenrose_iff`, `moorePenrose_equiv_comp_eq_iff`,
  `moorePenrose_isometry_comp_eq`, `moorePenrose_linearIsometryEquiv_comp_eq`.
* Witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `exists_normalGram_and_moorePenrose_witness_finTwo`,
  `exists_fderiv_moorePenrose_lipschitz_witness_finTwo`,
  `exists_outerInverse_decomposition_shear_counterexample_finTwo`.

## References

* Otmar Scherzer, Bernd Hofmann, Zuhair Nashed, *Newton's methods for solving linear inverse
  problems with neural network coders*, arXiv:2303.14058 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace NNReal Topology

namespace ContinuousLinearMap

/-! ### Left, right, and outer inverses of continuous linear maps -/

section LeftRightOuter

variable {R E F G X : Type*} [Semiring R]
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F]
  [TopologicalSpace G] [AddCommMonoid G] [Module R G]
  [TopologicalSpace X] [AddCommMonoid X] [Module R X]

/-- `B : F →L[R] E` is a **left inverse** of `A : E →L[R] F` if `B ∘L A = id E`. -/
def IsLeftInverse (A : E →L[R] F) (B : F →L[R] E) : Prop := B.comp A = ContinuousLinearMap.id R E

/-- Definitional unfolding of `ContinuousLinearMap.IsLeftInverse`. -/
theorem isLeftInverse_def (A : E →L[R] F) (B : F →L[R] E) :
    A.IsLeftInverse B ↔ B.comp A = ContinuousLinearMap.id R E := Iff.rfl

/-- Equational characterization of `ContinuousLinearMap.IsLeftInverse`. -/
@[simp, grind =] theorem isLeftInverse_iff {A : E →L[R] F} {B : F →L[R] E} :
    A.IsLeftInverse B ↔ B ∘L A = ContinuousLinearMap.id R E := Iff.rfl

/-- Multiplicative identity form of `IsLeftInverse`: `B ∘L A = 1`. -/
theorem isLeftInverse_iff_comp_eq_one {A : E →L[R] F} {B : F →L[R] E} :
    A.IsLeftInverse B ↔ B ∘L A = 1 := Iff.rfl

/-- Pointwise characterization of `ContinuousLinearMap.IsLeftInverse`. -/
theorem isLeftInverse_iff_apply {A : E →L[R] F} {B : F →L[R] E} :
    A.IsLeftInverse B ↔ ∀ x : E, B (A x) = x :=
  ⟨fun h x ↦ by simpa only [comp_apply, id_apply] using DFunLike.congr_fun h x, fun h ↦ ext h⟩

/-- Function-level characterization of `ContinuousLinearMap.IsLeftInverse`. -/
theorem isLeftInverse_iff_function_leftInverse {A : E →L[R] F} {B : F →L[R] E} :
    A.IsLeftInverse B ↔ Function.LeftInverse B A := isLeftInverse_iff_apply

/-- `B : F →L[R] E` is a **right inverse** of `A : E →L[R] F` if `A ∘L B = id F`. -/
def IsRightInverse (A : E →L[R] F) (B : F →L[R] E) : Prop := A.comp B = ContinuousLinearMap.id R F

/-- Definitional unfolding of `ContinuousLinearMap.IsRightInverse`. -/
theorem isRightInverse_def (A : E →L[R] F) (B : F →L[R] E) :
    A.IsRightInverse B ↔ A.comp B = ContinuousLinearMap.id R F := Iff.rfl

/-- Equational characterization of `ContinuousLinearMap.IsRightInverse`. -/
@[simp, grind =] theorem isRightInverse_iff {A : E →L[R] F} {B : F →L[R] E} :
    A.IsRightInverse B ↔ A ∘L B = ContinuousLinearMap.id R F := Iff.rfl

/-- Multiplicative identity form of `IsRightInverse`: `A ∘L B = 1`. -/
theorem isRightInverse_iff_comp_eq_one {A : E →L[R] F} {B : F →L[R] E} :
    A.IsRightInverse B ↔ A ∘L B = 1 := Iff.rfl

/-- Pointwise characterization of `ContinuousLinearMap.IsRightInverse`. -/
theorem isRightInverse_iff_apply {A : E →L[R] F} {B : F →L[R] E} :
    A.IsRightInverse B ↔ ∀ y : F, A (B y) = y :=
  ⟨fun h y ↦ by simpa only [comp_apply, id_apply] using DFunLike.congr_fun h y, fun h ↦ ext h⟩

/-- Function-level characterization of `ContinuousLinearMap.IsRightInverse`. -/
theorem isRightInverse_iff_function_rightInverse {A : E →L[R] F} {B : F →L[R] E} :
    A.IsRightInverse B ↔ Function.RightInverse B A := isRightInverse_iff_apply

/-- `B` is a right inverse of `A` if and only if `A` is a left inverse of `B`. -/
theorem isRightInverse_comm {A : E →L[R] F} {B : F →L[R] E} :
    A.IsRightInverse B ↔ B.IsLeftInverse A := Iff.rfl

/-- `B : F →L[R] E` is an **outer inverse** (Penrose `{2}`-inverse) of `A : E →L[R] F` if
`B ∘L A ∘L B = B`. -/
def IsOuterInverse (A : E →L[R] F) (B : F →L[R] E) : Prop := B.comp (A.comp B) = B

/-- Definitional unfolding of `ContinuousLinearMap.IsOuterInverse`. -/
theorem isOuterInverse_def (A : E →L[R] F) (B : F →L[R] E) :
    A.IsOuterInverse B ↔ B.comp (A.comp B) = B := Iff.rfl

/-- Equational characterization of `ContinuousLinearMap.IsOuterInverse`. -/
@[simp, grind =] theorem isOuterInverse_iff {A : E →L[R] F} {B : F →L[R] E} :
    A.IsOuterInverse B ↔ B ∘L A ∘L B = B := Iff.rfl

/-- Pointwise characterization of `ContinuousLinearMap.IsOuterInverse`. -/
theorem isOuterInverse_iff_apply {A : E →L[R] F} {B : F →L[R] E} :
    A.IsOuterInverse B ↔ ∀ y : F, B (A (B y)) = B y :=
  ⟨fun h y ↦ DFunLike.congr_fun h y, fun h ↦ ext h⟩

/-- The zero operator is an outer inverse of every continuous linear map. -/
theorem isOuterInverse_zero (A : E →L[R] F) : A.IsOuterInverse 0 := by simp [IsOuterInverse]

/-- The identity operator is a left inverse of itself. -/
theorem isLeftInverse_id :
    (ContinuousLinearMap.id R E).IsLeftInverse (ContinuousLinearMap.id R E) := by
  simp [IsLeftInverse]

/-- The identity operator is a right inverse of itself. -/
theorem isRightInverse_id :
    (ContinuousLinearMap.id R E).IsRightInverse (ContinuousLinearMap.id R E) := by
  simp [IsRightInverse]

/-- The identity operator is an outer inverse of itself. -/
theorem isOuterInverse_id :
    (ContinuousLinearMap.id R E).IsOuterInverse (ContinuousLinearMap.id R E) := by
  simp [IsOuterInverse]

/-- A continuous left inverse witnesses `ContinuousLinearMap.HasLeftInverse`. -/
theorem IsLeftInverse.hasLeftInverse {A : E →L[R] F} {B : F →L[R] E} (h : A.IsLeftInverse B) :
    A.HasLeftInverse := ⟨B, isLeftInverse_iff_apply.mp h⟩

/-- An operator admitting a left inverse is injective. -/
theorem IsLeftInverse.injective {A : E →L[R] F} {B : F →L[R] E} (h : A.IsLeftInverse B) :
    Function.Injective A := (isLeftInverse_iff_function_leftInverse.mp h).injective

/-- A left inverse of `A` is surjective. -/
theorem IsLeftInverse.surjective_inv {A : E →L[R] F} {B : F →L[R] E} (h : A.IsLeftInverse B) :
    Function.Surjective B := (isLeftInverse_iff_function_leftInverse.mp h).surjective

/-- A continuous right inverse witnesses `ContinuousLinearMap.HasRightInverse`. -/
theorem IsRightInverse.hasRightInverse {A : E →L[R] F} {B : F →L[R] E} (h : A.IsRightInverse B) :
    A.HasRightInverse := ⟨B, isRightInverse_iff_apply.mp h⟩

/-- An operator admitting a right inverse is surjective. -/
theorem IsRightInverse.surjective {A : E →L[R] F} {B : F →L[R] E} (h : A.IsRightInverse B) :
    Function.Surjective A := (isRightInverse_iff_function_rightInverse.mp h).surjective

/-- A right inverse of `A` is injective. -/
theorem IsRightInverse.injective_inv {A : E →L[R] F} {B : F →L[R] E} (h : A.IsRightInverse B) :
    Function.Injective B := (isRightInverse_iff_function_rightInverse.mp h).injective

/-- Every left inverse of `A` is an outer inverse of `A`. -/
theorem IsLeftInverse.isOuterInverse {A : E →L[R] F} {B : F →L[R] E} (h : A.IsLeftInverse B) :
    A.IsOuterInverse B := by
  rw [isLeftInverse_iff] at h; rw [isOuterInverse_iff, ← comp_assoc, h, id_comp]

/-- Every right inverse of `A` is an outer inverse of `A`. -/
theorem IsRightInverse.isOuterInverse {A : E →L[R] F} {B : F →L[R] E} (h : A.IsRightInverse B) :
    A.IsOuterInverse B := by
  rw [isRightInverse_iff] at h; rw [isOuterInverse_iff, h, comp_id]

/-- For an outer inverse `B` of `A`, `B ∘L A` is idempotent. -/
theorem IsOuterInverse.comp_left_idempotent {A : E →L[R] F} {B : F →L[R] E}
    (h : A.IsOuterInverse B) : (B ∘L A) ∘L (B ∘L A) = B ∘L A := by
  calc (B ∘L A) ∘L (B ∘L A) = (B ∘L A ∘L B) ∘L A := by simp only [comp_assoc]
    _ = B ∘L A := by rw [isOuterInverse_iff.mp h]

/-- For an outer inverse `B` of `A`, `A ∘L B` is idempotent. -/
theorem IsOuterInverse.comp_right_idempotent {A : E →L[R] F} {B : F →L[R] E}
    (h : A.IsOuterInverse B) : (A ∘L B) ∘L (A ∘L B) = A ∘L B := by
  rw [comp_assoc, isOuterInverse_iff.mp h]

/-- An outer inverse `B` of `A` acts as a left inverse on its own range. -/
theorem IsOuterInverse.apply_comp_of_mem_range {A : E →L[R] F} {B : F →L[R] E}
    (h : A.IsOuterInverse B) {x : E} (hx : x ∈ Set.range B) : B (A x) = x := by
  rcases hx with ⟨y, rfl⟩; exact isOuterInverse_iff_apply.mp h y

/-- A surjective outer inverse of `A` is a left inverse of `A`. -/
theorem IsOuterInverse.isLeftInverse_of_surjective {A : E →L[R] F} {B : F →L[R] E}
    (h : A.IsOuterInverse B) (hB : Function.Surjective B) : A.IsLeftInverse B :=
  isLeftInverse_iff_apply.mpr fun x ↦ by
    obtain ⟨y, rfl⟩ := hB x; exact isOuterInverse_iff_apply.mp h y

/-- An injective outer inverse of `A` is a right inverse of `A`. -/
theorem IsOuterInverse.isRightInverse_of_injective {A : E →L[R] F} {B : F →L[R] E}
    (h : A.IsOuterInverse B) (hB : Function.Injective B) : A.IsRightInverse B :=
  isRightInverse_iff_apply.mpr fun y ↦ hB (isOuterInverse_iff_apply.mp h y)

/-- If `A` is injective and `A ∘L B ∘L A = A`, then `B` is a left inverse of `A`. -/
theorem isLeftInverse_of_comp_comp_eq_self_of_injective {A : E →L[R] F} {B : F →L[R] E}
    (hA : Function.Injective A) (hinner : A ∘L B ∘L A = A) : A.IsLeftInverse B :=
  isLeftInverse_iff_apply.mpr fun x ↦ hA (DFunLike.congr_fun hinner x)

/-- If `B` is both a left and a right inverse of `A`, then `A` is invertible. -/
theorem IsLeftInverse.isInvertible_of_isRightInverse {A : E →L[R] F} {B : F →L[R] E}
    (hL : A.IsLeftInverse B) (hR : A.IsRightInverse B) : A.IsInvertible :=
  IsInvertible.of_inverse hR hL

/-- If `B` is both a left and a right inverse of `A`, then `A.inverse = B`. -/
theorem IsLeftInverse.inverse_eq_of_isRightInverse {A : E →L[R] F} {B : F →L[R] E}
    (hL : A.IsLeftInverse B) (hR : A.IsRightInverse B) : A.inverse = B :=
  inverse_eq hR hL

/-- Left inverses compose contravariantly. -/
theorem IsLeftInverse.comp {C : F →L[R] G} {D : G →L[R] F} {A : E →L[R] F} {B : F →L[R] E}
    (hC : C.IsLeftInverse D) (hA : A.IsLeftInverse B) : (C ∘L A).IsLeftInverse (B ∘L D) := by
  rw [isLeftInverse_iff] at hC hA ⊢; rw [comp_assoc, ← comp_assoc D, hC, id_comp, hA]

/-- Right inverses compose contravariantly. -/
theorem IsRightInverse.comp {C : F →L[R] G} {D : G →L[R] F} {A : E →L[R] F} {B : F →L[R] E}
    (hC : C.IsRightInverse D) (hA : A.IsRightInverse B) : (C ∘L A).IsRightInverse (B ∘L D) := by
  rw [isRightInverse_iff] at hC hA ⊢; rw [comp_assoc, ← comp_assoc A, hA, id_comp, hC]

/-- Post-composing `A` by `L` with left inverse `R_inv` transforms an outer inverse `B` of `A` into
an outer inverse `B ∘L R_inv` of `L ∘L A`. -/
theorem IsOuterInverse.comp_of_isLeftInverse {A : E →L[R] F} {B : F →L[R] E}
    {L : F →L[R] G} {R_inv : G →L[R] F}
    (hB : A.IsOuterInverse B) (hL : L.IsLeftInverse R_inv) :
    (L ∘L A).IsOuterInverse (B ∘L R_inv) := by
  rw [isLeftInverse_iff] at hL; rw [isOuterInverse_iff] at hB ⊢
  calc (B ∘L R_inv) ∘L (L ∘L A) ∘L (B ∘L R_inv)
      = B ∘L (R_inv ∘L L) ∘L A ∘L B ∘L R_inv := by simp only [comp_assoc]
    _ = (B ∘L A ∘L B) ∘L R_inv := by rw [hL, id_comp]; simp only [comp_assoc]
    _ = B ∘L R_inv := by rw [hB]

/-- Pre-composing `A` by `P` with right inverse `L_inv` transforms an outer inverse `B` of `A` into
an outer inverse `L_inv ∘L B` of `A ∘L P`. -/
theorem IsOuterInverse.comp_of_isRightInverse {A : E →L[R] F} {B : F →L[R] E}
    {P : X →L[R] E} {L_inv : E →L[R] X}
    (hB : A.IsOuterInverse B) (hP : P.IsRightInverse L_inv) :
    (A ∘L P).IsOuterInverse (L_inv ∘L B) := by
  rw [isRightInverse_iff] at hP; rw [isOuterInverse_iff] at hB ⊢
  calc (L_inv ∘L B) ∘L (A ∘L P) ∘L (L_inv ∘L B)
      = L_inv ∘L B ∘L A ∘L (P ∘L L_inv) ∘L B := by simp only [comp_assoc]
    _ = L_inv ∘L (B ∘L A ∘L B) := by rw [hP, id_comp]
    _ = L_inv ∘L B := by rw [hB]

/-- Post-composition by a continuous linear equivalence `e` transports outer inverses via
`B ∘L e.symm`. -/
theorem IsOuterInverse.comp_equiv_left {A : E →L[R] F} {B : F →L[R] E}
    (hB : A.IsOuterInverse B) (e : F ≃L[R] G) :
    ((e : F →L[R] G) ∘L A).IsOuterInverse (B ∘L (e.symm : G →L[R] F)) :=
  hB.comp_of_isLeftInverse (by rw [isLeftInverse_iff]; ext; simp)

/-- Pre-composition by a continuous linear equivalence `e` transports outer inverses via
`e.symm ∘L B`. -/
theorem IsOuterInverse.comp_equiv_right {A : E →L[R] F} {B : F →L[R] E}
    (hB : A.IsOuterInverse B) (e : X ≃L[R] E) :
    (A ∘L (e : X →L[R] E)).IsOuterInverse ((e.symm : E →L[R] X) ∘L B) :=
  hB.comp_of_isRightInverse (by rw [isRightInverse_iff]; ext; simp)

end LeftRightOuter

section LeftRightOuterEquiv

variable {R E F : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F]

/-- The inverse of a continuous linear equivalence is a left inverse. -/
theorem isLeftInverse_equiv_symm (e : E ≃L[R] F) :
    (e : E →L[R] F).IsLeftInverse (e.symm : F →L[R] E) := by rw [isLeftInverse_iff]; ext x; simp

/-- The inverse of a continuous linear equivalence is a right inverse. -/
theorem isRightInverse_equiv_symm (e : E ≃L[R] F) :
    (e : E →L[R] F).IsRightInverse (e.symm : F →L[R] E) := by rw [isRightInverse_iff]; ext y; simp

/-- The inverse of a continuous linear equivalence is an outer inverse. -/
theorem isOuterInverse_equiv_symm (e : E ≃L[R] F) :
    (e : E →L[R] F).IsOuterInverse (e.symm : F →L[R] E) :=
  (isLeftInverse_equiv_symm e).isOuterInverse

/-- When `A.IsLeftInverse B`, `A ∘L B` acts as the identity on `A.range`. -/
theorem IsLeftInverse.apply_comp_of_mem_range {A : E →L[R] F} {B : F →L[R] E}
    (h : A.IsLeftInverse B) {y : F} (hy : y ∈ LinearMap.range (A : E →ₗ[R] F)) :
    A (B y) = y := by rcases hy with ⟨x, rfl⟩; rw [coe_coe, isLeftInverse_iff_apply.mp h x]

end LeftRightOuterEquiv

section LeftInverseNormed

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A bounded left inverse `B` of `A` gives `‖x‖ ≤ ‖B‖ * ‖A x‖`. -/
theorem IsLeftInverse.norm_le_opNorm_mul_norm_apply {A : E →L[𝕜] F} {B : F →L[𝕜] E}
    (h : A.IsLeftInverse B) (x : E) : ‖x‖ ≤ ‖B‖ * ‖A x‖ := by
  calc ‖x‖ = ‖B (A x)‖ := by rw [isLeftInverse_iff_apply.mp h x]
    _ ≤ ‖B‖ * ‖A x‖ := B.le_opNorm (A x)

/-- Perturbation stability via `LeftInverseBootstrap`: if `P₀` is a left inverse of `A` and
`‖P₀.comp K‖ < 1`, then `perturbedLeftInverse P₀ K` is a left inverse of `A + K`. -/
theorem IsLeftInverse.perturbedLeftInverse [CompleteSpace E] {A K : E →L[𝕜] F} {P₀ : F →L[𝕜] E}
    (hP₀ : A.IsLeftInverse P₀) (hK : ‖P₀.comp K‖ < 1) :
    (A + K).IsLeftInverse (perturbedLeftInverse P₀ K) :=
  perturbedLeftInverse_comp_add hP₀ hK

end LeftInverseNormed

section OuterMoorePenroseSimple

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Every Moore–Penrose inverse is an outer inverse. -/
theorem isOuterInverse_of_isMoorePenroseInverse {A : H₁ →L[𝕜] H₂} {B : H₂ →L[𝕜] H₁}
    (h : LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (B : H₂ →ₗ[𝕜] H₁)) :
    A.IsOuterInverse B := coe_injective h.comp_comp_self'

end OuterMoorePenroseSimple

section OuterMoorePenrose

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The bounded Moore–Penrose pseudoinverse `A.moorePenrose hA` is an outer inverse of `A`. -/
theorem isOuterInverse_moorePenrose (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    A.IsOuterInverse (A.moorePenrose hA) :=
  isOuterInverse_of_isMoorePenroseInverse (A.isMoorePenroseInverse_moorePenrose hA)

/-- The Moore–Penrose pseudoinverse of an injective closed-range operator is a left inverse. -/
theorem isLeftInverse_moorePenrose_of_injective {A : H₁ →L[𝕜] H₂}
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    A.IsLeftInverse (A.moorePenrose hA) :=
  isLeftInverse_iff_apply.mpr fun x ↦
    LinearMap.congr_fun
      ((A.isMoorePenroseInverse_moorePenrose hA).comp_eq_id_of_injective hinj) x

/-- Left-inverse composition identity for `A.moorePenrose hA` when `A` is injective. -/
theorem moorePenrose_comp_of_injective {A : H₁ →L[𝕜] H₂}
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.moorePenrose hA).comp A = ContinuousLinearMap.id 𝕜 H₁ :=
  isLeftInverse_moorePenrose_of_injective hA hinj

/-- The Moore–Penrose pseudoinverse of a surjective closed-range operator is a right inverse. -/
theorem isRightInverse_moorePenrose_of_surjective {A : H₁ →L[𝕜] H₂}
    (hA : IsClosed (A.range : Set H₂)) (hsurj : Function.Surjective A) :
    A.IsRightInverse (A.moorePenrose hA) :=
  isRightInverse_iff_apply.mpr fun y ↦
    LinearMap.congr_fun
      ((A.isMoorePenroseInverse_moorePenrose hA).comp_eq_id_of_surjective hsurj) y

/-- Right-inverse composition identity for `A.moorePenrose hA` when `A` is surjective. -/
theorem comp_moorePenrose_of_surjective {A : H₁ →L[𝕜] H₂}
    (hA : IsClosed (A.range : Set H₂)) (hsurj : Function.Surjective A) :
    A.comp (A.moorePenrose hA) = ContinuousLinearMap.id 𝕜 H₂ :=
  isRightInverse_moorePenrose_of_surjective hA hsurj

/-- Taking Hilbert-space adjoints preserves the outer-inverse relation. -/
theorem isOuterInverse_adjoint_iff {A : H₁ →L[𝕜] H₂} {B : H₂ →L[𝕜] H₁} :
    A.adjoint.IsOuterInverse B.adjoint ↔ A.IsOuterInverse B := by
  simp only [isOuterInverse_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (B.adjoint ∘L A.adjoint ∘L B.adjoint).adjoint = B.adjoint.adjoint :=
      congrArg (fun T : H₁ →L[𝕜] H₂ ↦ T.adjoint) h
    simpa only [adjoint_comp, adjoint_adjoint, comp_assoc] using h'
  · calc B.adjoint ∘L A.adjoint ∘L B.adjoint
        = (B ∘L A ∘L B).adjoint := by simp only [adjoint_comp, comp_assoc]
      _ = B.adjoint := by rw [h]

/-- Taking Hilbert-space adjoints swaps left and right inverses. -/
theorem isLeftInverse_adjoint_iff_isRightInverse {A : H₁ →L[𝕜] H₂} {B : H₂ →L[𝕜] H₁} :
    A.adjoint.IsLeftInverse B.adjoint ↔ A.IsRightInverse B := by
  simp only [isLeftInverse_iff, isRightInverse_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← adjoint_comp, h, adjoint_id]⟩
  have h' : (B.adjoint ∘L A.adjoint).adjoint = (ContinuousLinearMap.id 𝕜 H₂).adjoint :=
    congrArg (fun T : H₂ →L[𝕜] H₂ ↦ T.adjoint) h
  simpa only [adjoint_comp, adjoint_id, adjoint_adjoint] using h'

end OuterMoorePenrose

/-! ### Normal Gram operator, coercivity, and invertibility -/

section NormalGram

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The **normal Gram operator** `A† ∘L A : H₁ →L[𝕜] H₁` associated with `A : H₁ →L[𝕜] H₂`. -/
noncomputable def normalGram (A : H₁ →L[𝕜] H₂) : H₁ →L[𝕜] H₁ := A.adjoint.comp A

/-- Definitional unfolding of `ContinuousLinearMap.normalGram`. -/
theorem normalGram_def (A : H₁ →L[𝕜] H₂) : A.normalGram = A.adjoint.comp A := rfl

/-- Evaluation formula for `ContinuousLinearMap.normalGram`. -/
@[simp, grind =] theorem normalGram_apply (A : H₁ →L[𝕜] H₂) (x : H₁) :
    A.normalGram x = A.adjoint (A x) := rfl

/-- The normal Gram operator `A† ∘L A` is self-adjoint. -/
@[simp] theorem isSelfAdjoint_normalGram (A : H₁ →L[𝕜] H₂) : IsSelfAdjoint A.normalGram := by
  rw [IsSelfAdjoint, star_eq_adjoint, normalGram_def, adjoint_comp, adjoint_adjoint]

/-- Adjoint invariance of the normal Gram operator. -/
@[simp] theorem adjoint_normalGram (A : H₁ →L[𝕜] H₂) : A.normalGram.adjoint = A.normalGram :=
  A.isSelfAdjoint_normalGram.adjoint_eq

/-- Quadratic form identity `⟪x, (A† ∘L A) x⟫_𝕜 = (‖A x‖ : 𝕜) ^ 2`. -/
theorem inner_normalGram_self (A : H₁ →L[𝕜] H₂) (x : H₁) :
    ⟪x, A.normalGram x⟫_𝕜 = (‖A x‖ : 𝕜) ^ 2 := by
  rw [normalGram_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]

/-- Over `ℝ`, `⟪x, (A† ∘L A) x⟫_ℝ = ‖A x‖ ^ 2`. -/
theorem inner_normalGram_self_real {P H : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : P →L[ℝ] H) (x : P) : ⟪x, A.normalGram x⟫_ℝ = ‖A x‖ ^ 2 := by
  simpa using A.inner_normalGram_self x

/-- The real part of the quadratic form of `normalGram A` is nonnegative. -/
theorem re_inner_normalGram_nonneg (A : H₁ →L[𝕜] H₂) (x : H₁) :
    0 ≤ RCLike.re ⟪x, A.normalGram x⟫_𝕜 := by
  rw [inner_normalGram_self, ← RCLike.ofReal_pow, RCLike.ofReal_re]; exact sq_nonneg ‖A x‖

/-- Over `ℝ`, the normal Gram operator has nonnegative quadratic form. -/
theorem inner_normalGram_nonneg {P H : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : P →L[ℝ] H) (x : P) : 0 ≤ ⟪x, A.normalGram x⟫_ℝ := by
  rw [inner_normalGram_self_real]; exact sq_nonneg ‖A x‖

/-- The operator norm of `A.normalGram` equals `‖A‖ ^ 2`. -/
@[simp] theorem opNorm_normalGram (A : H₁ →L[𝕜] H₂) : ‖A.normalGram‖ = ‖A‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · calc ‖A.adjoint.comp A‖ ≤ ‖A.adjoint‖ * ‖A‖ := opNorm_comp_le _ _
      _ = ‖A‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
  · have hsqrt : ‖A‖ ≤ Real.sqrt ‖A.normalGram‖ := by
      refine opNorm_le_sqrt_of_forall_sq_norm_le A fun x ↦ ?_
      have hre : ‖A x‖ ^ 2 = RCLike.re ⟪x, A.normalGram x⟫_𝕜 := by
        rw [inner_normalGram_self, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      calc ‖A x‖ ^ 2 = RCLike.re ⟪x, A.normalGram x⟫_𝕜 := hre
        _ ≤ ‖⟪x, A.normalGram x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖x‖ * ‖A.normalGram x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖A.normalGram‖ * ‖x‖) := by gcongr; exact A.normalGram.le_opNorm x
        _ = ‖A.normalGram‖ * ‖x‖ ^ 2 := by ring
    calc ‖A‖ ^ 2 ≤ (Real.sqrt ‖A.normalGram‖) ^ 2 := by gcongr
      _ = ‖A.normalGram‖ := Real.sq_sqrt (norm_nonneg _)

/-- The kernel of `A.normalGram` coincides with the kernel of `A`. -/
@[simp] theorem ker_normalGram_eq_ker (A : H₁ →L[𝕜] H₂) :
    LinearMap.ker (A.normalGram : H₁ →ₗ[𝕜] H₁) = LinearMap.ker (A : H₁ →ₗ[𝕜] H₂) := by
  ext x; simp only [LinearMap.mem_ker, coe_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [normalGram_apply, h, map_zero]⟩
  have hsq : ‖A x‖ ^ 2 = 0 := by
    have hre : (‖A x‖ : 𝕜) ^ 2 = 0 := by
      simpa only [h, inner_zero_right] using (A.inner_normalGram_self x).symm
    simpa only [← RCLike.ofReal_pow, RCLike.ofReal_re, map_zero] using congrArg RCLike.re hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- `A.normalGram` is injective if and only if `A` is injective. -/
@[simp] theorem normalGram_injective_iff (A : H₁ →L[𝕜] H₂) :
    Function.Injective A.normalGram ↔ Function.Injective A := by
  rw [show Function.Injective A.normalGram ↔ LinearMap.ker (A.normalGram : H₁ →ₗ[𝕜] H₁) = ⊥ from
      (LinearMap.ker_eq_bot (f := (A.normalGram : H₁ →ₗ[𝕜] H₁))).symm,
    show Function.Injective A ↔ LinearMap.ker (A : H₁ →ₗ[𝕜] H₂) = ⊥ from
      (LinearMap.ker_eq_bot (f := (A : H₁ →ₗ[𝕜] H₂))).symm,
    A.ker_normalGram_eq_ker]

/-- When `A` has closed range, the range of `A.normalGram` equals `A.kerᗮ`. -/
theorem range_normalGram_eq_orthogonal_ker_of_isClosed_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    LinearMap.range (A.normalGram : H₁ →ₗ[𝕜] H₁) = (LinearMap.ker (A : H₁ →ₗ[𝕜] H₂))ᗮ := by
  rw [← A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA]
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ ⟨A x, hx⟩) ?_
  rintro _ ⟨y, rfl⟩
  have : CompleteSpace A.range := hA.completeSpace_coe
  refine ⟨A.moorePenrose hA y, ?_⟩
  change A.adjoint (A (A.moorePenrose hA y)) = A.adjoint y
  rw [A.apply_moorePenrose_eq_starProjection hA y]
  have hdiff : y - A.range.starProjection y ∈ A.rangeᗮ :=
    A.range.sub_starProjection_mem_orthogonal y
  rw [A.orthogonal_range, LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at hdiff
  exact hdiff.symm

private lemma normalGram_forall_norm_le_of_coercive (A : H₁ →L[𝕜] H₂) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : H₁, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.normalGram x⟫_𝕜) :
    ∀ x : H₁, ‖x‖ ≤ c⁻¹ * ‖A.normalGram x‖ := fun x ↦ by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖A.normalGram x‖ :=
      (hcoerc x).trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
    exact (le_inv_mul_iff₀ hc).mpr (by nlinarith)

/-- If `A.normalGram` is `c`-coercive (`0 < c`), then `A.normalGram` is invertible. -/
theorem isInvertible_normalGram_of_coercive (A : H₁ →L[𝕜] H₂) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : H₁, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.normalGram x⟫_𝕜) :
    A.normalGram.IsInvertible := by
  have hbound := normalGram_forall_norm_le_of_coercive A hc hcoerc
  have hinj_adj : Function.Injective A.normalGram.adjoint := by
    rw [adjoint_normalGram]; exact injective_of_forall_norm_le hbound
  have hunit :=
    (isUnit_and_norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hc.le) hbound hinj_adj).1
  exact ⟨ContinuousLinearEquiv.unitsEquiv 𝕜 H₁ hunit.unit, by ext x; simp⟩

/-- Quantitative norm bound on `(normalGram A).inverse` under `c`-coercivity (`0 < c`). -/
theorem norm_normalGram_inverse_le_of_coercive (A : H₁ →L[𝕜] H₂) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : H₁, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.normalGram x⟫_𝕜) :
    ‖A.normalGram.inverse‖ ≤ c⁻¹ := by
  rw [← ringInverse_eq_inverse]
  exact norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hc.le)
    (normalGram_forall_norm_le_of_coercive A hc hcoerc)

/-- For any injective closed-range operator `A : H₁ →L[𝕜] H₂`, `A.normalGram` is invertible. -/
theorem isInvertible_normalGram_of_injective_of_isClosed_range (A : H₁ →L[𝕜] H₂)
    (hinj : Function.Injective A) (hA : IsClosed (A.range : Set H₂)) :
    A.normalGram.IsInvertible := by
  obtain ⟨K, hK⟩ := A.antilipschitz_of_injective_of_isClosed_range hinj hA
  by_cases hK0 : K = 0
  · subst hK0
    have hsub : Subsingleton H₁ := ⟨fun x y ↦ edist_le_zero.mp (by simpa using hK x y)⟩
    rw [Subsingleton.elim A.normalGram 0]
    exact isInvertible_zero_iff.mpr ⟨hsub, hsub⟩
  · have hKpos : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    refine A.isInvertible_normalGram_of_coercive (c := (K : ℝ)⁻¹ ^ 2) (by positivity) fun x ↦ ?_
    have hnorm : ‖x‖ ≤ (K : ℝ) * ‖A x‖ := by simpa [dist_zero_right] using hK.le_mul_dist x 0
    have hm : (K : ℝ)⁻¹ * ‖x‖ ≤ ‖A x‖ := (inv_mul_le_iff₀ hKpos).mpr hnorm
    have hre : RCLike.re ⟪x, A.normalGram x⟫_𝕜 = ‖A x‖ ^ 2 := by
      rw [inner_normalGram_self, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hre]
    nlinarith [sq_nonneg ((K : ℝ)⁻¹ * ‖x‖ - ‖A x‖), mul_nonneg (inv_nonneg.mpr hKpos.le)
      (norm_nonneg x), norm_nonneg (A x)]

end NormalGram

section FiniteDimClosedAndCoercive

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
  [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]

/-- The range of a continuous linear map out of a finite-dimensional normed space is closed. -/
theorem isClosed_range_of_finiteDimensional (A : H₁ →L[𝕜] H₂) : IsClosed (A.range : Set H₂) := by
  have : FiniteDimensional 𝕜 A.range :=
    Module.Finite.of_surjective A.toLinearMap.rangeRestrict
      (LinearMap.range_eq_top.mp A.toLinearMap.range_rangeRestrict)
  exact Submodule.isClosed_of_finiteDimensional A.range

/-- Any injective continuous linear map out of a finite-dimensional inner product space satisfies
`∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖A x‖`. -/
theorem exists_pos_mul_norm_le_of_injective (A : H₁ →L[𝕜] H₂) (hinj : Function.Injective A) :
    ∃ c > 0, ∀ x : H₁, c * ‖x‖ ≤ ‖A x‖ := by
  rcases subsingleton_or_nontrivial H₁ with hH | hH
  · exact ⟨1, one_pos, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩
  · let _ : NormedSpace ℝ H₁ := NormedSpace.restrictScalars ℝ 𝕜 H₁
    have : ProperSpace H₁ := FiniteDimensional.proper 𝕜 H₁
    have hne : (Metric.sphere (0 : H₁) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : H₁) 1).exists_isMinOn hne
      (continuous_norm.comp A.continuous).continuousOn
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hu; norm_num at hu
    have hc_pos : 0 < ‖A u‖ := norm_pos_iff.mpr fun hAu ↦ hu_ne (hinj (hAu.trans (map_zero A).symm))
    refine ⟨‖A u‖, hc_pos, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsph : (‖x‖⁻¹ : 𝕜) • x ∈ Metric.sphere (0 : H₁) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hle : ‖A u‖ ≤ ‖A ((‖x‖⁻¹ : 𝕜) • x)‖ := hmin hsph
      rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos,
        le_inv_mul_iff₀ hx_pos, mul_comm] at hle
      exact hle

end FiniteDimClosedAndCoercive

section FiniteDimNormalGram

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [FiniteDimensional 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Coercivity of `normalGram A` for injective `A` with `[FiniteDimensional 𝕜 H₁]`. -/
theorem exists_pos_mul_norm_sq_le_re_inner_normalGram (A : H₁ →L[𝕜] H₂)
    (hinj : Function.Injective A) :
    ∃ c > 0, ∀ x : H₁, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.normalGram x⟫_𝕜 := by
  obtain ⟨m, hm_pos, hm⟩ := A.exists_pos_mul_norm_le_of_injective hinj
  refine ⟨m ^ 2, sq_pos_of_pos hm_pos, fun x ↦ ?_⟩
  rw [show RCLike.re ⟪x, A.normalGram x⟫_𝕜 = ‖A x‖ ^ 2 by
    rw [inner_normalGram_self, ← RCLike.ofReal_pow, RCLike.ofReal_re]]
  calc m ^ 2 * ‖x‖ ^ 2 = (m * ‖x‖) ^ 2 := by ring
    _ ≤ ‖A x‖ ^ 2 := by gcongr; exact hm x

/-- Over `ℝ`, coercivity of `normalGram A` for injective `A` with `[FiniteDimensional ℝ P]`. -/
theorem exists_pos_mul_norm_sq_le_inner_normalGram
    {P H : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : P →L[ℝ] H) (hinj : Function.Injective A) :
    ∃ c > 0, ∀ x : P, c * ‖x‖ ^ 2 ≤ ⟪x, A.normalGram x⟫_ℝ := by
  simpa only [RCLike.re_to_real] using A.exists_pos_mul_norm_sq_le_re_inner_normalGram hinj

/-- Invertibility of `normalGram A` for injective `A` with `[FiniteDimensional 𝕜 H₁]`. -/
theorem isInvertible_normalGram_of_injective (A : H₁ →L[𝕜] H₂) (hinj : Function.Injective A) :
    A.normalGram.IsInvertible :=
  A.isInvertible_normalGram_of_injective_of_isClosed_range hinj
    A.isClosed_range_of_finiteDimensional

end FiniteDimNormalGram

/-! ### Explicit normal-Gram Moore–Penrose formula and perturbation bound -/

section NormalGramMoorePenrose

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Quantitative operator-norm bound `‖A.moorePenrose hA‖ ≤ c⁻¹` when `∀ x, c * ‖x‖ ≤ ‖A x‖`. -/
theorem norm_moorePenrose_le_of_forall_mul_norm_le (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {c : ℝ} (hc : 0 < c) (hbound : ∀ x : H₁, c * ‖x‖ ≤ ‖A x‖) :
    ‖A.moorePenrose hA‖ ≤ c⁻¹ := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  refine opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
  have h1 : c * ‖A.moorePenrose hA y‖ ≤ ‖A (A.moorePenrose hA y)‖ := hbound _
  have h2 : ‖A (A.moorePenrose hA y)‖ ≤ ‖y‖ := by
    rw [A.apply_moorePenrose_eq_starProjection hA y]; exact A.range.norm_starProjection_apply_le y
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact h1.trans h2

/-- Explicit normal-Gram formula `A.moorePenrose hA = (normalGram A).inverse.comp A.adjoint`. -/
theorem moorePenrose_eq_normalGram_inverse_comp_adjoint (A : H₁ →L[𝕜] H₂)
    (hinj : Function.Injective A) (hA : IsClosed (A.range : Set H₂)) :
    A.moorePenrose hA = (normalGram A).inverse.comp A.adjoint := by
  have hGinv := A.isInvertible_normalGram_of_injective_of_isClosed_range hinj hA
  set G : H₂ →L[𝕜] H₁ := A.normalGram.inverse.comp A.adjoint
  have hGA : G ∘L A = ContinuousLinearMap.id 𝕜 H₁ := by
    dsimp only [G]; rw [comp_assoc]; exact hGinv.inverse_comp_self
  have hGinv_adj : A.normalGram.inverse.adjoint = A.normalGram.inverse := by
    rw [← ringInverse_eq_inverse, ← ringInverse_adjoint, adjoint_normalGram]
  have hsymm_AG : (A ∘L G : H₂ →ₗ[𝕜] H₂).IsSymmetric := by
    have hadj : (A ∘L G).adjoint = A ∘L G := by
      calc (A ∘L G).adjoint
          = (A.adjoint.adjoint ∘L A.normalGram.inverse.adjoint) ∘L A.adjoint := by
            rw [adjoint_comp, adjoint_comp]
        _ = A ∘L (A.normalGram.inverse ∘L A.adjoint) := by
            rw [adjoint_adjoint, hGinv_adj, comp_assoc]
    intro x y
    simpa only [coe_coe] using (A ∘L G).adjoint_inner_right x y |>.symm.trans (by rw [hadj])
  have hGA' : (G : H₂ →ₗ[𝕜] H₁) ∘ₗ (A : H₁ →ₗ[𝕜] H₂) = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap hGA
  have hmp : LinearMap.IsMoorePenroseInverse (A : H₁ →ₗ[𝕜] H₂) (G : H₂ →ₗ[𝕜] H₁) :=
    { comp_comp_self := by
        change (A : H₁ →ₗ[𝕜] H₂) ∘ₗ ((G : H₂ →ₗ[𝕜] H₁) ∘ₗ (A : H₁ →ₗ[𝕜] H₂)) = _
        rw [hGA', LinearMap.comp_id]
      comp_comp_self' := by
        change ((G : H₂ →ₗ[𝕜] H₁) ∘ₗ (A : H₁ →ₗ[𝕜] H₂)) ∘ₗ (G : H₂ →ₗ[𝕜] H₁) = _
        rw [hGA', LinearMap.id_comp]
      isSymmetric_comp := hsymm_AG
      isSymmetric_comp' := by rw [hGA']; exact LinearMap.IsSymmetric.id }
  exact ((A.eq_moorePenrose_iff_isMoorePenroseInverse hA G).mp hmp).symm

/-- Finite-dimensional specialization of `moorePenrose_eq_normalGram_inverse_comp_adjoint`. -/
theorem moorePenrose_eq_normalGram_inverse_comp_adjoint_of_finiteDimensional
    [FiniteDimensional 𝕜 H₁] (A : H₁ →L[𝕜] H₂) (hinj : Function.Injective A) :
    A.moorePenrose A.isClosed_range_of_finiteDimensional = (normalGram A).inverse.comp A.adjoint :=
  A.moorePenrose_eq_normalGram_inverse_comp_adjoint hinj A.isClosed_range_of_finiteDimensional

/-- Explicit quantitative perturbation bound for `A₁.moorePenrose h₁ - A₂.moorePenrose h₂`. -/
theorem norm_moorePenrose_sub_moorePenrose_le {A₁ A₂ : H₁ →L[𝕜] H₂}
    (hinj₁ : Function.Injective A₁) (hinj₂ : Function.Injective A₂)
    (h₁ : IsClosed (A₁.range : Set H₂)) (h₂ : IsClosed (A₂.range : Set H₂))
    {M₁ M₂ B : ℝ} (hM₁ : ‖A₁.normalGram.inverse‖ ≤ M₁) (hM₂ : ‖A₂.normalGram.inverse‖ ≤ M₂)
    (hB₁ : ‖A₁‖ ≤ B) (hB₂ : ‖A₂‖ ≤ B) :
    ‖A₁.moorePenrose h₁ - A₂.moorePenrose h₂‖ ≤
      (M₁ + M₁ * M₂ * (2 * B) * B) * ‖A₁ - A₂‖ := by
  have hGinv₁ := A₁.isInvertible_normalGram_of_injective_of_isClosed_range hinj₁ h₁
  have hGinv₂ := A₂.isInvertible_normalGram_of_injective_of_isClosed_range hinj₂ h₂
  rw [A₁.moorePenrose_eq_normalGram_inverse_comp_adjoint hinj₁ h₁,
    A₂.moorePenrose_eq_normalGram_inverse_comp_adjoint hinj₂ h₂]
  have hM₁_nonneg : 0 ≤ M₁ := (norm_nonneg _).trans hM₁
  have hM₂_nonneg : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hB_nonneg : 0 ≤ B := (norm_nonneg A₁).trans hB₁
  have hsplit : A₁.normalGram.inverse.comp A₁.adjoint - A₂.normalGram.inverse.comp A₂.adjoint =
      A₁.normalGram.inverse.comp (A₁.adjoint - A₂.adjoint) +
        (A₁.normalGram.inverse - A₂.normalGram.inverse).comp A₂.adjoint := by
    rw [comp_sub, sub_comp, sub_add_sub_cancel]
  have hinv_diff : A₁.normalGram.inverse - A₂.normalGram.inverse =
      A₁.normalGram.inverse.comp ((A₂.normalGram - A₁.normalGram).comp A₂.normalGram.inverse) := by
    rw [sub_comp, comp_sub, hGinv₂.self_comp_inverse, comp_id,
      ← comp_assoc A₁.normalGram.inverse, hGinv₁.inverse_comp_self, id_comp]
  have hgram_diff : A₂.normalGram - A₁.normalGram =
      A₂.adjoint.comp (A₂ - A₁) + (A₂.adjoint - A₁.adjoint).comp A₁ := by
    rw [comp_sub, sub_comp, sub_add_sub_cancel]; rfl
  have hnorm_gram : ‖A₂.normalGram - A₁.normalGram‖ ≤ (2 * B) * ‖A₁ - A₂‖ := by
    rw [hgram_diff]
    calc ‖A₂.adjoint.comp (A₂ - A₁) + (A₂.adjoint - A₁.adjoint).comp A₁‖
        ≤ ‖A₂.adjoint.comp (A₂ - A₁)‖ + ‖(A₂.adjoint - A₁.adjoint).comp A₁‖ := norm_add_le _ _
      _ ≤ ‖A₂.adjoint‖ * ‖A₂ - A₁‖ + ‖A₂.adjoint - A₁.adjoint‖ * ‖A₁‖ := by
          gcongr <;> exact opNorm_comp_le _ _
      _ = ‖A₂‖ * ‖A₁ - A₂‖ + ‖A₁ - A₂‖ * ‖A₁‖ := by
          rw [LinearIsometryEquiv.norm_map, ← map_sub, LinearIsometryEquiv.norm_map,
            norm_sub_rev A₂ A₁]
      _ ≤ B * ‖A₁ - A₂‖ + ‖A₁ - A₂‖ * B := by gcongr
      _ = (2 * B) * ‖A₁ - A₂‖ := by ring
  have hnorm_inv : ‖A₁.normalGram.inverse - A₂.normalGram.inverse‖ ≤
      M₁ * M₂ * (2 * B) * ‖A₁ - A₂‖ := by
    rw [hinv_diff]
    calc ‖A₁.normalGram.inverse.comp ((A₂.normalGram - A₁.normalGram).comp A₂.normalGram.inverse)‖
        ≤ ‖A₁.normalGram.inverse‖ *
            ‖(A₂.normalGram - A₁.normalGram).comp A₂.normalGram.inverse‖ := opNorm_comp_le _ _
      _ ≤ ‖A₁.normalGram.inverse‖ * (‖A₂.normalGram - A₁.normalGram‖ *
            ‖A₂.normalGram.inverse‖) := by gcongr; exact opNorm_comp_le _ _
      _ ≤ M₁ * ((2 * B) * ‖A₁ - A₂‖ * M₂) := by gcongr
      _ = M₁ * M₂ * (2 * B) * ‖A₁ - A₂‖ := by ring
  rw [hsplit]
  calc ‖A₁.normalGram.inverse.comp (A₁.adjoint - A₂.adjoint) +
          (A₁.normalGram.inverse - A₂.normalGram.inverse).comp A₂.adjoint‖
      ≤ ‖A₁.normalGram.inverse.comp (A₁.adjoint - A₂.adjoint)‖ +
          ‖(A₁.normalGram.inverse - A₂.normalGram.inverse).comp A₂.adjoint‖ := norm_add_le _ _
    _ ≤ ‖A₁.normalGram.inverse‖ * ‖A₁.adjoint - A₂.adjoint‖ +
          ‖A₁.normalGram.inverse - A₂.normalGram.inverse‖ * ‖A₂.adjoint‖ := by
        gcongr <;> exact opNorm_comp_le _ _
    _ ≤ M₁ * ‖A₁ - A₂‖ + (M₁ * M₂ * (2 * B) * ‖A₁ - A₂‖) * B := by
        rw [← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; gcongr
    _ = (M₁ + M₁ * M₂ * (2 * B) * B) * ‖A₁ - A₂‖ := by ring

end NormalGramMoorePenrose

/-! ### Local uniform boundedness and Lipschitz continuity of Moore–Penrose pseudoinverses -/

section LocalLipschitzMoorePenrose

/-- Local uniform boundedness and Lipschitz continuity of `q ↦ (A q).moorePenrose` for a
Lipschitz and bounded operator family `A : Q → (H₁ →L[ℝ] H₂)` on an open set `U`. -/
theorem exists_closedBall_moorePenrose_lipschitz_of_lipschitzOn
    {Q H₁ H₂ : Type*} [PseudoMetricSpace Q]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : Q → (H₁ →L[ℝ] H₂)) {U : Set Q} (hU : IsOpen U) {q₀ : Q} (hq₀ : q₀ ∈ U)
    {C_L C_I : ℝ}
    (hLip : ∀ q₁ ∈ U, ∀ q₂ ∈ U, ‖A q₁ - A q₂‖ ≤ C_L * dist q₁ q₂)
    (hBdd : ∀ q ∈ U, ‖A q‖ ≤ C_I)
    (hinj₀ : Function.Injective (A q₀)) :
    ∃ r > 0, ∃ C_B ≥ 0, ∃ C_BL ≥ 0,
      Metric.closedBall q₀ r ⊆ U ∧
      (∀ q ∈ Metric.closedBall q₀ r,
        Function.Injective (A q) ∧
          ∀ hq : IsClosed ((A q).range : Set H₂), ‖(A q).moorePenrose hq‖ ≤ C_B) ∧
      ∀ q₁ ∈ Metric.closedBall q₀ r, ∀ q₂ ∈ Metric.closedBall q₀ r,
        ∀ (h₁ : IsClosed ((A q₁).range : Set H₂)) (h₂ : IsClosed ((A q₂).range : Set H₂)),
          ‖(A q₁).moorePenrose h₁ - (A q₂).moorePenrose h₂‖ ≤ C_BL * dist q₁ q₂ := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  let hcl₀ : IsClosed ((A q₀).range : Set H₂) := (A q₀).isClosed_range_of_finiteDimensional
  let P₀ : H₂ →L[ℝ] H₁ := (A q₀).moorePenrose hcl₀
  have hP₀_left : (A q₀).IsLeftInverse P₀ := isLeftInverse_moorePenrose_of_injective hcl₀ hinj₀
  let M₀ : ℝ := max ‖P₀‖ 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let L₀ : ℝ := max C_L 0
  have hL₀_nonneg : 0 ≤ L₀ := le_max_right _ _
  let r : ℝ := min (r₀ / 2) ((2 * M₀ * (L₀ + 1))⁻¹)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (by positivity)
  have hr_ball : Metric.closedBall q₀ r ⊆ U :=
    (Metric.closedBall_subset_ball
      ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos))).trans hr₀_sub
  let C_B : ℝ := 2 * M₀
  let M_G : ℝ := C_B ^ 2
  let B₀ : ℝ := max C_I 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right _ _
  let C_BL : ℝ := (M_G + M_G * M_G * (2 * B₀) * B₀) * L₀
  have hball_props : ∀ q ∈ Metric.closedBall q₀ r,
      Function.Injective (A q) ∧ (∀ x : H₁, ‖x‖ ≤ C_B * ‖A q x‖) ∧
        ‖(A q).normalGram.inverse‖ ≤ M_G := by
    intro q hq
    have hq_dist : dist q q₀ ≤ r := Metric.mem_closedBall.mp hq
    have hdiff_le : ‖A q - A q₀‖ ≤ L₀ * r := by
      calc ‖A q - A q₀‖ ≤ C_L * dist q q₀ := hLip q (hr_ball hq) q₀ hq₀
        _ ≤ L₀ * r := mul_le_mul (le_max_left _ _) hq_dist dist_nonneg hL₀_nonneg
    have hK_lt_half : ‖P₀.comp (A q - A q₀)‖ ≤ 1 / 2 := by
      calc ‖P₀.comp (A q - A q₀)‖ ≤ ‖P₀‖ * ‖A q - A q₀‖ := opNorm_comp_le _ _
        _ ≤ M₀ * (L₀ * r) := mul_le_mul (le_max_left _ _) hdiff_le (norm_nonneg _) hM₀_pos.le
        _ ≤ M₀ * (L₀ * (2 * M₀ * (L₀ + 1))⁻¹) := by gcongr; exact min_le_right _ _
        _ ≤ 1 / 2 := by
            have hden : 0 < 2 * M₀ * (L₀ + 1) := by positivity
            rw [← mul_assoc, mul_inv_le_iff₀ hden]; nlinarith [hM₀_pos, hL₀_nonneg]
    have hK_lt_one : ‖P₀.comp (A q - A q₀)‖ < 1 := hK_lt_half.trans_lt (by norm_num)
    have hinv_sub : (1 - ‖P₀.comp (A q - A q₀)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hAq_eq : A q₀ + (A q - A q₀) = A q := add_sub_cancel (A q₀) (A q)
    have hinjq : Function.Injective (A q) := by
      simpa only [hAq_eq] using injective_add_of_norm_comp_lt_one hP₀_left hK_lt_one
    have hcoercq : ∀ x : H₁, ‖x‖ ≤ C_B * ‖A q x‖ := fun x ↦ by
      have h := norm_le_of_leftInverse_add hP₀_left hK_lt_one x
      rw [hAq_eq] at h
      calc ‖x‖ ≤ (1 - ‖P₀.comp (A q - A q₀)‖)⁻¹ * ‖P₀‖ * ‖A q x‖ := h
        _ ≤ 2 * M₀ * ‖A q x‖ := by gcongr; exact le_max_left _ _
    have hG_bound : ‖(A q).normalGram.inverse‖ ≤ M_G := by
      refine ((A q).norm_normalGram_inverse_le_of_coercive (c := C_B⁻¹ ^ 2)
        (by positivity) fun x ↦ ?_).trans_eq (by rw [inv_pow, inv_inv])
      have hlow : C_B⁻¹ * ‖x‖ ≤ ‖A q x‖ :=
        (inv_mul_le_iff₀ (by positivity : 0 < C_B)).mpr (hcoercq x)
      rw [inner_normalGram_self_real]
      calc C_B⁻¹ ^ 2 * ‖x‖ ^ 2 = (C_B⁻¹ * ‖x‖) ^ 2 := by ring
        _ ≤ ‖A q x‖ ^ 2 := by gcongr
    exact ⟨hinjq, hcoercq, hG_bound⟩
  refine ⟨r, hr_pos, C_B, by positivity, C_BL, by positivity, hr_ball, fun q hq ↦ ?_,
    fun q₁ hq₁ q₂ hq₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨hinjq, hcoercq, _⟩ := hball_props q hq
    refine ⟨hinjq, fun hclosed ↦ ?_⟩
    exact ((A q).norm_moorePenrose_le_of_forall_mul_norm_le hclosed (c := C_B⁻¹) (by positivity)
      fun x ↦ (inv_mul_le_iff₀ (by positivity : 0 < C_B)).mpr (hcoercq x)).trans_eq (inv_inv C_B)
  · obtain ⟨hinj₁, _, hM₁⟩ := hball_props q₁ hq₁
    obtain ⟨hinj₂, _, hM₂⟩ := hball_props q₂ hq₂
    have hB₁ : ‖A q₁‖ ≤ B₀ := (hBdd q₁ (hr_ball hq₁)).trans (le_max_left _ _)
    have hB₂ : ‖A q₂‖ ≤ B₀ := (hBdd q₂ (hr_ball hq₂)).trans (le_max_left _ _)
    have hmp := norm_moorePenrose_sub_moorePenrose_le hinj₁ hinj₂ h₁ h₂ hM₁ hM₂ hB₁ hB₂
    have hdiff : ‖A q₁ - A q₂‖ ≤ L₀ * dist q₁ q₂ := by
      calc ‖A q₁ - A q₂‖ ≤ C_L * dist q₁ q₂ := hLip q₁ (hr_ball hq₁) q₂ (hr_ball hq₂)
        _ ≤ L₀ * dist q₁ q₂ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    calc ‖(A q₁).moorePenrose h₁ - (A q₂).moorePenrose h₂‖
        ≤ (M_G + M_G * M_G * (2 * B₀) * B₀) * ‖A q₁ - A q₂‖ := hmp
      _ ≤ (M_G + M_G * M_G * (2 * B₀) * B₀) * (L₀ * dist q₁ q₂) := by gcongr
      _ = C_BL * dist q₁ q₂ := by ring

/-- Local uniform boundedness and Lipschitz continuity of `q ↦ (A q).moorePenrose` for a
locally Lipschitz operator family `A : Q → (H₁ →L[ℝ] H₂)` at `q₀ ∈ U`. -/
theorem exists_closedBall_moorePenrose_lipschitz_of_locallyLipschitz
    {Q H₁ H₂ : Type*} [PseudoMetricSpace Q]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : Q → (H₁ →L[ℝ] H₂)) {U : Set Q} (hU : IsOpen U) {q₀ : Q} (hq₀ : q₀ ∈ U)
    (hloc : ∃ K : ℝ≥0, ∃ s ∈ 𝓝 q₀, LipschitzOnWith K A s)
    (hinj₀ : Function.Injective (A q₀)) :
    ∃ r > 0, ∃ C_B ≥ 0, ∃ C_BL ≥ 0,
      Metric.closedBall q₀ r ⊆ U ∧
      (∀ q ∈ Metric.closedBall q₀ r,
        Function.Injective (A q) ∧
          ∀ hq : IsClosed ((A q).range : Set H₂), ‖(A q).moorePenrose hq‖ ≤ C_B) ∧
      ∀ q₁ ∈ Metric.closedBall q₀ r, ∀ q₂ ∈ Metric.closedBall q₀ r,
        ∀ (h₁ : IsClosed ((A q₁).range : Set H₂)) (h₂ : IsClosed ((A q₂).range : Set H₂)),
          ‖(A q₁).moorePenrose h₁ - (A q₂).moorePenrose h₂‖ ≤ C_BL * dist q₁ q₂ := by
  obtain ⟨K, s, hs, hK⟩ := hloc
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hU.mem_nhds hq₀))
  have hball_U : Metric.ball q₀ r₀ ⊆ U := hr₀_sub.trans Set.inter_subset_right
  have hball_s : Metric.ball q₀ r₀ ⊆ s := hr₀_sub.trans Set.inter_subset_left
  have hLip : ∀ q₁ ∈ Metric.ball q₀ r₀, ∀ q₂ ∈ Metric.ball q₀ r₀,
      ‖A q₁ - A q₂‖ ≤ (K : ℝ) * dist q₁ q₂ := fun q₁ h₁ q₂ h₂ ↦ by
    simpa only [dist_eq_norm] using hK.dist_le_mul q₁ (hball_s h₁) q₂ (hball_s h₂)
  have hBdd : ∀ q ∈ Metric.ball q₀ r₀, ‖A q‖ ≤ ‖A q₀‖ + (K : ℝ) * r₀ := fun q hq ↦ by
    have hq_dist : dist q q₀ < r₀ := Metric.mem_ball.mp hq
    calc ‖A q‖ = ‖(A q - A q₀) + A q₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖A q - A q₀‖ + ‖A q₀‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * dist q q₀ + ‖A q₀‖ := by
          gcongr; exact hLip q hq q₀ (Metric.mem_ball_self hr₀_pos)
      _ ≤ ‖A q₀‖ + (K : ℝ) * r₀ := by rw [add_comm]; gcongr
  obtain ⟨r, hr_pos, C_B, hC_B, C_BL, hC_BL, hr_sub, h1, h2⟩ :=
    exists_closedBall_moorePenrose_lipschitz_of_lipschitzOn A Metric.isOpen_ball
      (Metric.mem_ball_self hr₀_pos) hLip hBdd hinj₀
  exact ⟨r, hr_pos, C_B, hC_B, C_BL, hC_BL, hr_sub.trans hball_U, h1, h2⟩

/-- Local uniform boundedness and Lipschitz continuity of `q ↦ (fderiv ℝ Ψ q).moorePenrose`
when `fderiv ℝ Ψ` is `C_L`-Lipschitz and bounded by `C_I` on `U`. -/
theorem exists_closedBall_fderiv_moorePenrose_lipschitz
    {P H : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ψ : P → H) {U : Set P} (hU : IsOpen U) {p₀ : P} (hp₀ : p₀ ∈ U)
    {C_L C_I : ℝ}
    (hLip : ∀ q₁ ∈ U, ∀ q₂ ∈ U, ‖fderiv ℝ Ψ q₁ - fderiv ℝ Ψ q₂‖ ≤ C_L * ‖q₁ - q₂‖)
    (hBdd : ∀ q ∈ U, ‖fderiv ℝ Ψ q‖ ≤ C_I)
    (hinj₀ : Function.Injective (fderiv ℝ Ψ p₀)) :
    ∃ r > 0, ∃ C_B ≥ 0, ∃ C_BL ≥ 0,
      Metric.closedBall p₀ r ⊆ U ∧
      (∀ q ∈ Metric.closedBall p₀ r,
        Function.Injective (fderiv ℝ Ψ q) ∧
          ∀ hq : IsClosed ((fderiv ℝ Ψ q).range : Set H),
            ‖(fderiv ℝ Ψ q).moorePenrose hq‖ ≤ C_B) ∧
      ∀ q₁ ∈ Metric.closedBall p₀ r, ∀ q₂ ∈ Metric.closedBall p₀ r,
        ∀ (h₁ : IsClosed ((fderiv ℝ Ψ q₁).range : Set H))
          (h₂ : IsClosed ((fderiv ℝ Ψ q₂).range : Set H)),
          ‖(fderiv ℝ Ψ q₁).moorePenrose h₁ - (fderiv ℝ Ψ q₂).moorePenrose h₂‖ ≤
            C_BL * ‖q₁ - q₂‖ := by
  have hLip' : ∀ q₁ ∈ U, ∀ q₂ ∈ U, ‖fderiv ℝ Ψ q₁ - fderiv ℝ Ψ q₂‖ ≤ C_L * dist q₁ q₂ :=
    fun q₁ h₁ q₂ h₂ ↦ by simpa only [dist_eq_norm] using hLip q₁ h₁ q₂ h₂
  simpa only [dist_eq_norm] using
    exists_closedBall_moorePenrose_lipschitz_of_lipschitzOn (fderiv ℝ Ψ) hU hp₀ hLip' hBdd hinj₀

/-- Combined Mean Value Lipschitz bound for `Ψ` and local uniform boundedness / Lipschitz
continuity of `q ↦ (fderiv ℝ Ψ q).moorePenrose`. -/
theorem exists_closedBall_fderiv_lipschitz_and_moorePenrose_lipschitz
    {P H : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ψ : P → H) {U : Set P} (hU : IsOpen U) {p₀ : P} (hp₀ : p₀ ∈ U)
    (hΨ : DifferentiableOn ℝ Ψ U) {C_L C_I : ℝ}
    (hLip : ∀ q₁ ∈ U, ∀ q₂ ∈ U, ‖fderiv ℝ Ψ q₁ - fderiv ℝ Ψ q₂‖ ≤ C_L * ‖q₁ - q₂‖)
    (hBdd : ∀ q ∈ U, ‖fderiv ℝ Ψ q‖ ≤ C_I)
    (hinj₀ : Function.Injective (fderiv ℝ Ψ p₀)) :
    ∃ r > 0, ∃ C_B ≥ 0, ∃ C_BL ≥ 0,
      Metric.closedBall p₀ r ⊆ U ∧
      (∀ q₁ ∈ Metric.closedBall p₀ r, ∀ q₂ ∈ Metric.closedBall p₀ r,
        ‖Ψ q₁ - Ψ q₂‖ ≤ C_I * ‖q₁ - q₂‖) ∧
      (∀ q ∈ Metric.closedBall p₀ r,
        Function.Injective (fderiv ℝ Ψ q) ∧
          ∀ hq : IsClosed ((fderiv ℝ Ψ q).range : Set H),
            ‖(fderiv ℝ Ψ q).moorePenrose hq‖ ≤ C_B) ∧
      ∀ q₁ ∈ Metric.closedBall p₀ r, ∀ q₂ ∈ Metric.closedBall p₀ r,
        ∀ (h₁ : IsClosed ((fderiv ℝ Ψ q₁).range : Set H))
          (h₂ : IsClosed ((fderiv ℝ Ψ q₂).range : Set H)),
          ‖(fderiv ℝ Ψ q₁).moorePenrose h₁ - (fderiv ℝ Ψ q₂).moorePenrose h₂‖ ≤
            C_BL * ‖q₁ - q₂‖ := by
  obtain ⟨r, hr_pos, C_B, hC_B, C_BL, hC_BL, hr_sub, h1, h2⟩ :=
    exists_closedBall_fderiv_moorePenrose_lipschitz Ψ hU hp₀ hLip hBdd hinj₀
  refine ⟨r, hr_pos, C_B, hC_B, C_BL, hC_BL, hr_sub, fun q₁ hq₁ q₂ hq₂ ↦ ?_, h1, h2⟩
  simpa only [norm_sub_rev] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq ↦ hΨ.differentiableAt (hU.mem_nhds (hr_sub hq)))
    (fun q hq ↦ hBdd q (hr_sub hq)) (convex_closedBall p₀ r) hq₂ hq₁

/-- Local uniform boundedness and Lipschitz continuity of `q ↦ (fderiv ℝ Ψ q).moorePenrose` for a
`C^2` map `Ψ : P → H` on an open set `U` whose differential at `p₀ ∈ U` is injective. -/
theorem exists_closedBall_fderiv_moorePenrose_lipschitz_of_contDiffOn
    {P H : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ψ : P → H) {U : Set P} (hU : IsOpen U) {p₀ : P} (hp₀ : p₀ ∈ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) (hinj₀ : Function.Injective (fderiv ℝ Ψ p₀)) :
    ∃ r > 0, ∃ C_B ≥ 0, ∃ C_BL ≥ 0,
      Metric.closedBall p₀ r ⊆ U ∧
      (∀ q ∈ Metric.closedBall p₀ r,
        Function.Injective (fderiv ℝ Ψ q) ∧
          ∀ hq : IsClosed ((fderiv ℝ Ψ q).range : Set H),
            ‖(fderiv ℝ Ψ q).moorePenrose hq‖ ≤ C_B) ∧
      ∀ q₁ ∈ Metric.closedBall p₀ r, ∀ q₂ ∈ Metric.closedBall p₀ r,
        ∀ (h₁ : IsClosed ((fderiv ℝ Ψ q₁).range : Set H))
          (h₂ : IsClosed ((fderiv ℝ Ψ q₂).range : Set H)),
          ‖(fderiv ℝ Ψ q₁).moorePenrose h₁ - (fderiv ℝ Ψ q₂).moorePenrose h₂‖ ≤
            C_BL * ‖q₁ - q₂‖ := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ Ψ) p₀ :=
    (hΨ.contDiffAt (hU.mem_nhds hp₀)).fderiv_right (by norm_num)
  simpa only [dist_eq_norm] using
    exists_closedBall_moorePenrose_lipschitz_of_locallyLipschitz (fderiv ℝ Ψ) hU hp₀
      (ContDiffAt.exists_lipschitzOnWith hdf) hinj₀

end LocalLipschitzMoorePenrose

/-! ### Outer-inverse and Moore–Penrose decomposition under composition -/

section OuterInverseDecomposition

section RangeInv

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Canonical linear inverse `LinearMap.range (F : X →ₗ[𝕜] Y) →ₗ[𝕜] X` of injective `F`. -/
noncomputable def rangeInv (F : X →L[𝕜] Y) (hF : Function.Injective F) :
    LinearMap.range (F : X →ₗ[𝕜] Y) →ₗ[𝕜] X :=
  (LinearEquiv.ofInjective (F : X →ₗ[𝕜] Y) hF).symm.toLinearMap

/-- `F.rangeInv hF` sends `⟨F x, _⟩` back to `x`. -/
@[simp] theorem rangeInv_apply_apply (F : X →L[𝕜] Y) (hF : Function.Injective F) (x : X) :
    F.rangeInv hF ⟨F x, LinearMap.mem_range_self (F : X →ₗ[𝕜] Y) x⟩ = x :=
  (LinearEquiv.ofInjective (F : X →ₗ[𝕜] Y) hF).symm_apply_apply x

/-- Applying `F` to `F.rangeInv hF z` recovers `(z : Y)`. -/
@[simp] theorem apply_rangeInv (F : X →L[𝕜] Y) (hF : Function.Injective F)
    (z : LinearMap.range (F : X →ₗ[𝕜] Y)) : F (F.rangeInv hF z) = (z : Y) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (F : X →ₗ[𝕜] Y) hF).apply_symm_apply z)

end RangeInv

section OuterCompRangeInv

variable {𝕜 P X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup P] [InnerProductSpace 𝕜 P] [CompleteSpace P]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The canonical linear outer inverse `B := A.moorePenrose hA ∘ₗ F.rangeInv hF` on
`LinearMap.range (F : X →ₗ[𝕜] Y)`. -/
noncomputable def outerInverseCompRangeInv (F : X →L[𝕜] Y) (hF : Function.Injective F)
    (A : P →L[𝕜] X) (hA : IsClosed (A.range : Set X)) :
    LinearMap.range (F : X →ₗ[𝕜] Y) →ₗ[𝕜] P :=
  (A.moorePenrose hA : X →ₗ[𝕜] P).comp (F.rangeInv hF)

/-- Evaluating `outerInverseCompRangeInv` on `F (A p)` recovers `A.moorePenrose hA (A p)`. -/
theorem outerInverseCompRangeInv_apply_comp (F : X →L[𝕜] Y) (hF : Function.Injective F)
    (A : P →L[𝕜] X) (hA : IsClosed (A.range : Set X)) (p : P) :
    F.outerInverseCompRangeInv hF A hA
        ⟨F (A p), LinearMap.mem_range_self (F : X →ₗ[𝕜] Y) (A p)⟩ =
      A.moorePenrose hA (A p) := by
  simp only [outerInverseCompRangeInv, LinearMap.comp_apply, rangeInv_apply_apply, coe_coe]

/-- When `A` is injective, `outerInverseCompRangeInv` is a left inverse on `range F`. -/
theorem outerInverseCompRangeInv_apply_comp_of_injective (F : X →L[𝕜] Y)
    (hF : Function.Injective F) (A : P →L[𝕜] X) (hA : IsClosed (A.range : Set X))
    (hinj : Function.Injective A) (p : P) :
    F.outerInverseCompRangeInv hF A hA
        ⟨F (A p), LinearMap.mem_range_self (F : X →ₗ[𝕜] Y) (A p)⟩ = p := by
  rw [outerInverseCompRangeInv_apply_comp]
  exact isLeftInverse_iff_apply.mp (isLeftInverse_moorePenrose_of_injective hA hinj) p

/-- `outerInverseCompRangeInv` satisfies `B (F (A (B z))) = B z` on `LinearMap.range F`. -/
theorem outerInverseCompRangeInv_isOuter (F : X →L[𝕜] Y) (hF : Function.Injective F)
    (A : P →L[𝕜] X) (hA : IsClosed (A.range : Set X))
    (z : LinearMap.range (F : X →ₗ[𝕜] Y)) :
    let B := F.outerInverseCompRangeInv hF A hA
    B ⟨F (A (B z)), LinearMap.mem_range_self (F : X →ₗ[𝕜] Y) (A (B z))⟩ = B z := by
  intro B; rw [outerInverseCompRangeInv_apply_comp]
  exact isOuterInverse_iff_apply.mp (A.isOuterInverse_moorePenrose hA) (F.rangeInv hF z)

end OuterCompRangeInv

section EquivAndClosedRange

variable {𝕜 P X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup P] [InnerProductSpace 𝕜 P] [CompleteSpace P]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

omit [CompleteSpace P] in
/-- If `F : X →L[𝕜] Y` is injective with closed range and `A : P →L[𝕜] X` has closed range, then
`(F.comp A).range` is closed in `Y`. -/
theorem isClosed_range_comp_of_injective_of_isClosed_range
    (F : X →L[𝕜] Y) (hF_inj : Function.Injective F) (hF : IsClosed (F.range : Set Y))
    (A : P →L[𝕜] X) (hA : IsClosed (A.range : Set X)) :
    IsClosed ((F.comp A).range : Set Y) := by
  have : CompleteSpace F.range := hF.completeSpace_coe
  let e : X ≃L[𝕜] F.range :=
    (LinearEquiv.ofInjective (F : X →ₗ[𝕜] Y) hF_inj).toContinuousLinearEquivOfContinuous
      ((F.continuous.comp continuous_id).subtype_mk _)
  have himg : ((F.comp A).range : Set Y) = Subtype.val '' (e '' (A.range : Set X)) := by
    ext y; simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, comp_apply, Set.mem_image,
      Subtype.exists]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨F (A p), LinearMap.mem_range_self (F : X →ₗ[𝕜] Y) (A p),
        ⟨A p, ⟨p, rfl⟩, rfl⟩, hp⟩,
      fun ⟨_, _, ⟨_, ⟨p, rfl⟩, hxe⟩, hw⟩ ↦ ⟨p, (congrArg Subtype.val hxe).trans hw⟩⟩
  rw [himg]
  exact hF.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
    ((e.toHomeomorph.isClosed_image).mpr hA)

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma isClosed_range_equiv (F_e : X ≃L[𝕜] Y) :
    IsClosed ((F_e : X →L[𝕜] Y).range : Set Y) := by
  have htop : ((F_e : X →L[𝕜] Y).range : Set Y) = Set.univ := by
    ext y; simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, ContinuousLinearEquiv.coe_coe,
      Set.mem_univ, iff_true]; exact ⟨F_e.symm y, F_e.apply_symm_apply y⟩
  rw [htop]; exact isClosed_univ

omit [CompleteSpace P] in
/-- Post-composition by a continuous linear equivalence preserves closedness of the range. -/
theorem isClosed_range_comp_equiv (F_e : X ≃L[𝕜] Y) (A : P →L[𝕜] X)
    (hA : IsClosed (A.range : Set X)) :
    IsClosed (((F_e : X →L[𝕜] Y).comp A).range : Set Y) :=
  isClosed_range_comp_of_injective_of_isClosed_range (F_e : X →L[𝕜] Y) F_e.injective
    (isClosed_range_equiv F_e) A hA

omit [CompleteSpace Y] in
/-- For `F_e : X ≃L[𝕜] Y` and closed-range `A : P →L[𝕜] X`,
`(A.moorePenrose hA).comp (F_e.symm : Y →L[𝕜] X)` is a bounded outer inverse of `F_e ∘L A`. -/
theorem isOuterInverse_comp_equiv (F_e : X ≃L[𝕜] Y) (A : P →L[𝕜] X)
    (hA : IsClosed (A.range : Set X)) :
    ((F_e : X →L[𝕜] Y).comp A).IsOuterInverse
      ((A.moorePenrose hA).comp (F_e.symm : Y →L[𝕜] X)) :=
  (A.isOuterInverse_moorePenrose hA).comp_equiv_left F_e

omit [CompleteSpace Y] in
/-- When `A` is injective with closed range and `F_e : X ≃L[𝕜] Y`,
`(A.moorePenrose hA).comp (F_e.symm : Y →L[𝕜] X)` is a bounded left inverse of `F_e ∘L A`. -/
theorem isLeftInverse_comp_equiv_of_injective (F_e : X ≃L[𝕜] Y) (A : P →L[𝕜] X)
    (hA : IsClosed (A.range : Set X)) (hinj : Function.Injective A) :
    ((F_e : X →L[𝕜] Y).comp A).IsLeftInverse
      ((A.moorePenrose hA).comp (F_e.symm : Y →L[𝕜] X)) :=
  (isLeftInverse_equiv_symm F_e).comp (isLeftInverse_moorePenrose_of_injective hA hinj)

private lemma moorePenrose_of_isometry (F : X →L[𝕜] Y) (hF : Isometry F)
    (hF_closed : IsClosed (F.range : Set Y)) : F.moorePenrose hF_closed = F.adjoint := by
  have hleft := adjoint_comp_self_eq_one_of_isometry hF
  have hFx_id : ∀ x : X, F.adjoint (F x) = x := fun x ↦ by
    simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hleft x
  have hcomp : F ∘L F.adjoint = F.range.starProjection := by
    have : CompleteSpace F.range := hF_closed.completeSpace_coe; ext y
    have hdec := F.range.starProjection_add_starProjection_orthogonal y
    rcases F.range.starProjection_apply_mem y with ⟨x, hx⟩
    have hx' : F x = F.range.starProjection y := hx
    have horth : F.rangeᗮ.starProjection y ∈ LinearMap.ker (F.adjoint : Y →ₗ[𝕜] X) :=
      F.orthogonal_range ▸ F.rangeᗮ.starProjection_apply_mem y
    rw [LinearMap.mem_ker, coe_coe] at horth
    conv_lhs => rw [comp_apply, ← hdec, map_add, horth, add_zero, ← hx', hFx_id x, hx']
  have hsymm : (F ∘L F.adjoint : Y →ₗ[𝕜] Y).IsSymmetric := by
    have : CompleteSpace F.range := hF_closed.completeSpace_coe
    rw [show (F ∘L F.adjoint : Y →ₗ[𝕜] Y) = (F.range.starProjection : Y →ₗ[𝕜] Y) from
      congrArg ContinuousLinearMap.toLinearMap hcomp]
    exact F.range.starProjection_isSymmetric
  have hmp : LinearMap.IsMoorePenroseInverse (F : X →ₗ[𝕜] Y) (F.adjoint : Y →ₗ[𝕜] X) :=
    { comp_comp_self := LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, coe_coe, hFx_id x]
      comp_comp_self' := LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, coe_coe, hFx_id (F.adjoint y)]
      isSymmetric_comp := hsymm
      isSymmetric_comp' := by
        rw [show (F.adjoint : Y →ₗ[𝕜] X) ∘ₗ (F : X →ₗ[𝕜] Y) = LinearMap.id from
          congrArg ContinuousLinearMap.toLinearMap hleft]
        exact LinearMap.IsSymmetric.id }
  exact ((F.eq_moorePenrose_iff_isMoorePenroseInverse hF_closed F.adjoint).mp hmp).symm

/-- **Exact characterization of Moore–Penrose factorization under injective closed-range
post-composition**: `(F.comp A).moorePenrose hFA = (A.moorePenrose hA).comp (F.moorePenrose hF)`
if and only if `∀ x ∈ A.rangeᗮ, ∀ y ∈ A.range, ⟪F x, F y⟫_𝕜 = 0`. -/
theorem moorePenrose_comp_eq_moorePenrose_comp_moorePenrose_iff
    (F : X →L[𝕜] Y) (hF_inj : Function.Injective F) (hF : IsClosed (F.range : Set Y))
    (A : P →L[𝕜] X) (hA : IsClosed (A.range : Set X))
    (hFA : IsClosed ((F.comp A).range : Set Y)) :
    (F.comp A).moorePenrose hFA = (A.moorePenrose hA).comp (F.moorePenrose hF) ↔
      ∀ x ∈ A.rangeᗮ, ∀ y ∈ A.range, ⟪F x, F y⟫_𝕜 = 0 := by
  have : CompleteSpace F.range := hF.completeSpace_coe
  have : CompleteSpace A.range := hA.completeSpace_coe
  set N : P →L[𝕜] Y := F.comp A
  set B : Y →L[𝕜] P := (A.moorePenrose hA).comp (F.moorePenrose hF)
  have hFF := moorePenrose_comp_of_injective hF hF_inj
  have hABA : A ∘L A.moorePenrose hA ∘L A = A :=
    coe_injective (A.isMoorePenroseInverse_moorePenrose hA).comp_comp_self
  have h1 : N ∘L B ∘L N = N := by
    calc N ∘L B ∘L N
        = F ∘L (A ∘L A.moorePenrose hA ∘L ((F.moorePenrose hF ∘L F) ∘L A)) := by
          simp only [N, B, comp_assoc]
      _ = N := by rw [hFF, id_comp, hABA]
  have h2 : B ∘L N ∘L B = B := by
    calc B ∘L N ∘L B
        = (A.moorePenrose hA ∘L ((F.moorePenrose hF ∘L F) ∘L A ∘L A.moorePenrose hA)) ∘L
            F.moorePenrose hF := by simp only [N, B, comp_assoc]
      _ = (A.moorePenrose hA ∘L A ∘L A.moorePenrose hA) ∘L F.moorePenrose hF := by rw [hFF, id_comp]
      _ = B := by rw [isOuterInverse_iff.mp (A.isOuterInverse_moorePenrose hA)]
  have h4 : (B ∘L N : P →ₗ[𝕜] P).IsSymmetric := by
    have hBN : B ∘L N = A.moorePenrose hA ∘L A := by
      calc B ∘L N = A.moorePenrose hA ∘L ((F.moorePenrose hF ∘L F) ∘L A) := by
            simp only [N, B, comp_assoc]
        _ = A.moorePenrose hA ∘L A := by rw [hFF, id_comp]
    rw [congrArg ContinuousLinearMap.toLinearMap hBN]
    exact (A.isMoorePenroseInverse_moorePenrose hA).isSymmetric_comp'
  have hmp_iff : N.moorePenrose hFA = B ↔ (N ∘L B : Y →ₗ[𝕜] Y).IsSymmetric := by
    rw [eq_comm, ← N.eq_moorePenrose_iff_isMoorePenroseInverse hFA B]
    exact ⟨fun h ↦ h.isSymmetric_comp, fun h3 ↦
      { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap h1
        comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap h2
        isSymmetric_comp := h3, isSymmetric_comp' := h4 }⟩
  have hNB_formula : N ∘L B = F ∘L (A.range.starProjection ∘L F.moorePenrose hF) := by
    calc N ∘L B = F ∘L ((A ∘L A.moorePenrose hA) ∘L F.moorePenrose hF) := by
          simp only [N, B, comp_assoc]
      _ = F ∘L (A.range.starProjection ∘L F.moorePenrose hF) := by
          rw [A.comp_moorePenrose_eq_starProjection_range hA]
  have hNB_apply : ∀ (x y : X) (v : Y), v ∈ F.rangeᗮ → x ∈ A.rangeᗮ → y ∈ A.range →
      (N ∘L B) (F x + F y + v) = F y := fun x y v hv hx hy ↦ by
    have hFx : F.moorePenrose hF (F x) = x := by
      simpa only [comp_apply, id_apply] using DFunLike.congr_fun hFF x
    have hFy : F.moorePenrose hF (F y) = y := by
      simpa only [comp_apply, id_apply] using DFunLike.congr_fun hFF y
    have harg : F.moorePenrose hF (F x + F y + v) = x + y := by
      rw [map_add, map_add, hFx, hFy, F.moorePenrose_apply_of_mem_orthogonal_range hF hv, add_zero]
    rw [hNB_formula, comp_apply, comp_apply, harg, map_add,
      A.range.starProjection_apply_eq_zero_iff.mpr hx,
      A.range.starProjection_eq_self_iff.mpr hy, zero_add]
  have hdecomp : ∀ u : Y, ∃ x ∈ A.rangeᗮ, ∃ y ∈ A.range, ∃ v ∈ F.rangeᗮ,
      u = F x + F y + v := fun u ↦ by
    rcases F.range.starProjection_apply_mem u with ⟨w, hw⟩
    refine ⟨A.rangeᗮ.starProjection w, A.rangeᗮ.starProjection_apply_mem w,
      A.range.starProjection w, A.range.starProjection_apply_mem w,
      F.rangeᗮ.starProjection u, F.rangeᗮ.starProjection_apply_mem u, ?_⟩
    have h1' := F.range.starProjection_add_starProjection_orthogonal u
    have h2' := A.range.starProjection_add_starProjection_orthogonal w
    conv_lhs => rw [← h1', ← hw, ← h2', add_comm (A.range.starProjection w), map_add]
    rfl
  rw [hmp_iff]
  refine ⟨fun hsym x hx y hy ↦ ?_, fun horth u₁ u₂ ↦ ?_⟩
  · have h1' := hNB_apply x 0 0 (Submodule.zero_mem _) hx (Submodule.zero_mem _)
    have h2' := hNB_apply 0 y 0 (Submodule.zero_mem _) (Submodule.zero_mem _) hy
    simp only [map_zero, add_zero, zero_add] at h1' h2'
    have heq := hsym (F x) (F y); simp only [coe_coe] at heq
    rw [h1', h2', inner_zero_left] at heq; exact heq.symm
  · obtain ⟨x₁, hx₁, y₁, hy₁, v₁, hv₁, rfl⟩ := hdecomp u₁
    obtain ⟨x₂, hx₂, y₂, hy₂, v₂, hv₂, rfl⟩ := hdecomp u₂
    have hv₂_y₁ : ⟪F y₁, v₂⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal F.range v₂).mp hv₂ (F y₁) (LinearMap.mem_range_self _ y₁)
    have hv₁_y₂ : ⟪v₁, F y₂⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' F.range v₁).mp hv₁ (F y₂) (LinearMap.mem_range_self _ y₂)
    have hy₁x₂ : ⟪F y₁, F x₂⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, horth x₂ hx₂ y₁ hy₁, map_zero]
    have hx₁y₂ : ⟪F x₁, F y₂⟫_𝕜 = 0 := horth x₁ hx₁ y₂ hy₂
    simp only [coe_coe, hNB_apply x₁ y₁ v₁ hv₁ hx₁ hy₁, hNB_apply x₂ y₂ v₂ hv₂ hx₂ hy₂]
    conv_lhs => rw [inner_add_right, inner_add_right, hy₁x₂, hv₂_y₁, zero_add, add_zero]
    conv_rhs => rw [inner_add_left, inner_add_left, hx₁y₂, hv₁_y₂, zero_add, add_zero]

/-- Exact characterization of `(F_e ∘L A)⁺ = A⁺ ∘L F_e.symm` for `F_e : X ≃L[𝕜] Y`. -/
theorem moorePenrose_equiv_comp_eq_iff (F_e : X ≃L[𝕜] Y) (A : P →L[𝕜] X)
    (hA : IsClosed (A.range : Set X))
    (hFA : IsClosed (((F_e : X →L[𝕜] Y).comp A).range : Set Y)) :
    ((F_e : X →L[𝕜] Y).comp A).moorePenrose hFA =
        (A.moorePenrose hA).comp (F_e.symm : Y →L[𝕜] X) ↔
      ∀ x ∈ A.rangeᗮ, ∀ y ∈ A.range, ⟪F_e x, F_e y⟫_𝕜 = 0 := by
  have hF_closed := isClosed_range_equiv F_e
  have hF_mp : (F_e.symm : Y →L[𝕜] X) = (F_e : X →L[𝕜] Y).moorePenrose hF_closed :=
    ((F_e : X →L[𝕜] Y).eq_moorePenrose_iff_isMoorePenroseInverse hF_closed
      (F_e.symm : Y →L[𝕜] X)).mp F_e.toLinearEquiv.isMoorePenroseInverse
  simpa only [← hF_mp, ContinuousLinearEquiv.coe_coe] using
    moorePenrose_comp_eq_moorePenrose_comp_moorePenrose_iff (F_e : X →L[𝕜] Y) F_e.injective
      hF_closed A hA hFA

/-- When `F : X →L[𝕜] Y` is a linear isometry, `(F.comp A).moorePenrose hFA` equals
`(A.moorePenrose hA).comp F.adjoint`. -/
theorem moorePenrose_isometry_comp_eq (F : X →L[𝕜] Y) (hF : Isometry F)
    (A : P →L[𝕜] X) (hA : IsClosed (A.range : Set X))
    (hFA : IsClosed ((F.comp A).range : Set Y)) :
    (F.comp A).moorePenrose hFA = (A.moorePenrose hA).comp F.adjoint := by
  have hF_closed : IsClosed (F.range : Set Y) := by
    simpa only [LinearMap.coe_range, coe_coe] using hF.isClosedEmbedding.isClosed_range
  rw [← moorePenrose_of_isometry F hF hF_closed,
    moorePenrose_comp_eq_moorePenrose_comp_moorePenrose_iff F hF.injective hF_closed A hA hFA]
  intro x hx y hy
  have hinner : ⟪F x, F y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
    rw [← F.adjoint_inner_left]
    have hx' : F.adjoint (F x) = x := by
      simpa only [comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (adjoint_comp_self_eq_one_of_isometry hF) x
    rw [hx']
  rw [hinner]; exact (Submodule.mem_orthogonal' A.range x).mp hx y hy

/-- For `F_e : X ≃ₗᵢ[𝕜] Y`, `(F_e ∘L A).moorePenrose hFA = (A.moorePenrose hA).comp F_e.symm`. -/
theorem moorePenrose_linearIsometryEquiv_comp_eq (F_e : X ≃ₗᵢ[𝕜] Y) (A : P →L[𝕜] X)
    (hA : IsClosed (A.range : Set X))
    (hFA : IsClosed (((F_e : X →L[𝕜] Y).comp A).range : Set Y)) :
    ((F_e : X →L[𝕜] Y).comp A).moorePenrose hFA =
      (A.moorePenrose hA).comp (F_e.symm : Y →L[𝕜] X) := by
  have h := moorePenrose_isometry_comp_eq (F_e : X →L[𝕜] Y) F_e.isometry A hA hFA
  rwa [LinearIsometryEquiv.adjoint_eq_symm] at h

end EquivAndClosedRange

end OuterInverseDecomposition

/-! ### Nontrivial witnesses and sharpness counterexamples on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def finTwoShearEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else x 1)
      invFun := fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y 0 - y 1 else y 1)
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i
        · dsimp; ring
        · dsimp
      map_smul' := fun _ _ ↦ by
        ext i; fin_cases i
        · dsimp; ring
        · dsimp
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp }
  e.toContinuousLinearEquiv

private lemma finTwoShearEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (finTwoShearEquiv x) i = if i = 0 then x 0 + x 1 else x 1 := rfl

private lemma finTwoShearEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (finTwoShearEquiv.symm y) i = if i = 0 then y 0 - y 1 else y 1 := rfl

private noncomputable def finTwoTwoOneEmbedding : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (WithLp.toLp 2 ![2, 1])

private noncomputable def finTwoFirstAxisEmbedding : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private noncomputable def finTwoFstCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma finTwoFstCoord_apply (x : EuclideanSpace ℝ (Fin 2)) : finTwoFstCoord x = x 0 := rfl

private noncomputable def finTwoProjOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

/-- Concrete normal-Gram and Moore–Penrose witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_normalGram_and_moorePenrose_witness_finTwo :
    ∃ (A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hA : IsClosed (A.range : Set (EuclideanSpace ℝ (Fin 2))))
      (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Function.Injective A ∧ A.normalGram = (5 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
      A.normalGram.IsInvertible ∧ A.moorePenrose hA = A.normalGram.inverse.comp A.adjoint ∧
      A.moorePenrose hA (WithLp.toLp 2 ![3, 4]) = 2 ∧ ¬ P.normalGram.IsInvertible := by
  let A := finTwoTwoOneEmbedding
  have hinj : Function.Injective A := fun _ _ hxy ↦ by
    simpa [A, finTwoTwoOneEmbedding] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
  have hA := A.isClosed_range_of_finiteDimensional
  have hgram : A.normalGram = (5 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    have h1 : ⟪(1 : ℝ), A.normalGram t⟫_ℝ = 5 * t := by
      rw [normalGram_apply, adjoint_inner_right]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, A, finTwoTwoOneEmbedding, smulRight_apply, id_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    simpa only [RCLike.inner_apply, conj_trivial, mul_one, smul_apply, id_apply, smul_eq_mul]
      using h1
  have heval : A.moorePenrose hA (WithLp.toLp 2 ![3, 4]) = 2 := by
    rw [A.moorePenrose_eq_normalGram_inverse_comp_adjoint hinj hA, comp_apply]
    have hinv5 : A.normalGram.inverse = ((5⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
      rw [hgram]; refine inverse_eq ?_ ?_ <;> (ext; simp)
    have hadj : A.adjoint (WithLp.toLp 2 ![3, 4]) = 10 := by
      have h0 : ⟪(1 : ℝ), A.adjoint (WithLp.toLp 2 ![3, 4])⟫_ℝ = 10 := by
        rw [adjoint_inner_right]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_two, A, finTwoTwoOneEmbedding, smulRight_apply, id_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      simpa only [RCLike.inner_apply, conj_trivial, mul_one] using h0
    rw [hadj, hinv5]; simp; norm_num
  let P := finTwoProjOp
  have hnotinv : ¬ P.normalGram.IsInvertible := fun hPinv ↦ by
    have hinjP := P.normalGram_injective_iff.mp hPinv.injective
    have h01 : P (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = P 0 := by
      ext i; fin_cases i <;> simp [P, finTwoProjOp]
    have hne : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp at this
    exact hne (hinjP h01)
  exact ⟨A, hA, P, hinj, hgram, A.isInvertible_normalGram_of_injective hinj,
    A.moorePenrose_eq_normalGram_inverse_comp_adjoint hinj hA, heval, hnotinv⟩

/-- Concrete nonlinear `C^∞` witness for `exists_closedBall_fderiv_moorePenrose_lipschitz`. -/
theorem exists_fderiv_moorePenrose_lipschitz_witness_finTwo :
    let Ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 2 / 2]
    Function.Injective (fderiv ℝ Ψ 0) ∧
      ∃ r > 0, ∃ C_B ≥ 0, ∃ C_BL ≥ 0,
        (∀ q ∈ Metric.closedBall (0 : ℝ) r, Function.Injective (fderiv ℝ Ψ q) ∧
          ∀ hq : IsClosed ((fderiv ℝ Ψ q).range : Set (EuclideanSpace ℝ (Fin 2))),
            ‖(fderiv ℝ Ψ q).moorePenrose hq‖ ≤ C_B) ∧
        ∀ q₁ ∈ Metric.closedBall (0 : ℝ) r, ∀ q₂ ∈ Metric.closedBall (0 : ℝ) r,
          ∀ (h₁ : IsClosed ((fderiv ℝ Ψ q₁).range : Set (EuclideanSpace ℝ (Fin 2))))
            (h₂ : IsClosed ((fderiv ℝ Ψ q₂).range : Set (EuclideanSpace ℝ (Fin 2)))),
            ‖(fderiv ℝ Ψ q₁).moorePenrose h₁ - (fderiv ℝ Ψ q₂).moorePenrose h₂‖ ≤
              C_BL * ‖q₁ - q₂‖ := by
  intro Ψ
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hΨ_eq : Ψ = fun t : ℝ ↦ t • e0 + (t * t / 2) • e1 := by
    ext t i; fin_cases i <;> simp [Ψ, e0, e1, sq]
  have hΨ_contDiff : ContDiff ℝ 2 Ψ := by
    rw [hΨ_eq]
    exact (contDiff_id.smul contDiff_const).add
      (((contDiff_id.mul contDiff_id).div_const 2).smul contDiff_const)
  have hhasDeriv : HasDerivAt Ψ e0 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const e0
    have h2 :=
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).div_const (2 : ℝ)).smul_const e1
    have hadd : HasDerivAt (fun t : ℝ ↦ t • e0 + (t * t / 2) • e1) e0 0 := by
      convert h1.add h2 using 1
      · ext t i; rfl
      · simp
    rwa [← hΨ_eq] at hadd
  have hfderiv0 : fderiv ℝ Ψ 0 1 = e0 := by
    simpa [ContinuousLinearMap.smulRight_apply] using
      congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L 1) hhasDeriv.hasFDerivAt.fderiv
  have hinj0 : Function.Injective (fderiv ℝ Ψ 0) := fun x y hxy ↦ by
    have hmul : x • fderiv ℝ Ψ 0 1 = y • fderiv ℝ Ψ 0 1 := by
      simpa only [← map_smul, smul_eq_mul, mul_one] using hxy
    rw [hfderiv0] at hmul; simpa [e0] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmul
  obtain ⟨r, hr_pos, C_B, hC_B, C_BL, hC_BL, _, h1, h2⟩ :=
    exists_closedBall_fderiv_moorePenrose_lipschitz_of_contDiffOn Ψ isOpen_univ
      (Set.mem_univ 0) hΨ_contDiff.contDiffOn hinj0
  exact ⟨hinj0, r, hr_pos, C_B, hC_B, C_BL, hC_BL, h1, h2⟩

/-- Concrete 2D outer-inverse decomposition and shear counterexample on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_outerInverse_decomposition_shear_counterexample_finTwo :
    ∃ (F_e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hA : IsClosed (A.range : Set (EuclideanSpace ℝ (Fin 2))))
      (hFA : IsClosed (((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        A).range : Set (EuclideanSpace ℝ (Fin 2)))),
      let B := (A.moorePenrose hA).comp (F_e.symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      ((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp A).IsLeftInverse B ∧
      ((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp A).IsOuterInverse B ∧
      ((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        A).moorePenrose hFA ≠ B ∧
      ((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp A).moorePenrose hFA
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 ∧
      B (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = -1 := by
  let F_e := finTwoShearEquiv; let A := finTwoFirstAxisEmbedding
  have hinjA : Function.Injective A := fun _ _ hxy ↦ by
    simpa [A, finTwoFirstAxisEmbedding] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
  have hA := A.isClosed_range_of_finiteDimensional
  have hFA := isClosed_range_comp_equiv F_e A hA
  have hFA_eq : (F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp A = A := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    ext i; fin_cases i <;> simp [F_e, A, finTwoShearEquiv_apply, finTwoFirstAxisEmbedding]
  let P_0 := finTwoFstCoord
  have hA_mp : A.moorePenrose hA = P_0 := by
    have hleft : P_0 ∘L A = ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [P_0, finTwoFstCoord_apply, A, finTwoFirstAxisEmbedding]
    have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    have hs1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
    have hcomp_symm : (A ∘L P_0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)).IsSymmetric := fun x y ↦ by
      simp only [coe_coe, comp_apply, P_0, finTwoFstCoord_apply, A, finTwoFirstAxisEmbedding,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        smulRight_apply, id_apply, PiLp.smul_apply, smul_eq_mul, hs0, hs1]; ring
    have hmp : LinearMap.IsMoorePenroseInverse (A : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (P_0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :=
      { comp_comp_self := LinearMap.ext fun t ↦ by
          simpa [LinearMap.comp_apply, coe_coe] using congrArg A (DFunLike.congr_fun hleft t)
        comp_comp_self' := LinearMap.ext fun y ↦ by
          simpa [LinearMap.comp_apply, coe_coe] using DFunLike.congr_fun hleft (P_0 y)
        isSymmetric_comp := hcomp_symm
        isSymmetric_comp' := by
          rw [show (P_0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) ∘ₗ
              (A : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = LinearMap.id from
            congrArg ContinuousLinearMap.toLinearMap hleft]
          exact LinearMap.IsSymmetric.id }
    exact ((A.eq_moorePenrose_iff_isMoorePenroseInverse hA P_0).mp hmp).symm
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hFA_mp_e1 : ((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      A).moorePenrose hFA e1 = 0 := by
    have hmp_eq : A.moorePenrose hA = ((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)).comp A).moorePenrose hFA := by
      rw [← ((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        A).eq_moorePenrose_iff_isMoorePenroseInverse hFA (A.moorePenrose hA), hFA_eq]
      exact A.isMoorePenroseInverse_moorePenrose hA
    rw [← hmp_eq, hA_mp, show P_0 e1 = e1 0 from rfl]; simp [e1]
  have hB_e1 : ((A.moorePenrose hA).comp (F_e.symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) e1 = -1 := by
    have hP : P_0 ((F_e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) e1) =
        (F_e.symm e1) 0 := rfl
    rw [comp_apply, hA_mp, hP]; simp [F_e, finTwoShearEquiv_symm_apply, e1]
  have hne : ((F_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      A).moorePenrose hFA ≠ (A.moorePenrose hA).comp (F_e.symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun heq ↦ by
    have hval := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ T e1) heq
    rw [hFA_mp_e1, hB_e1] at hval; norm_num at hval
  exact ⟨F_e, A, hA, hFA, isLeftInverse_comp_equiv_of_injective F_e A hA hinjA,
    isOuterInverse_comp_equiv F_e A hA, hne, hFA_mp_e1, hB_e1⟩

end Witnesses

end ContinuousLinearMap
