module

public import PaperLib.Algebra.TransposedPoisson.Basic

import Mathlib.Tactic.FinCases

/-!
# Hom-Algebras, Transposed Hom-Poisson Algebras, and Hom-Pre-Lie Poisson Algebras

Coordinate-free foundations of Hom-associative, Hom-Lie, Hom-Poisson, transposed Hom-Poisson,
and Hom-pre-Lie Poisson algebras over arbitrary commutative base rings `R` (using
`[Invertible (2 : R)]` only where cancellation or division by `2` is needed), reusing
`LinearMap.cyclicSum`, `LinearMap.commBracket`, `LinearMap.IsLieBracket`,
`LinearMap.IsAssociative`, `LinearMap.IsLeftSymmetric`, `LinearMap.IsTransposedLeibniz`,
`LinearMap.IsTransposedPoissonBracket`, and `LinearMap.IsMulDerivation` from
`PaperLib.Algebra.NonAssoc.LeftSymmetric` and `PaperLib.Algebra.TransposedPoisson.Basic`.

## Main declarations

- `LinearMap.IsHomIntertwiner`, `LinearMap.IsSymmMul`, `LinearMap.IsSkewMul`,
  `LinearMap.IsAltMul`, `LinearMap.isAltMul_iff_isSkewMul`, `LinearMap.IsMultiplicativeHomAlg`,
  `LinearMap.homAssociator`, `LinearMap.IsHomAssociative`,
  `LinearMap.isHomAssociative_iff_homAssociator_eq_zero`, `LinearMap.IsCommHomAssociative`,
  `LinearMap.IsHomDerivation`, `LinearMap.IsHomJacobi`, `LinearMap.IsHomLieBracket`,
  `LinearMap.IsAltHomLieBracket`, `LinearMap.IsHomLeibniz`, `LinearMap.isHomLeibniz_iff_left`,
  `LinearMap.IsHomPoisson`, `LinearMap.IsTransposedHomLeibniz`,
  `LinearMap.IsTransposedHomPoisson`, `LinearMap.IsHomPreLie`, `LinearMap.IsHomPreLiePoisson`.
- `Submodule.IsHomSubalgebra`, `Submodule.IsHomIdeal`, `Submodule.IsTwoSidedHomIdeal`,
  `LinearMap.IsHomAlgHom`, `LinearMap.IsHomPairHom`,
  `LinearMap.IsHomPairHom.isTwoSidedHomIdeal_ker`, `LinearMap.IsHomPairHom.isHomIdeal_ker`.
- `LinearMap.commDerivBracket`, `LinearMap.IsCommHomAssociative.isHomLieBracket_commDerivBracket`,
  `LinearMap.IsCommHomAssociative.isHomPoisson_commDerivBracket`, `LinearMap.homWronskianBracket`,
  `LinearMap.IsCommHomAssociative.isTransposedHomPoisson_homWronskianBracket`.
- `LinearMap.IsHomPreLie.isHomLieBracket_commBracket`,
  `LinearMap.IsHomPreLiePoisson.isTransposedHomPoisson_commBracket`,
  `LinearMap.IsTransposedHomPoisson.two_nsmul_cyclic_mul_apply`,
  `LinearMap.IsTransposedHomPoisson.cyclic_mul_apply`,
  `LinearMap.isHomPoisson_and_isTransposedHomPoisson_iff`.
- `LinearMap.homTensorMul`, `LinearMap.homTensorBracket`, `LinearMap.homTensorAlpha`,
  `LinearMap.IsCommHomAssociative.homTensorMul`, `LinearMap.IsTransposedHomPoisson.homTensor`,
  `LinearMap.IsHomPreLiePoisson.homTensor`.
- `LinearMap.yauTwist`, `LinearMap.IsHomAlgHom.yauTwist`, `LinearMap.IsHomPairHom.yauTwist`,
  `LinearMap.IsTransposedHomPoisson.yauTwist_of_id`,
  `LinearMap.IsHomPreLiePoisson.yauTwist_of_id`, `LinearMap.IsHomPreLiePoisson.twist_morphism`,
  `LinearMap.IsHomPreLiePoisson.derivedType1`, `LinearMap.IsHomPreLiePoisson.derivedType2`,
  `LinearMap.IsRigid`, `LinearMap.not_isRigid_of_yauTwist`,
  `LinearMap.isTransposedHomPoisson_id_iff`,
  `LinearMap.IsTransposedPoissonBracket.isTransposedHomPoisson_mulLeft`.
- `LinearMap.commNonAssocHomMul`, `LinearMap.commNonAssocHomAlpha`,
  `LinearMap.dualNumMul`, `LinearMap.dualNumDeriv`, `LinearMap.dualNumBracket`,
  `LinearMap.nonMultPreLieMul`, `LinearMap.nonMultPreLieAst`,
  `LinearMap.nonMultPreLieAlpha`.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras
  and bialgebras*, arXiv:2106.03277 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace LinearMap

private lemma eq_zero_of_two_nsmul_eq_zero (R : Type*) {A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [Invertible (2 : R)] {x : A} (hx : (2 : ℕ) • x = 0) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]; exact hx
  calc x = ⅟(2 : R) • ((2 : R) • x) := (invOf_smul_smul (2 : R) x).symm
    _ = 0 := by rw [h2, smul_zero]

/-! ### 1. Hom-Module, Hom-Algebra, Hom-Lie, Hom-Poisson, and Hom-Pre-Lie Predicates -/

section HomModule
variable {R M N P : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear map `f : M →ₗ[R] N` intertwines `α` and `β` if `f ∘ₗ α = β ∘ₗ f`. -/
def IsHomIntertwiner (f : M →ₗ[R] N) (α : Module.End R M) (β : Module.End R N) : Prop :=
  f ∘ₗ α = β ∘ₗ f
theorem isHomIntertwiner_def (f : M →ₗ[R] N) (α : Module.End R M) (β : Module.End R N) :
    IsHomIntertwiner f α β = (f ∘ₗ α = β ∘ₗ f) := rfl
@[simp, grind =] theorem isHomIntertwiner_iff {f : M →ₗ[R] N} {α : Module.End R M}
    {β : Module.End R N} : IsHomIntertwiner f α β ↔ f ∘ₗ α = β ∘ₗ f := Iff.rfl
/-- Elementwise form of `LinearMap.IsHomIntertwiner`. -/
theorem IsHomIntertwiner.apply {f : M →ₗ[R] N} {α : Module.End R M} {β : Module.End R N}
    (h : IsHomIntertwiner f α β) (x : M) : f (α x) = β (f x) := LinearMap.congr_fun h x
/-- The identity linear map intertwines any endomorphism with itself. -/
theorem isHomIntertwiner_id (α : Module.End R M) :
    IsHomIntertwiner (LinearMap.id : M →ₗ[R] M) α α := rfl
/-- Composition of Hom-module intertwiners. -/
theorem IsHomIntertwiner.comp {g : N →ₗ[R] P} {f : M →ₗ[R] N} {α : Module.End R M}
    {β : Module.End R N} {γ : Module.End R P}
    (hg : IsHomIntertwiner g β γ) (hf : IsHomIntertwiner f α β) :
    IsHomIntertwiner (g ∘ₗ f) α γ := by ext x; simp [hg.apply, hf.apply]
end HomModule

section HomAlgPreds
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear multiplication `μ` is *symmetric* if `μ x y = μ y x` for all `x, y : A`. -/
def IsSymmMul (μ : A →ₗ[R] A →ₗ[R] A) : Prop := ∀ x y : A, μ x y = μ y x
theorem isSymmMul_def (μ : A →ₗ[R] A →ₗ[R] A) :
    IsSymmMul μ = ∀ x y : A, μ x y = μ y x := rfl
theorem isSymmMul_iff {μ : A →ₗ[R] A →ₗ[R] A} :
    IsSymmMul μ ↔ ∀ x y : A, μ x y = μ y x := Iff.rfl
/-- Symmetry of `μ` applied to elements. -/
theorem IsSymmMul.comm {μ : A →ₗ[R] A →ₗ[R] A} (h : IsSymmMul μ) (x y : A) : μ x y = μ y x :=
  h x y
/-- The zero bilinear map is symmetric. -/
theorem isSymmMul_zero : IsSymmMul (0 : A →ₗ[R] A →ₗ[R] A) := fun _ _ ↦ rfl

/-- An `R`-bilinear bracket `br` is *skew-symmetric* if `br x y = -br y x` for all `x, y : A`. -/
def IsSkewMul (br : A →ₗ[R] A →ₗ[R] A) : Prop := ∀ x y : A, br x y = -br y x
theorem isSkewMul_def (br : A →ₗ[R] A →ₗ[R] A) :
    IsSkewMul br = ∀ x y : A, br x y = -br y x := rfl
theorem isSkewMul_iff {br : A →ₗ[R] A →ₗ[R] A} :
    IsSkewMul br ↔ ∀ x y : A, br x y = -br y x := Iff.rfl
/-- Skew-symmetry of `br` applied to elements. -/
theorem IsSkewMul.skew {br : A →ₗ[R] A →ₗ[R] A} (h : IsSkewMul br) (x y : A) : br x y = -br y x :=
  h x y
/-- The zero bilinear map is skew-symmetric. -/
theorem isSkewMul_zero : IsSkewMul (0 : A →ₗ[R] A →ₗ[R] A) := fun _ _ ↦ by simp

/-- An `R`-bilinear bracket `br` is *alternating* if `br x x = 0` for all `x : A`. -/
def IsAltMul (br : A →ₗ[R] A →ₗ[R] A) : Prop := ∀ x : A, br x x = 0
theorem isAltMul_def (br : A →ₗ[R] A →ₗ[R] A) : IsAltMul br = ∀ x : A, br x x = 0 := rfl
theorem isAltMul_iff {br : A →ₗ[R] A →ₗ[R] A} :
    IsAltMul br ↔ ∀ x : A, br x x = 0 := Iff.rfl
/-- Alternating bilinear maps are skew-symmetric in arbitrary characteristic. -/
theorem IsAltMul.isSkewMul {br : A →ₗ[R] A →ₗ[R] A} (h : IsAltMul br) : IsSkewMul br :=
  fun x y ↦ bracket_skew_of_self h y x
/-- When `2` is invertible in `R`, alternating and skew-symmetric bilinear maps coincide. -/
theorem isAltMul_iff_isSkewMul [Invertible (2 : R)] {br : A →ₗ[R] A →ₗ[R] A} :
    IsAltMul br ↔ IsSkewMul br := by
  refine ⟨IsAltMul.isSkewMul, fun h x ↦ eq_zero_of_two_nsmul_eq_zero R ?_⟩
  rw [two_nsmul]; conv_lhs => rhs; rw [h x x]
  exact add_neg_cancel _

/-- `(μ, α)` is *multiplicative* if `α (μ x y) = μ (α x) (α y)` for all `x, y : A`. -/
def IsMultiplicativeHomAlg (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y : A, α (μ x y) = μ (α x) (α y)
theorem isMultiplicativeHomAlg_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsMultiplicativeHomAlg μ α = ∀ x y : A, α (μ x y) = μ (α x) (α y) := rfl
theorem isMultiplicativeHomAlg_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} : IsMultiplicativeHomAlg μ α ↔ ∀ x y : A, α (μ x y) = μ (α x) (α y) :=
  Iff.rfl
/-- Any bilinear product is multiplicative with respect to `LinearMap.id`. -/
theorem isMultiplicativeHomAlg_id (μ : A →ₗ[R] A →ₗ[R] A) :
    IsMultiplicativeHomAlg μ LinearMap.id := fun _ _ ↦ rfl

/-- The *Hom-associator* `μ (μ x y) (α z) - μ (α x) (μ y z)` of `(μ, α)`. -/
def homAssociator (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y z : A) : A :=
  μ (μ x y) (α z) - μ (α x) (μ y z)
theorem homAssociator_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y z : A) :
    homAssociator μ α x y z = μ (μ x y) (α z) - μ (α x) (μ y z) := rfl
@[simp, grind =] theorem homAssociator_apply (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (x y z : A) : homAssociator μ α x y z = μ (μ x y) (α z) - μ (α x) (μ y z) := rfl
/-- At `α = LinearMap.id`, `homAssociator` coincides with `mulAssociator`. -/
theorem homAssociator_id_eq_mulAssociator (μ : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    homAssociator μ LinearMap.id x y z = mulAssociator μ x y z := rfl

/-- `(μ, α)` is *Hom-associative* if `μ (μ x y) (α z) = μ (α x) (μ y z)` for all `x, y, z : A`. -/
def IsHomAssociative (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y z : A, μ (μ x y) (α z) = μ (α x) (μ y z)
theorem isHomAssociative_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomAssociative μ α = ∀ x y z : A, μ (μ x y) (α z) = μ (α x) (μ y z) := rfl
theorem isHomAssociative_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomAssociative μ α ↔ ∀ x y z : A, μ (μ x y) (α z) = μ (α x) (μ y z) := Iff.rfl
/-- Hom-associativity is equivalent to identical vanishing of `homAssociator`. -/
theorem isHomAssociative_iff_homAssociator_eq_zero {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} : IsHomAssociative μ α ↔ ∀ x y z : A, homAssociator μ α x y z = 0 := by
  simp only [isHomAssociative_iff, homAssociator_apply, sub_eq_zero]
/-- At `α = LinearMap.id`, `IsHomAssociative` coincides with `IsAssociative`. -/
theorem isHomAssociative_id_iff {μ : A →ₗ[R] A →ₗ[R] A} :
    IsHomAssociative μ LinearMap.id ↔ IsAssociative μ := Iff.rfl

/-- `(μ, α)` is *commutative Hom-associative* if `IsSymmMul μ` and `IsHomAssociative μ α`. -/
def IsCommHomAssociative (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsSymmMul μ ∧ IsHomAssociative μ α
theorem isCommHomAssociative_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsCommHomAssociative μ α = (IsSymmMul μ ∧ IsHomAssociative μ α) := rfl
@[simp, grind =] theorem isCommHomAssociative_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} : IsCommHomAssociative μ α ↔ IsSymmMul μ ∧ IsHomAssociative μ α := Iff.rfl
/-- Symmetry projection from `LinearMap.IsCommHomAssociative`. -/
theorem IsCommHomAssociative.isSymmMul {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssociative μ α) : IsSymmMul μ := h.1
/-- Hom-associativity projection from `LinearMap.IsCommHomAssociative`. -/
theorem IsCommHomAssociative.isHomAssociative {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssociative μ α) : IsHomAssociative μ α := h.2
/-- Commutativity of `μ` for a commutative Hom-associative algebra. -/
theorem IsCommHomAssociative.comm {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssociative μ α) (x y : A) : μ x y = μ y x := h.1 x y
/-- Hom-associativity identity `μ (μ x y) (α z) = μ (α x) (μ y z)`. -/
theorem IsCommHomAssociative.assoc {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssociative μ α) (x y z : A) : μ (μ x y) (α z) = μ (α x) (μ y z) := h.2 x y z
/-- Swapping arguments in `μ (α x) (μ y z) = μ (α y) (μ x z)`. -/
theorem IsCommHomAssociative.mul_alpha_comm_left {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssociative μ α) (x y z : A) : μ (α x) (μ y z) = μ (α y) (μ x z) := by
  rw [← h.assoc x y z, h.comm x y, h.assoc y x z]
/-- Cyclic invariance `μ (α x) (μ y z) = μ (α y) (μ z x)`. -/
theorem IsCommHomAssociative.mul_alpha_cycle {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssociative μ α) (x y z : A) : μ (α x) (μ y z) = μ (α y) (μ z x) := by
  rw [h.mul_alpha_comm_left x y z, h.comm x z]

/-- `D` is a *Hom-derivation* of `(μ, α)` if `α ∘ₗ D = D ∘ₗ α` and
`D (μ x y) = μ (D x) y + μ x (D y)`. -/
def IsHomDerivation (μ : A →ₗ[R] A →ₗ[R] A) (α D : Module.End R A) : Prop :=
  α ∘ₗ D = D ∘ₗ α ∧ ∀ x y : A, D (μ x y) = μ (D x) y + μ x (D y)
theorem isHomDerivation_def (μ : A →ₗ[R] A →ₗ[R] A) (α D : Module.End R A) :
    IsHomDerivation μ α D =
      (α ∘ₗ D = D ∘ₗ α ∧ ∀ x y : A, D (μ x y) = μ (D x) y + μ x (D y)) := rfl
@[simp, grind =] theorem isHomDerivation_iff {μ : A →ₗ[R] A →ₗ[R] A} {α D : Module.End R A} :
    IsHomDerivation μ α D ↔
      α ∘ₗ D = D ∘ₗ α ∧ ∀ x y : A, D (μ x y) = μ (D x) y + μ x (D y) := Iff.rfl
/-- Elementwise commutation `α (D x) = D (α x)` for a Hom-derivation. -/
theorem IsHomDerivation.alpha_apply {μ : A →ₗ[R] A →ₗ[R] A} {α D : Module.End R A}
    (hD : IsHomDerivation μ α D) (x : A) : α (D x) = D (α x) := LinearMap.congr_fun hD.1 x
/-- Leibniz product rule for a Hom-derivation. -/
theorem IsHomDerivation.map_mul {μ : A →ₗ[R] A →ₗ[R] A} {α D : Module.End R A}
    (hD : IsHomDerivation μ α D) (x y : A) : D (μ x y) = μ (D x) y + μ x (D y) := hD.2 x y

/-- `br` satisfies the *Hom-Jacobi identity* for `α` if
`cyclicSum (fun a b c ↦ br (α a) (br b c)) x y z = 0`. -/
def IsHomJacobi (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y z : A, cyclicSum (fun a b c ↦ br (α a) (br b c)) x y z = 0
theorem isHomJacobi_def (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomJacobi br α =
      ∀ x y z : A, cyclicSum (fun a b c ↦ br (α a) (br b c)) x y z = 0 := rfl
@[simp, grind =] theorem isHomJacobi_iff {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomJacobi br α ↔
      ∀ x y z : A, br (α x) (br y z) + br (α y) (br z x) + br (α z) (br x y) = 0 := Iff.rfl

/-- `(br, α)` is a *Hom-Lie bracket* if `IsSkewMul br` and `IsHomJacobi br α`. -/
def IsHomLieBracket (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsSkewMul br ∧ IsHomJacobi br α
theorem isHomLieBracket_def (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomLieBracket br α = (IsSkewMul br ∧ IsHomJacobi br α) := rfl
@[simp, grind =] theorem isHomLieBracket_iff {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomLieBracket br α ↔ IsSkewMul br ∧ IsHomJacobi br α := Iff.rfl
/-- Skew-symmetry projection from `LinearMap.IsHomLieBracket`. -/
theorem IsHomLieBracket.skew {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomLieBracket br α) (x y : A) : br x y = -br y x := h.1 x y
/-- Hom-Jacobi projection from `LinearMap.IsHomLieBracket`. -/
theorem IsHomLieBracket.jacobi {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomLieBracket br α) (x y z : A) :
    br (α x) (br y z) + br (α y) (br z x) + br (α z) (br x y) = 0 := h.2 x y z
/-- Adjoint derivation form of the Hom-Jacobi identity for a Hom-Lie bracket. -/
theorem IsHomLieBracket.jacobi_leibniz {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomLieBracket br α) (x y z : A) :
    br (α x) (br y z) = br (br x y) (α z) + br (α y) (br x z) := by
  have hj := h.jacobi x y z
  rw [h.skew z x, map_neg, h.skew (α z) (br x y)] at hj
  exact eq_of_sub_eq_zero (by rw [← hj]; abel)
/-- Every `IsLieBracket` defines a Hom-Lie bracket with `α = LinearMap.id`. -/
theorem IsLieBracket.isHomLieBracket_id {br : A →ₗ[R] A →ₗ[R] A} (h : IsLieBracket br) :
    IsHomLieBracket br LinearMap.id := ⟨fun x y ↦ h.skew y x, h.2⟩
/-- When `2` is invertible in `R`, `IsHomLieBracket br LinearMap.id ↔ IsLieBracket br`. -/
theorem isHomLieBracket_id_iff [Invertible (2 : R)] {br : A →ₗ[R] A →ₗ[R] A} :
    IsHomLieBracket br LinearMap.id ↔ IsLieBracket br :=
  ⟨fun ⟨hs, hj⟩ ↦ ⟨isAltMul_iff_isSkewMul.mpr hs, hj⟩, IsLieBracket.isHomLieBracket_id⟩

/-- `(μ, br, α)` satisfies the *Hom-Leibniz identity* if
`br (α x) (μ y z) = μ (α y) (br x z) + μ (α z) (br x y)`. -/
def IsHomLeibniz (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y z : A, br (α x) (μ y z) = μ (α y) (br x z) + μ (α z) (br x y)
theorem isHomLeibniz_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomLeibniz μ br α =
      ∀ x y z : A, br (α x) (μ y z) = μ (α y) (br x z) + μ (α z) (br x y) := rfl
@[simp, grind =] theorem isHomLeibniz_iff {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomLeibniz μ br α ↔
      ∀ x y z : A, br (α x) (μ y z) = μ (α y) (br x z) + μ (α z) (br x y) := Iff.rfl
/-- Left-hand Leibniz equivalence for `IsHomLeibniz` under symmetry of `μ` and skew-symmetry of
`br`. -/
theorem isHomLeibniz_iff_left {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hμ : IsSymmMul μ) (hbr : IsSkewMul br) :
    IsHomLeibniz μ br α ↔
      ∀ x y z : A, br (μ x y) (α z) = μ (br x z) (α y) + μ (α x) (br y z) := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [hbr (μ x y) (α z), h z x y, hbr z y, hbr z x, map_neg, map_neg, hμ (α y) (br x z)]; abel
  · rw [hbr (α x) (μ y z), h y z x, hbr y x, hbr z x, map_neg, LinearMap.neg_apply,
      map_neg, hμ (br x y) (α z)]; abel

/-- `(μ, br, α)` is a *Hom-Poisson algebra*. -/
def IsHomPoisson (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsCommHomAssociative μ α ∧ IsHomLieBracket br α ∧ IsHomLeibniz μ br α
theorem isHomPoisson_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomPoisson μ br α =
      (IsCommHomAssociative μ α ∧ IsHomLieBracket br α ∧ IsHomLeibniz μ br α) := rfl
@[simp, grind =] theorem isHomPoisson_iff {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomPoisson μ br α ↔
      IsCommHomAssociative μ α ∧ IsHomLieBracket br α ∧ IsHomLeibniz μ br α := Iff.rfl

/-- `(μ, br, α)` satisfies the *transposed Hom-Leibniz identity* if
`(2 : ℕ) • μ (α z) (br x y) = br (μ z x) (α y) + br (α x) (μ z y)`. -/
def IsTransposedHomLeibniz (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y z : A, (2 : ℕ) • μ (α z) (br x y) = br (μ z x) (α y) + br (α x) (μ z y)
theorem isTransposedHomLeibniz_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsTransposedHomLeibniz μ br α =
      ∀ x y z : A, (2 : ℕ) • μ (α z) (br x y) = br (μ z x) (α y) + br (α x) (μ z y) := rfl
@[simp, grind =] theorem isTransposedHomLeibniz_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} :
    IsTransposedHomLeibniz μ br α ↔
      ∀ x y z : A, (2 : ℕ) • μ (α z) (br x y) = br (μ z x) (α y) + br (α x) (μ z y) := Iff.rfl
/-- Equivalent `R`-scalar form of `LinearMap.IsTransposedHomLeibniz`. -/
theorem isTransposedHomLeibniz_iff_smul_two {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsTransposedHomLeibniz μ br α ↔
      ∀ x y z : A, (2 : R) • μ (α z) (br x y) = br (μ z x) (α y) + br (α x) (μ z y) := by
  simp only [isTransposedHomLeibniz_iff]
  exact forall₃_congr fun _ _ _ ↦ by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
/-- Characterization of `LinearMap.IsTransposedHomLeibniz` when `2` is invertible in `R`. -/
theorem isTransposedHomLeibniz_iff_invOf_two [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsTransposedHomLeibniz μ br α ↔
      ∀ x y z : A, μ (α z) (br x y) = ⅟(2 : R) • (br (μ z x) (α y) + br (α x) (μ z y)) := by
  rw [isTransposedHomLeibniz_iff_smul_two]
  exact forall₃_congr fun _ _ _ ↦
    ⟨fun h ↦ by rw [← h, invOf_smul_smul], fun h ↦ by rw [h, smul_invOf_smul]⟩

/-- `(μ, br, α)` is a *transposed Hom-Poisson algebra*. -/
def IsTransposedHomPoisson (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsCommHomAssociative μ α ∧ IsHomLieBracket br α ∧ IsTransposedHomLeibniz μ br α
theorem isTransposedHomPoisson_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsTransposedHomPoisson μ br α =
      (IsCommHomAssociative μ α ∧ IsHomLieBracket br α ∧ IsTransposedHomLeibniz μ br α) := rfl
@[simp, grind =] theorem isTransposedHomPoisson_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} :
    IsTransposedHomPoisson μ br α ↔
      IsCommHomAssociative μ α ∧ IsHomLieBracket br α ∧ IsTransposedHomLeibniz μ br α := Iff.rfl
/-- Commutative Hom-associative projection from `LinearMap.IsTransposedHomPoisson`. -/
theorem IsTransposedHomPoisson.isCommHomAssociative {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsTransposedHomPoisson μ br α) : IsCommHomAssociative μ α := h.1
/-- Hom-Lie projection from `LinearMap.IsTransposedHomPoisson`. -/
theorem IsTransposedHomPoisson.isHomLieBracket {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsTransposedHomPoisson μ br α) : IsHomLieBracket br α := h.2.1
/-- Transposed Hom-Leibniz projection from `LinearMap.IsTransposedHomPoisson`. -/
theorem IsTransposedHomPoisson.transposedHomLeibniz {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsTransposedHomPoisson μ br α) (x y z : A) :
    (2 : ℕ) • μ (α z) (br x y) = br (μ z x) (α y) + br (α x) (μ z y) := h.2.2 x y z

/-- `(ast, α)` is a *(left) Hom-pre-Lie algebra* if `homAssociator ast α` is symmetric in its
first two arguments. -/
def IsHomPreLie (ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  ∀ x y z : A, homAssociator ast α x y z = homAssociator ast α y x z
theorem isHomPreLie_def (ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomPreLie ast α = ∀ x y z : A, homAssociator ast α x y z = homAssociator ast α y x z := rfl
@[simp, grind =] theorem isHomPreLie_iff {ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomPreLie ast α ↔
      ∀ x y z : A, homAssociator ast α x y z = homAssociator ast α y x z := Iff.rfl
/-- At `α = LinearMap.id`, `IsHomPreLie` coincides with `IsLeftSymmetric`. -/
theorem isHomPreLie_id_iff {ast : A →ₗ[R] A →ₗ[R] A} :
    IsHomPreLie ast LinearMap.id ↔ IsLeftSymmetric ast := Iff.rfl

/-- `(μ, ast, α)` is a *Hom-pre-Lie Poisson algebra*. -/
def IsHomPreLiePoisson (μ ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsCommHomAssociative μ α ∧ IsHomPreLie ast α ∧
    (∀ x y z : A, ast (μ x y) (α z) = μ (α x) (ast y z)) ∧
    (∀ x y z : A, μ (ast x y) (α z) - μ (ast y x) (α z) = ast (α x) (μ y z) - ast (α y) (μ x z))
theorem isHomPreLiePoisson_def (μ ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomPreLiePoisson μ ast α =
      (IsCommHomAssociative μ α ∧ IsHomPreLie ast α ∧
        (∀ x y z : A, ast (μ x y) (α z) = μ (α x) (ast y z)) ∧
        (∀ x y z : A,
          μ (ast x y) (α z) - μ (ast y x) (α z) = ast (α x) (μ y z) - ast (α y) (μ x z))) := rfl
@[simp, grind =] theorem isHomPreLiePoisson_iff {μ ast : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} :
    IsHomPreLiePoisson μ ast α ↔
      IsCommHomAssociative μ α ∧ IsHomPreLie ast α ∧
        (∀ x y z : A, ast (μ x y) (α z) = μ (α x) (ast y z)) ∧
        (∀ x y z : A,
          μ (ast x y) (α z) - μ (ast y x) (α z) =
            ast (α x) (μ y z) - ast (α y) (μ x z)) := Iff.rfl
end HomAlgPreds

/-! ### 2. Hom-Subalgebras, Hom-Ideals, and Hom-Morphisms -/

end LinearMap

namespace Submodule
section HomSubstructures
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A submodule `H` is a *Hom-subalgebra* for `(μ, br, α)` if `H` is closed under `α`, `μ`,
and `br`. -/
def IsHomSubalgebra (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (H : Submodule R A) :
    Prop :=
  (∀ x ∈ H, α x ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, μ x y ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, br x y ∈ H)
theorem isHomSubalgebra_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (H : Submodule R A) :
    IsHomSubalgebra μ br α H =
      ((∀ x ∈ H, α x ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, μ x y ∈ H) ∧
        (∀ x ∈ H, ∀ y ∈ H, br x y ∈ H)) := rfl
@[simp, grind =] theorem isHomSubalgebra_iff {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {H : Submodule R A} :
    IsHomSubalgebra μ br α H ↔
      (∀ x ∈ H, α x ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, μ x y ∈ H) ∧
        (∀ x ∈ H, ∀ y ∈ H, br x y ∈ H) := Iff.rfl
/-- The zero submodule `⊥` is a Hom-subalgebra. -/
theorem isHomSubalgebra_bot (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomSubalgebra μ br α (⊥ : Submodule R A) := by
  refine ⟨fun x hx ↦ ?_, fun x hx _ _ ↦ ?_, fun x hx _ _ ↦ ?_⟩ <;>
    simp only [mem_bot] at hx ⊢ <;> simp [hx]
/-- The top submodule `⊤` is a Hom-subalgebra. -/
theorem isHomSubalgebra_top (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomSubalgebra μ br α (⊤ : Submodule R A) :=
  ⟨fun _ _ ↦ mem_top, fun _ _ _ _ ↦ mem_top, fun _ _ _ _ ↦ mem_top⟩

/-- A submodule `H` is a *Hom-ideal* for `(μ, br, α)` if `H` is closed under `α`, `μ A H ⊆ H`,
and `br A H ⊆ H`. -/
def IsHomIdeal (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (H : Submodule R A) : Prop :=
  (∀ x ∈ H, α x ∈ H) ∧ (∀ x : A, ∀ y ∈ H, μ x y ∈ H) ∧ (∀ x : A, ∀ y ∈ H, br x y ∈ H)
theorem isHomIdeal_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (H : Submodule R A) :
    IsHomIdeal μ br α H =
      ((∀ x ∈ H, α x ∈ H) ∧ (∀ x : A, ∀ y ∈ H, μ x y ∈ H) ∧
        (∀ x : A, ∀ y ∈ H, br x y ∈ H)) := rfl
@[simp, grind =] theorem isHomIdeal_iff {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {H : Submodule R A} :
    IsHomIdeal μ br α H ↔
      (∀ x ∈ H, α x ∈ H) ∧ (∀ x : A, ∀ y ∈ H, μ x y ∈ H) ∧
        (∀ x : A, ∀ y ∈ H, br x y ∈ H) := Iff.rfl
/-- Every Hom-ideal is a Hom-subalgebra. -/
theorem IsHomIdeal.isHomSubalgebra {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {H : Submodule R A} (hH : IsHomIdeal μ br α H) : IsHomSubalgebra μ br α H :=
  ⟨hH.1, fun x _ y hy ↦ hH.2.1 x y hy, fun x _ y hy ↦ hH.2.2 x y hy⟩
/-- When `μ` is symmetric, a Hom-ideal is closed under left multiplication by `H`. -/
theorem IsHomIdeal.mul_mem_left {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {H : Submodule R A} (hH : IsHomIdeal μ br α H) (hμ : LinearMap.IsSymmMul μ)
    {x : A} (hx : x ∈ H) (y : A) : μ x y ∈ H := by
  rw [hμ x y]; exact hH.2.1 y x hx
/-- When `br` is skew-symmetric, a Hom-ideal is closed under left bracketing by `H`. -/
theorem IsHomIdeal.br_mem_left {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {H : Submodule R A} (hH : IsHomIdeal μ br α H) (hbr : LinearMap.IsSkewMul br)
    {x : A} (hx : x ∈ H) (y : A) : br x y ∈ H := by
  rw [hbr x y]; exact H.neg_mem (hH.2.2 y x hx)
/-- The zero submodule `⊥` is a Hom-ideal. -/
theorem isHomIdeal_bot (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomIdeal μ br α (⊥ : Submodule R A) := by
  refine ⟨fun x hx ↦ ?_, fun _ y hy ↦ ?_, fun _ y hy ↦ ?_⟩
  · simp only [mem_bot] at hx ⊢; simp [hx]
  · simp only [mem_bot] at hy ⊢; simp [hy]
  · simp only [mem_bot] at hy ⊢; simp [hy]
/-- The top submodule `⊤` is a Hom-ideal. -/
theorem isHomIdeal_top (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomIdeal μ br α (⊤ : Submodule R A) :=
  ⟨fun _ _ ↦ mem_top, fun _ _ _ ↦ mem_top, fun _ _ _ ↦ mem_top⟩
end HomSubstructures
end Submodule

namespace LinearMap

section HomMorphisms
variable {R A₁ A₂ A₃ : Type*} [CommRing R]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]

/-- `f : A₁ →ₗ[R] A₂` is a *Hom-algebra morphism* if it intertwines `α₁, α₂` and preserves `μ`. -/
def IsHomAlgHom (μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α₁ : Module.End R A₁)
    (μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (α₂ : Module.End R A₂) (f : A₁ →ₗ[R] A₂) : Prop :=
  IsHomIntertwiner f α₁ α₂ ∧ ∀ x y : A₁, f (μ₁ x y) = μ₂ (f x) (f y)
theorem isHomAlgHom_def (μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α₁ : Module.End R A₁)
    (μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (α₂ : Module.End R A₂) (f : A₁ →ₗ[R] A₂) :
    IsHomAlgHom μ₁ α₁ μ₂ α₂ f =
      (IsHomIntertwiner f α₁ α₂ ∧ ∀ x y : A₁, f (μ₁ x y) = μ₂ (f x) (f y)) := rfl
@[simp, grind =] theorem isHomAlgHom_iff {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂} :
    IsHomAlgHom μ₁ α₁ μ₂ α₂ f ↔
      f ∘ₗ α₁ = α₂ ∘ₗ f ∧ ∀ x y : A₁, f (μ₁ x y) = μ₂ (f x) (f y) := Iff.rfl
/-- Twisting-map preservation for a Hom-algebra morphism. -/
theorem IsHomAlgHom.map_alpha {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomAlgHom μ₁ α₁ μ₂ α₂ f) (x : A₁) : f (α₁ x) = α₂ (f x) := hf.1.apply x
/-- Multiplication preservation for a Hom-algebra morphism. -/
theorem IsHomAlgHom.map_mul {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomAlgHom μ₁ α₁ μ₂ α₂ f) (x y : A₁) : f (μ₁ x y) = μ₂ (f x) (f y) := hf.2 x y
/-- The identity map is a Hom-algebra endomorphism. -/
theorem isHomAlgHom_id (μ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α : Module.End R A₁) :
    IsHomAlgHom μ α μ α (LinearMap.id : A₁ →ₗ[R] A₁) := ⟨isHomIntertwiner_id α, fun _ _ ↦ rfl⟩
/-- Composition of Hom-algebra morphisms. -/
theorem IsHomAlgHom.comp {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    {μ₃ : A₃ →ₗ[R] A₃ →ₗ[R] A₃} {α₃ : Module.End R A₃} {g : A₂ →ₗ[R] A₃} {f : A₁ →ₗ[R] A₂}
    (hg : IsHomAlgHom μ₂ α₂ μ₃ α₃ g) (hf : IsHomAlgHom μ₁ α₁ μ₂ α₂ f) :
    IsHomAlgHom μ₁ α₁ μ₃ α₃ (g ∘ₗ f) :=
  ⟨hg.1.comp hf.1, fun x y ↦ by simp only [LinearMap.comp_apply, hf.map_mul, hg.map_mul]⟩
/-- `α` is a Hom-algebra endomorphism of `(μ, α)` iff `(μ, α)` is multiplicative. -/
theorem isHomAlgHom_self_iff_isMultiplicativeHomAlg (μ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (α : Module.End R A₁) : IsHomAlgHom μ α μ α α ↔ IsMultiplicativeHomAlg μ α :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- `f : A₁ →ₗ[R] A₂` is a *Hom-pair morphism* (covering Hom-Poisson, transposed Hom-Poisson,
and Hom-pre-Lie Poisson algebras) if it intertwines `α₁, α₂` and preserves both operations. -/
def IsHomPairHom (μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α₁ : Module.End R A₁)
    (μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (α₂ : Module.End R A₂) (f : A₁ →ₗ[R] A₂) : Prop :=
  IsHomIntertwiner f α₁ α₂ ∧
    (∀ x y : A₁, f (μ₁ x y) = μ₂ (f x) (f y)) ∧ (∀ x y : A₁, f (br₁ x y) = br₂ (f x) (f y))
theorem isHomPairHom_def (μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α₁ : Module.End R A₁)
    (μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (α₂ : Module.End R A₂) (f : A₁ →ₗ[R] A₂) :
    IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f =
      (IsHomIntertwiner f α₁ α₂ ∧ (∀ x y : A₁, f (μ₁ x y) = μ₂ (f x) (f y)) ∧
        (∀ x y : A₁, f (br₁ x y) = br₂ (f x) (f y))) := rfl
@[simp, grind =] theorem isHomPairHom_iff {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂} :
    IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f ↔
      f ∘ₗ α₁ = α₂ ∘ₗ f ∧ (∀ x y : A₁, f (μ₁ x y) = μ₂ (f x) (f y)) ∧
        (∀ x y : A₁, f (br₁ x y) = br₂ (f x) (f y)) := Iff.rfl
/-- Twisting-map preservation for a Hom-pair morphism. -/
theorem IsHomPairHom.map_alpha {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) (x : A₁) : f (α₁ x) = α₂ (f x) := hf.1.apply x
/-- First operation preservation for a Hom-pair morphism. -/
theorem IsHomPairHom.map_mul {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) (x y : A₁) : f (μ₁ x y) = μ₂ (f x) (f y) :=
  hf.2.1 x y
/-- Second operation preservation for a Hom-pair morphism. -/
theorem IsHomPairHom.map_br {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) (x y : A₁) : f (br₁ x y) = br₂ (f x) (f y) :=
  hf.2.2 x y
/-- Underlying Hom-algebra morphism on the first bilinear operation. -/
theorem IsHomPairHom.isHomAlgHom_left {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) : IsHomAlgHom μ₁ α₁ μ₂ α₂ f := ⟨hf.1, hf.2.1⟩
/-- Underlying Hom-algebra morphism on the second bilinear operation. -/
theorem IsHomPairHom.isHomAlgHom_right {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) : IsHomAlgHom br₁ α₁ br₂ α₂ f := ⟨hf.1, hf.2.2⟩
/-- The identity map is a Hom-pair endomorphism. -/
theorem isHomPairHom_id (μ br : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (α : Module.End R A₁) :
    IsHomPairHom μ br α μ br α (LinearMap.id : A₁ →ₗ[R] A₁) :=
  ⟨isHomIntertwiner_id α, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Composition of Hom-pair morphisms. -/
theorem IsHomPairHom.comp {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    {μ₃ br₃ : A₃ →ₗ[R] A₃ →ₗ[R] A₃} {α₃ : Module.End R A₃} {g : A₂ →ₗ[R] A₃} {f : A₁ →ₗ[R] A₂}
    (hg : IsHomPairHom μ₂ br₂ α₂ μ₃ br₃ α₃ g) (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) :
    IsHomPairHom μ₁ br₁ α₁ μ₃ br₃ α₃ (g ∘ₗ f) :=
  ⟨hg.1.comp hf.1,
    fun x y ↦ by simp only [LinearMap.comp_apply, hf.map_mul, hg.map_mul],
    fun x y ↦ by simp only [LinearMap.comp_apply, hf.map_br, hg.map_br]⟩
/-- The kernel of a Hom-pair morphism is a Hom-ideal. -/
theorem IsHomPairHom.isHomIdeal_ker {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) :
    Submodule.IsHomIdeal μ₁ br₁ α₁ (LinearMap.ker f) := by
  refine ⟨fun x hx ↦ ?_, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
  · simp only [LinearMap.mem_ker] at hx ⊢; rw [hf.map_alpha, hx, map_zero]
  · simp only [LinearMap.mem_ker] at hy ⊢; rw [hf.map_mul, hy, map_zero]
  · simp only [LinearMap.mem_ker] at hy ⊢; rw [hf.map_br, hy, map_zero]
/-- A Hom-pair morphism of Hom-pre-Lie Poisson algebras preserves sub-adjacent commutators. -/
theorem IsHomPairHom.commBracket {μ₁ ast₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ ast₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ ast₁ α₁ μ₂ ast₂ α₂ f) :
    IsHomPairHom μ₁ (commBracket ast₁) α₁ μ₂ (commBracket ast₂) α₂ f :=
  ⟨hf.1, hf.2.1, fun x y ↦ by simp only [commBracket_apply, map_sub, hf.map_br]⟩
end HomMorphisms

/-! ### 3. Constructions, Sub-Adjacency, Cyclic Identity, and Poisson Incompatibility -/

section Constructions
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Bracket `(x, y) ↦ μ (D₁ x) (D₂ y) - μ (D₁ y) (D₂ x)` attached to `D₁, D₂ : Module.End R A`. -/
def commDerivBracket (μ : A →ₗ[R] A →ₗ[R] A) (D₁ D₂ : Module.End R A) :
    A →ₗ[R] A →ₗ[R] A := commBracket (μ.compl₁₂ D₁ D₂)
theorem commDerivBracket_def (μ : A →ₗ[R] A →ₗ[R] A) (D₁ D₂ : Module.End R A) :
    commDerivBracket μ D₁ D₂ = commBracket (μ.compl₁₂ D₁ D₂) := rfl
@[simp, grind =] theorem commDerivBracket_apply (μ : A →ₗ[R] A →ₗ[R] A)
    (D₁ D₂ : Module.End R A) (x y : A) :
    commDerivBracket μ D₁ D₂ x y = μ (D₁ x) (D₂ y) - μ (D₁ y) (D₂ x) := rfl

/-- For commuting Hom-derivations `D₁, D₂` of a commutative Hom-associative algebra `(μ, α)`,
`commDerivBracket μ D₁ D₂` is a Hom-Lie bracket. -/
theorem IsCommHomAssociative.isHomLieBracket_commDerivBracket {μ : A →ₗ[R] A →ₗ[R] A}
    {α D₁ D₂ : Module.End R A} (hμ : IsCommHomAssociative μ α)
    (hD₁ : IsHomDerivation μ α D₁) (hD₂ : IsHomDerivation μ α D₂)
    (hcomm : D₁ ∘ₗ D₂ = D₂ ∘ₗ D₁) : IsHomLieBracket (commDerivBracket μ D₁ D₂) α := by
  have h12 : ∀ u : A, D₁ (D₂ u) = D₂ (D₁ u) := LinearMap.congr_fun hcomm
  refine ⟨fun x y ↦ by simp only [commDerivBracket_apply]; abel, fun x y z ↦ ?_⟩
  have term : ∀ a b c : A,
      commDerivBracket μ D₁ D₂ (α a) (commDerivBracket μ D₁ D₂ b c) =
        (μ (α (D₁ a)) (μ (D₂ (D₁ b)) (D₂ c)) - μ (α (D₁ b)) (μ (D₂ (D₁ c)) (D₂ a))) +
        (μ (α (D₁ a)) (μ (D₁ b) (D₂ (D₂ c))) - μ (α (D₁ c)) (μ (D₁ a) (D₂ (D₂ b)))) +
        (μ (μ (D₁ (D₁ c)) (D₂ b)) (α (D₂ a)) - μ (μ (D₁ (D₁ b)) (D₂ a)) (α (D₂ c))) +
        (μ (α (D₁ c)) (μ (D₂ (D₁ b)) (D₂ a)) - μ (α (D₁ a)) (μ (D₂ (D₁ c)) (D₂ b))) := by
    intro a b c
    simp only [commDerivBracket_apply, map_sub, hD₁.map_mul, hD₂.map_mul, map_add,
      LinearMap.add_apply, ← hD₁.alpha_apply, ← hD₂.alpha_apply]
    have e1 : μ (μ (D₁ b) (D₁ (D₂ c))) (α (D₂ a)) = μ (α (D₁ b)) (μ (D₂ (D₁ c)) (D₂ a)) := by
      rw [hμ.assoc, h12 c]
    have e2 : μ (α (D₁ a)) (μ (D₁ c) (D₂ (D₂ b))) = μ (α (D₁ c)) (μ (D₁ a) (D₂ (D₂ b))) :=
      hμ.mul_alpha_comm_left _ _ _
    have e3 : μ (μ (D₁ (D₁ b)) (D₂ c)) (α (D₂ a)) = μ (μ (D₁ (D₁ b)) (D₂ a)) (α (D₂ c)) := by
      rw [hμ.assoc, hμ.comm (D₂ c) (D₂ a), ← hμ.assoc]
    have e4 : μ (μ (D₁ c) (D₁ (D₂ b))) (α (D₂ a)) = μ (α (D₁ c)) (μ (D₂ (D₁ b)) (D₂ a)) := by
      rw [hμ.assoc, h12 b]
    rw [e1, e2, e3, e4]; abel
  simp only [cyclicSum_apply, term]; abel

/-- For commuting Hom-derivations `D₁, D₂` of a commutative Hom-associative algebra `(μ, α)`,
`(μ, commDerivBracket μ D₁ D₂, α)` is a Hom-Poisson algebra. -/
theorem IsCommHomAssociative.isHomPoisson_commDerivBracket {μ : A →ₗ[R] A →ₗ[R] A}
    {α D₁ D₂ : Module.End R A} (hμ : IsCommHomAssociative μ α)
    (hD₁ : IsHomDerivation μ α D₁) (hD₂ : IsHomDerivation μ α D₂)
    (hcomm : D₁ ∘ₗ D₂ = D₂ ∘ₗ D₁) : IsHomPoisson μ (commDerivBracket μ D₁ D₂) α := by
  have hLie := hμ.isHomLieBracket_commDerivBracket hD₁ hD₂ hcomm
  refine ⟨hμ, hLie, (isHomLeibniz_iff_left hμ.isSymmMul hLie.1).mpr fun x y z ↦ ?_⟩
  simp only [commDerivBracket_apply, map_sub, LinearMap.sub_apply, hD₁.map_mul, hD₂.map_mul,
    ← hD₁.alpha_apply, ← hD₂.alpha_apply, map_add, LinearMap.add_apply]
  have e1 : μ (μ (D₁ x) (D₂ z)) (α y) = μ (μ (D₁ x) y) (α (D₂ z)) := by
    rw [hμ.assoc, hμ.comm (D₂ z) y, ← hμ.assoc]
  have e2 : μ (α x) (μ (D₁ y) (D₂ z)) = μ (μ x (D₁ y)) (α (D₂ z)) := (hμ.assoc _ _ _).symm
  have e3 : μ (μ (D₁ z) (D₂ x)) (α y) = μ (α (D₁ z)) (μ (D₂ x) y) := hμ.assoc _ _ _
  have e4 : μ (α x) (μ (D₁ z) (D₂ y)) = μ (α (D₁ z)) (μ x (D₂ y)) := hμ.mul_alpha_comm_left _ _ _
  rw [e1, e2, e3, e4]; abel

/-- The *Hom-Wronskian bracket* `(x, y) ↦ μ x (D y) - μ (D x) y`. -/
def homWronskianBracket (μ : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) :
    A →ₗ[R] A →ₗ[R] A := μ.compl₁₂ LinearMap.id D - μ.compl₁₂ D LinearMap.id
theorem homWronskianBracket_def (μ : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A) :
    homWronskianBracket μ D = μ.compl₁₂ LinearMap.id D - μ.compl₁₂ D LinearMap.id := rfl
@[simp, grind =] theorem homWronskianBracket_apply (μ : A →ₗ[R] A →ₗ[R] A) (D : Module.End R A)
    (x y : A) : homWronskianBracket μ D x y = μ x (D y) - μ (D x) y := rfl

/-- For any Hom-derivation `D` of a commutative Hom-associative algebra `(μ, α)`,
`(μ, homWronskianBracket μ D, α)` is a transposed Hom-Poisson algebra (characteristic-free). -/
theorem IsCommHomAssociative.isTransposedHomPoisson_homWronskianBracket
    {μ : A →ₗ[R] A →ₗ[R] A} {α D : Module.End R A} (hμ : IsCommHomAssociative μ α)
    (hD : IsHomDerivation μ α D) : IsTransposedHomPoisson μ (homWronskianBracket μ D) α := by
  refine ⟨hμ, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · simp only [homWronskianBracket_apply, hμ.comm x (D y), hμ.comm (D x) y]; abel
  · have term : ∀ a b c : A,
        homWronskianBracket μ D (α a) (homWronskianBracket μ D b c) =
          (μ (α a) (μ b (D (D c))) - μ (α c) (μ a (D (D b)))) +
          (μ (α (D a)) (μ (D b) c) - μ (α (D c)) (μ (D a) b)) := by
      intro a b c
      simp only [homWronskianBracket_apply, map_sub, hD.map_mul, map_add, ← hD.alpha_apply]
      have e1 : μ (α a) (μ (D (D b)) c) = μ (α c) (μ a (D (D b))) := by
        rw [hμ.comm (D (D b)) c, hμ.mul_alpha_comm_left a c (D (D b))]
      have e2 : μ (α (D a)) (μ b (D c)) = μ (α (D c)) (μ (D a) b) := by
        rw [hμ.comm b (D c), hμ.mul_alpha_comm_left (D a) (D c) b, hμ.comm (D a) b]
      rw [e1, e2]; abel
    simp only [cyclicSum_apply, term]; abel
  · simp only [homWronskianBracket_apply, map_sub, hD.map_mul, map_add, LinearMap.add_apply,
      ← hD.alpha_apply, two_nsmul]
    have e1 : μ (μ z x) (α (D y)) = μ (α z) (μ x (D y)) := hμ.assoc _ _ _
    have e2 : μ (α x) (μ z (D y)) = μ (α z) (μ x (D y)) := hμ.mul_alpha_comm_left _ _ _
    have e3 : μ (μ z (D x)) (α y) = μ (α z) (μ (D x) y) := hμ.assoc _ _ _
    have e4 : μ (α (D x)) (μ z y) = μ (α z) (μ (D x) y) := hμ.mul_alpha_comm_left _ _ _
    have e5 : μ (μ (D z) x) (α y) = μ (α x) (μ (D z) y) := by rw [hμ.comm (D z) x, hμ.assoc]
    rw [e1, e2, e3, e4, e5]; abel

/-- Hom-associator identity for the cyclic Jacobi sum of a commutator bracket. -/
theorem cyclicSum_commBracket_hom (ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y z : A) :
    cyclicSum (fun a b c ↦ commBracket ast (α a) (commBracket ast b c)) x y z =
      cyclicSum (fun a b c ↦ homAssociator ast α b a c - homAssociator ast α a b c) x y z := by
  simp only [cyclicSum_apply, commBracket_apply, homAssociator_apply, map_sub]
  abel

/-- The commutator bracket of any Hom-pre-Lie algebra is a Hom-Lie bracket. -/
theorem IsHomPreLie.isHomLieBracket_commBracket {ast : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsHomPreLie ast α) : IsHomLieBracket (commBracket ast) α := by
  refine ⟨commBracket_swap ast, fun x y z ↦ ?_⟩
  change cyclicSum (fun a b c ↦ commBracket ast (α a) (commBracket ast b c)) x y z = 0
  rw [cyclicSum_commBracket_hom]
  simp only [cyclicSum_apply, h _ _ _, sub_self, add_zero]

/-- The commutator bracket of a Hom-pre-Lie Poisson algebra yields a sub-adjacent transposed
Hom-Poisson algebra (characteristic-free). -/
theorem IsHomPreLiePoisson.isTransposedHomPoisson_commBracket {μ ast : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsHomPreLiePoisson μ ast α) :
    IsTransposedHomPoisson μ (commBracket ast) α := by
  refine ⟨h.1, h.2.1.isHomLieBracket_commBracket, fun x y z ↦ ?_⟩
  simp only [commBracket_apply, map_sub, two_nsmul]
  have h1 := h.2.2.1 z x y
  have h2 := h.2.2.1 z y x
  have h3 := h.2.2.2 x y z
  rw [h.1.comm (ast x y) (α z), h.1.comm (ast y x) (α z), h.1.comm y z, h.1.comm x z] at h3
  calc (μ (α z) (ast x y) - μ (α z) (ast y x)) + (μ (α z) (ast x y) - μ (α z) (ast y x))
      = (ast (μ z x) (α y) - ast (μ z y) (α x)) + (ast (α x) (μ z y) - ast (α y) (μ z x)) := by
        rw [h1, h2, h3]
    _ = _ := by abel

/-- Characteristic-free `2`-scaled cyclic identity for a transposed Hom-Poisson algebra. -/
theorem IsTransposedHomPoisson.two_nsmul_cyclic_mul_apply {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsTransposedHomPoisson μ br α) (x y z : A) :
    (2 : ℕ) • (μ (α x) (br y z) + μ (α y) (br z x) + μ (α z) (br x y)) = 0 := by
  rw [smul_add, smul_add, h.transposedHomLeibniz y z x, h.transposedHomLeibniz z x y,
    h.transposedHomLeibniz x y z, h.1.comm y x, h.1.comm x z, h.1.comm z y,
    h.2.1.skew (μ x y) (α z), h.2.1.skew (μ z x) (α y), h.2.1.skew (μ y z) (α x)]
  abel

/-- Cyclic identity `μ (α x) (br y z) + μ (α y) (br z x) + μ (α z) (br x y) = 0` when `2` is
invertible in `R`. -/
theorem IsTransposedHomPoisson.cyclic_mul_apply [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsTransposedHomPoisson μ br α) (x y z : A) :
    μ (α x) (br y z) + μ (α y) (br z x) + μ (α z) (br x y) = 0 :=
  eq_zero_of_two_nsmul_eq_zero R (h.two_nsmul_cyclic_mul_apply x y z)

/-- **Incompatibility of Hom-Poisson and transposed Hom-Poisson structures**: when `2` is
invertible in `R`, both structures hold simultaneously iff `μ (α x) (br y z) = 0` and
`br (μ x y) (α z) = 0` identically. -/
theorem isHomPoisson_and_isTransposedHomPoisson_iff [Invertible (2 : R)]
    (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    (IsHomPoisson μ br α ∧ IsTransposedHomPoisson μ br α) ↔
      IsCommHomAssociative μ α ∧ IsHomLieBracket br α ∧
        ∀ x y z : A, μ (α x) (br y z) = 0 ∧ br (μ x y) (α z) = 0 := by
  constructor
  · rintro ⟨hP, hTP⟩
    refine ⟨hP.1, hP.2.1, fun x y z ↦ ?_⟩
    have hL := (isHomLeibniz_iff_left hP.1.isSymmMul hP.2.1.1).mp hP.2.2
    have hsymm : ∀ a b c : A, μ (α a) (br b c) = μ (α b) (br a c) := fun a b c ↦ by
      have htl := hTP.transposedHomLeibniz a b c
      rw [hL c a b, hP.2.2 a c b, two_nsmul, hP.1.comm (br c b) (α a),
        hP.2.1.skew c b, map_neg] at htl
      have hd : μ (α b) (br a c) - μ (α a) (br b c) = 0 := by
        calc μ (α b) (br a c) - μ (α a) (br b c)
            = (-μ (α a) (br b c) + μ (α c) (br a b) +
                (μ (α c) (br a b) + μ (α b) (br a c))) -
                (μ (α c) (br a b) + μ (α c) (br a b)) := by abel
          _ = 0 := by rw [← htl]; abel
      exact (sub_eq_zero.mp hd).symm
    have hmul : ∀ a b c : A, μ (α a) (br b c) = 0 := fun a b c ↦ by
      have hcyc := hTP.cyclic_mul_apply b c a
      rw [hP.2.1.skew a b, map_neg, hsymm c b a] at hcyc
      have hre : μ (α b) (br c a) + -(μ (α b) (br c a)) + μ (α a) (br b c) =
          μ (α a) (br b c) := by abel
      rwa [hre] at hcyc
    exact ⟨hmul x y z, by
      rw [hL x y z, hP.1.comm (br x z) (α y), hmul y x z, hmul x y z, add_zero]⟩
  · rintro ⟨hμ, hbr, h0⟩
    refine ⟨⟨hμ, hbr, fun x y z ↦ ?_⟩, ⟨hμ, hbr, fun x y z ↦ ?_⟩⟩
    · rw [hbr.skew (α x) (μ y z), (h0 y z x).2, neg_zero, (h0 y x z).1, (h0 z x y).1, add_zero]
    · rw [(h0 z x y).1, smul_zero, (h0 z x y).2, hbr.skew (α x) (μ z y), (h0 z y x).2,
        neg_zero, add_zero]
end Constructions

/-! ### 4. Tensor Products of Hom-Algebras -/

section TensorProducts
variable {R A₁ A₂ : Type*} [CommRing R]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]

/-- Tensor product multiplication `(x₁ ⊗ₜ x₂, y₁ ⊗ₜ y₂) ↦ μ₁ x₁ y₁ ⊗ₜ μ₂ x₂ y₂`. -/
def homTensorMul (μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) := TensorProduct.map₂ μ₁ μ₂
theorem homTensorMul_def (μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    homTensorMul μ₁ μ₂ = TensorProduct.map₂ μ₁ μ₂ := rfl
@[simp, grind =] theorem homTensorMul_tmul (μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (x₁ y₁ : A₁) (x₂ y₂ : A₂) :
    homTensorMul μ₁ μ₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) = (μ₁ x₁ y₁) ⊗ₜ[R] (μ₂ x₂ y₂) := rfl

/-- Tensor product bracket `(x₁ ⊗ₜ x₂, y₁ ⊗ₜ y₂) ↦ br₁ x₁ y₁ ⊗ₜ μ₂ x₂ y₂ + μ₁ x₁ y₁ ⊗ₜ br₂ x₂ y₂`.
-/
def homTensorBracket (μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) :=
  TensorProduct.map₂ br₁ μ₂ + TensorProduct.map₂ μ₁ br₂
theorem homTensorBracket_def (μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    homTensorBracket μ₁ br₁ μ₂ br₂ = TensorProduct.map₂ br₁ μ₂ + TensorProduct.map₂ μ₁ br₂ := rfl
@[simp, grind =] theorem homTensorBracket_tmul (μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (x₁ y₁ : A₁) (x₂ y₂ : A₂) :
    homTensorBracket μ₁ br₁ μ₂ br₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) =
      (br₁ x₁ y₁) ⊗ₜ[R] (μ₂ x₂ y₂) + (μ₁ x₁ y₁) ⊗ₜ[R] (br₂ x₂ y₂) := rfl

/-- Tensor product twisting map `TensorProduct.map α₁ α₂`. -/
def homTensorAlpha (α₁ : Module.End R A₁) (α₂ : Module.End R A₂) : Module.End R (A₁ ⊗[R] A₂) :=
  TensorProduct.map α₁ α₂
theorem homTensorAlpha_def (α₁ : Module.End R A₁) (α₂ : Module.End R A₂) :
    homTensorAlpha α₁ α₂ = TensorProduct.map α₁ α₂ := rfl
@[simp, grind =] theorem homTensorAlpha_tmul (α₁ : Module.End R A₁) (α₂ : Module.End R A₂)
    (x₁ : A₁) (x₂ : A₂) : homTensorAlpha α₁ α₂ (x₁ ⊗ₜ[R] x₂) = (α₁ x₁) ⊗ₜ[R] (α₂ x₂) := rfl

private lemma tensor_rel₂ (P : (A₁ ⊗[R] A₂) → (A₁ ⊗[R] A₂) → Prop)
    (hadd₁ : ∀ x₁ x₂ y, P x₁ y → P x₂ y → P (x₁ + x₂) y)
    (hadd₂ : ∀ x y₁ y₂, P x y₁ → P x y₂ → P x (y₁ + y₂))
    (ht : ∀ a₁ a₂ b₁ b₂, P (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂)) : ∀ x y, P x y :=
  fun x ↦ TensorProduct.inductionOn x
    (fun a₁ a₂ y ↦ TensorProduct.inductionOn y (ht a₁ a₂) fun _ _ h₁ h₂ ↦ hadd₂ _ _ _ h₁ h₂)
    fun _ _ hx₁ hx₂ y ↦ hadd₁ _ _ y (hx₁ y) (hx₂ y)

private lemma tensor_rel₃ (P : (A₁ ⊗[R] A₂) → (A₁ ⊗[R] A₂) → (A₁ ⊗[R] A₂) → Prop)
    (hadd₁ : ∀ x₁ x₂ y z, P x₁ y z → P x₂ y z → P (x₁ + x₂) y z)
    (hadd₂ : ∀ x y₁ y₂ z, P x y₁ z → P x y₂ z → P x (y₁ + y₂) z)
    (hadd₃ : ∀ x y z₁ z₂, P x y z₁ → P x y z₂ → P x y (z₁ + z₂))
    (ht : ∀ a₁ a₂ b₁ b₂ c₁ c₂, P (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) (c₁ ⊗ₜ[R] c₂)) :
    ∀ x y z, P x y z :=
  fun x ↦ TensorProduct.inductionOn x
    (fun a₁ a₂ y ↦ TensorProduct.inductionOn y
      (fun b₁ b₂ z ↦ TensorProduct.inductionOn z (ht a₁ a₂ b₁ b₂) fun _ _ h₁ h₂ ↦
        hadd₃ _ _ _ _ h₁ h₂)
      fun _ _ hy₁ hy₂ z ↦ hadd₂ _ _ _ z (hy₁ z) (hy₂ z))
    fun _ _ hx₁ hx₂ y z ↦ hadd₁ _ _ y z (hx₁ y z) (hx₂ y z)

/-- The tensor product of two commutative Hom-associative algebras is commutative
Hom-associative. -/
theorem IsCommHomAssociative.homTensorMul {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsCommHomAssociative μ₁ α₁) (h₂ : IsCommHomAssociative μ₂ α₂) :
    IsCommHomAssociative (homTensorMul μ₁ μ₂) (homTensorAlpha α₁ α₂) := by
  refine ⟨tensor_rel₂ _ ?_ ?_ ?_, tensor_rel₃ _ ?_ ?_ ?_ ?_⟩
  · intro x₁ x₂ y hx₁ hx₂; simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  · intro x y₁ y₂ hy₁ hy₂; simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  · intro a₁ a₂ b₁ b₂; simp only [homTensorMul_tmul, h₁.comm a₁ b₁, h₂.comm a₂ b₂]
  · intro x₁ x₂ y z hx₁ hx₂; simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  · intro x y₁ y₂ z hy₁ hy₂; simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  · intro x y z₁ z₂ hz₁ hz₂; simp only [map_add, hz₁, hz₂]
  · intro a₁ a₂ b₁ b₂ c₁ c₂
    simp only [homTensorMul_tmul, homTensorAlpha_tmul, h₁.assoc a₁ b₁ c₁, h₂.assoc a₂ b₂ c₂]

private lemma transposedHom_tensor_jacobi_cross [Invertible (2 : R)]
    {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsTransposedHomPoisson μ₁ br₁ α₁) (h₂ : IsTransposedHomPoisson μ₂ br₂ α₂)
    (a₁ b₁ c₁ : A₁) (a₂ b₂ c₂ : A₂) :
    ((μ₁ (α₁ a₁) (br₁ b₁ c₁) ⊗ₜ[R] br₂ (α₂ a₂) (μ₂ b₂ c₂) +
        μ₁ (α₁ b₁) (br₁ c₁ a₁) ⊗ₜ[R] br₂ (α₂ b₂) (μ₂ c₂ a₂) +
        μ₁ (α₁ c₁) (br₁ a₁ b₁) ⊗ₜ[R] br₂ (α₂ c₂) (μ₂ a₂ b₂)) +
      (br₁ (α₁ a₁) (μ₁ b₁ c₁) ⊗ₜ[R] μ₂ (α₂ a₂) (br₂ b₂ c₂) +
        br₁ (α₁ b₁) (μ₁ c₁ a₁) ⊗ₜ[R] μ₂ (α₂ b₂) (br₂ c₂ a₂) +
        br₁ (α₁ c₁) (μ₁ a₁ b₁) ⊗ₜ[R] μ₂ (α₂ c₂) (br₂ a₂ b₂))) = 0 := by
  apply eq_zero_of_two_nsmul_eq_zero R
  have tl₁ : ∀ u v w : A₁, μ₁ (α₁ w) (br₁ u v) + μ₁ (α₁ w) (br₁ u v) =
      br₁ (α₁ u) (μ₁ w v) - br₁ (α₁ v) (μ₁ w u) := fun u v w ↦ by
    rw [← two_nsmul, h₁.transposedHomLeibniz u v w, h₁.2.1.skew (μ₁ w u) (α₁ v), add_comm]
    abel
  have tl₂ : ∀ u v w : A₂, μ₂ (α₂ w) (br₂ u v) + μ₂ (α₂ w) (br₂ u v) =
      br₂ (α₂ u) (μ₂ w v) - br₂ (α₂ v) (μ₂ w u) := fun u v w ↦ by
    rw [← two_nsmul, h₂.transposedHomLeibniz u v w, h₂.2.1.skew (μ₂ w u) (α₂ v), add_comm]
    abel
  rw [two_nsmul]
  calc _ = ((μ₁ (α₁ a₁) (br₁ b₁ c₁) + μ₁ (α₁ a₁) (br₁ b₁ c₁)) ⊗ₜ[R] br₂ (α₂ a₂) (μ₂ b₂ c₂) +
          (μ₁ (α₁ b₁) (br₁ c₁ a₁) + μ₁ (α₁ b₁) (br₁ c₁ a₁)) ⊗ₜ[R] br₂ (α₂ b₂) (μ₂ c₂ a₂) +
          (μ₁ (α₁ c₁) (br₁ a₁ b₁) + μ₁ (α₁ c₁) (br₁ a₁ b₁)) ⊗ₜ[R] br₂ (α₂ c₂) (μ₂ a₂ b₂)) +
        (br₁ (α₁ a₁) (μ₁ b₁ c₁) ⊗ₜ[R] (μ₂ (α₂ a₂) (br₂ b₂ c₂) + μ₂ (α₂ a₂) (br₂ b₂ c₂)) +
          br₁ (α₁ b₁) (μ₁ c₁ a₁) ⊗ₜ[R] (μ₂ (α₂ b₂) (br₂ c₂ a₂) + μ₂ (α₂ b₂) (br₂ c₂ a₂)) +
          br₁ (α₁ c₁) (μ₁ a₁ b₁) ⊗ₜ[R] (μ₂ (α₂ c₂) (br₂ a₂ b₂) + μ₂ (α₂ c₂) (br₂ a₂ b₂))) := by
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
    _ = 0 := by
      rw [tl₁ b₁ c₁ a₁, tl₁ c₁ a₁ b₁, tl₁ a₁ b₁ c₁, tl₂ b₂ c₂ a₂, tl₂ c₂ a₂ b₂, tl₂ a₂ b₂ c₂,
        h₁.1.comm a₁ c₁, h₁.1.comm b₁ a₁, h₁.1.comm c₁ b₁,
        h₂.1.comm a₂ c₂, h₂.1.comm b₂ a₂, h₂.1.comm c₂ b₂]
      simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel

/-- **Tensor product closure for transposed Hom-Poisson algebras**: when `2` is invertible in
`R`, the tensor product of two transposed Hom-Poisson algebras is a transposed Hom-Poisson
algebra (without assuming a unit). -/
theorem IsTransposedHomPoisson.homTensor [Invertible (2 : R)]
    {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsTransposedHomPoisson μ₁ br₁ α₁) (h₂ : IsTransposedHomPoisson μ₂ br₂ α₂) :
    IsTransposedHomPoisson (homTensorMul μ₁ μ₂) (homTensorBracket μ₁ br₁ μ₂ br₂)
      (homTensorAlpha α₁ α₂) := by
  refine ⟨h₁.1.homTensorMul h₂.1, ⟨tensor_rel₂ _ ?_ ?_ ?_, fun x y z ↦ ?_⟩,
      tensor_rel₃ _ ?_ ?_ ?_ ?_⟩
  · intro x₁ x₂ y hx₁ hx₂; simp only [map_add, LinearMap.add_apply, neg_add, hx₁, hx₂]
  · intro x y₁ y₂ hy₁ hy₂; simp only [map_add, LinearMap.add_apply, neg_add, hy₁, hy₂]
  · intro a₁ a₂ b₁ b₂
    simp only [homTensorBracket_tmul, h₁.2.1.skew a₁ b₁, h₁.1.comm a₁ b₁,
      h₂.2.1.skew a₂ b₂, h₂.1.comm a₂ b₂, TensorProduct.neg_tmul, TensorProduct.tmul_neg]; abel
  · change homTensorBracket μ₁ br₁ μ₂ br₂ (homTensorAlpha α₁ α₂ x)
        (homTensorBracket μ₁ br₁ μ₂ br₂ y z) +
      homTensorBracket μ₁ br₁ μ₂ br₂ (homTensorAlpha α₁ α₂ y)
        (homTensorBracket μ₁ br₁ μ₂ br₂ z x) +
      homTensorBracket μ₁ br₁ μ₂ br₂ (homTensorAlpha α₁ α₂ z)
        (homTensorBracket μ₁ br₁ μ₂ br₂ x y) = 0
    revert x y z; refine tensor_rel₃ _ ?_ ?_ ?_ ?_
    · intro x₁ x₂ y z hx₁ hx₂; simp only [map_add, LinearMap.add_apply]
      rw [show (0 : A₁ ⊗[R] A₂) = 0 + 0 from (add_zero 0).symm]
      nth_rw 1 [← hx₁]; nth_rw 1 [← hx₂]; abel
    · intro x y₁ y₂ z hy₁ hy₂; simp only [map_add, LinearMap.add_apply]
      rw [show (0 : A₁ ⊗[R] A₂) = 0 + 0 from (add_zero 0).symm]
      nth_rw 1 [← hy₁]; nth_rw 1 [← hy₂]; abel
    · intro x y z₁ z₂ hz₁ hz₂; simp only [map_add, LinearMap.add_apply]
      rw [show (0 : A₁ ⊗[R] A₂) = 0 + 0 from (add_zero 0).symm]
      nth_rw 1 [← hz₁]; nth_rw 1 [← hz₂]; abel
    · intro a₁ a₂ b₁ b₂ c₁ c₂
      simp only [homTensorAlpha_tmul, homTensorBracket_tmul, map_add]
      have ha : br₁ (α₁ a₁) (br₁ b₁ c₁) ⊗ₜ[R] μ₂ (α₂ a₂) (μ₂ b₂ c₂) +
          br₁ (α₁ b₁) (br₁ c₁ a₁) ⊗ₜ[R] μ₂ (α₂ b₂) (μ₂ c₂ a₂) +
          br₁ (α₁ c₁) (br₁ a₁ b₁) ⊗ₜ[R] μ₂ (α₂ c₂) (μ₂ a₂ b₂) = 0 := by
        have e₁ : μ₂ (α₂ b₂) (μ₂ c₂ a₂) = μ₂ (α₂ a₂) (μ₂ b₂ c₂) :=
          (h₂.1.mul_alpha_cycle a₂ b₂ c₂).symm
        have e₂ : μ₂ (α₂ c₂) (μ₂ a₂ b₂) = μ₂ (α₂ a₂) (μ₂ b₂ c₂) :=
          h₂.1.mul_alpha_cycle c₂ a₂ b₂
        rw [e₁, e₂, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, h₁.2.1.jacobi a₁ b₁ c₁,
          TensorProduct.zero_tmul]
      have hb : μ₁ (α₁ a₁) (μ₁ b₁ c₁) ⊗ₜ[R] br₂ (α₂ a₂) (br₂ b₂ c₂) +
          μ₁ (α₁ b₁) (μ₁ c₁ a₁) ⊗ₜ[R] br₂ (α₂ b₂) (br₂ c₂ a₂) +
          μ₁ (α₁ c₁) (μ₁ a₁ b₁) ⊗ₜ[R] br₂ (α₂ c₂) (br₂ a₂ b₂) = 0 := by
        have e₁ : μ₁ (α₁ b₁) (μ₁ c₁ a₁) = μ₁ (α₁ a₁) (μ₁ b₁ c₁) :=
          (h₁.1.mul_alpha_cycle a₁ b₁ c₁).symm
        have e₂ : μ₁ (α₁ c₁) (μ₁ a₁ b₁) = μ₁ (α₁ a₁) (μ₁ b₁ c₁) :=
          h₁.1.mul_alpha_cycle c₁ a₁ b₁
        rw [e₁, e₂, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, h₂.2.1.jacobi a₂ b₂ c₂,
          TensorProduct.tmul_zero]
      have hc := transposedHom_tensor_jacobi_cross h₁ h₂ a₁ b₁ c₁ a₂ b₂ c₂
      calc _ = (br₁ (α₁ a₁) (br₁ b₁ c₁) ⊗ₜ[R] μ₂ (α₂ a₂) (μ₂ b₂ c₂) +
                br₁ (α₁ b₁) (br₁ c₁ a₁) ⊗ₜ[R] μ₂ (α₂ b₂) (μ₂ c₂ a₂) +
                br₁ (α₁ c₁) (br₁ a₁ b₁) ⊗ₜ[R] μ₂ (α₂ c₂) (μ₂ a₂ b₂)) +
              (μ₁ (α₁ a₁) (μ₁ b₁ c₁) ⊗ₜ[R] br₂ (α₂ a₂) (br₂ b₂ c₂) +
                μ₁ (α₁ b₁) (μ₁ c₁ a₁) ⊗ₜ[R] br₂ (α₂ b₂) (br₂ c₂ a₂) +
                μ₁ (α₁ c₁) (μ₁ a₁ b₁) ⊗ₜ[R] br₂ (α₂ c₂) (br₂ a₂ b₂)) +
              ((μ₁ (α₁ a₁) (br₁ b₁ c₁) ⊗ₜ[R] br₂ (α₂ a₂) (μ₂ b₂ c₂) +
                  μ₁ (α₁ b₁) (br₁ c₁ a₁) ⊗ₜ[R] br₂ (α₂ b₂) (μ₂ c₂ a₂) +
                  μ₁ (α₁ c₁) (br₁ a₁ b₁) ⊗ₜ[R] br₂ (α₂ c₂) (μ₂ a₂ b₂)) +
                (br₁ (α₁ a₁) (μ₁ b₁ c₁) ⊗ₜ[R] μ₂ (α₂ a₂) (br₂ b₂ c₂) +
                  br₁ (α₁ b₁) (μ₁ c₁ a₁) ⊗ₜ[R] μ₂ (α₂ b₂) (br₂ c₂ a₂) +
                  br₁ (α₁ c₁) (μ₁ a₁ b₁) ⊗ₜ[R] μ₂ (α₂ c₂) (br₂ a₂ b₂))) := by abel
        _ = 0 := by rw [ha, hb, hc, add_zero, add_zero]
  · intro x₁ x₂ y z hx₁ hx₂; simp only [map_add, LinearMap.add_apply, smul_add, hx₁, hx₂]; abel
  · intro x y₁ y₂ z hy₁ hy₂; simp only [map_add, smul_add, hy₁, hy₂]; abel
  · intro x y z₁ z₂ hz₁ hz₂; simp only [map_add, LinearMap.add_apply, smul_add, hz₁, hz₂]; abel
  · intro a₁ a₂ b₁ b₂ c₁ c₂
    simp only [homTensorAlpha_tmul, homTensorBracket_tmul, homTensorMul_tmul, map_add, smul_add]
    have tl₁ := h₁.transposedHomLeibniz a₁ b₁ c₁
    have tl₂ := h₂.transposedHomLeibniz a₂ b₂ c₂
    rw [two_nsmul] at tl₁ tl₂
    calc _ = ((μ₁ (α₁ c₁) (br₁ a₁ b₁) + μ₁ (α₁ c₁) (br₁ a₁ b₁)) ⊗ₜ[R] μ₂ (α₂ c₂) (μ₂ a₂ b₂)) +
          (μ₁ (α₁ c₁) (μ₁ a₁ b₁) ⊗ₜ[R] (μ₂ (α₂ c₂) (br₂ a₂ b₂) + μ₂ (α₂ c₂) (br₂ a₂ b₂))) := by
          simp only [two_nsmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
      _ = _ := by
        rw [tl₁, tl₂, h₁.1.assoc c₁ a₁ b₁, h₁.1.mul_alpha_comm_left a₁ c₁ b₁,
          h₂.1.assoc c₂ a₂ b₂, h₂.1.mul_alpha_comm_left a₂ c₂ b₂]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel

private lemma homTensor_preLie_pure
    {μ₁ ast₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ ast₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsHomPreLiePoisson μ₁ ast₁ α₁) (h₂ : IsHomPreLiePoisson μ₂ ast₂ α₂)
    (a₁ b₁ c₁ : A₁) (a₂ b₂ c₂ : A₂) :
    homAssociator (homTensorBracket μ₁ ast₁ μ₂ ast₂) (homTensorAlpha α₁ α₂)
        (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) (c₁ ⊗ₜ[R] c₂) -
      homAssociator (homTensorBracket μ₁ ast₁ μ₂ ast₂) (homTensorAlpha α₁ α₂)
        (b₁ ⊗ₜ[R] b₂) (a₁ ⊗ₜ[R] a₂) (c₁ ⊗ₜ[R] c₂) = 0 := by
  have expand : ∀ u₁ v₁ : A₁, ∀ u₂ v₂ : A₂,
      homAssociator (homTensorBracket μ₁ ast₁ μ₂ ast₂) (homTensorAlpha α₁ α₂)
          (u₁ ⊗ₜ[R] u₂) (v₁ ⊗ₜ[R] v₂) (c₁ ⊗ₜ[R] c₂) =
        homAssociator ast₁ α₁ u₁ v₁ c₁ ⊗ₜ[R] μ₂ (μ₂ u₂ v₂) (α₂ c₂) +
          μ₁ (μ₁ u₁ v₁) (α₁ c₁) ⊗ₜ[R] homAssociator ast₂ α₂ u₂ v₂ c₂ +
          (μ₁ (ast₁ u₁ v₁) (α₁ c₁) - ast₁ (α₁ u₁) (μ₁ v₁ c₁)) ⊗ₜ[R] ast₂ (μ₂ u₂ v₂) (α₂ c₂) +
          ast₁ (μ₁ u₁ v₁) (α₁ c₁) ⊗ₜ[R]
            (μ₂ (ast₂ u₂ v₂) (α₂ c₂) - ast₂ (α₂ u₂) (μ₂ v₂ c₂)) := by
    intro u₁ v₁ u₂ v₂
    simp only [homAssociator_apply, homTensorBracket_tmul, homTensorAlpha_tmul, map_add,
      LinearMap.add_apply, h₂.1.assoc u₂ v₂ c₂, h₁.1.assoc u₁ v₁ c₁, ← h₂.2.2.1 u₂ v₂ c₂,
      ← h₁.2.2.1 u₁ v₁ c₁, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
  rw [expand a₁ b₁ a₂ b₂, expand b₁ a₁ b₂ a₂]
  have e1 : homAssociator ast₁ α₁ a₁ b₁ c₁ ⊗ₜ[R] μ₂ (μ₂ a₂ b₂) (α₂ c₂) =
      homAssociator ast₁ α₁ b₁ a₁ c₁ ⊗ₜ[R] μ₂ (μ₂ b₂ a₂) (α₂ c₂) := by
    rw [h₁.2.1 a₁ b₁ c₁, h₂.1.comm a₂ b₂]
  have e2 : μ₁ (μ₁ a₁ b₁) (α₁ c₁) ⊗ₜ[R] homAssociator ast₂ α₂ a₂ b₂ c₂ =
      μ₁ (μ₁ b₁ a₁) (α₁ c₁) ⊗ₜ[R] homAssociator ast₂ α₂ b₂ a₂ c₂ := by
    rw [h₁.1.comm a₁ b₁, h₂.2.1 a₂ b₂ c₂]
  have e3 : (μ₁ (ast₁ a₁ b₁) (α₁ c₁) - ast₁ (α₁ a₁) (μ₁ b₁ c₁)) ⊗ₜ[R] ast₂ (μ₂ a₂ b₂) (α₂ c₂) -
      (μ₁ (ast₁ b₁ a₁) (α₁ c₁) - ast₁ (α₁ b₁) (μ₁ a₁ c₁)) ⊗ₜ[R] ast₂ (μ₂ b₂ a₂) (α₂ c₂) = 0 := by
    rw [h₂.1.comm b₂ a₂, ← TensorProduct.sub_tmul]
    have hsub : (μ₁ (ast₁ a₁ b₁) (α₁ c₁) - ast₁ (α₁ a₁) (μ₁ b₁ c₁)) -
        (μ₁ (ast₁ b₁ a₁) (α₁ c₁) - ast₁ (α₁ b₁) (μ₁ a₁ c₁)) = 0 := by
      rw [sub_eq_zero]; have hc := h₁.2.2.2 a₁ b₁ c₁
      calc μ₁ (ast₁ a₁ b₁) (α₁ c₁) - ast₁ (α₁ a₁) (μ₁ b₁ c₁)
          = (μ₁ (ast₁ a₁ b₁) (α₁ c₁) - μ₁ (ast₁ b₁ a₁) (α₁ c₁)) +
              μ₁ (ast₁ b₁ a₁) (α₁ c₁) - ast₁ (α₁ a₁) (μ₁ b₁ c₁) := by abel
        _ = _ := by rw [hc]; abel
    rw [hsub, TensorProduct.zero_tmul]
  have e4 : ast₁ (μ₁ a₁ b₁) (α₁ c₁) ⊗ₜ[R] (μ₂ (ast₂ a₂ b₂) (α₂ c₂) - ast₂ (α₂ a₂) (μ₂ b₂ c₂)) -
      ast₁ (μ₁ b₁ a₁) (α₁ c₁) ⊗ₜ[R]
        (μ₂ (ast₂ b₂ a₂) (α₂ c₂) - ast₂ (α₂ b₂) (μ₂ a₂ c₂)) = 0 := by
    rw [h₁.1.comm b₁ a₁, ← TensorProduct.tmul_sub]
    have hsub : (μ₂ (ast₂ a₂ b₂) (α₂ c₂) - ast₂ (α₂ a₂) (μ₂ b₂ c₂)) -
        (μ₂ (ast₂ b₂ a₂) (α₂ c₂) - ast₂ (α₂ b₂) (μ₂ a₂ c₂)) = 0 := by
      rw [sub_eq_zero]; have hc := h₂.2.2.2 a₂ b₂ c₂
      calc μ₂ (ast₂ a₂ b₂) (α₂ c₂) - ast₂ (α₂ a₂) (μ₂ b₂ c₂)
          = (μ₂ (ast₂ a₂ b₂) (α₂ c₂) - μ₂ (ast₂ b₂ a₂) (α₂ c₂)) +
              μ₂ (ast₂ b₂ a₂) (α₂ c₂) - ast₂ (α₂ a₂) (μ₂ b₂ c₂) := by abel
        _ = _ := by rw [hc]; abel
    rw [hsub, TensorProduct.tmul_zero]
  rw [e1, e2]
  calc _ = ((μ₁ (ast₁ a₁ b₁) (α₁ c₁) - ast₁ (α₁ a₁) (μ₁ b₁ c₁)) ⊗ₜ[R] ast₂ (μ₂ a₂ b₂) (α₂ c₂) -
          (μ₁ (ast₁ b₁ a₁) (α₁ c₁) - ast₁ (α₁ b₁) (μ₁ a₁ c₁)) ⊗ₜ[R] ast₂ (μ₂ b₂ a₂) (α₂ c₂)) +
        (ast₁ (μ₁ a₁ b₁) (α₁ c₁) ⊗ₜ[R] (μ₂ (ast₂ a₂ b₂) (α₂ c₂) - ast₂ (α₂ a₂) (μ₂ b₂ c₂)) -
          ast₁ (μ₁ b₁ a₁) (α₁ c₁) ⊗ₜ[R]
            (μ₂ (ast₂ b₂ a₂) (α₂ c₂) - ast₂ (α₂ b₂) (μ₂ a₂ c₂))) := by abel
    _ = 0 := by rw [e3, e4, add_zero]

/-- **Tensor product closure for Hom-pre-Lie Poisson algebras** (characteristic-free). -/
theorem IsHomPreLiePoisson.homTensor
    {μ₁ ast₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ ast₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsHomPreLiePoisson μ₁ ast₁ α₁) (h₂ : IsHomPreLiePoisson μ₂ ast₂ α₂) :
    IsHomPreLiePoisson (homTensorMul μ₁ μ₂) (homTensorBracket μ₁ ast₁ μ₂ ast₂)
      (homTensorAlpha α₁ α₂) := by
  refine ⟨h₁.1.homTensorMul h₂.1, fun x y z ↦ sub_eq_zero.mp ?_,
      tensor_rel₃ _ ?_ ?_ ?_ ?_, tensor_rel₃ _ ?_ ?_ ?_ ?_⟩
  · revert x y z; refine tensor_rel₃ _ ?_ ?_ ?_ ?_
    · intro x₁ x₂ y z hx₁ hx₂
      have h1 := hx₁; have h2 := hx₂
      simp only [homAssociator_apply, map_add, LinearMap.add_apply] at h1 h2 ⊢
      rw [show (0 : A₁ ⊗[R] A₂) = 0 + 0 from (add_zero 0).symm]
      nth_rw 1 [← h1]; nth_rw 1 [← h2]; abel
    · intro x y₁ y₂ z hy₁ hy₂
      have h1 := hy₁; have h2 := hy₂
      simp only [homAssociator_apply, map_add, LinearMap.add_apply] at h1 h2 ⊢
      rw [show (0 : A₁ ⊗[R] A₂) = 0 + 0 from (add_zero 0).symm]
      nth_rw 1 [← h1]; nth_rw 1 [← h2]; abel
    · intro x y z₁ z₂ hz₁ hz₂
      have h1 := hz₁; have h2 := hz₂
      simp only [homAssociator_apply, map_add] at h1 h2 ⊢
      rw [show (0 : A₁ ⊗[R] A₂) = 0 + 0 from (add_zero 0).symm]
      nth_rw 1 [← h1]; nth_rw 1 [← h2]; abel
    · exact fun a₁ a₂ b₁ b₂ c₁ c₂ ↦ homTensor_preLie_pure h₁ h₂ a₁ b₁ c₁ a₂ b₂ c₂
  · intro x₁ x₂ y z hx₁ hx₂; simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  · intro x y₁ y₂ z hy₁ hy₂; simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  · intro x y z₁ z₂ hz₁ hz₂; simp only [map_add, hz₁, hz₂]
  · intro a₁ a₂ b₁ b₂ c₁ c₂
    simp only [homTensorMul_tmul, homTensorBracket_tmul, homTensorAlpha_tmul, map_add,
      h₁.2.2.1 a₁ b₁ c₁, h₂.2.2.1 a₂ b₂ c₂, h₁.1.assoc a₁ b₁ c₁, h₂.1.assoc a₂ b₂ c₂]
  · intro x₁ x₂ y z hx₁ hx₂
    simp only [map_add, LinearMap.add_apply, add_sub_add_comm, hx₁, hx₂]
  · intro x y₁ y₂ z hy₁ hy₂
    simp only [map_add, LinearMap.add_apply, add_sub_add_comm, hy₁, hy₂]
  · intro x y z₁ z₂ hz₁ hz₂
    simp only [map_add, add_sub_add_comm, hz₁, hz₂]
  · intro a₁ a₂ b₁ b₂ c₁ c₂
    simp only [homTensorBracket_tmul, homTensorMul_tmul, homTensorAlpha_tmul, map_add,
      LinearMap.add_apply, h₁.1.comm b₁ a₁, h₂.1.comm b₂ a₂]
    have e₁ : (μ₁ (ast₁ a₁ b₁) (α₁ c₁) - μ₁ (ast₁ b₁ a₁) (α₁ c₁)) ⊗ₜ[R] μ₂ (μ₂ a₂ b₂) (α₂ c₂) =
        ast₁ (α₁ a₁) (μ₁ b₁ c₁) ⊗ₜ[R] μ₂ (α₂ a₂) (μ₂ b₂ c₂) -
          ast₁ (α₁ b₁) (μ₁ a₁ c₁) ⊗ₜ[R] μ₂ (α₂ b₂) (μ₂ a₂ c₂) := by
      rw [h₁.2.2.2 a₁ b₁ c₁, TensorProduct.sub_tmul, h₂.1.assoc a₂ b₂ c₂,
        h₂.1.mul_alpha_comm_left a₂ b₂ c₂]
    have e₂ : μ₁ (μ₁ a₁ b₁) (α₁ c₁) ⊗ₜ[R] (μ₂ (ast₂ a₂ b₂) (α₂ c₂) - μ₂ (ast₂ b₂ a₂) (α₂ c₂)) =
        μ₁ (α₁ a₁) (μ₁ b₁ c₁) ⊗ₜ[R] ast₂ (α₂ a₂) (μ₂ b₂ c₂) -
          μ₁ (α₁ b₁) (μ₁ a₁ c₁) ⊗ₜ[R] ast₂ (α₂ b₂) (μ₂ a₂ c₂) := by
      rw [h₂.2.2.2 a₂ b₂ c₂, TensorProduct.tmul_sub, h₁.1.assoc a₁ b₁ c₁,
        h₁.1.mul_alpha_comm_left a₁ b₁ c₁]
    rw [TensorProduct.sub_tmul] at e₁
    rw [TensorProduct.tmul_sub] at e₂
    calc _ = (μ₁ (ast₁ a₁ b₁) (α₁ c₁) ⊗ₜ[R] μ₂ (μ₂ a₂ b₂) (α₂ c₂) -
            μ₁ (ast₁ b₁ a₁) (α₁ c₁) ⊗ₜ[R] μ₂ (μ₂ a₂ b₂) (α₂ c₂)) +
          (μ₁ (μ₁ a₁ b₁) (α₁ c₁) ⊗ₜ[R] μ₂ (ast₂ a₂ b₂) (α₂ c₂) -
            μ₁ (μ₁ a₁ b₁) (α₁ c₁) ⊗ₜ[R] μ₂ (ast₂ b₂ a₂) (α₂ c₂)) := by abel
      _ = _ := by rw [e₁, e₂]; abel

end TensorProducts

/-! ### 5. Yau Twists, Derived Algebras, Non-Rigidity, and Transposed Poisson Bridges -/

section YauTwists
variable {R A A₁ A₂ : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]

/-- The *Yau twist* `α ∘₂ μ` sending `(x, y)` to `α (μ x y)`. -/
def yauTwist (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ α (μ x y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])
theorem yauTwist_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y : A) :
    yauTwist μ α x y = α (μ x y) := rfl
@[simp, grind =] theorem yauTwist_apply (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y : A) :
    yauTwist μ α x y = α (μ x y) := rfl
@[simp, grind =] theorem yauTwist_id (μ : A →ₗ[R] A →ₗ[R] A) :
    yauTwist μ LinearMap.id = μ := by ext x y; rfl

/-- Functoriality of Hom-algebra morphisms under Yau twisting by commuting endomorphisms. -/
theorem IsHomAlgHom.yauTwist {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ β₁ : Module.End R A₁}
    {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ β₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomAlgHom μ₁ α₁ μ₂ α₂ f) (hβ : f ∘ₗ β₁ = β₂ ∘ₗ f) :
    IsHomAlgHom (yauTwist μ₁ β₁) (α₁ ∘ₗ β₁) (yauTwist μ₂ β₂) (α₂ ∘ₗ β₂) f := by
  have hβ' : ∀ u : A₁, f (β₁ u) = β₂ (f u) := fun u ↦ LinearMap.congr_fun hβ u
  refine ⟨?_, fun x y ↦ ?_⟩
  · ext x; simp only [LinearMap.comp_apply, hf.map_alpha, hβ']
  · simp only [yauTwist_apply, hβ', hf.map_mul]

/-- Functoriality of Hom-pair morphisms under Yau twisting by commuting endomorphisms. -/
theorem IsHomPairHom.yauTwist {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ β₁ : Module.End R A₁}
    {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ β₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) (hβ : f ∘ₗ β₁ = β₂ ∘ₗ f) :
    IsHomPairHom (yauTwist μ₁ β₁) (yauTwist br₁ β₁) (α₁ ∘ₗ β₁)
      (yauTwist μ₂ β₂) (yauTwist br₂ β₂) (α₂ ∘ₗ β₂) f :=
  ⟨(hf.isHomAlgHom_left.yauTwist hβ).1,
    (hf.isHomAlgHom_left.yauTwist hβ).2,
    (hf.isHomAlgHom_right.yauTwist hβ).2⟩

/-- **Yau twist of a transposed Poisson algebra**: twisting `(μ, br, id)` by a morphism `α`
yields a transposed Hom-Poisson algebra `(yauTwist μ α, yauTwist br α, α)`. -/
theorem IsTransposedHomPoisson.yauTwist_of_id {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsTransposedHomPoisson μ br LinearMap.id)
    (hα : IsHomPairHom μ br LinearMap.id μ br LinearMap.id α) :
    IsTransposedHomPoisson (yauTwist μ α) (yauTwist br α) α := by
  refine ⟨⟨fun x y ↦ by simp only [yauTwist_apply, h.1.comm x y],
      fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · simp only [yauTwist_apply]
    rw [← hα.map_mul (μ x y) z, ← hα.map_mul x (μ y z)]
    simpa using congrArg (α ∘ₗ α) (h.1.assoc x y z)
  · simp only [yauTwist_apply, h.2.1.skew x y, map_neg]
  · have hj := congrArg (α ∘ₗ α) (h.2.1.jacobi x y z)
    simp only [LinearMap.comp_apply, map_add, map_zero, LinearMap.id_apply] at hj
    simp only [yauTwist_apply, ← hα.map_br]; exact hj
  · have htl := congrArg (α ∘ₗ α) (h.2.2 x y z)
    simp only [LinearMap.comp_apply, map_nsmul, map_add, LinearMap.id_apply] at htl
    simp only [yauTwist_apply, ← hα.map_mul, ← hα.map_br]; exact htl

private lemma IsCommHomAssociative.yauTwist_morphism {μ : A →ₗ[R] A →ₗ[R] A}
    {α α' : Module.End R A} (hμ : IsCommHomAssociative μ α)
    (hα' : IsHomAlgHom μ α μ α α') :
    IsCommHomAssociative (yauTwist μ α') (α ∘ₗ α') := by
  refine ⟨fun x y ↦ by simp only [yauTwist_apply, hμ.comm x y], fun x y z ↦ ?_⟩
  simp only [yauTwist_apply, LinearMap.comp_apply]
  rw [hα'.map_mul x y, hμ.assoc, ← hα'.map_alpha x, ← hα'.map_mul y z]

private lemma IsHomPreLie.yauTwist_morphism {ast : A →ₗ[R] A →ₗ[R] A}
    {α α' : Module.End R A} (hast : IsHomPreLie ast α)
    (hα' : IsHomAlgHom ast α ast α α') :
    IsHomPreLie (yauTwist ast α') (α ∘ₗ α') := by
  intro x y z
  have hp := congrArg α' (hast (α' x) (α' y) (α' z))
  simp only [homAssociator_apply, map_sub] at hp
  simp only [homAssociator_apply, yauTwist_apply, LinearMap.comp_apply]
  rw [hα'.map_mul x y, hα'.map_mul y x, hα'.map_mul y z, hα'.map_mul x z]
  exact hp

/-- **Morphism-induced twist of a Hom-pre-Lie Poisson algebra**. -/
theorem IsHomPreLiePoisson.twist_morphism {μ ast : A →ₗ[R] A →ₗ[R] A}
    {α α' : Module.End R A} (h : IsHomPreLiePoisson μ ast α)
    (hα' : IsHomPairHom μ ast α μ ast α α') :
    IsHomPreLiePoisson (yauTwist μ α') (yauTwist ast α') (α ∘ₗ α') := by
  refine ⟨h.1.yauTwist_morphism hα'.isHomAlgHom_left,
      h.2.1.yauTwist_morphism hα'.isHomAlgHom_right, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have hc := congrArg α' (h.2.2.1 (α' x) (α' y) (α' z))
    simp only [yauTwist_apply, LinearMap.comp_apply]
    rw [hα'.map_mul x y, hα'.map_br y z]; exact hc
  · have hc := congrArg α' (h.2.2.2 (α' x) (α' y) (α' z))
    simp only [map_sub] at hc
    simp only [yauTwist_apply, LinearMap.comp_apply]
    rw [hα'.map_br x y, hα'.map_br y x, hα'.map_mul y z, hα'.map_mul x z]
    exact hc

/-- **Yau twist of a pre-Lie Poisson algebra** by a morphism `α`. -/
theorem IsHomPreLiePoisson.yauTwist_of_id {μ ast : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsHomPreLiePoisson μ ast LinearMap.id)
    (hα : IsHomPairHom μ ast LinearMap.id μ ast LinearMap.id α) :
    IsHomPreLiePoisson (yauTwist μ α) (yauTwist ast α) α := by
  simpa using h.twist_morphism hα

private lemma isHomPairHom_pow_self {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hμ : IsMultiplicativeHomAlg μ α) (hast : IsMultiplicativeHomAlg ast α) (k : ℕ) :
    IsHomPairHom μ ast α μ ast α (α ^ k) := by
  induction k with
  | zero => exact isHomPairHom_id μ ast α
  | succ k ih =>
    have hpow : α ^ (k + 1) = α ∘ₗ (α ^ k) := by rw [pow_succ']; rfl
    rw [hpow]; exact IsHomPairHom.comp ⟨rfl, hμ, hast⟩ ih

/-- **Derived Hom-pre-Lie Poisson algebra of type 1** (for all `n : ℕ`). -/
theorem IsHomPreLiePoisson.derivedType1 {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomPreLiePoisson μ ast α) (hμ : IsMultiplicativeHomAlg μ α)
    (hast : IsMultiplicativeHomAlg ast α) (n : ℕ) :
    IsHomPreLiePoisson (yauTwist μ (α ^ n)) (yauTwist ast (α ^ n)) (α ^ (n + 1)) := by
  have hpow : α ∘ₗ (α ^ n) = α ^ (n + 1) := by rw [pow_succ']; rfl
  rw [← hpow]; exact h.twist_morphism (isHomPairHom_pow_self hμ hast n)

/-- **Derived Hom-pre-Lie Poisson algebra of type 2** (for all `n : ℕ`). -/
theorem IsHomPreLiePoisson.derivedType2 {μ ast : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomPreLiePoisson μ ast α) (hμ : IsMultiplicativeHomAlg μ α)
    (hast : IsMultiplicativeHomAlg ast α) (n : ℕ) :
    IsHomPreLiePoisson (yauTwist μ (α ^ (2 ^ n - 1))) (yauTwist ast (α ^ (2 ^ n - 1)))
      (α ^ (2 ^ n)) := by
  have hpow : α ∘ₗ (α ^ (2 ^ n - 1)) = α ^ (2 ^ n) := by
    have hs : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
    conv_rhs => rw [← hs, pow_succ']
    rfl
  rw [← hpow]; exact h.twist_morphism (isHomPairHom_pow_self hμ hast (2 ^ n - 1))

/-- `(μ, br)` is *rigid* if every Yau twist by a morphism `α` of `(μ, br, LinearMap.id)` is
either trivial (`yauTwist μ α = 0 ∧ yauTwist br α = 0`) or isomorphic to `(μ, br)`. -/
def IsRigid (μ br : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ α : Module.End R A, IsHomPairHom μ br LinearMap.id μ br LinearMap.id α →
    (yauTwist μ α = 0 ∧ yauTwist br α = 0) ∨
      ∃ e : A ≃ₗ[R] A,
        IsHomPairHom (yauTwist μ α) (yauTwist br α) LinearMap.id μ br LinearMap.id e.toLinearMap
theorem isRigid_def (μ br : A →ₗ[R] A →ₗ[R] A) :
    IsRigid μ br =
      ∀ α : Module.End R A, IsHomPairHom μ br LinearMap.id μ br LinearMap.id α →
        (yauTwist μ α = 0 ∧ yauTwist br α = 0) ∨
          ∃ e : A ≃ₗ[R] A,
            IsHomPairHom (yauTwist μ α) (yauTwist br α) LinearMap.id μ br LinearMap.id
              e.toLinearMap := rfl
@[simp, grind =] theorem isRigid_iff {μ br : A →ₗ[R] A →ₗ[R] A} :
    IsRigid μ br ↔
      ∀ α : Module.End R A, IsHomPairHom μ br LinearMap.id μ br LinearMap.id α →
        (yauTwist μ α = 0 ∧ yauTwist br α = 0) ∨
          ∃ e : A ≃ₗ[R] A,
            IsHomPairHom (yauTwist μ α) (yauTwist br α) LinearMap.id μ br LinearMap.id
              e.toLinearMap := Iff.rfl

/-- **Non-rigidity criterion**: if a morphism twist `yauTwist μ α` fails associativity or
`yauTwist br α` fails `IsLieBracket`, then `(μ, br)` is not rigid. -/
theorem not_isRigid_of_yauTwist {μ br : A →ₗ[R] A →ₗ[R] A}
    (hμ : IsAssociative μ) (hbr : IsLieBracket br) {α : Module.End R A}
    (hα : IsHomPairHom μ br LinearMap.id μ br LinearMap.id α)
    (hne : ¬ IsAssociative (yauTwist μ α) ∨ ¬ IsLieBracket (yauTwist br α)) :
    ¬ IsRigid μ br := by
  intro hrig
  rcases hrig α hα with ⟨h0μ, h0br⟩ | ⟨e, he⟩
  · rcases hne with hna | hnl
    · exact hna fun x y z ↦ by simp [h0μ]
    · exact hnl ⟨fun x ↦ by simp [h0br], fun x y z ↦ by simp [cyclicSum_apply, h0br]⟩
  · have hm : ∀ x y : A, e (yauTwist μ α x y) = μ (e x) (e y) := fun x y ↦ he.map_mul x y
    have hb : ∀ x y : A, e (yauTwist br α x y) = br (e x) (e y) := fun x y ↦ he.map_br x y
    rcases hne with hna | hnl
    · exact hna fun x y z ↦ e.injective (by simp only [hm, hμ (e x) (e y) (e z)])
    · refine hnl ⟨fun x ↦ e.injective ?_, fun x y z ↦ e.injective ?_⟩
      · simp only [hb, hbr.1 (e x), map_zero]
      · have hj := hbr.2 (e x) (e y) (e z)
        simp only [cyclicSum_apply] at hj ⊢
        simp only [map_add, hb, hj, map_zero]
end YauTwists

section TransposedPoissonBridges
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Every transposed Poisson bracket on `A` defines a transposed Hom-Poisson algebra with
`α = LinearMap.id`. -/
theorem IsTransposedPoissonBracket.isTransposedHomPoisson_id {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsTransposedPoissonBracket) :
    IsTransposedHomPoisson (LinearMap.mul R A) B LinearMap.id :=
  ⟨⟨fun x y ↦ mul_comm x y, fun x y z ↦ mul_assoc x y z⟩, hB.isLieBracket.isHomLieBracket_id, hB.2⟩

/-- When `2` is invertible in `R`, `IsTransposedHomPoisson (LinearMap.mul R A) B LinearMap.id`
coincides with `B.IsTransposedPoissonBracket`. -/
theorem isTransposedHomPoisson_id_iff [Invertible (2 : R)] (B : A →ₗ[R] A →ₗ[R] A) :
    IsTransposedHomPoisson (LinearMap.mul R A) B LinearMap.id ↔ B.IsTransposedPoissonBracket :=
  ⟨fun ⟨_, hLie, hTL⟩ ↦ ⟨isHomLieBracket_id_iff.mp hLie, hTL⟩,
    IsTransposedPoissonBracket.isTransposedHomPoisson_id⟩

/-- Twisting a transposed Poisson algebra `(A, B)` by left multiplication `LinearMap.mulLeft R h`
yields a transposed Hom-Poisson algebra when `2` is invertible in `R`. -/
theorem IsTransposedPoissonBracket.isTransposedHomPoisson_mulLeft [Invertible (2 : R)]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsTransposedPoissonBracket) (h : A) :
    IsTransposedHomPoisson (LinearMap.mul R A) B (LinearMap.mulLeft R h) := by
  refine ⟨⟨fun x y ↦ mul_comm x y, fun x y z ↦ ?_⟩,
      ⟨fun x y ↦ hB.skew x y, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · simp only [LinearMap.mul_apply', LinearMap.mulLeft_apply]
    rw [mul_left_comm (x * y) h z, mul_assoc h x (y * z), mul_assoc x y z]
  · simp only [cyclicSum_apply, LinearMap.mulLeft_apply]
    exact hB.homLie_jacobi h x y z
  · simp only [LinearMap.mul_apply', LinearMap.mulLeft_apply]
    have hm := hB.mixed_mul_bracket x y z h
    rw [mul_comm x z, mul_comm y h, mul_comm x h, mul_comm y z, mul_comm z h] at hm
    exact hm.symm
end TransposedPoissonBridges

/-! ### 6. Nontrivial Separation Witnesses over `[CommRing R] [Nontrivial R]` -/

section SeparationWitnesses
variable (R : Type*) [CommRing R]

/-- Commutative multiplication on `Fin 3 → R` with `e₀ · e₀ = e₀`, `e₁ · e₁ = e₂`,
`e₁ · e₂ = e₂ · e₁ = e₁`. -/
def commNonAssocHomMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => x 0 * y 0 | 1 => x 1 * y 2 + x 2 * y 1 | 2 => x 1 * y 1
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring
theorem commNonAssocHomMul_def (x y : Fin 3 → R) :
    commNonAssocHomMul R x y = fun i ↦ match i with
      | 0 => x 0 * y 0 | 1 => x 1 * y 2 + x 2 * y 1 | 2 => x 1 * y 1 := rfl
@[simp, grind =] theorem commNonAssocHomMul_apply (x y : Fin 3 → R) (i : Fin 3) :
    commNonAssocHomMul R x y i = match i with
      | 0 => x 0 * y 0 | 1 => x 1 * y 2 + x 2 * y 1 | 2 => x 1 * y 1 := rfl

/-- Twisting projection `x ↦ (x 0, 0, 0)` on `Fin 3 → R`. -/
def commNonAssocHomAlpha : Module.End R (Fin 3 → R) where
  toFun x i := match i with | 0 => x 0 | 1 => 0 | 2 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem commNonAssocHomAlpha_def (x : Fin 3 → R) :
    commNonAssocHomAlpha R x = fun i ↦ match i with | 0 => x 0 | 1 => 0 | 2 => 0 := rfl
@[simp, grind =] theorem commNonAssocHomAlpha_apply (x : Fin 3 → R) (i : Fin 3) :
    commNonAssocHomAlpha R x i = match i with | 0 => x 0 | 1 => 0 | 2 => 0 := rfl

/-- `(commNonAssocHomMul R, commNonAssocHomAlpha R)` is commutative Hom-associative. -/
theorem isCommHomAssociative_commNonAssocHom :
    IsCommHomAssociative (commNonAssocHomMul R) (commNonAssocHomAlpha R) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp [mul_assoc]

/-- Over `[Nontrivial R]`, `commNonAssocHomAlpha R ≠ LinearMap.id` and `commNonAssocHomMul R`
is non-associative. -/
theorem commNonAssocHom_separation [Nontrivial R] :
    commNonAssocHomAlpha R ≠ LinearMap.id ∧ ¬ IsAssociative (commNonAssocHomMul R) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun (LinearMap.congr_fun h (fun i ↦ if i = 1 then 1 else 0)) 1
    simp at h1
  · have ha := congrFun (h (fun i ↦ if i = 1 then 1 else 0)
      (fun i ↦ if i = 1 then 1 else 0) (fun i ↦ if i = 2 then 1 else 0)) 2
    simp at ha

/-- Dual-number multiplication `(x₀, x₁) · (y₀, y₁) = (x₀ y₀, x₀ y₁ + x₁ y₀)` on `Fin 2 → R`. -/
def dualNumMul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => x 0 * y 0 | 1 => x 0 * y 1 + x 1 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring
theorem dualNumMul_def (x y : Fin 2 → R) :
    dualNumMul R x y = fun i ↦ match i with
      | 0 => x 0 * y 0 | 1 => x 0 * y 1 + x 1 * y 0 := rfl
@[simp, grind =] theorem dualNumMul_apply (x y : Fin 2 → R) (i : Fin 2) :
    dualNumMul R x y i = match i with | 0 => x 0 * y 0 | 1 => x 0 * y 1 + x 1 * y 0 := rfl

/-- Grading derivation `(x₀, x₁) ↦ (0, x₁)` on `Fin 2 → R`. -/
def dualNumDeriv : Module.End R (Fin 2 → R) where
  toFun x i := match i with | 0 => 0 | 1 => x 1
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem dualNumDeriv_def (x : Fin 2 → R) :
    dualNumDeriv R x = fun i ↦ match i with | 0 => 0 | 1 => x 1 := rfl
@[simp, grind =] theorem dualNumDeriv_apply (x : Fin 2 → R) (i : Fin 2) :
    dualNumDeriv R x i = match i with | 0 => 0 | 1 => x 1 := rfl

/-- Wronskian bracket `homWronskianBracket (dualNumMul R) (dualNumDeriv R)` on `Fin 2 → R`. -/
def dualNumBracket : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  homWronskianBracket (dualNumMul R) (dualNumDeriv R)
theorem dualNumBracket_def :
    dualNumBracket R = homWronskianBracket (dualNumMul R) (dualNumDeriv R) := rfl
@[simp, grind =] theorem dualNumBracket_apply (x y : Fin 2 → R) (i : Fin 2) :
    dualNumBracket R x y i = match i with | 0 => 0 | 1 => x 0 * y 1 - x 1 * y 0 := by
  fin_cases i <;> simp [dualNumBracket]

/-- `(dualNumMul R, dualNumBracket R, -LinearMap.id)` is a transposed Hom-Poisson algebra. -/
theorem isTransposedHomPoisson_dualNum :
    IsTransposedHomPoisson (dualNumMul R) (dualNumBracket R) (-LinearMap.id) := by
  have hμ : IsCommHomAssociative (dualNumMul R) (-LinearMap.id) :=
    ⟨fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
      fun x y z ↦ by ext i; fin_cases i <;> simp <;> ring⟩
  have hD : IsHomDerivation (dualNumMul R) (-LinearMap.id) (dualNumDeriv R) :=
    ⟨by ext x i; fin_cases i <;> simp,
      fun x y ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)⟩
  exact hμ.isTransposedHomPoisson_homWronskianBracket hD

/-- When `[Nontrivial R]` and `[Invertible (2 : R)]`, `-LinearMap.id ≠ LinearMap.id` and
`(dualNumMul R, dualNumBracket R, -LinearMap.id)` fails `IsHomPoisson`. -/
theorem dualNum_not_isHomPoisson [Nontrivial R] [Invertible (2 : R)] :
    (-LinearMap.id : Module.End R (Fin 2 → R)) ≠ LinearMap.id ∧
      ¬ IsHomPoisson (dualNumMul R) (dualNumBracket R) (-LinearMap.id) := by
  refine ⟨fun h ↦ ?_, fun hP ↦ ?_⟩
  · have h0 := congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) 0
    simp only [LinearMap.neg_apply, LinearMap.id_apply, Pi.neg_apply] at h0
    have h2 : (2 : ℕ) • (1 : R) = 0 := by
      rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.mpr h0.symm
    exact one_ne_zero (eq_zero_of_two_nsmul_eq_zero R h2)
  · have h0 := ((isHomPoisson_and_isTransposedHomPoisson_iff _ _ _).mp
      ⟨hP, isTransposedHomPoisson_dualNum R⟩).2.2
    have hval := congrFun (h0 (fun i ↦ if i = 0 then (1 : R) else 0)
      (fun i ↦ if i = 0 then (1 : R) else 0) (fun i ↦ if i = 1 then (1 : R) else 0)).1 1
    simp at hval

/-- Commutative multiplication `(x₀, x₁) · (y₀, y₁) = (0, x₀ y₀)` on `Fin 2 → R`. -/
def nonMultPreLieMul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => x 0 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring) }
  map_add' _ _ := by ext y i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' _ _ := by ext y i; fin_cases i <;> first | (simp; done) | (simp; ring)
theorem nonMultPreLieMul_def (x y : Fin 2 → R) :
    nonMultPreLieMul R x y = fun i ↦ match i with | 0 => 0 | 1 => x 0 * y 0 := rfl
@[simp, grind =] theorem nonMultPreLieMul_apply (x y : Fin 2 → R) (i : Fin 2) :
    nonMultPreLieMul R x y i = match i with | 0 => 0 | 1 => x 0 * y 0 := rfl

/-- Hom-pre-Lie multiplication `(x₀, x₁) * (y₀, y₁) = (x₀ y₀, x₀ y₁)` on `Fin 2 → R`. -/
def nonMultPreLieAst : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => x 0 * y 0 | 1 => x 0 * y 1
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring
theorem nonMultPreLieAst_def (x y : Fin 2 → R) :
    nonMultPreLieAst R x y = fun i ↦ match i with
      | 0 => x 0 * y 0 | 1 => x 0 * y 1 := rfl
@[simp, grind =] theorem nonMultPreLieAst_apply (x y : Fin 2 → R) (i : Fin 2) :
    nonMultPreLieAst R x y i = match i with | 0 => x 0 * y 0 | 1 => x 0 * y 1 := rfl

/-- Projection endomorphism `(x₀, x₁) ↦ (0, x₁)` on `Fin 2 → R`. -/
def nonMultPreLieAlpha : Module.End R (Fin 2 → R) where
  toFun x i := match i with | 0 => 0 | 1 => x 1
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem nonMultPreLieAlpha_def (x : Fin 2 → R) :
    nonMultPreLieAlpha R x = fun i ↦ match i with | 0 => 0 | 1 => x 1 := rfl
@[simp, grind =] theorem nonMultPreLieAlpha_apply (x : Fin 2 → R) (i : Fin 2) :
    nonMultPreLieAlpha R x i = match i with | 0 => 0 | 1 => x 1 := rfl

/-- `(nonMultPreLieMul R, nonMultPreLieAst R, nonMultPreLieAlpha R)` is a Hom-pre-Lie Poisson
algebra. -/
theorem isHomPreLiePoisson_nonMultPreLie :
    IsHomPreLiePoisson (nonMultPreLieMul R) (nonMultPreLieAst R) (nonMultPreLieAlpha R) := by
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;>
      first | (simp [homAssociator_apply]; done) | (simp [homAssociator_apply]; ring)
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-- Over `[Nontrivial R]`, `nonMultPreLieAlpha R` fails multiplicativity for both operations. -/
theorem nonMultPreLie_not_multiplicative [Nontrivial R] :
    ¬ IsMultiplicativeHomAlg (nonMultPreLieMul R) (nonMultPreLieAlpha R) ∧
      ¬ IsMultiplicativeHomAlg (nonMultPreLieAst R) (nonMultPreLieAlpha R) := by
  refine ⟨fun hm ↦ ?_, fun ha ↦ ?_⟩
  · have h1 := congrFun (hm (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 0 then 1 else 0)) 1
    simp at h1
  · have h1 := congrFun (ha (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 1 then 1 else 0)) 1
    simp at h1

end SeparationWitnesses

end LinearMap
