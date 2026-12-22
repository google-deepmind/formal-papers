module

public import PaperLib.Algebra.HomAlgebra.Representation

import Mathlib.Tactic.FinCases

/-!
# O-Operators and Rota--Baxter Operators on Hom-Algebras

Coordinate-free theory of $\mathcal{O}$-operators and weight-zero Rota--Baxter operators on
commutative Hom-associative, Hom-Lie, and transposed Hom-Poisson algebras over arbitrary
commutative base rings `R` (without assuming `2` is invertible or finite dimensionality).

## Main declarations

- `LinearMap.IsHomAssocOOperator`, `LinearMap.IsHomLieOOperator`,
  `LinearMap.IsTransposedHomPoissonOOperator`, `LinearMap.IsHomLieRotaBaxter`,
  `LinearMap.IsTransposedHomPoissonRotaBaxter`: $\mathcal{O}$-operator and Rota--Baxter
  predicates with `_def`, `@[simp, grind =] _iff`, component projections, and zero lemmas.
- `LinearMap.homAssocOOperatorMul`, `LinearMap.homLieOOperatorMul`: induced commutative
  Hom-associative and Hom-pre-Lie operations on `V`.
- `LinearMap.IsHomAssocOOperator.isCommHomAssociative`,
  `LinearMap.IsHomAssocOOperator.isHomAlgHom`, `LinearMap.IsHomLieOOperator.isHomPreLie`,
  `LinearMap.IsHomLieOOperator.isHomAlgHom_commBracket`,
  `LinearMap.IsTransposedHomPoissonOOperator.isTransposedHomPoisson`,
  `LinearMap.IsTransposedHomPoissonOOperator.isHomPairHom`,
  `LinearMap.IsHomPairHom.isHomSubalgebra_range`,
  `LinearMap.IsTransposedHomPoissonOOperator.isHomSubalgebra_range`: induced structures and
  morphism theorems.
- `LinearMap.IsHomLieOOperator.ker_invariant`,
  `LinearMap.IsTransposedHomPoissonOOperator.isHomIdeal_ker`, `LinearMap.rangeMul`,
  `LinearMap.rangeBr`, `LinearMap.rangeAlpha`, `LinearMap.IsHomPairHom.subtype_range`,
  `LinearMap.IsTransposedHomPoisson.isHomSubalgebra`,
  `LinearMap.IsTransposedHomPoissonOOperator.isTransposedHomPoisson_range`,
  `LinearMap.rangeOOpPreLie`, `LinearMap.rangeOOpPreLie_rangeRestrict`,
  `LinearMap.eq_rangeOOpPreLie_of_rangeRestrict`, `LinearMap.existsUnique_rangeOOpPreLie`,
  `LinearMap.IsHomLieOOperator.isHomPreLie_rangeOOpPreLie`,
  `LinearMap.IsHomLieOOperator.commBracket_rangeOOpPreLie`,
  `LinearMap.IsTransposedHomPoissonOOperator.isHomPairHom_rangeRestrict`: kernel invariance and
  well-defined induced structures on `LinearMap.range T`.
- `LinearMap.IsHomLieBracket.isHomLieRep_regular`, `LinearMap.IsHomLieRotaBaxter.isHomPreLie`,
  `LinearMap.IsHomLieRotaBaxter.isHomAlgHom_commBracket`,
  `LinearMap.IsTransposedHomPoissonRotaBaxter.isTransposedHomPoisson`,
  `LinearMap.IsTransposedHomPoissonRotaBaxter.isHomPairHom`,
  `LinearMap.IsTransposedHomPoissonRotaBaxter.isHomSubalgebra_range`,
  `LinearMap.IsTransposedHomPoissonRotaBaxter.isTransposedHomPoisson_range`: Rota--Baxter
  specializations for multiplicative algebras.
- `LinearMap.truncPolyMul`, `LinearMap.truncPolyBr`, `LinearMap.truncPolyAlpha`,
  `LinearMap.truncPolyRB`, `LinearMap.isTransposedHomPoisson_truncPoly`,
  `LinearMap.isTransposedHomPoissonRotaBaxter_truncPoly`,
  `LinearMap.isTransposedHomPoisson_truncPoly_induced`,
  `LinearMap.not_isHomPreLiePoisson_truncPoly_induced`, `LinearMap.truncPoly_nontrivial`,
  `LinearMap.not_isHomAssocOOperator_id`: nontrivial positive and negative witnesses.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras
  and bialgebras*, arXiv:2106.03277 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

/-! ### 1. O-Operator and Rota--Baxter Operator Predicates -/

section OOperatorPreds
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

section HomAssocOOp
/-- An `R`-linear map `T : V →ₗ[R] A` is an *$\mathcal{O}$-operator* on a commutative
Hom-associative algebra `(μ, α)` with respect to `(s, β)` if `α ∘ₗ T = T ∘ₗ β` and
`μ (T u) (T v) = T (s (T u) v + s (T v) u)` for all `u, v : V`. -/
def IsHomAssocOOperator (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s : A →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] A) : Prop :=
  α ∘ₗ T = T ∘ₗ β ∧ ∀ u v : V, μ (T u) (T v) = T (s (T u) v + s (T v) u)

theorem isHomAssocOOperator_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s : A →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] A) :
    IsHomAssocOOperator μ α s β T =
      (α ∘ₗ T = T ∘ₗ β ∧ ∀ u v : V, μ (T u) (T v) = T (s (T u) v + s (T v) u)) := rfl

@[simp, grind =] theorem isHomAssocOOperator_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A} :
    IsHomAssocOOperator μ α s β T ↔
      α ∘ₗ T = T ∘ₗ β ∧ ∀ u v : V, μ (T u) (T v) = T (s (T u) v + s (T v) u) := Iff.rfl

/-- The zero linear map is an $\mathcal{O}$-operator on `(μ, α)`. -/
theorem isHomAssocOOperator_zero (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsHomAssocOOperator μ α s β (0 : V →ₗ[R] A) :=
  ⟨by ext; simp, fun _ _ ↦ by simp⟩

variable {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s : A →ₗ[R] Module.End R V}
  {β : Module.End R V} {T : V →ₗ[R] A}
/-- Equivariance `α ∘ₗ T = T ∘ₗ β` of an associative $\mathcal{O}$-operator. -/
theorem IsHomAssocOOperator.equivariant (hT : IsHomAssocOOperator μ α s β T) :
    α ∘ₗ T = T ∘ₗ β := hT.1

/-- Elementwise equivariance `α (T u) = T (β u)` of an associative $\mathcal{O}$-operator. -/
theorem IsHomAssocOOperator.alpha_apply (hT : IsHomAssocOOperator μ α s β T) (u : V) :
    α (T u) = T (β u) := LinearMap.congr_fun hT.1 u

/-- Defining multiplication identity for an associative $\mathcal{O}$-operator. -/
theorem IsHomAssocOOperator.mul_apply (hT : IsHomAssocOOperator μ α s β T) (u v : V) :
    μ (T u) (T v) = T (s (T u) v + s (T v) u) := hT.2 u v
end HomAssocOOp

section HomLieOOp
/-- An `R`-linear map `T : V →ₗ[R] A` is an *$\mathcal{O}$-operator* on a Hom-Lie algebra
`(br, α)` with respect to `(ρ, β)` if `α ∘ₗ T = T ∘ₗ β` and
`br (T u) (T v) = T (ρ (T u) v - ρ (T v) u)` for all `u, v : V`. -/
def IsHomLieOOperator (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] A) : Prop :=
  α ∘ₗ T = T ∘ₗ β ∧ ∀ u v : V, br (T u) (T v) = T (ρ (T u) v - ρ (T v) u)

theorem isHomLieOOperator_def (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] A) :
    IsHomLieOOperator br α ρ β T =
      (α ∘ₗ T = T ∘ₗ β ∧ ∀ u v : V, br (T u) (T v) = T (ρ (T u) v - ρ (T v) u)) := rfl

@[simp, grind =] theorem isHomLieOOperator_iff {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A} :
    IsHomLieOOperator br α ρ β T ↔
      α ∘ₗ T = T ∘ₗ β ∧ ∀ u v : V, br (T u) (T v) = T (ρ (T u) v - ρ (T v) u) := Iff.rfl

/-- The zero linear map is an $\mathcal{O}$-operator on `(br, α)`. -/
theorem isHomLieOOperator_zero (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsHomLieOOperator br α ρ β (0 : V →ₗ[R] A) :=
  ⟨by ext; simp, fun _ _ ↦ by simp⟩

variable {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {ρ : A →ₗ[R] Module.End R V}
  {β : Module.End R V} {T : V →ₗ[R] A}
/-- Equivariance `α ∘ₗ T = T ∘ₗ β` of a Hom-Lie $\mathcal{O}$-operator. -/
theorem IsHomLieOOperator.equivariant (hT : IsHomLieOOperator br α ρ β T) :
    α ∘ₗ T = T ∘ₗ β := hT.1

/-- Elementwise equivariance `α (T u) = T (β u)` of a Hom-Lie $\mathcal{O}$-operator. -/
theorem IsHomLieOOperator.alpha_apply (hT : IsHomLieOOperator br α ρ β T) (u : V) :
    α (T u) = T (β u) := LinearMap.congr_fun hT.1 u

/-- Defining bracket identity for a Hom-Lie $\mathcal{O}$-operator. -/
theorem IsHomLieOOperator.br_apply (hT : IsHomLieOOperator br α ρ β T) (u v : V) :
    br (T u) (T v) = T (ρ (T u) v - ρ (T v) u) := hT.2 u v
end HomLieOOp

section TransposedHomPoissonOOp
/-- An `R`-linear map `T : V →ₗ[R] A` is an *$\mathcal{O}$-operator* on `(μ, br, α)` with respect
to `(s, ρ, β)` if it is simultaneously an $\mathcal{O}$-operator for `(μ, α, s, β)` and for
`(br, α, ρ, β)`. -/
def IsTransposedHomPoissonOOperator (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] A) : Prop :=
  IsHomAssocOOperator μ α s β T ∧ IsHomLieOOperator br α ρ β T

theorem isTransposedHomPoissonOOperator_def (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] A) :
    IsTransposedHomPoissonOOperator μ br α s ρ β T =
      (IsHomAssocOOperator μ α s β T ∧ IsHomLieOOperator br α ρ β T) := rfl

@[simp, grind =] theorem isTransposedHomPoissonOOperator_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A} :
    IsTransposedHomPoissonOOperator μ br α s ρ β T ↔
      IsHomAssocOOperator μ α s β T ∧ IsHomLieOOperator br α ρ β T := Iff.rfl

/-- The zero linear map is a transposed Hom-Poisson $\mathcal{O}$-operator. -/
theorem isTransposedHomPoissonOOperator_zero (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsTransposedHomPoissonOOperator μ br α s ρ β (0 : V →ₗ[R] A) :=
  ⟨isHomAssocOOperator_zero μ α s β, isHomLieOOperator_zero br α ρ β⟩

variable {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
  {β : Module.End R V} {T : V →ₗ[R] A}
/-- Commutative Hom-associative $\mathcal{O}$-operator projection. -/
theorem IsTransposedHomPoissonOOperator.isHomAssocOOperator
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) :
    IsHomAssocOOperator μ α s β T := hT.1

/-- Hom-Lie $\mathcal{O}$-operator projection. -/
theorem IsTransposedHomPoissonOOperator.isHomLieOOperator
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) :
    IsHomLieOOperator br α ρ β T := hT.2

/-- Equivariance `α ∘ₗ T = T ∘ₗ β` of a transposed Hom-Poisson $\mathcal{O}$-operator. -/
theorem IsTransposedHomPoissonOOperator.equivariant
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) :
    α ∘ₗ T = T ∘ₗ β := hT.1.equivariant

/-- Elementwise equivariance `α (T u) = T (β u)`. -/
theorem IsTransposedHomPoissonOOperator.alpha_apply
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) (u : V) :
    α (T u) = T (β u) := hT.1.alpha_apply u

/-- Multiplication identity for a transposed Hom-Poisson $\mathcal{O}$-operator. -/
theorem IsTransposedHomPoissonOOperator.mul_apply
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) (u v : V) :
    μ (T u) (T v) = T (s (T u) v + s (T v) u) := hT.1.mul_apply u v

/-- Bracket identity for a transposed Hom-Poisson $\mathcal{O}$-operator. -/
theorem IsTransposedHomPoissonOOperator.br_apply
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) (u v : V) :
    br (T u) (T v) = T (ρ (T u) v - ρ (T v) u) := hT.2.br_apply u v
end TransposedHomPoissonOOp
end OOperatorPreds

section RotaBaxterPreds
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- `RB : Module.End R A` is a weight-zero *Rota--Baxter operator* on `(br, α)` if it is an
$\mathcal{O}$-operator with respect to the left adjoint action `leftAction br`. -/
def IsHomLieRotaBaxter (br : A →ₗ[R] A →ₗ[R] A) (α RB : Module.End R A) : Prop :=
  IsHomLieOOperator br α (leftAction br) α RB

theorem isHomLieRotaBaxter_def (br : A →ₗ[R] A →ₗ[R] A) (α RB : Module.End R A) :
    IsHomLieRotaBaxter br α RB = IsHomLieOOperator br α (leftAction br) α RB := rfl

@[simp, grind =] theorem isHomLieRotaBaxter_iff {br : A →ₗ[R] A →ₗ[R] A}
    {α RB : Module.End R A} :
    IsHomLieRotaBaxter br α RB ↔ IsHomLieOOperator br α (leftAction br) α RB := Iff.rfl

/-- The zero endomorphism is a Hom-Lie Rota--Baxter operator. -/
theorem isHomLieRotaBaxter_zero (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomLieRotaBaxter br α (0 : Module.End R A) :=
  isHomLieOOperator_zero br α (leftAction br) α

/-- Underlying Hom-Lie $\mathcal{O}$-operator of a Hom-Lie Rota--Baxter operator. -/
theorem IsHomLieRotaBaxter.isHomLieOOperator {br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsHomLieRotaBaxter br α RB) : IsHomLieOOperator br α (leftAction br) α RB := hRB

/-- Equivariance `α ∘ₗ RB = RB ∘ₗ α` of a Hom-Lie Rota--Baxter operator. -/
theorem IsHomLieRotaBaxter.equivariant {br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsHomLieRotaBaxter br α RB) : α ∘ₗ RB = RB ∘ₗ α := hRB.1

/-- Elementwise equivariance `α (RB x) = RB (α x)` of a Hom-Lie Rota--Baxter operator. -/
theorem IsHomLieRotaBaxter.alpha_apply {br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsHomLieRotaBaxter br α RB) (x : A) : α (RB x) = RB (α x) :=
  LinearMap.congr_fun hRB.1 x

/-- Bracket identity `br (RB x) (RB y) = RB (br (RB x) y - br (RB y) x)`. -/
theorem IsHomLieRotaBaxter.br_apply {br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsHomLieRotaBaxter br α RB) (x y : A) :
    br (RB x) (RB y) = RB (br (RB x) y - br (RB y) x) := hRB.2 x y

/-- `RB : Module.End R A` is a weight-zero *Rota--Baxter operator* on `(μ, br, α)` if it is an
$\mathcal{O}$-operator with respect to `(leftAction μ, leftAction br, α)`. -/
def IsTransposedHomPoissonRotaBaxter (μ br : A →ₗ[R] A →ₗ[R] A)
    (α RB : Module.End R A) : Prop :=
  IsTransposedHomPoissonOOperator μ br α (leftAction μ) (leftAction br) α RB

theorem isTransposedHomPoissonRotaBaxter_def (μ br : A →ₗ[R] A →ₗ[R] A)
    (α RB : Module.End R A) :
    IsTransposedHomPoissonRotaBaxter μ br α RB =
      IsTransposedHomPoissonOOperator μ br α (leftAction μ) (leftAction br) α RB := rfl

@[simp, grind =] theorem isTransposedHomPoissonRotaBaxter_iff
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A} :
    IsTransposedHomPoissonRotaBaxter μ br α RB ↔
      IsTransposedHomPoissonOOperator μ br α (leftAction μ) (leftAction br) α RB := Iff.rfl

/-- The zero endomorphism is a transposed Hom-Poisson Rota--Baxter operator. -/
theorem isTransposedHomPoissonRotaBaxter_zero (μ br : A →ₗ[R] A →ₗ[R] A)
    (α : Module.End R A) :
    IsTransposedHomPoissonRotaBaxter μ br α (0 : Module.End R A) :=
  isTransposedHomPoissonOOperator_zero μ br α (leftAction μ) (leftAction br) α

/-- Underlying transposed Hom-Poisson $\mathcal{O}$-operator of a Rota--Baxter operator. -/
theorem IsTransposedHomPoissonRotaBaxter.isTransposedHomPoissonOOperator
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB) :
    IsTransposedHomPoissonOOperator μ br α (leftAction μ) (leftAction br) α RB := hRB

/-- Underlying Hom-Lie Rota--Baxter operator of a transposed Hom-Poisson Rota--Baxter operator. -/
theorem IsTransposedHomPoissonRotaBaxter.isHomLieRotaBaxter
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB) :
    IsHomLieRotaBaxter br α RB := hRB.2

/-- Equivariance `α ∘ₗ RB = RB ∘ₗ α` of a transposed Hom-Poisson Rota--Baxter operator. -/
theorem IsTransposedHomPoissonRotaBaxter.equivariant
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB) : α ∘ₗ RB = RB ∘ₗ α := hRB.1.1

/-- Elementwise equivariance `α (RB x) = RB (α x)`. -/
theorem IsTransposedHomPoissonRotaBaxter.alpha_apply
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB) (x : A) :
    α (RB x) = RB (α x) := hRB.1.alpha_apply x

/-- Multiplication identity `μ (RB x) (RB y) = RB (μ (RB x) y + μ (RB y) x)`. -/
theorem IsTransposedHomPoissonRotaBaxter.mul_apply
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB) (x y : A) :
    μ (RB x) (RB y) = RB (μ (RB x) y + μ (RB y) x) := hRB.1.2 x y

/-- Bracket identity `br (RB x) (RB y) = RB (br (RB x) y - br (RB y) x)`. -/
theorem IsTransposedHomPoissonRotaBaxter.br_apply
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB) (x y : A) :
    br (RB x) (RB y) = RB (br (RB x) y - br (RB y) x) := hRB.2.2 x y
end RotaBaxterPreds

/-! ### 2. Induced Operations and Homomorphism Theorems -/

section InducedOperations
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Induced commutative product `u ⋄ v = s (T u) v + s (T v) u` on `V` attached to `s` and `T`. -/
def homAssocOOperatorMul (s : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (fun u v ↦ s (T u) v + s (T v) u)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])

theorem homAssocOOperatorMul_def (s : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) (u v : V) :
    homAssocOOperatorMul s T u v = s (T u) v + s (T v) u := rfl

@[simp, grind =] theorem homAssocOOperatorMul_apply (s : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) (u v : V) :
    homAssocOOperatorMul s T u v = s (T u) v + s (T v) u := rfl

/-- Symmetry of `LinearMap.homAssocOOperatorMul`. -/
theorem homAssocOOperatorMul_comm (s : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) (u v : V) :
    homAssocOOperatorMul s T u v = homAssocOOperatorMul s T v u := add_comm _ _

/-- Induced Hom-pre-Lie product `u * v = ρ (T u) v` on `V` attached to `ρ` and `T`. -/
def homLieOOperatorMul (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    V →ₗ[R] V →ₗ[R] V :=
  ρ ∘ₗ T

theorem homLieOOperatorMul_def (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    homLieOOperatorMul ρ T = ρ ∘ₗ T := rfl

@[simp, grind =] theorem homLieOOperatorMul_apply (ρ : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) (u v : V) :
    homLieOOperatorMul ρ T u v = ρ (T u) v := rfl

/-- An $\mathcal{O}$-operator `T` on a commutative Hom-associative algebra `(μ, α)` with
respect to a bimodule `(s, β)` induces a commutative Hom-associative structure
`(homAssocOOperatorMul s T, β)` on `V`. -/
theorem IsHomAssocOOperator.isCommHomAssociative {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomAssocOOperator μ α s β T) (hμ : IsCommHomAssociative μ α)
    (hs : IsHomAssocBimodule μ α s β) :
    IsCommHomAssociative (homAssocOOperatorMul s T) β := by
  refine ⟨fun u v ↦ homAssocOOperatorMul_comm s T u v, fun u v w ↦ ?_⟩
  simp only [homAssocOOperatorMul_apply]
  rw [← hT.mul_apply u v, ← hT.mul_apply v w, ← hT.alpha_apply w, ← hT.alpha_apply u]
  simp only [map_add, ← hs.map_mul]
  rw [hμ.comm (T w) (T u), hμ.comm (T w) (T v)]
  abel

/-- An associative $\mathcal{O}$-operator `T` is a Hom-algebra morphism from
`(homAssocOOperatorMul s T, β)` to `(μ, α)`. -/
theorem IsHomAssocOOperator.isHomAlgHom {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomAssocOOperator μ α s β T) :
    IsHomAlgHom (homAssocOOperatorMul s T) β μ α T :=
  ⟨hT.equivariant.symm, fun u v ↦ (hT.mul_apply u v).symm⟩

/-- A Hom-Lie $\mathcal{O}$-operator `T` on `(br, α)` with respect to `(ρ, β)` induces a
Hom-pre-Lie structure `(homLieOOperatorMul ρ T, β)` on `V`. -/
theorem IsHomLieOOperator.isHomPreLie {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) (hρ : IsHomLieRep br α ρ β) :
    IsHomPreLie (homLieOOperatorMul ρ T) β := by
  intro u v w
  refine sub_eq_zero.mp ?_
  simp only [homAssociator_apply, homLieOOperatorMul_apply, ← hT.alpha_apply]
  have hsub : T (ρ (T u) v) - T (ρ (T v) u) = br (T u) (T v) := by
    rw [← map_sub, hT.br_apply u v]
  calc (ρ (T (ρ (T u) v)) (β w) - ρ (α (T u)) (ρ (T v) w)) -
        (ρ (T (ρ (T v) u)) (β w) - ρ (α (T v)) (ρ (T u) w))
      = (ρ (T (ρ (T u) v)) (β w) - ρ (T (ρ (T v) u)) (β w)) -
          (ρ (α (T u)) (ρ (T v) w) - ρ (α (T v)) (ρ (T u) w)) := by abel
    _ = ρ (br (T u) (T v)) (β w) -
          (ρ (α (T u)) (ρ (T v) w) - ρ (α (T v)) (ρ (T u) w)) := by
        rw [← LinearMap.sub_apply, ← map_sub, hsub]
    _ = 0 := sub_eq_zero.mpr (hρ.map_br (T u) (T v) w)

/-- A Hom-Lie $\mathcal{O}$-operator `T` is a Hom-algebra morphism from the sub-adjacent
Hom-Lie algebra `(commBracket (homLieOOperatorMul ρ T), β)` to `(br, α)`. -/
theorem IsHomLieOOperator.isHomAlgHom_commBracket {br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) :
    IsHomAlgHom (commBracket (homLieOOperatorMul ρ T)) β br α T :=
  ⟨hT.equivariant.symm, fun u v ↦ by
    simp only [commBracket_apply, homLieOOperatorMul_apply, (hT.br_apply u v).symm]⟩

/-- Characteristic-free over any commutative ring `R`: a transposed Hom-Poisson
$\mathcal{O}$-operator `T` induces a transposed Hom-Poisson algebra
`(homAssocOOperatorMul s T, commBracket (homLieOOperatorMul ρ T), β)` on `V`. -/
theorem IsTransposedHomPoissonOOperator.isTransposedHomPoisson
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
    {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T)
    (h : IsTransposedHomPoisson μ br α) (hrep : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsTransposedHomPoisson (homAssocOOperatorMul s T)
      (commBracket (homLieOOperatorMul ρ T)) β := by
  refine ⟨hT.isHomAssocOOperator.isCommHomAssociative h.isCommHomAssociative
      hrep.isHomAssocBimodule,
      (hT.isHomLieOOperator.isHomPreLie hrep.isHomLieRep).isHomLieBracket_commBracket,
      fun u v w ↦ ?_⟩
  simp only [homAssocOOperatorMul_apply, commBracket_apply, homLieOOperatorMul_apply]
  have hbr : T (ρ (T u) v - ρ (T v) u) = br (T u) (T v) := (hT.br_apply u v).symm
  have hwu : T (s (T w) u + s (T u) w) = μ (T w) (T u) := (hT.mul_apply w u).symm
  have hwv : T (s (T w) v + s (T v) w) = μ (T w) (T v) := (hT.mul_apply w v).symm
  rw [← hT.alpha_apply w, ← hT.alpha_apply u, ← hT.alpha_apply v, hbr, hwu, hwv]
  simp only [map_add, map_sub, smul_add, smul_sub]
  rw [hrep.two_nsmul_mul_apply (T w) (T u) v, hrep.two_nsmul_mul_apply (T w) (T v) u,
    hrep.two_nsmul_br_apply (T u) (T v) w]
  abel

/-- A transposed Hom-Poisson $\mathcal{O}$-operator `T` is a Hom-pair morphism from
`(homAssocOOperatorMul s T, commBracket (homLieOOperatorMul ρ T), β)` to `(μ, br, α)`. -/
theorem IsTransposedHomPoissonOOperator.isHomPairHom
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
    {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) :
    IsHomPairHom (homAssocOOperatorMul s T) (commBracket (homLieOOperatorMul ρ T)) β μ br α T :=
  ⟨hT.isHomAssocOOperator.isHomAlgHom.1,
    hT.isHomAssocOOperator.isHomAlgHom.2,
    hT.isHomLieOOperator.isHomAlgHom_commBracket.2⟩

/-- Kernel invariance of a Hom-Lie $\mathcal{O}$-operator: if `T w = 0`, then
`T (ρ (T u) w) = 0` for every `u : V`. -/
theorem IsHomLieOOperator.ker_invariant {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) {u w : V} (hw : T w = 0) :
    T (ρ (T u) w) = 0 := by
  have hbr := hT.br_apply u w
  simp only [hw, map_zero, LinearMap.zero_apply, sub_zero] at hbr
  exact hbr.symm

/-- The kernel `LinearMap.ker T` of a transposed Hom-Poisson $\mathcal{O}$-operator is a Hom-ideal
of the induced transposed Hom-Poisson algebra. -/
theorem IsTransposedHomPoissonOOperator.isHomIdeal_ker
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
    {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) :
    Submodule.IsHomIdeal (homAssocOOperatorMul s T) (commBracket (homLieOOperatorMul ρ T)) β
      (LinearMap.ker T) :=
  hT.isHomPairHom.isHomIdeal_ker

end InducedOperations

section RangeHomSubalgebra
variable {R A A' : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A']

/-- The range of any Hom-pair morphism is a Hom-subalgebra of the codomain. -/
theorem IsHomPairHom.isHomSubalgebra_range {μ₁ br₁ : A →ₗ[R] A →ₗ[R] A} {α₁ : Module.End R A}
    {μ₂ br₂ : A' →ₗ[R] A' →ₗ[R] A'} {α₂ : Module.End R A'} {f : A →ₗ[R] A'}
    (hf : IsHomPairHom μ₁ br₁ α₁ μ₂ br₂ α₂ f) :
    Submodule.IsHomSubalgebra μ₂ br₂ α₂ (LinearMap.range f) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩; exact ⟨α₁ u, hf.map_alpha u⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨μ₁ u v, hf.map_mul u v⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨br₁ u v, hf.map_br u v⟩

end RangeHomSubalgebra

section RangeTransposedOOp
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- The image `LinearMap.range T` of a transposed Hom-Poisson $\mathcal{O}$-operator is a
Hom-subalgebra of `(μ, br, α)`. -/
theorem IsTransposedHomPoissonOOperator.isHomSubalgebra_range
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
    {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) :
    Submodule.IsHomSubalgebra μ br α (LinearMap.range T) :=
  hT.isHomPairHom.isHomSubalgebra_range

end RangeTransposedOOp

/-! ### 3. Restricted Operations on Hom-Subalgebras and `LinearMap.range T` -/

section RangeSubalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Restriction of the multiplication `μ` to a Hom-subalgebra `H`. -/
def rangeMul (μ : A →ₗ[R] A →ₗ[R] A) {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {H : Submodule R A} (hSub : Submodule.IsHomSubalgebra μ br α H) :
    H →ₗ[R] H →ₗ[R] H :=
  LinearMap.mk₂ R (fun x y ↦ ⟨μ x y, hSub.2.1 x x.property y y.property⟩)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)

theorem rangeMul_def (μ : A →ₗ[R] A →ₗ[R] A) {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {H : Submodule R A} (hSub : Submodule.IsHomSubalgebra μ br α H) (x y : H) :
    rangeMul μ hSub x y = ⟨μ x y, hSub.2.1 x x.property y y.property⟩ := rfl

@[simp, grind =] theorem coe_rangeMul_apply (μ : A →ₗ[R] A →ₗ[R] A)
    {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {H : Submodule R A}
    (hSub : Submodule.IsHomSubalgebra μ br α H) (x y : H) :
    ((rangeMul μ hSub x y : H) : A) = μ x y := rfl

/-- Restriction of the bracket `br` to a Hom-subalgebra `H`. -/
def rangeBr {μ : A →ₗ[R] A →ₗ[R] A} (br : A →ₗ[R] A →ₗ[R] A) {α : Module.End R A}
    {H : Submodule R A} (hSub : Submodule.IsHomSubalgebra μ br α H) :
    H →ₗ[R] H →ₗ[R] H :=
  LinearMap.mk₂ R (fun x y ↦ ⟨br x y, hSub.2.2 x x.property y y.property⟩)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp)

theorem rangeBr_def {μ : A →ₗ[R] A →ₗ[R] A} (br : A →ₗ[R] A →ₗ[R] A) {α : Module.End R A}
    {H : Submodule R A} (hSub : Submodule.IsHomSubalgebra μ br α H) (x y : H) :
    rangeBr br hSub x y = ⟨br x y, hSub.2.2 x x.property y y.property⟩ := rfl

@[simp, grind =] theorem coe_rangeBr_apply {μ : A →ₗ[R] A →ₗ[R] A}
    (br : A →ₗ[R] A →ₗ[R] A) {α : Module.End R A} {H : Submodule R A}
    (hSub : Submodule.IsHomSubalgebra μ br α H) (x y : H) :
    ((rangeBr br hSub x y : H) : A) = br x y := rfl

/-- Restriction of the twisting endomorphism `α` to a Hom-subalgebra `H`. -/
def rangeAlpha {μ br : A →ₗ[R] A →ₗ[R] A} (α : Module.End R A)
    {H : Submodule R A} (hSub : Submodule.IsHomSubalgebra μ br α H) : Module.End R H :=
  α.restrict hSub.1

theorem rangeAlpha_def {μ br : A →ₗ[R] A →ₗ[R] A} (α : Module.End R A)
    {H : Submodule R A} (hSub : Submodule.IsHomSubalgebra μ br α H) :
    rangeAlpha α hSub = α.restrict hSub.1 := rfl

@[simp, grind =] theorem coe_rangeAlpha_apply {μ br : A →ₗ[R] A →ₗ[R] A}
    (α : Module.End R A) {H : Submodule R A}
    (hSub : Submodule.IsHomSubalgebra μ br α H) (x : H) :
    ((rangeAlpha α hSub x : H) : A) = α x := rfl

/-- The canonical inclusion `H.subtype : H →ₗ[R] A` of a Hom-subalgebra is a Hom-pair
morphism. -/
theorem IsHomPairHom.subtype_range {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {H : Submodule R A} (hSub : Submodule.IsHomSubalgebra μ br α H) :
    IsHomPairHom (rangeMul μ hSub) (rangeBr br hSub) (rangeAlpha α hSub) μ br α H.subtype :=
  ⟨by ext x; simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Any Hom-subalgebra `H` of a transposed Hom-Poisson algebra `(μ, br, α)` inherits a
transposed Hom-Poisson algebra structure `(rangeMul μ hSub, rangeBr br hSub, rangeAlpha α hSub)`.
-/
theorem IsTransposedHomPoisson.isHomSubalgebra {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {H : Submodule R A} (h : IsTransposedHomPoisson μ br α)
    (hSub : Submodule.IsHomSubalgebra μ br α H) :
    IsTransposedHomPoisson (rangeMul μ hSub) (rangeBr br hSub) (rangeAlpha α hSub) := by
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩ <;> ext
  · simp only [coe_rangeMul_apply]; exact h.1.comm x y
  · simp only [coe_rangeMul_apply, coe_rangeAlpha_apply]; exact h.1.assoc x y z
  · simp only [coe_rangeBr_apply, NegMemClass.coe_neg]; exact h.2.1.skew x y
  · simp only [cyclicSum_apply, Submodule.coe_add, coe_rangeBr_apply, coe_rangeAlpha_apply,
      ZeroMemClass.coe_zero]
    exact h.2.1.jacobi x y z
  · simp only [SetLike.val_smul_of_tower, coe_rangeMul_apply, coe_rangeAlpha_apply,
      coe_rangeBr_apply, Submodule.coe_add]
    exact h.2.2 x y z

end RangeSubalgebra

section RangePreLie
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Restricted transposed Hom-Poisson algebra structure on `LinearMap.range T` induced by a
transposed Hom-Poisson $\mathcal{O}$-operator `T`. -/
theorem IsTransposedHomPoissonOOperator.isTransposedHomPoisson_range
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
    {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T)
    (h : IsTransposedHomPoisson μ br α) :
    IsTransposedHomPoisson (rangeMul μ hT.isHomSubalgebra_range)
      (rangeBr br hT.isHomSubalgebra_range) (rangeAlpha α hT.isHomSubalgebra_range) :=
  h.isHomSubalgebra hT.isHomSubalgebra_range

private lemma rangeOOpPreLie_well_defined {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) (x : LinearMap.range T) {v₁ v₂ : V}
    (hv : T v₁ = T v₂) :
    T (ρ (x : A) v₁) = T (ρ (x : A) v₂) := by
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp x.property
  have hw : T (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  have hinv := hT.ker_invariant (u := u) hw
  rw [hu, map_sub, map_sub, sub_eq_zero] at hinv
  exact hinv

/-- Canonical well-defined Hom-pre-Lie multiplication on `LinearMap.range T` induced by a
Hom-Lie $\mathcal{O}$-operator `T`, sending `(T.rangeRestrict u, T.rangeRestrict v)` to
`T.rangeRestrict (homLieOOperatorMul ρ T u v)`. -/
noncomputable def rangeOOpPreLie {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) :
    LinearMap.range T →ₗ[R] LinearMap.range T →ₗ[R] LinearMap.range T :=
  LinearMap.mk₂ R
    (fun x y ↦ T.rangeRestrict (ρ (x : A) (Classical.choose (LinearMap.mem_range.mp y.property))))
    (fun x₁ x₂ y ↦ by
      ext
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.codRestrict_apply])
    (fun c x y ↦ by
      ext
      simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.codRestrict_apply])
    (fun x y₁ y₂ ↦ by
      ext
      have h1 := Classical.choose_spec (LinearMap.mem_range.mp y₁.property)
      have h2 := Classical.choose_spec (LinearMap.mem_range.mp y₂.property)
      have h12 := Classical.choose_spec (LinearMap.mem_range.mp (y₁ + y₂).property)
      have heq : T (Classical.choose (LinearMap.mem_range.mp (y₁ + y₂).property)) =
          T (Classical.choose (LinearMap.mem_range.mp y₁.property) +
            Classical.choose (LinearMap.mem_range.mp y₂.property)) := by
        rw [h12, map_add, h1, h2]; rfl
      simp only [Submodule.coe_add, LinearMap.codRestrict_apply]
      rw [rangeOOpPreLie_well_defined hT x heq, map_add, map_add])
    (fun c x y ↦ by
      ext
      have hy := Classical.choose_spec (LinearMap.mem_range.mp y.property)
      have hcy := Classical.choose_spec (LinearMap.mem_range.mp (c • y).property)
      have heq : T (Classical.choose (LinearMap.mem_range.mp (c • y).property)) =
          T (c • Classical.choose (LinearMap.mem_range.mp y.property)) := by
        rw [hcy, map_smul, hy]; rfl
      simp only [SetLike.val_smul, LinearMap.codRestrict_apply]
      rw [rangeOOpPreLie_well_defined hT x heq, map_smul, map_smul])

theorem rangeOOpPreLie_def {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) (x y : LinearMap.range T) :
    rangeOOpPreLie hT x y =
      T.rangeRestrict (ρ (x : A) (Classical.choose (LinearMap.mem_range.mp y.property))) := rfl

@[simp, grind =] theorem coe_rangeOOpPreLie_apply {br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) (x y : LinearMap.range T) :
    ((rangeOOpPreLie hT x y : LinearMap.range T) : A) =
      T (ρ (x : A) (Classical.choose (LinearMap.mem_range.mp y.property))) := rfl

/-- Evaluation of `LinearMap.rangeOOpPreLie` on any representatives `T u = x` and `T v = y`. -/
theorem rangeOOpPreLie_apply_eq {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) {x y : LinearMap.range T} {u v : V}
    (hu : T u = x) (hv : T v = y) :
    rangeOOpPreLie hT x y = T.rangeRestrict (homLieOOperatorMul ρ T u v) := by
  ext
  have hy := Classical.choose_spec (LinearMap.mem_range.mp y.property)
  have heq : T (Classical.choose (LinearMap.mem_range.mp y.property)) = T v := hy.trans hv.symm
  simp only [coe_rangeOOpPreLie_apply, LinearMap.codRestrict_apply, homLieOOperatorMul_apply]
  rw [rangeOOpPreLie_well_defined hT x heq, hu]

/-- Specification of `LinearMap.rangeOOpPreLie` on `T.rangeRestrict`:
`rangeOOpPreLie hT (T.rangeRestrict u) (T.rangeRestrict v)` equals
`T.rangeRestrict (homLieOOperatorMul ρ T u v)`. -/
theorem rangeOOpPreLie_rangeRestrict {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) (u v : V) :
    rangeOOpPreLie hT (T.rangeRestrict u) (T.rangeRestrict v) =
      T.rangeRestrict (homLieOOperatorMul ρ T u v) :=
  rangeOOpPreLie_apply_eq hT rfl rfl

/-- Uniqueness of `LinearMap.rangeOOpPreLie`: any bilinear operation on `LinearMap.range T`
intertwining `homLieOOperatorMul ρ T` via `T.rangeRestrict` equals `rangeOOpPreLie hT`. -/
theorem eq_rangeOOpPreLie_of_rangeRestrict {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T)
    (ast' : LinearMap.range T →ₗ[R] LinearMap.range T →ₗ[R] LinearMap.range T)
    (hast' : ∀ u v : V,
      ast' (T.rangeRestrict u) (T.rangeRestrict v) =
        T.rangeRestrict (homLieOOperatorMul ρ T u v)) :
    ast' = rangeOOpPreLie hT := by
  ext x y
  obtain ⟨u, rfl⟩ := T.surjective_rangeRestrict x
  obtain ⟨v, rfl⟩ := T.surjective_rangeRestrict y
  rw [hast' u v, rangeOOpPreLie_rangeRestrict hT u v]

/-- Existence and uniqueness of the induced Hom-pre-Lie multiplication on `LinearMap.range T`. -/
theorem existsUnique_rangeOOpPreLie {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) :
    ∃! ast' : LinearMap.range T →ₗ[R] LinearMap.range T →ₗ[R] LinearMap.range T,
      ∀ u v : V, ast' (T.rangeRestrict u) (T.rangeRestrict v) =
        T.rangeRestrict (homLieOOperatorMul ρ T u v) :=
  ⟨rangeOOpPreLie hT, rangeOOpPreLie_rangeRestrict hT,
    fun ast' hast' ↦ eq_rangeOOpPreLie_of_rangeRestrict hT ast' hast'⟩

private lemma rangeAlpha_rangeRestrict {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T)
    (hSub : Submodule.IsHomSubalgebra μ br α (LinearMap.range T)) (u : V) :
    rangeAlpha α hSub (T.rangeRestrict u) = T.rangeRestrict (β u) := by
  ext; simp [hT.alpha_apply u]

/-- `(rangeOOpPreLie hT, rangeAlpha α hSub)` is a Hom-pre-Lie algebra on `LinearMap.range T`. -/
theorem IsHomLieOOperator.isHomPreLie_rangeOOpPreLie {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T) (hρ : IsHomLieRep br α ρ β)
    (hSub : Submodule.IsHomSubalgebra μ br α (LinearMap.range T)) :
    IsHomPreLie (rangeOOpPreLie hT) (rangeAlpha α hSub) := by
  have hPL := hT.isHomPreLie hρ
  intro x y z
  obtain ⟨u, rfl⟩ := T.surjective_rangeRestrict x
  obtain ⟨v, rfl⟩ := T.surjective_rangeRestrict y
  obtain ⟨w, rfl⟩ := T.surjective_rangeRestrict z
  have h1 : homAssociator (rangeOOpPreLie hT) (rangeAlpha α hSub)
        (T.rangeRestrict u) (T.rangeRestrict v) (T.rangeRestrict w) =
      T.rangeRestrict (homAssociator (homLieOOperatorMul ρ T) β u v w) := by
    simp only [homAssociator_apply, rangeOOpPreLie_rangeRestrict, rangeAlpha_rangeRestrict hT hSub,
      map_sub]
  have h2 : homAssociator (rangeOOpPreLie hT) (rangeAlpha α hSub)
        (T.rangeRestrict v) (T.rangeRestrict u) (T.rangeRestrict w) =
      T.rangeRestrict (homAssociator (homLieOOperatorMul ρ T) β v u w) := by
    simp only [homAssociator_apply, rangeOOpPreLie_rangeRestrict, rangeAlpha_rangeRestrict hT hSub,
      map_sub]
  rw [h1, h2, hPL u v w]

/-- The commutator bracket of `rangeOOpPreLie hT` coincides with the restricted bracket
`rangeBr br hSub` on `LinearMap.range T`. -/
theorem IsHomLieOOperator.commBracket_rangeOOpPreLie {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T)
    (hSub : Submodule.IsHomSubalgebra μ br α (LinearMap.range T)) :
    commBracket (rangeOOpPreLie hT) = rangeBr br hSub := by
  ext x y
  obtain ⟨u, rfl⟩ := T.surjective_rangeRestrict x
  obtain ⟨v, rfl⟩ := T.surjective_rangeRestrict y
  simp only [Submodule.coe_sub, commBracket_apply, rangeOOpPreLie_rangeRestrict,
    LinearMap.codRestrict_apply, homLieOOperatorMul_apply, coe_rangeBr_apply]
  rw [← map_sub, ← hT.br_apply u v]

/-- `T.rangeRestrict` is a surjective Hom-pair morphism
`(homAssocOOperatorMul s T, homLieOOperatorMul ρ T, β) →
(rangeMul μ hSub, rangeOOpPreLie hT.isHomLieOOperator, rangeAlpha α hSub)` onto
`LinearMap.range T`. -/
theorem IsTransposedHomPoissonOOperator.isHomPairHom_rangeRestrict
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
    {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) :
    IsHomPairHom (homAssocOOperatorMul s T) (homLieOOperatorMul ρ T) β
      (rangeMul μ hT.isHomSubalgebra_range)
      (rangeOOpPreLie hT.isHomLieOOperator)
      (rangeAlpha α hT.isHomSubalgebra_range)
      T.rangeRestrict := by
  refine ⟨?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · ext u; exact (hT.alpha_apply u).symm
  · ext; simp [hT.mul_apply u v]
  · exact (rangeOOpPreLie_rangeRestrict hT.isHomLieOOperator u v).symm

/-- Passing to commutator brackets, `T.rangeRestrict` is also a Hom-pair morphism into
`(rangeMul μ hSub, rangeBr br hSub, rangeAlpha α hSub)`. -/
theorem IsTransposedHomPoissonOOperator.isHomPairHom_rangeRestrict_commBracket
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V}
    {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T) :
    IsHomPairHom (homAssocOOperatorMul s T) (commBracket (homLieOOperatorMul ρ T)) β
      (rangeMul μ hT.isHomSubalgebra_range)
      (rangeBr br hT.isHomSubalgebra_range)
      (rangeAlpha α hT.isHomSubalgebra_range)
      T.rangeRestrict := by
  rw [← hT.isHomLieOOperator.commBracket_rangeOOpPreLie hT.isHomSubalgebra_range]
  exact hT.isHomPairHom_rangeRestrict.commBracket

end RangePreLie

/-! ### 4. Rota--Baxter Specializations for Multiplicative Algebras -/

section RotaBaxterTheorems
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Regular Hom-Lie representation `(leftAction br, α)` of a multiplicative Hom-Lie algebra
`(br, α)`. -/
theorem IsHomLieBracket.isHomLieRep_regular {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hbr : IsHomLieBracket br α) (hm : IsMultiplicativeHomAlg br α) :
    IsHomLieRep br α (leftAction br) α := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩ <;> ext z
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply]
    rw [hbr.jacobi_leibniz x y z]; abel
  · simp only [LinearMap.comp_apply, leftAction_apply, hm x z]

/-- A Rota--Baxter operator `RB` on a multiplicative Hom-Lie algebra `(br, α)` induces a
Hom-pre-Lie product `homLieOOperatorMul (leftAction br) RB` with twist `α`. -/
theorem IsHomLieRotaBaxter.isHomPreLie {br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsHomLieRotaBaxter br α RB) (hbr : IsHomLieBracket br α)
    (hm : IsMultiplicativeHomAlg br α) :
    IsHomPreLie (homLieOOperatorMul (leftAction br) RB) α :=
  hRB.isHomLieOOperator.isHomPreLie (hbr.isHomLieRep_regular hm)

/-- A Rota--Baxter operator `RB` on `(br, α)` is a Hom-algebra morphism from the sub-adjacent
Hom-Lie algebra `(commBracket (homLieOOperatorMul (leftAction br) RB), α)` to `(br, α)`. -/
theorem IsHomLieRotaBaxter.isHomAlgHom_commBracket {br : A →ₗ[R] A →ₗ[R] A}
    {α RB : Module.End R A} (hRB : IsHomLieRotaBaxter br α RB) :
    IsHomAlgHom (commBracket (homLieOOperatorMul (leftAction br) RB)) α br α RB :=
  hRB.isHomLieOOperator.isHomAlgHom_commBracket

/-- A Rota--Baxter operator `RB` on a multiplicative transposed Hom-Poisson algebra `(μ, br, α)`
induces a transposed Hom-Poisson structure
`(homAssocOOperatorMul (leftAction μ) RB, commBracket (homLieOOperatorMul (leftAction br) RB), α)`.
-/
theorem IsTransposedHomPoissonRotaBaxter.isTransposedHomPoisson
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB)
    (h : IsTransposedHomPoisson μ br α)
    (hμ : IsMultiplicativeHomAlg μ α) (hbr : IsMultiplicativeHomAlg br α) :
    IsTransposedHomPoisson (homAssocOOperatorMul (leftAction μ) RB)
      (commBracket (homLieOOperatorMul (leftAction br) RB)) α :=
  hRB.isTransposedHomPoissonOOperator.isTransposedHomPoisson h
    (h.isTransposedHomPoissonRep_regular hμ hbr)

/-- A Rota--Baxter operator `RB` on `(μ, br, α)` is a Hom-pair morphism from the induced
transposed Hom-Poisson algebra into `(μ, br, α)`. -/
theorem IsTransposedHomPoissonRotaBaxter.isHomPairHom
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB) :
    IsHomPairHom (homAssocOOperatorMul (leftAction μ) RB)
      (commBracket (homLieOOperatorMul (leftAction br) RB)) α μ br α RB :=
  hRB.isTransposedHomPoissonOOperator.isHomPairHom

/-- The range `LinearMap.range RB` of a transposed Hom-Poisson Rota--Baxter operator is a
Hom-subalgebra of `(μ, br, α)`. -/
theorem IsTransposedHomPoissonRotaBaxter.isHomSubalgebra_range
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB) :
    Submodule.IsHomSubalgebra μ br α (LinearMap.range RB) :=
  hRB.isTransposedHomPoissonOOperator.isHomSubalgebra_range

/-- Restricted transposed Hom-Poisson structure on `LinearMap.range RB`. -/
theorem IsTransposedHomPoissonRotaBaxter.isTransposedHomPoisson_range
    {μ br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB)
    (h : IsTransposedHomPoisson μ br α) :
    IsTransposedHomPoisson (rangeMul μ hRB.isHomSubalgebra_range)
      (rangeBr br hRB.isHomSubalgebra_range) (rangeAlpha α hRB.isHomSubalgebra_range) :=
  hRB.isTransposedHomPoissonOOperator.isTransposedHomPoisson_range h

end RotaBaxterTheorems

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Truncated polynomial multiplication `eᵢ · eⱼ = e_{i+j+1}` on `Fin 3 → ℚ` (corresponding to
`(x) / (x^4)` in `ℚ[x]`). -/
def truncPolyMul : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y i ↦ match i with
      | 0 => 0
      | 1 => x 0 * y 0
      | 2 => x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem truncPolyMul_def (x y : Fin 3 → ℚ) :
    truncPolyMul x y = fun i ↦ match i with
      | 0 => 0
      | 1 => x 0 * y 0
      | 2 => x 0 * y 1 + x 1 * y 0 := rfl

@[simp, grind =] theorem truncPolyMul_apply (x y : Fin 3 → ℚ) (i : Fin 3) :
    truncPolyMul x y i = match i with
      | 0 => 0
      | 1 => x 0 * y 0
      | 2 => x 0 * y 1 + x 1 * y 0 := rfl

/-- Truncated polynomial Wronskian bracket `[eᵢ, eⱼ] = (j - i) e_{i+j+1}` on `Fin 3 → ℚ`. -/
def truncPolyBr : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y i ↦ match i with
      | 0 => 0
      | 1 => 0
      | 2 => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

theorem truncPolyBr_def (x y : Fin 3 → ℚ) :
    truncPolyBr x y = fun i ↦ match i with
      | 0 => 0
      | 1 => 0
      | 2 => x 0 * y 1 - x 1 * y 0 := rfl

@[simp, grind =] theorem truncPolyBr_apply (x y : Fin 3 → ℚ) (i : Fin 3) :
    truncPolyBr x y i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => x 0 * y 1 - x 1 * y 0 := rfl

/-- Twisting automorphism `α(eᵢ) = 2^(i+1) • eᵢ` on `Fin 3 → ℚ`. -/
def truncPolyAlpha : Module.End ℚ (Fin 3 → ℚ) where
  toFun x i := match i with | 0 => 2 * x 0 | 1 => 4 * x 1 | 2 => 8 * x 2
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

theorem truncPolyAlpha_def (x : Fin 3 → ℚ) :
    truncPolyAlpha x = fun i ↦ match i with
      | 0 => 2 * x 0 | 1 => 4 * x 1 | 2 => 8 * x 2 := rfl

@[simp, grind =] theorem truncPolyAlpha_apply (x : Fin 3 → ℚ) (i : Fin 3) :
    truncPolyAlpha x i = match i with
      | 0 => 2 * x 0 | 1 => 4 * x 1 | 2 => 8 * x 2 := rfl

/-- Weight-zero Rota--Baxter operator `RB(eᵢ) = (1 / (i + 1)) • eᵢ` on `Fin 3 → ℚ`. -/
def truncPolyRB : Module.End ℚ (Fin 3 → ℚ) where
  toFun x i := match i with
    | 0 => x 0
    | 1 => (1 / 2 : ℚ) * x 1
    | 2 => (1 / 3 : ℚ) * x 2
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

theorem truncPolyRB_def (x : Fin 3 → ℚ) :
    truncPolyRB x = fun i ↦ match i with
      | 0 => x 0 | 1 => (1 / 2 : ℚ) * x 1 | 2 => (1 / 3 : ℚ) * x 2 := rfl

@[simp, grind =] theorem truncPolyRB_apply (x : Fin 3 → ℚ) (i : Fin 3) :
    truncPolyRB x i = match i with
      | 0 => x 0 | 1 => (1 / 2 : ℚ) * x 1 | 2 => (1 / 3 : ℚ) * x 2 := rfl

/-- `(truncPolyMul, truncPolyBr, truncPolyAlpha)` is a multiplicative transposed Hom-Poisson
algebra on `Fin 3 → ℚ`. -/
theorem isTransposedHomPoisson_truncPoly :
    IsTransposedHomPoisson truncPolyMul truncPolyBr truncPolyAlpha ∧
      IsMultiplicativeHomAlg truncPolyMul truncPolyAlpha ∧
      IsMultiplicativeHomAlg truncPolyBr truncPolyAlpha := by
  refine ⟨⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩,
      fun x y z ↦ ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
    ext i <;> fin_cases i <;> first | (simp; done) | (simp; ring)

/-- `truncPolyRB` is a Rota--Baxter operator on `(truncPolyMul, truncPolyBr, truncPolyAlpha)`. -/
theorem isTransposedHomPoissonRotaBaxter_truncPoly :
    IsTransposedHomPoissonRotaBaxter truncPolyMul truncPolyBr truncPolyAlpha truncPolyRB := by
  refine ⟨⟨?_, fun x y ↦ ?_⟩, ⟨?_, fun x y ↦ ?_⟩⟩ <;>
    first
    | (ext x i; fin_cases i <;> first | (simp; done) | (simp; ring))
    | (ext i; fin_cases i <;> first | (simp [leftAction_apply]; done) |
        (simp [leftAction_apply]; ring))

/-- `truncPolyRB` induces a transposed Hom-Poisson structure on `Fin 3 → ℚ`. -/
theorem isTransposedHomPoisson_truncPoly_induced :
    IsTransposedHomPoisson (homAssocOOperatorMul (leftAction truncPolyMul) truncPolyRB)
      (commBracket (homLieOOperatorMul (leftAction truncPolyBr) truncPolyRB)) truncPolyAlpha :=
  isTransposedHomPoissonRotaBaxter_truncPoly.isTransposedHomPoisson
    isTransposedHomPoisson_truncPoly.1
    isTransposedHomPoisson_truncPoly.2.1
    isTransposedHomPoisson_truncPoly.2.2

/-- **Hom-pre-Lie Poisson obstruction witness**: although `truncPolyRB` is a transposed
Hom-Poisson Rota--Baxter operator inducing a transposed Hom-Poisson structure, the pair
`(homAssocOOperatorMul (leftAction truncPolyMul) truncPolyRB,
  homLieOOperatorMul (leftAction truncPolyBr) truncPolyRB, truncPolyAlpha)` explicitly fails
`IsHomPreLiePoisson`. -/
theorem not_isHomPreLiePoisson_truncPoly_induced :
    ¬ IsHomPreLiePoisson (homAssocOOperatorMul (leftAction truncPolyMul) truncPolyRB)
      (homLieOOperatorMul (leftAction truncPolyBr) truncPolyRB) truncPolyAlpha := by
  intro h
  let e₀ : Fin 3 → ℚ := fun i ↦ if i = 0 then 1 else 0
  have hc := congrFun (h.2.2.1 e₀ e₀ e₀) 2
  simp only [homAssocOOperatorMul_apply, homLieOOperatorMul_apply, leftAction_apply,
    truncPolyAlpha_apply, truncPolyRB_apply, truncPolyBr_apply, e₀] at hc
  norm_num at hc

/-- Nontriviality of the truncated-polynomial Rota--Baxter witness: `truncPolyMul ≠ 0`,
`truncPolyBr ≠ 0`, `truncPolyAlpha ≠ id`, `truncPolyRB ≠ 0`, `truncPolyRB ≠ id`, and the induced
commutator bracket is nonzero. -/
theorem truncPoly_nontrivial :
    truncPolyMul ≠ 0 ∧ truncPolyBr ≠ 0 ∧ truncPolyAlpha ≠ LinearMap.id ∧ truncPolyRB ≠ 0 ∧
      truncPolyRB ≠ LinearMap.id ∧
      commBracket (homLieOOperatorMul (leftAction truncPolyBr) truncPolyRB) ≠ 0 := by
  let e₀ : Fin 3 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → ℚ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₀) 1; simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 2
    simp [e₀, e₁] at hv
  · have hv := congrFun (LinearMap.congr_fun h e₀) 0; simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun h e₀) 0; simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun h e₁) 1; simp [e₁] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 2
    simp only [commBracket_apply, homLieOOperatorMul_apply, leftAction_apply,
      LinearMap.zero_apply, Pi.zero_apply, Pi.sub_apply, truncPolyRB_apply, truncPolyBr_apply,
      e₀, e₁] at hv
    norm_num at hv

/-- **Negative witness for `IsHomAssocOOperator`**: over every nontrivial commutative ring `R`,
`LinearMap.id` fails to be an $\mathcal{O}$-operator for `(LinearMap.mul R R, LinearMap.id)`
with respect to the regular action `leftAction (LinearMap.mul R R)`. -/
theorem not_isHomAssocOOperator_id (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsHomAssocOOperator (LinearMap.mul R R) LinearMap.id
      (leftAction (LinearMap.mul R R)) LinearMap.id LinearMap.id := by
  intro h
  have hm := h.mul_apply (1 : R) (1 : R)
  simp only [LinearMap.id_apply, leftAction_apply, LinearMap.mul_apply', mul_one] at hm
  exact one_ne_zero (add_left_cancel (a := (1 : R)) (by rw [add_zero]; exact hm.symm))

end Witnesses

end LinearMap
