module

public import PaperLib.Algebra.HomAlgebra.BilinearHomAlgebra
public import PaperLib.Algebra.NonAssoc.NovikovPoisson
public import Mathlib.Algebra.DualNumber

/-!
# Hom-Novikov Algebras, Twisting, Untwisting, and Operator Constructions

Coordinate-free `R`-bilinear theory of Hom-Novikov algebras over an arbitrary commutative ring `R`,
without characteristic or finite-dimensionality assumptions, following Yau (2009/2011) and
Yuan--You (2012).

1. **Core Hom-Novikov predicates and untwisted bridges** (`HomAlgebra.IsHomNovikov`,
   `HomAlgebra.IsMultiplicativeHomNovikov`, `HomAlgebra.IsInvolutiveHomNovikov`): twisted
   right-commutativity `(x * y) * α z = (x * z) * α y` and twisted left-symmetry of the associator
   `(x * y) * α z - α x * (y * z) = (y * x) * α z - α y * (x * z)`, equivalence at `LinearMap.id`
   with `NovikovPoisson.IsLeftNovikovBilin`, specialization from `HomAlgebra.IsCommHomAssoc`, and
   the canonical self-inverse linear equivalence `HomAlgebra.IsInvolutiveHomNovikov.toLinearEquiv`.
2. **Sub-adjacent Hom-Lie admissibility** (`HomAlgebra.IsHomNovikov.commBilin_mul_twist_cyclic`,
   `HomAlgebra.IsHomNovikov.twist_mul_commBilin_cyclic`,
   `HomAlgebra.IsHomNovikov.isHomLie_commBilin`): cyclic commutator annihilation identities on the
   left and right of twisted factors, yielding the Hom-Jacobi identity and Hom-Lie structure on
   `commBilin μ`.
3. **Yau twisting, higher twists, and regular/involutive untwisting**
   (`HomAlgebra.IsMultiplicative.isHomNovikov_twistBilin`,
   `HomAlgebra.IsMultiplicativeHomNovikov.twistBilin_pow`,
   `HomAlgebra.IsMultiplicativeHomNovikov.isLeftNovikovBilin_twistBilin_symm`,
   `HomAlgebra.lieAlgebraOfRegularHomNovikov`,
   `HomAlgebra.IsInvolutiveHomNovikov.isLeftNovikovBilin_twistBilin`,
   `HomAlgebra.lieAlgebraOfInvolutiveHomNovikov`): functorial endomorphism twisting, iterated
   `α ^ n` twists, and recovery of untwisted left Novikov and Lie algebras via `α⁻¹` or an
   involution `α`.
4. **Operator constructions on commutative Hom-associative algebras**
   (`HomAlgebra.isHomNovikov_rightOpMul_of_derivation`,
   `HomAlgebra.isHomAssoc_rightOpMul_of_averaging`,
   `HomAlgebra.isHomNovikov_rightOpMul_of_averaging`,
   `HomAlgebra.isMultiplicativeHomNovikov_rightOpMul_of_averaging`): right-operator products
   `x ⋆ y = x · d y` for `α`-commuting derivations or averaging-type retractions, together with a
   sharpness counterexample showing `IsMultiplicative cdot α` cannot be omitted.
5. **Non-derivation operator model on dual-number polynomials** (`HomAlgebra.dualPolyProj`,
   `HomAlgebra.dualPolyShift`, `HomAlgebra.not_isBilinDerivation_mul_dualPolyProj`,
   `HomAlgebra.isMultiplicativeHomNovikov_rightOpMul_twistBilin_dualPolyShift`,
   `HomAlgebra.rightOpMul_twistBilin_dualPolyShift_monomial_add`): explicit idempotent algebra
   retraction and polynomial shift family on `DualNumber (Polynomial R)`.

## Main declarations

- `HomAlgebra.IsHomNovikov`, `HomAlgebra.isHomNovikov_id_iff`,
  `HomAlgebra.IsCommHomAssoc.isHomNovikov`, `HomAlgebra.IsMultiplicativeHomNovikov`,
  `HomAlgebra.isMultiplicativeHomNovikov_id_iff`, `HomAlgebra.IsInvolutiveHomNovikov`,
  `HomAlgebra.IsInvolutiveHomNovikov.toLinearEquiv`.
- `HomAlgebra.IsHomNovikov.commBilin_mul_twist_cyclic`,
  `HomAlgebra.IsHomNovikov.twist_mul_commBilin_cyclic`,
  `HomAlgebra.IsHomNovikov.homJacobi_commBilin`,
  `HomAlgebra.IsHomNovikov.isHomLie_commBilin`,
  `HomAlgebra.IsMultiplicativeHomNovikov.commBilin`.
- `HomAlgebra.IsMultiplicative.isHomNovikov_twistBilin`,
  `HomAlgebra.IsMultiplicative.isMultiplicativeHomNovikov_twistBilin`,
  `HomAlgebra.IsMultiplicative.isMultiplicativeHomNovikov_twistBilin_of_leftNovikov`,
  `HomAlgebra.IsMultiplicativeHomNovikov.twistBilin_pow`,
  `HomAlgebra.IsMultiplicativeHomNovikov.isLeftNovikovBilin_twistBilin_symm`,
  `HomAlgebra.IsMultiplicativeHomNovikov.isHomLie_twistBilin_commBilin_symm`,
  `HomAlgebra.lieRingOfRegularHomNovikov`, `HomAlgebra.lieAlgebraOfRegularHomNovikov`,
  `HomAlgebra.IsInvolutiveHomNovikov.isLeftNovikovBilin_twistBilin`,
  `HomAlgebra.IsInvolutiveHomNovikov.isHomLie_twistBilin_commBilin`,
  `HomAlgebra.lieRingOfInvolutiveHomNovikov`, `HomAlgebra.lieAlgebraOfInvolutiveHomNovikov`.
- `HomAlgebra.isHomNovikov_rightOpMul_of_derivation`,
  `HomAlgebra.isMultiplicativeHomNovikov_rightOpMul_of_derivation`,
  `HomAlgebra.isHomAssoc_rightOpMul_of_averaging`,
  `HomAlgebra.isHomNovikov_rightOpMul_of_averaging`,
  `HomAlgebra.isMultiplicativeHomNovikov_rightOpMul_of_averaging`,
  `HomAlgebra.not_isMultiplicative_rightOpMul_mul_id_two_smul_id`.
- `HomAlgebra.dualPolyProj`, `HomAlgebra.dualPolyShift`,
  `HomAlgebra.not_isBilinDerivation_mul_dualPolyProj`,
  `HomAlgebra.isLeftNovikovBilin_rightOpMul_mul_dualPolyProj`,
  `HomAlgebra.rightOpMul_mul_dualPolyProj_monomial_add`,
  `HomAlgebra.isMultiplicativeHomNovikov_rightOpMul_twistBilin_dualPolyShift`,
  `HomAlgebra.rightOpMul_twistBilin_dualPolyShift_monomial_add`.

## References

* Lamei Yuan, Hong You, *Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras*, arXiv:1204.6373
  (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace HomAlgebra

/-! ### 1. Core Hom-Novikov Predicates and Untwisted Bridges -/

section Predicates
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-bilinear multiplication `μ` with twisting map `α` defines a *Hom-Novikov `R`-algebra*
(Yau; Yuan--You) if `μ (μ x y) (α z) = μ (μ x z) (α y)` and
`μ (μ x y) (α z) - μ (α x) (μ y z) = μ (μ y x) (α z) - μ (α y) (μ x z)` for all `x, y, z : A`. -/
def IsHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  (∀ x y z : A, μ (μ x y) (α z) = μ (μ x z) (α y)) ∧
    (∀ x y z : A, μ (μ x y) (α z) - μ (α x) (μ y z) = μ (μ y x) (α z) - μ (α y) (μ x z))

/-- Definitional unfolding of `HomAlgebra.IsHomNovikov`. -/
theorem isHomNovikov_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomNovikov μ α =
      ((∀ x y z : A, μ (μ x y) (α z) = μ (μ x z) (α y)) ∧
        (∀ x y z : A, μ (μ x y) (α z) - μ (α x) (μ y z) =
          μ (μ y x) (α z) - μ (α y) (μ x z))) := rfl

/-- Pointwise characterization of `HomAlgebra.IsHomNovikov`. -/
@[simp, grind =] theorem isHomNovikov_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsHomNovikov μ α ↔
      (∀ x y z : A, μ (μ x y) (α z) = μ (μ x z) (α y)) ∧
        (∀ x y z : A, μ (μ x y) (α z) - μ (α x) (μ y z) =
          μ (μ y x) (α z) - μ (α y) (μ x z)) := Iff.rfl

/-- Twisted right-commutativity `μ (μ x y) (α z) = μ (μ x z) (α y)` in a Hom-Novikov algebra. -/
theorem IsHomNovikov.mul_right_comm {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikov μ α) (x y z : A) :
    μ (μ x y) (α z) = μ (μ x z) (α y) := h.1 x y z

/-- Twisted left-symmetry of the Hom-associator in a Hom-Novikov algebra. -/
theorem IsHomNovikov.assoc_symm {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikov μ α) (x y z : A) :
    μ (μ x y) (α z) - μ (α x) (μ y z) = μ (μ y x) (α z) - μ (α y) (μ x z) := h.2 x y z

/-- A Hom-Novikov structure with twisting map `LinearMap.id` is equivalent to an untwisted left
Novikov `R`-bilinear multiplication `NovikovPoisson.IsLeftNovikovBilin`. -/
theorem isHomNovikov_id_iff (μ : A →ₗ[R] A →ₗ[R] A) :
    IsHomNovikov μ LinearMap.id ↔ NovikovPoisson.IsLeftNovikovBilin μ := by
  simp only [isHomNovikov_iff, NovikovPoisson.isLeftNovikovBilin_iff, LinearMap.id_apply]

/-- Every commutative Hom-associative `R`-algebra `(μ, α)` is a Hom-Novikov `R`-algebra. -/
theorem IsCommHomAssoc.isHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsCommHomAssoc μ α) : IsHomNovikov μ α := by
  have hassoc := isHomAssoc_iff.mp h.isHomAssoc
  have hcomm := isCommBilin_iff.mp h.isCommBilin
  refine isHomNovikov_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [← hassoc x y z, hcomm y z, hassoc x z y]
  · rw [← hassoc x y z, sub_self, ← hassoc y x z, sub_self]

/-- The zero `R`-bilinear operation is Hom-Novikov with respect to every endomorphism `α`. -/
theorem isHomNovikov_zero (α : Module.End R A) :
    IsHomNovikov (0 : A →ₗ[R] A →ₗ[R] A) α := by simp

/-- Scalar multiples of a Hom-Novikov `R`-bilinear operation remain Hom-Novikov with the same
twisting map `α`. -/
theorem IsHomNovikov.smul {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikov μ α) (r : R) : IsHomNovikov (r • μ) α := by
  refine isHomNovikov_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, smul_smul, h.mul_right_comm x y z]
  · simp only [LinearMap.smul_apply, map_smul, smul_smul, ← smul_sub, h.assoc_symm x y z]

/-- A Hom-Novikov `R`-algebra `(μ, α)` is *multiplicative* if `α` is multiplicative for `μ`. -/
def IsMultiplicativeHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsHomNovikov μ α ∧ IsMultiplicative μ α

/-- Definitional unfolding of `HomAlgebra.IsMultiplicativeHomNovikov`. -/
theorem isMultiplicativeHomNovikov_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsMultiplicativeHomNovikov μ α = (IsHomNovikov μ α ∧ IsMultiplicative μ α) := rfl

/-- Characterization of `HomAlgebra.IsMultiplicativeHomNovikov`. -/
@[simp, grind =] theorem isMultiplicativeHomNovikov_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} :
    IsMultiplicativeHomNovikov μ α ↔ IsHomNovikov μ α ∧ IsMultiplicative μ α := Iff.rfl

/-- Underlying `IsHomNovikov` structure of a multiplicative Hom-Novikov algebra. -/
theorem IsMultiplicativeHomNovikov.isHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicativeHomNovikov μ α) : IsHomNovikov μ α := h.1

/-- Underlying multiplicativity of `α` in a multiplicative Hom-Novikov algebra. -/
theorem IsMultiplicativeHomNovikov.isMultiplicative {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicativeHomNovikov μ α) : IsMultiplicative μ α := h.2

/-- Multiplicative Hom-Novikov structure at `LinearMap.id` is equivalent to
`NovikovPoisson.IsLeftNovikovBilin`. -/
theorem isMultiplicativeHomNovikov_id_iff (μ : A →ₗ[R] A →ₗ[R] A) :
    IsMultiplicativeHomNovikov μ LinearMap.id ↔ NovikovPoisson.IsLeftNovikovBilin μ := by
  rw [isMultiplicativeHomNovikov_iff, isHomNovikov_id_iff, and_iff_left (isMultiplicative_id μ)]

/-- A Hom-Novikov `R`-algebra `(μ, α)` is *involutive* if it is multiplicative and satisfies
`α.comp α = LinearMap.id`. -/
def IsInvolutiveHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsMultiplicativeHomNovikov μ α ∧ α.comp α = LinearMap.id

/-- Definitional unfolding of `HomAlgebra.IsInvolutiveHomNovikov`. -/
theorem isInvolutiveHomNovikov_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsInvolutiveHomNovikov μ α =
      (IsMultiplicativeHomNovikov μ α ∧ α.comp α = LinearMap.id) := rfl

/-- Characterization of `HomAlgebra.IsInvolutiveHomNovikov`. -/
@[simp, grind =] theorem isInvolutiveHomNovikov_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    IsInvolutiveHomNovikov μ α ↔
      IsMultiplicativeHomNovikov μ α ∧ α.comp α = LinearMap.id := Iff.rfl

/-- Underlying multiplicative Hom-Novikov structure of an involutive Hom-Novikov algebra. -/
theorem IsInvolutiveHomNovikov.isMultiplicativeHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsInvolutiveHomNovikov μ α) :
    IsMultiplicativeHomNovikov μ α := h.1

/-- Underlying `IsHomNovikov` structure of an involutive Hom-Novikov algebra. -/
theorem IsInvolutiveHomNovikov.isHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsInvolutiveHomNovikov μ α) : IsHomNovikov μ α := h.1.1

/-- Underlying multiplicativity of `α` in an involutive Hom-Novikov algebra. -/
theorem IsInvolutiveHomNovikov.isMultiplicative {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsInvolutiveHomNovikov μ α) : IsMultiplicative μ α := h.1.2

/-- Involution identity `α.comp α = LinearMap.id` in an involutive Hom-Novikov algebra. -/
theorem IsInvolutiveHomNovikov.comp_self {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsInvolutiveHomNovikov μ α) : α.comp α = LinearMap.id := h.2

/-- Pointwise involution identity `α (α x) = x` in an involutive Hom-Novikov algebra. -/
theorem IsInvolutiveHomNovikov.apply_apply {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsInvolutiveHomNovikov μ α) (x : A) : α (α x) = x := by
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using congr($(h.comp_self) x)

/-- Canonical self-inverse `R`-linear equivalence `A ≃ₗ[R] A` attached to the twisting map `α` of an
involutive Hom-Novikov algebra. -/
def IsInvolutiveHomNovikov.toLinearEquiv {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsInvolutiveHomNovikov μ α) : A ≃ₗ[R] A :=
  LinearEquiv.ofLinearMap α α h.comp_self h.comp_self

/-- Definitional unfolding of `HomAlgebra.IsInvolutiveHomNovikov.toLinearEquiv`. -/
theorem IsInvolutiveHomNovikov.toLinearEquiv_def {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsInvolutiveHomNovikov μ α) :
    h.toLinearEquiv = LinearEquiv.ofLinearMap α α h.comp_self h.comp_self := rfl

@[simp, grind =] theorem IsInvolutiveHomNovikov.toLinearEquiv_toLinearMap {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsInvolutiveHomNovikov μ α) :
    h.toLinearEquiv.toLinearMap = α := rfl

@[simp, grind =] theorem IsInvolutiveHomNovikov.toLinearEquiv_apply {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsInvolutiveHomNovikov μ α) (x : A) :
    h.toLinearEquiv x = α x := rfl

@[simp, grind =] theorem IsInvolutiveHomNovikov.toLinearEquiv_symm {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsInvolutiveHomNovikov μ α) :
    h.toLinearEquiv.symm = h.toLinearEquiv := rfl

end Predicates

/-! ### 2. Sub-Adjacent Hom-Lie Admissibility and Cyclic Commutator Identities -/

section SubAdjacentHomLie
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Rearranged Hom-Novikov left-symmetry identity
`μ (α x) (μ y z) - μ (α y) (μ x z) = μ (commBilin μ x y) (α z)`. -/
theorem IsHomNovikov.twist_mul_sub_swap {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikov μ α) (x y z : A) :
    μ (α x) (μ y z) - μ (α y) (μ x z) = μ (commBilin μ x y) (α z) := by
  have hassoc := h.assoc_symm x y z
  rw [commBilin_apply, map_sub, LinearMap.sub_apply]
  exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr hassoc]; abel)

/-- Left-commutator cyclic identity
`[x, y] * α z + [y, z] * α x + [z, x] * α y = 0` in any Hom-Novikov `R`-algebra. -/
theorem IsHomNovikov.commBilin_mul_twist_cyclic {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikov μ α) (x y z : A) :
    μ (commBilin μ x y) (α z) + μ (commBilin μ y z) (α x) + μ (commBilin μ z x) (α y) = 0 := by
  simp only [commBilin_apply, map_sub, LinearMap.sub_apply]
  rw [h.mul_right_comm x y z, h.mul_right_comm y z x, h.mul_right_comm z x y]
  abel

/-- Right-commutator cyclic identity
`α x * [y, z] + α y * [z, x] + α z * [x, y] = 0` in any Hom-Novikov `R`-algebra. -/
theorem IsHomNovikov.twist_mul_commBilin_cyclic {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikov μ α) (x y z : A) :
    μ (α x) (commBilin μ y z) + μ (α y) (commBilin μ z x) + μ (α z) (commBilin μ x y) = 0 := by
  have h1 := h.twist_mul_sub_swap x y z
  have h2 := h.twist_mul_sub_swap y z x
  have h3 := h.twist_mul_sub_swap z x y
  calc
    μ (α x) (commBilin μ y z) + μ (α y) (commBilin μ z x) + μ (α z) (commBilin μ x y)
        = (μ (α x) (μ y z) - μ (α y) (μ x z)) + (μ (α y) (μ z x) - μ (α z) (μ y x)) +
            (μ (α z) (μ x y) - μ (α x) (μ z y)) := by
          simp only [commBilin_apply, map_sub]; abel
    _ = μ (commBilin μ x y) (α z) + μ (commBilin μ y z) (α x) + μ (commBilin μ z x) (α y) := by
          rw [h1, h2, h3]
    _ = 0 := h.commBilin_mul_twist_cyclic x y z

/-- **Yuan--You Hom-Jacobi theorem**: the commutator bracket `commBilin μ` of any Hom-Novikov
`R`-algebra `(μ, α)` satisfies `HomJacobi (commBilin μ) α`. -/
theorem IsHomNovikov.homJacobi_commBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikov μ α) : HomJacobi (commBilin μ) α :=
  homJacobi_iff.mpr fun x y z ↦ by
    calc
      commBilin μ (commBilin μ x y) (α z) + commBilin μ (commBilin μ z x) (α y) +
          commBilin μ (commBilin μ y z) (α x)
          = (μ (commBilin μ x y) (α z) + μ (commBilin μ y z) (α x) +
              μ (commBilin μ z x) (α y)) -
            (μ (α x) (commBilin μ y z) + μ (α y) (commBilin μ z x) +
              μ (α z) (commBilin μ x y)) := by
            simp only [commBilin_apply]; abel
      _ = 0 := by rw [h.commBilin_mul_twist_cyclic x y z, h.twist_mul_commBilin_cyclic x y z,
                    sub_zero]

/-- **Sub-adjacent Hom-Lie admissibility**: for every Hom-Novikov `R`-algebra `(μ, α)`,
`(commBilin μ, α)` is a Hom-Lie `R`-algebra. -/
theorem IsHomNovikov.isHomLie_commBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikov μ α) : IsHomLie (commBilin μ) α :=
  isHomLie_iff.mpr ⟨isSkewBilin_commBilin μ, h.homJacobi_commBilin⟩

/-- In a multiplicative Hom-Novikov `R`-algebra `(μ, α)`, the twisting map `α` is multiplicative
with respect to the sub-adjacent commutator bracket `commBilin μ`. -/
theorem IsMultiplicativeHomNovikov.commBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicativeHomNovikov μ α) : IsMultiplicative (commBilin μ) α :=
  h.isMultiplicative.commBilin

end SubAdjacentHomLie

/-! ### 3. Yau Twisting, Higher Twists, and Regular/Involutive Untwisting -/

section TwistingAndUntwisting
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Yau twisting of Hom-Novikov algebras**: if `β` is multiplicative for `μ` and `(μ, α)` is a
Hom-Novikov `R`-algebra, then `(twistBilin μ β, β.comp α)` is a Hom-Novikov `R`-algebra. -/
theorem IsMultiplicative.isHomNovikov_twistBilin {μ : A →ₗ[R] A →ₗ[R] A}
    {α β : Module.End R A} (hβ : IsMultiplicative μ β) (hμ : IsHomNovikov μ α) :
    IsHomNovikov (twistBilin μ β) (β.comp α) := by
  have hβ' := isMultiplicative_iff.mp hβ
  refine isHomNovikov_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [twistBilin_apply, LinearMap.comp_apply, ← hβ' (μ x y) (α z), ← hβ' (μ x z) (α y),
      hμ.mul_right_comm x y z]
  · simp only [twistBilin_apply, LinearMap.comp_apply, ← hβ' (μ x y) (α z), ← hβ' (α x) (μ y z),
      ← hβ' (μ y x) (α z), ← hβ' (α y) (μ x z), ← map_sub, hμ.assoc_symm x y z]

/-- If `β` and `α` are multiplicative for `μ`, `(μ, α)` is Hom-Novikov, and `Commute β α` holds,
then `(twistBilin μ β, β.comp α)` is a multiplicative Hom-Novikov `R`-algebra. -/
theorem IsMultiplicative.isMultiplicativeHomNovikov_twistBilin {μ : A →ₗ[R] A →ₗ[R] A}
    {α β : Module.End R A} (hβ : IsMultiplicative μ β) (hμ : IsHomNovikov μ α)
    (hα : IsMultiplicative μ α) (hcomm : Commute β α) :
    IsMultiplicativeHomNovikov (twistBilin μ β) (β.comp α) :=
  ⟨hβ.isHomNovikov_twistBilin hμ, hβ.twistBilin_self.comp (hα.twistBilin_of_commute hcomm)⟩

/-- Twisting a multiplicative Hom-Novikov `R`-algebra `(μ, α)` along a `μ`-multiplicative
endomorphism `β` commuting with `α` produces a multiplicative Hom-Novikov `R`-algebra
`(twistBilin μ β, β.comp α)`. -/
theorem IsMultiplicativeHomNovikov.twistBilin_of_commute {μ : A →ₗ[R] A →ₗ[R] A}
    {α β : Module.End R A} (h : IsMultiplicativeHomNovikov μ α) (hβ : IsMultiplicative μ β)
    (hcomm : Commute β α) :
    IsMultiplicativeHomNovikov (twistBilin μ β) (β.comp α) :=
  hβ.isMultiplicativeHomNovikov_twistBilin h.isHomNovikov h.isMultiplicative hcomm

/-- **Yau twist from a left Novikov algebra**: if `μ` is an untwisted left Novikov `R`-bilinear
multiplication and `α` is multiplicative for `μ`, then `(twistBilin μ α, α)` is a multiplicative
Hom-Novikov `R`-algebra. -/
theorem IsMultiplicative.isMultiplicativeHomNovikov_twistBilin_of_leftNovikov
    {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hμ : NovikovPoisson.IsLeftNovikovBilin μ) (hα : IsMultiplicative μ α) :
    IsMultiplicativeHomNovikov (twistBilin μ α) α :=
  ⟨hα.isHomNovikov_twistBilin ((isHomNovikov_id_iff μ).mpr hμ), hα.twistBilin_self⟩

/-- **Higher Yau twists**: for any multiplicative Hom-Novikov `R`-algebra `(μ, α)` and `n : ℕ`,
`(twistBilin μ (α ^ n), α ^ (n + 1))` is a multiplicative Hom-Novikov `R`-algebra. -/
theorem IsMultiplicativeHomNovikov.twistBilin_pow {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicativeHomNovikov μ α) (n : ℕ) :
    IsMultiplicativeHomNovikov (twistBilin μ (α ^ n)) (α ^ (n + 1)) := by
  have hcomp : (α ^ n).comp α = α ^ (n + 1) := by rw [pow_succ]; rfl
  rw [← hcomp]
  exact h.twistBilin_of_commute (h.isMultiplicative.pow n) ((Commute.refl α).pow_left n)

/-- Diagonal vanishing of any endomorphism twist `twistBilin (commBilin μ) β` in arbitrary
characteristic. -/
@[grind =]
theorem twistBilin_commBilin_self_eq_zero (μ : A →ₗ[R] A →ₗ[R] A) (β : Module.End R A) (x : A) :
    twistBilin (commBilin μ) β x x = 0 := by
  simp only [twistBilin_apply, commBilin_apply, sub_self, map_zero]

/-- **Regular Hom-Novikov untwisting**: for a multiplicative Hom-Novikov `R`-algebra
`(μ, α.toLinearMap)` whose twisting map `α : A ≃ₗ[R] A` is an `R`-linear equivalence,
`twistBilin μ α.symm.toLinearMap` is an untwisted left Novikov `R`-bilinear multiplication. -/
theorem IsMultiplicativeHomNovikov.isLeftNovikovBilin_twistBilin_symm
    {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsMultiplicativeHomNovikov μ α.toLinearMap) :
    NovikovPoisson.IsLeftNovikovBilin (twistBilin μ α.symm.toLinearMap) := by
  rw [← isHomNovikov_id_iff, ← α.symm_comp]
  exact h.isMultiplicative.symm.isHomNovikov_twistBilin h.isHomNovikov

/-- **Regular sub-adjacent Lie untwisting**: for a regular Hom-Novikov `R`-algebra
`(μ, α.toLinearMap)`, `twistBilin (commBilin μ) α.symm.toLinearMap` is an untwisted Hom-Lie bracket
at `LinearMap.id`. -/
theorem IsMultiplicativeHomNovikov.isHomLie_twistBilin_commBilin_symm
    {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsMultiplicativeHomNovikov μ α.toLinearMap) :
    IsHomLie (twistBilin (HomAlgebra.commBilin μ) α.symm.toLinearMap) LinearMap.id := by
  rw [← α.symm_comp]
  exact h.isMultiplicative.symm.commBilin.isHomLie_twistBilin h.isHomNovikov.isHomLie_commBilin

/-- Canonical `LieRing A` structure untwisted via `α.symm` from a regular Hom-Novikov `R`-algebra
`(μ, α.toLinearMap)`. -/
@[instance_reducible]
def lieRingOfRegularHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsMultiplicativeHomNovikov μ α.toLinearMap) : LieRing A :=
  lieRingOfIsHomLieId h.isHomLie_twistBilin_commBilin_symm
    (twistBilin_commBilin_self_eq_zero μ α.symm.toLinearMap)

/-- Canonical `LieAlgebra R A` structure untwisted via `α.symm` from a regular Hom-Novikov
`R`-algebra `(μ, α.toLinearMap)`. -/
@[instance_reducible]
def lieAlgebraOfRegularHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsMultiplicativeHomNovikov μ α.toLinearMap) :
    @LieAlgebra R A _ (lieRingOfRegularHomNovikov h) :=
  lieAlgebraOfIsHomLieId h.isHomLie_twistBilin_commBilin_symm
    (twistBilin_commBilin_self_eq_zero μ α.symm.toLinearMap)

/-- **Involutive Hom-Novikov untwisting**: for an involutive Hom-Novikov `R`-algebra `(μ, α)`,
`twistBilin μ α` is an untwisted left Novikov `R`-bilinear multiplication. -/
theorem IsInvolutiveHomNovikov.isLeftNovikovBilin_twistBilin
    {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} (h : IsInvolutiveHomNovikov μ α) :
    NovikovPoisson.IsLeftNovikovBilin (twistBilin μ α) :=
  IsMultiplicativeHomNovikov.isLeftNovikovBilin_twistBilin_symm (α := h.toLinearEquiv)
    h.isMultiplicativeHomNovikov

/-- **Involutive sub-adjacent Lie untwisting**: for an involutive Hom-Novikov `R`-algebra `(μ, α)`,
`twistBilin (commBilin μ) α` is an untwisted Hom-Lie bracket at `LinearMap.id`. -/
theorem IsInvolutiveHomNovikov.isHomLie_twistBilin_commBilin
    {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} (h : IsInvolutiveHomNovikov μ α) :
    IsHomLie (twistBilin (commBilin μ) α) LinearMap.id :=
  IsMultiplicativeHomNovikov.isHomLie_twistBilin_commBilin_symm (α := h.toLinearEquiv)
    h.isMultiplicativeHomNovikov

/-- Canonical `LieRing A` structure untwisted via `α` from an involutive Hom-Novikov `R`-algebra
`(μ, α)`. -/
@[instance_reducible]
def lieRingOfInvolutiveHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsInvolutiveHomNovikov μ α) : LieRing A :=
  lieRingOfIsHomLieId h.isHomLie_twistBilin_commBilin
    (twistBilin_commBilin_self_eq_zero μ α)

/-- Canonical `LieAlgebra R A` structure untwisted via `α` from an involutive Hom-Novikov
`R`-algebra `(μ, α)`. -/
@[instance_reducible]
def lieAlgebraOfInvolutiveHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsInvolutiveHomNovikov μ α) :
    @LieAlgebra R A _ (lieRingOfInvolutiveHomNovikov h) :=
  lieAlgebraOfIsHomLieId h.isHomLie_twistBilin_commBilin
    (twistBilin_commBilin_self_eq_zero μ α)

end TwistingAndUntwisting

/-! ### 4. Operator Constructions on Commutative Hom-Associative Algebras -/

section OperatorConstructions
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma rightOpMul_mul_right_comm_of_commute {cdot : A →ₗ[R] A →ₗ[R] A}
    {α d : Module.End R A} (hCA : IsCommHomAssoc cdot α) (hcomm : Commute d α) (x y z : A) :
    NovikovPoisson.rightOpMul cdot d (NovikovPoisson.rightOpMul cdot d x y) (α z) =
      NovikovPoisson.rightOpMul cdot d (NovikovPoisson.rightOpMul cdot d x z) (α y) := by
  have hassoc := isHomAssoc_iff.mp hCA.isHomAssoc
  have hcomm_cdot := isCommBilin_iff.mp hCA.isCommBilin
  have hdα : ∀ w : A, d (α w) = α (d w) := fun w ↦ congr($(hcomm.eq) w)
  simp only [NovikovPoisson.rightOpMul_apply, hdα]
  rw [← hassoc x (d y) (d z), hcomm_cdot (d y) (d z), hassoc x (d z) (d y)]

/-- If `α` is multiplicative for `cdot` and `d` commutes with `α`, then `α` is multiplicative for
`NovikovPoisson.rightOpMul cdot d`. -/
theorem IsMultiplicative.rightOpMul_of_commute {cdot : A →ₗ[R] A →ₗ[R] A} {α d : Module.End R A}
    (hmult : IsMultiplicative cdot α) (hcomm : Commute d α) :
    IsMultiplicative (NovikovPoisson.rightOpMul cdot d) α :=
  isMultiplicative_iff.mpr fun x y ↦ by
    have hdα : d (α y) = α (d y) := congr($(hcomm.eq) y)
    simp only [NovikovPoisson.rightOpMul_apply, isMultiplicative_iff.mp hmult x (d y), hdα]

/-- **Gel'fand--Dorfman Hom-Novikov construction** (Yau; Yuan--You): if `(cdot, α)` is a
commutative Hom-associative `R`-algebra and `d` is a derivation of `cdot` commuting with `α`, then
`(NovikovPoisson.rightOpMul cdot d, α)` is a Hom-Novikov `R`-algebra. -/
theorem isHomNovikov_rightOpMul_of_derivation {cdot : A →ₗ[R] A →ₗ[R] A} {α d : Module.End R A}
    (hCA : IsCommHomAssoc cdot α) (hcomm : Commute d α) (hd : IsBilinDerivation cdot d) :
    IsHomNovikov (NovikovPoisson.rightOpMul cdot d) α := by
  have hassoc := isHomAssoc_iff.mp hCA.isHomAssoc
  have hcomm_cdot := isCommBilin_iff.mp hCA.isCommBilin
  have hd_apply := isBilinDerivation_iff.mp hd
  have hdα : ∀ w : A, d (α w) = α (d w) := fun w ↦ congr($(hcomm.eq) w)
  have key : ∀ x y z : A,
      NovikovPoisson.rightOpMul cdot d (NovikovPoisson.rightOpMul cdot d x y) (α z) -
          NovikovPoisson.rightOpMul cdot d (α x) (NovikovPoisson.rightOpMul cdot d y z) =
        -cdot (cdot x y) (α (d (d z))) := fun x y z ↦ by
    simp only [NovikovPoisson.rightOpMul_apply, hdα, hd_apply y (d z), map_add]
    rw [← hassoc x (d y) (d z), hassoc x y (d (d z))]
    abel
  refine isHomNovikov_iff.mpr ⟨rightOpMul_mul_right_comm_of_commute hCA hcomm, fun x y z ↦ ?_⟩
  rw [key x y z, key y x z, hcomm_cdot x y]

/-- Multiplicative refinement of `isHomNovikov_rightOpMul_of_derivation`: when `α` is also
multiplicative for `cdot`, `(NovikovPoisson.rightOpMul cdot d, α)` is a multiplicative Hom-Novikov
`R`-algebra. -/
theorem isMultiplicativeHomNovikov_rightOpMul_of_derivation {cdot : A →ₗ[R] A →ₗ[R] A}
    {α d : Module.End R A} (hCA : IsCommHomAssoc cdot α) (hmult : IsMultiplicative cdot α)
    (hcomm : Commute d α) (hd : IsBilinDerivation cdot d) :
    IsMultiplicativeHomNovikov (NovikovPoisson.rightOpMul cdot d) α :=
  ⟨isHomNovikov_rightOpMul_of_derivation hCA hcomm hd, hmult.rightOpMul_of_commute hcomm⟩

/-- If `(cdot, α)` is Hom-associative and `d` commutes with `α` and satisfies the averaging-type
identity `d (cdot x (d y)) = cdot (d x) (d y)`, then `(NovikovPoisson.rightOpMul cdot d, α)` is
Hom-associative. -/
theorem isHomAssoc_rightOpMul_of_averaging {cdot : A →ₗ[R] A →ₗ[R] A} {α d : Module.End R A}
    (hassoc : IsHomAssoc cdot α) (hcomm : Commute d α)
    (hd : ∀ x y : A, d (cdot x (d y)) = cdot (d x) (d y)) :
    IsHomAssoc (NovikovPoisson.rightOpMul cdot d) α :=
  isHomAssoc_iff.mpr fun x y z ↦ by
    have hdα : d (α z) = α (d z) := congr($(hcomm.eq) z)
    simp only [NovikovPoisson.rightOpMul_apply, hd y z, hdα,
      isHomAssoc_iff.mp hassoc x (d y) (d z)]

/-- **Averaging Hom-Novikov construction** (Yuan--You): if `(cdot, α)` is a commutative
Hom-associative `R`-algebra and `d` commutes with `α` and satisfies
`d (cdot x (d y)) = cdot (d x) (d y)`, then `(NovikovPoisson.rightOpMul cdot d, α)` is a
Hom-Novikov `R`-algebra. -/
theorem isHomNovikov_rightOpMul_of_averaging {cdot : A →ₗ[R] A →ₗ[R] A} {α d : Module.End R A}
    (hCA : IsCommHomAssoc cdot α) (hcomm : Commute d α)
    (hd : ∀ x y : A, d (cdot x (d y)) = cdot (d x) (d y)) :
    IsHomNovikov (NovikovPoisson.rightOpMul cdot d) α := by
  have hHA := isHomAssoc_iff.mp (isHomAssoc_rightOpMul_of_averaging hCA.isHomAssoc hcomm hd)
  refine isHomNovikov_iff.mpr ⟨rightOpMul_mul_right_comm_of_commute hCA hcomm, fun x y z ↦ ?_⟩
  rw [← hHA x y z, sub_self, ← hHA y x z, sub_self]

/-- Multiplicative refinement of `isHomNovikov_rightOpMul_of_averaging`: when `α` is also
multiplicative for `cdot`, `(NovikovPoisson.rightOpMul cdot d, α)` is a multiplicative Hom-Novikov
`R`-algebra. -/
theorem isMultiplicativeHomNovikov_rightOpMul_of_averaging {cdot : A →ₗ[R] A →ₗ[R] A}
    {α d : Module.End R A} (hCA : IsCommHomAssoc cdot α) (hmult : IsMultiplicative cdot α)
    (hcomm : Commute d α) (hd : ∀ x y : A, d (cdot x (d y)) = cdot (d x) (d y)) :
    IsMultiplicativeHomNovikov (NovikovPoisson.rightOpMul cdot d) α :=
  ⟨isHomNovikov_rightOpMul_of_averaging hCA hcomm hd, hmult.rightOpMul_of_commute hcomm⟩

end OperatorConstructions

section SharpnessOfMultiplicative

/-- On `A = R`, ordinary ring multiplication `LinearMap.mul R R` is commutative Hom-associative
with respect to the scalar twisting map `(2 : R) • LinearMap.id`. -/
theorem isCommHomAssoc_mul_two_smul_id (R : Type*) [CommRing R] :
    IsCommHomAssoc (LinearMap.mul R R) ((2 : R) • (LinearMap.id : Module.End R R)) :=
  isCommHomAssoc_iff.mpr ⟨isHomAssoc_iff.mpr fun x y z ↦ by
    simp only [LinearMap.mul_apply', LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring,
    isCommBilin_mul⟩

/-- On `A = R` with `cdot = LinearMap.mul R R`, `α = (2 : R) • LinearMap.id`, and
`d = LinearMap.id`, all hypotheses and the Hom-Novikov conclusion of
`isHomNovikov_rightOpMul_of_averaging` hold over every commutative ring `R`. -/
theorem isHomNovikov_rightOpMul_mul_id_two_smul_id (R : Type*) [CommRing R] :
    IsCommHomAssoc (LinearMap.mul R R) ((2 : R) • (LinearMap.id : Module.End R R)) ∧
      Commute (LinearMap.id : Module.End R R) ((2 : R) • (LinearMap.id : Module.End R R)) ∧
      (∀ x y : R, (LinearMap.id (R := R)) (LinearMap.mul R R x (LinearMap.id (R := R) y)) =
        LinearMap.mul R R (LinearMap.id (R := R) x) (LinearMap.id (R := R) y)) ∧
      IsHomNovikov (NovikovPoisson.rightOpMul (LinearMap.mul R R) (LinearMap.id : Module.End R R))
        ((2 : R) • (LinearMap.id : Module.End R R)) := by
  have hCA := isCommHomAssoc_mul_two_smul_id R
  have hcomm : Commute (LinearMap.id : Module.End R R) ((2 : R) • LinearMap.id) :=
    Commute.one_left _
  have hd : ∀ x y : R, (LinearMap.id (R := R)) (LinearMap.mul R R x (LinearMap.id (R := R) y)) =
      LinearMap.mul R R (LinearMap.id (R := R) x) (LinearMap.id (R := R) y) := fun _ _ ↦ rfl
  exact ⟨hCA, hcomm, hd, isHomNovikov_rightOpMul_of_averaging hCA hcomm hd⟩

/-- Exact characterization of multiplicativity for `NovikovPoisson.rightOpMul (LinearMap.mul R R)
LinearMap.id` under `(2 : R) • LinearMap.id`: it holds if and only if `(2 : R) = 0`. -/
theorem isMultiplicative_rightOpMul_mul_id_two_smul_id_iff (R : Type*) [CommRing R] :
    IsMultiplicative (NovikovPoisson.rightOpMul (LinearMap.mul R R) (LinearMap.id : Module.End R R))
        ((2 : R) • (LinearMap.id : Module.End R R)) ↔ (2 : R) = 0 := by
  refine ⟨fun h ↦ ?_, fun h2 ↦ ?_⟩
  · have h11 := isMultiplicative_iff.mp h 1 1
    simp only [NovikovPoisson.rightOpMul_apply, LinearMap.mul_apply', LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, mul_one] at h11
    calc
      (2 : R) = 2 * 2 - 2 := by ring
      _ = 2 - 2 := by rw [← h11]
      _ = 0 := sub_self 2
  · rw [h2, zero_smul]
    exact isMultiplicative_iff.mpr fun x y ↦ by simp

/-- **Sharpness of `IsMultiplicative cdot α`**: whenever `(2 : R) ≠ 0`,
`NovikovPoisson.rightOpMul (LinearMap.mul R R) LinearMap.id` is Hom-Novikov under
`(2 : R) • LinearMap.id`, yet `(2 : R) • LinearMap.id` is not multiplicative. -/
theorem not_isMultiplicative_rightOpMul_mul_id_two_smul_id {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    ¬ IsMultiplicative (NovikovPoisson.rightOpMul (LinearMap.mul R R) LinearMap.id)
        ((2 : R) • (LinearMap.id : Module.End R R)) :=
  fun h ↦ h2 ((isMultiplicative_rightOpMul_mul_id_two_smul_id_iff R).mp h)

/-- Over any characteristic-zero field `F`, `(2 : F) • LinearMap.id` fails to be multiplicative for
`NovikovPoisson.rightOpMul (LinearMap.mul F F) LinearMap.id`. -/
theorem not_isMultiplicative_rightOpMul_mul_id_two_smul_id_of_charZero (F : Type*) [Field F]
    [CharZero F] :
    ¬ IsMultiplicative (NovikovPoisson.rightOpMul (LinearMap.mul F F) LinearMap.id)
        ((2 : F) • (LinearMap.id : Module.End F F)) :=
  not_isMultiplicative_rightOpMul_mul_id_two_smul_id two_ne_zero

end SharpnessOfMultiplicative

/-! ### 5. Non-Derivation Operator Model on Dual-Number Polynomials -/

section DualNumberPolynomials
variable {R : Type*} [CommRing R]

/-- Idempotent `R`-linear projection `f(t) + θ g(t) ↦ f(t)` on `DualNumber (Polynomial R)`,
realized as `x ↦ TrivSqZeroExt.inl x.fst`. -/
noncomputable def dualPolyProj : Module.End R (DualNumber (Polynomial R)) where
  toFun x := TrivSqZeroExt.inl x.fst
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Definitional unfolding of `HomAlgebra.dualPolyProj`. -/
theorem dualPolyProj_def :
    (dualPolyProj (R := R) : Module.End R (DualNumber (Polynomial R))) =
      { toFun := fun x ↦ TrivSqZeroExt.inl x.fst
        map_add' := fun x y ↦ by ext <;> simp
        map_smul' := fun r x ↦ by ext <;> simp } := rfl

@[simp, grind =] theorem dualPolyProj_apply (x : DualNumber (Polynomial R)) :
    dualPolyProj x = TrivSqZeroExt.inl x.fst := rfl

@[grind =] theorem fst_dualPolyProj (x : DualNumber (Polynomial R)) :
    (dualPolyProj x).fst = x.fst := rfl

@[grind =] theorem snd_dualPolyProj (x : DualNumber (Polynomial R)) :
    (dualPolyProj x).snd = 0 := rfl

/-- `dualPolyProj` is idempotent (`dualPolyProj ∘ dualPolyProj = dualPolyProj`). -/
@[simp, grind =] theorem dualPolyProj_comp_self :
    (dualPolyProj (R := R)).comp dualPolyProj = dualPolyProj := by ext x <;> simp

/-- Polynomial-shift `R`-linear endomorphism `f(t) + θ g(t) ↦ f(t + c)` on
`DualNumber (Polynomial R)`, sending `x` to
`TrivSqZeroExt.inl (x.fst.comp (Polynomial.X + Polynomial.C c))`. -/
noncomputable def dualPolyShift (c : R) : Module.End R (DualNumber (Polynomial R)) where
  toFun x := TrivSqZeroExt.inl (x.fst.comp (Polynomial.X + Polynomial.C c))
  map_add' x y := by ext <;> simp
  map_smul' r x :=
    TrivSqZeroExt.ext
      (by simp only [RingHom.id_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_smul,
            Polynomial.smul_eq_C_mul, Polynomial.C_mul_comp])
      (by simp)

/-- Definitional unfolding of `HomAlgebra.dualPolyShift`. -/
theorem dualPolyShift_def (c : R) :
    dualPolyShift c =
      { toFun := fun (x : DualNumber (Polynomial R)) ↦
          TrivSqZeroExt.inl (x.fst.comp (Polynomial.X + Polynomial.C c))
        map_add' := fun x y ↦ by ext <;> simp
        map_smul' := fun r x ↦
          TrivSqZeroExt.ext
            (by simp only [RingHom.id_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_smul,
                  Polynomial.smul_eq_C_mul, Polynomial.C_mul_comp])
            (by simp) } := rfl

@[simp, grind =] theorem dualPolyShift_apply (c : R) (x : DualNumber (Polynomial R)) :
    dualPolyShift c x = TrivSqZeroExt.inl (x.fst.comp (Polynomial.X + Polynomial.C c)) := rfl

@[grind =] theorem fst_dualPolyShift (c : R) (x : DualNumber (Polynomial R)) :
    (dualPolyShift c x).fst = x.fst.comp (Polynomial.X + Polynomial.C c) := rfl

@[grind =] theorem snd_dualPolyShift (c : R) (x : DualNumber (Polynomial R)) :
    (dualPolyShift c x).snd = 0 := rfl

/-- Over any nontrivial commutative ring `R` (regardless of characteristic), `dualPolyProj` is not
a derivation of `LinearMap.mul R (DualNumber (Polynomial R))`, witnessed on `(1, 1)`. -/
theorem not_isBilinDerivation_mul_dualPolyProj [Nontrivial R] :
    ¬ IsBilinDerivation (LinearMap.mul R (DualNumber (Polynomial R))) dualPolyProj := by
  intro hd
  have h11 := congr($(isBilinDerivation_iff.mp hd 1 1).fst)
  simp only [LinearMap.mul_apply', dualPolyProj_apply, mul_one, one_mul, TrivSqZeroExt.fst_one,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_add] at h11
  have h10 : (1 : Polynomial R) = 0 := by
    calc
      (1 : Polynomial R) = (1 + 1) - 1 := by ring
      _ = 1 - 1 := by rw [← h11]
      _ = 0 := sub_self 1
  exact one_ne_zero h10

/-- `dualPolyProj` satisfies the averaging identity
`dualPolyProj (x * dualPolyProj y) = dualPolyProj x * dualPolyProj y` on
`DualNumber (Polynomial R)`. -/
theorem dualPolyProj_mul_dualPolyProj (x y : DualNumber (Polynomial R)) :
    dualPolyProj (LinearMap.mul R (DualNumber (Polynomial R)) x (dualPolyProj y)) =
      LinearMap.mul R (DualNumber (Polynomial R)) (dualPolyProj x) (dualPolyProj y) := by
  ext <;> simp

/-- The untwisted right-operator product
`NovikovPoisson.rightOpMul (LinearMap.mul R (DualNumber (Polynomial R))) dualPolyProj` is a left
Novikov `R`-bilinear multiplication over every commutative ring `R`. -/
theorem isLeftNovikovBilin_rightOpMul_mul_dualPolyProj :
    NovikovPoisson.IsLeftNovikovBilin
      (NovikovPoisson.rightOpMul (LinearMap.mul R (DualNumber (Polynomial R))) dualPolyProj) :=
  NovikovPoisson.isLeftNovikovBilin_rightOpMul_of_averaging Algebra.isCommAssocBilin_mul
    dualPolyProj_mul_dualPolyProj

/-- Explicit formula for the untwisted right-operator product on `DualNumber (Polynomial R)`:
`(f₁ + θ g₁) *₁ (f₂ + θ g₂) = f₁ f₂ + θ (g₁ f₂)`. -/
theorem rightOpMul_mul_dualPolyProj_apply_inl_add_inr (f₁ g₁ f₂ g₂ : Polynomial R) :
    NovikovPoisson.rightOpMul (LinearMap.mul R (DualNumber (Polynomial R))) dualPolyProj
        (TrivSqZeroExt.inl f₁ + TrivSqZeroExt.inr g₁)
        (TrivSqZeroExt.inl f₂ + TrivSqZeroExt.inr g₂) =
      TrivSqZeroExt.inl (f₁ * f₂) + TrivSqZeroExt.inr (g₁ * f₂) := by
  ext <;> simp

/-- Explicit monomial generator formula for the untwisted right-operator product:
`(X ^ n₁ + θ X ^ m₁) *₁ (X ^ n₂ + θ X ^ m₂) = X ^ (n₁ + n₂) + θ X ^ (m₁ + n₂)`. -/
theorem rightOpMul_mul_dualPolyProj_monomial_add (n₁ m₁ n₂ m₂ : ℕ) :
    NovikovPoisson.rightOpMul (LinearMap.mul R (DualNumber (Polynomial R))) dualPolyProj
        (TrivSqZeroExt.inl (Polynomial.X ^ n₁) + TrivSqZeroExt.inr (Polynomial.X ^ m₁))
        (TrivSqZeroExt.inl (Polynomial.X ^ n₂) + TrivSqZeroExt.inr (Polynomial.X ^ m₂)) =
      TrivSqZeroExt.inl (Polynomial.X ^ (n₁ + n₂)) +
        TrivSqZeroExt.inr (Polynomial.X ^ (m₁ + n₂)) := by
  rw [rightOpMul_mul_dualPolyProj_apply_inl_add_inr, ← pow_add, ← pow_add]

/-- Every shift operator `dualPolyShift c` is a multiplicative endomorphism of
`LinearMap.mul R (DualNumber (Polynomial R))`. -/
theorem isMultiplicative_mul_dualPolyShift (c : R) :
    IsMultiplicative (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c) :=
  isMultiplicative_iff.mpr fun x y ↦ by ext <;> simp

/-- `dualPolyProj` commutes with `dualPolyShift c` for every `c : R`. -/
theorem commute_dualPolyProj_dualPolyShift (c : R) :
    Commute (dualPolyProj (R := R)) (dualPolyShift c) := by
  ext x <;> simp

/-- The Yau-twisted product `bullet_c := twistBilin (LinearMap.mul R _) (dualPolyShift c)` is a
commutative Hom-associative `R`-algebra with twisting map `dualPolyShift c`. -/
theorem isCommHomAssoc_twistBilin_mul_dualPolyShift (c : R) :
    IsCommHomAssoc
      (twistBilin (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c))
      (dualPolyShift c) :=
  isCommHomAssoc_iff.mpr
    ⟨(isMultiplicative_mul_dualPolyShift c).isHomAssoc_twistBilin_of_assoc isHomAssoc_mul_id,
      isCommBilin_mul.twistBilin (dualPolyShift c)⟩

/-- `dualPolyProj` satisfies the averaging identity on the Yau-twisted product
`twistBilin (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c)`. -/
theorem dualPolyProj_twistBilin_mul_dualPolyShift_dualPolyProj (c : R)
    (x y : DualNumber (Polynomial R)) :
    dualPolyProj
        (twistBilin (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c) x
          (dualPolyProj y)) =
      twistBilin (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c)
        (dualPolyProj x) (dualPolyProj y) := by
  ext <;> simp

/-- For every `c : R`, `star_c := NovikovPoisson.rightOpMul bullet_c dualPolyProj` is
Hom-associative with twisting map `dualPolyShift c`. -/
theorem isHomAssoc_rightOpMul_twistBilin_dualPolyShift (c : R) :
    IsHomAssoc
      (NovikovPoisson.rightOpMul
        (twistBilin (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c))
        dualPolyProj)
      (dualPolyShift c) :=
  isHomAssoc_rightOpMul_of_averaging
    (isCommHomAssoc_twistBilin_mul_dualPolyShift c).isHomAssoc
    (commute_dualPolyProj_dualPolyShift c)
    (dualPolyProj_twistBilin_mul_dualPolyShift_dualPolyProj c)

/-- **Dual-number polynomial operator model**: for every `c : R`,
`star_c := NovikovPoisson.rightOpMul bullet_c dualPolyProj` with twisting map `dualPolyShift c` is
a multiplicative Hom-Novikov `R`-algebra on `DualNumber (Polynomial R)`. -/
theorem isMultiplicativeHomNovikov_rightOpMul_twistBilin_dualPolyShift (c : R) :
    IsMultiplicativeHomNovikov
      (NovikovPoisson.rightOpMul
        (twistBilin (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c))
        dualPolyProj)
      (dualPolyShift c) :=
  isMultiplicativeHomNovikov_rightOpMul_of_averaging
    (isCommHomAssoc_twistBilin_mul_dualPolyShift c)
    (isMultiplicative_mul_dualPolyShift c).twistBilin_self
    (commute_dualPolyProj_dualPolyShift c)
    (dualPolyProj_twistBilin_mul_dualPolyShift_dualPolyProj c)

/-- Explicit formula for `star_c` on decomposed elements of `DualNumber (Polynomial R)`:
`(f₁(t) + θ g₁(t)) ⋆_c (f₂(t) + θ g₂(t)) = f₁(t + c) f₂(t + c)`. -/
theorem rightOpMul_twistBilin_dualPolyShift_apply_inl_add_inr (c : R)
    (f₁ g₁ f₂ g₂ : Polynomial R) :
    NovikovPoisson.rightOpMul
        (twistBilin (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c))
        dualPolyProj
        (TrivSqZeroExt.inl f₁ + TrivSqZeroExt.inr g₁)
        (TrivSqZeroExt.inl f₂ + TrivSqZeroExt.inr g₂) =
      TrivSqZeroExt.inl
        (f₁.comp (Polynomial.X + Polynomial.C c) *
          f₂.comp (Polynomial.X + Polynomial.C c)) := by
  ext <;> simp

/-- Explicit monomial generator formula for `star_c`:
`(X ^ n₁ + θ X ^ m₁) ⋆_c (X ^ n₂ + θ X ^ m₂) = (X + C c) ^ (n₁ + n₂)`. -/
theorem rightOpMul_twistBilin_dualPolyShift_monomial_add (c : R) (n₁ m₁ n₂ m₂ : ℕ) :
    NovikovPoisson.rightOpMul
        (twistBilin (LinearMap.mul R (DualNumber (Polynomial R))) (dualPolyShift c))
        dualPolyProj
        (TrivSqZeroExt.inl (Polynomial.X ^ n₁) + TrivSqZeroExt.inr (Polynomial.X ^ m₁))
        (TrivSqZeroExt.inl (Polynomial.X ^ n₂) + TrivSqZeroExt.inr (Polynomial.X ^ m₂)) =
      TrivSqZeroExt.inl ((Polynomial.X + Polynomial.C c) ^ (n₁ + n₂)) := by
  rw [rightOpMul_twistBilin_dualPolyShift_apply_inl_add_inr, Polynomial.X_pow_comp,
    Polynomial.X_pow_comp, ← pow_add]

end DualNumberPolynomials

end HomAlgebra
