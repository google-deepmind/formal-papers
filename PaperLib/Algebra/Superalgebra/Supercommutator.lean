module

public import PaperLib.Algebra.Superalgebra.Defs
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.Algebra.Module.GradedModule.Coarsen

import TauCeti.Algebra.Group.Action.SemiconjBy
import TauCeti.RingTheory.GradedAlgebra.Coarsen
import TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Basic
import TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Generators
import TauCeti.RingTheory.GradedAlgebra.Supercommutativity.Generators

/-!
# Supercommutators, Endomorphism Lie Superalgebras, and Superderivations

This module establishes the graded Lie superalgebra identities of the Koszul supercommutator,
degree additivity on graded rings and endomorphism superspaces, the submodule structure and scalar
vanishing of graded superderivations, inner superderivations defined via parity twists, closure of
superderivations under the endomorphism supercommutator, parity coarsening of integer-graded
differential graded algebras, and explicit non-vacuity witnesses.

## Main declarations

- `Superalgebra.supercommutator_skew`, `Superalgebra.koszulSign_smul_supercommutator_swap`:
  graded skew-symmetry of the Koszul supercommutator.
- `Superalgebra.supercommutator_mul_right`, `Superalgebra.supercommutator_mul_left`:
  graded left and right Poisson (Leibniz) identities for the supercommutator.
- `Superalgebra.supercommutator_jacobi`: the graded Jacobi identity.
- `Superalgebra.supercommutator_mem`, `Superalgebra.isHomogeneous_supercommutator`:
  homogeneity preservation of the supercommutator on graded rings and linear endomorphisms.
- `Superalgebra.superderivationSubmodule`: the `R`-submodule of parity-`d` superderivations.
- `Superalgebra.IsSuperderivation.map_one`, `Superalgebra.IsSuperderivation.map_algebraMap`:
  vanishing of superderivations on the unit and on scalars from the base semiring.
- `Superalgebra.innerSuperderivation`, `Superalgebra.isSuperderivation_innerSuperderivation`:
  the inner (adjoint) superderivation `b ↦ x * b - τ_d(b) * x` of a homogeneous element `x ∈ 𝒜 d`.
- `Superalgebra.IsSuperderivation.supercommutator`: closure of superderivations under the
  endomorphism supercommutator.
- `Superalgebra.isSuperderivation_parityGrading_of_isNonUnitalDGAlgebra`,
  `Superalgebra.isSuperderivation_parityGrading_of_isDGAlgebra`,
  `Superalgebra.supercommutator_eq_zero_of_isNonUnitalDGAlgebra`:
  parity reduction of `ℤ`-graded differential graded algebras to odd square-zero superderivations.
- `Superalgebra.oddNilpotentProdMap`,
  `Superalgebra.supercommutator_oddNilpotentProdMap_prodComm_ne_zero`,
  `Superalgebra.not_isSuperderivation_id_purelyEvenGrading`:
  nontrivial witnesses for odd endomorphism supercommutators and non-superderivations.

## References

* Z. Araghi Rostami, P. Niroomand, *On the Schur multipliers of Lie superalgebras of maximal
  class*, arXiv:2309.05415 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Superalgebra

/-! ### Graded Lie superalgebra identities of `supercommutator` -/

section SupercommutatorIdentities
variable {A : Type*} [Ring A]

private lemma koszulSign_smul_mul_assoc (i j : ZMod 2) (x y : A) :
    (koszulSign i j • x) * y = koszulSign i j • (x * y) := by
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]

private lemma mul_koszulSign_smul_comm (i j : ZMod 2) (x y : A) :
    x * (koszulSign i j • y) = koszulSign i j • (x * y) := by
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]

/-- The Koszul supercommutator vanishes when its left element is `0`. -/
@[simp, grind =] theorem supercommutator_zero_arg_left (i j : ZMod 2) (y : A) :
    supercommutator i j (0 : A) y = 0 := by
  simp [supercommutator_def]

/-- The Koszul supercommutator vanishes when its right element is `0`. -/
@[simp, grind =] theorem supercommutator_zero_arg_right (i j : ZMod 2) (x : A) :
    supercommutator i j x (0 : A) = 0 := by
  simp [supercommutator_def]

/-- Left additivity of the Koszul supercommutator for fixed parities `i, j : ZMod 2`. -/
theorem supercommutator_add_left (i j : ZMod 2) (x₁ x₂ y : A) :
    supercommutator i j (x₁ + x₂) y = supercommutator i j x₁ y + supercommutator i j x₂ y := by
  rw [supercommutator_def, supercommutator_def, supercommutator_def, add_mul, mul_add, smul_add]
  abel

/-- Right additivity of the Koszul supercommutator for fixed parities `i, j : ZMod 2`. -/
theorem supercommutator_add_right (i j : ZMod 2) (x y₁ y₂ : A) :
    supercommutator i j x (y₁ + y₂) = supercommutator i j x y₁ + supercommutator i j x y₂ := by
  rw [supercommutator_def, supercommutator_def, supercommutator_def, mul_add, add_mul, smul_add]
  abel

/-- Left negation law for the Koszul supercommutator. -/
theorem supercommutator_neg_left (i j : ZMod 2) (x y : A) :
    supercommutator i j (-x) y = -supercommutator i j x y := by
  rw [supercommutator_def, supercommutator_def, neg_mul, mul_neg, smul_neg]
  abel

/-- Right negation law for the Koszul supercommutator. -/
theorem supercommutator_neg_right (i j : ZMod 2) (x y : A) :
    supercommutator i j x (-y) = -supercommutator i j x y := by
  rw [supercommutator_def, supercommutator_def, mul_neg, neg_mul, smul_neg]
  abel

/-- Left subtraction law for the Koszul supercommutator. -/
theorem supercommutator_sub_left (i j : ZMod 2) (x₁ x₂ y : A) :
    supercommutator i j (x₁ - x₂) y = supercommutator i j x₁ y - supercommutator i j x₂ y := by
  rw [sub_eq_add_neg, supercommutator_add_left, supercommutator_neg_left, ← sub_eq_add_neg]

/-- Right subtraction law for the Koszul supercommutator. -/
theorem supercommutator_sub_right (i j : ZMod 2) (x y₁ y₂ : A) :
    supercommutator i j x (y₁ - y₂) = supercommutator i j x y₁ - supercommutator i j x y₂ := by
  rw [sub_eq_add_neg, supercommutator_add_right, supercommutator_neg_right, ← sub_eq_add_neg]

/-- Swapping arguments in the Koszul supercommutator and scaling by `koszulSign i j` negates the
bracket. -/
theorem koszulSign_smul_supercommutator_swap (i j : ZMod 2) (x y : A) :
    koszulSign i j • supercommutator j i y x = -supercommutator i j x y := by
  rw [supercommutator_def, supercommutator_def, smul_sub, smul_smul, koszulSign_comm j i,
    koszulSign_mul_self, one_smul, neg_sub]

/-- Graded skew-symmetry of the Koszul supercommutator:
`[x, y]_s = -((-1) ^ (i * j) • [y, x]_s)`. -/
theorem supercommutator_skew (i j : ZMod 2) (x y : A) :
    supercommutator i j x y = -(koszulSign i j • supercommutator j i y x) := by
  rw [koszulSign_smul_supercommutator_swap, neg_neg]

/-- Left graded Poisson (Leibniz) identity for the Koszul supercommutator in its right argument. -/
theorem supercommutator_mul_right (i j k : ZMod 2) (x y z : A) :
    supercommutator i (j + k) x (y * z) =
      supercommutator i j x y * z + koszulSign i j • (y * supercommutator i k x z) := by
  rw [supercommutator_def, supercommutator_def, supercommutator_def, koszulSign_add_right,
    sub_mul, koszulSign_smul_mul_assoc, mul_sub, mul_koszulSign_smul_comm, smul_sub, smul_smul,
    mul_assoc, mul_assoc, mul_assoc]
  abel

/-- Right graded Poisson (Leibniz) identity for the Koszul supercommutator in its left argument. -/
theorem supercommutator_mul_left (i j k : ZMod 2) (x y z : A) :
    supercommutator (i + j) k (x * y) z =
      x * supercommutator j k y z + koszulSign j k • (supercommutator i k x z * y) := by
  rw [supercommutator_def, supercommutator_def, supercommutator_def, koszulSign_add_left,
    mul_sub, mul_koszulSign_smul_comm, sub_mul, koszulSign_smul_mul_assoc, smul_sub, smul_smul,
    mul_comm (koszulSign j k) (koszulSign i k), mul_assoc, mul_assoc, mul_assoc]
  abel

/-- Graded Jacobi identity for the Koszul supercommutator on a ring `A`. -/
theorem supercommutator_jacobi (i j k : ZMod 2) (x y z : A) :
    koszulSign i k • supercommutator i (j + k) x (supercommutator j k y z) +
      koszulSign j i • supercommutator j (k + i) y (supercommutator k i z x) +
      koszulSign k j • supercommutator k (i + j) z (supercommutator i j x y) = 0 := by
  have expand : ∀ (p q r : ZMod 2) (u v w : A),
      koszulSign p r • supercommutator p (q + r) u (supercommutator q r v w) =
        koszulSign p r • (u * (v * w)) -
          (koszulSign p r * koszulSign q r) • (u * (w * v)) -
          koszulSign p q • ((v * w) * u) +
          (koszulSign p q * koszulSign q r) • ((w * v) * u) := by
    intro p q r u v w
    rw [supercommutator_def, supercommutator_def, mul_sub, mul_koszulSign_smul_comm, sub_mul,
      koszulSign_smul_mul_assoc, koszulSign_add_right]
    simp only [smul_sub, smul_smul]
    have hp1 : koszulSign p r * (koszulSign p q * koszulSign p r) = koszulSign p q := by
      rw [mul_left_comm, koszulSign_mul_self, mul_one]
    have hp2 :
        koszulSign p r * (koszulSign p q * koszulSign p r * koszulSign q r) =
          koszulSign p q * koszulSign q r := by
      rw [← mul_assoc, hp1]
    rw [hp1, hp2]
    abel
  rw [expand i j k x y z, expand j k i y z x, expand k i j z x y]
  simp only [mul_assoc, koszulSign_comm j i, koszulSign_comm k i, koszulSign_comm k j,
    mul_comm (koszulSign j k) (koszulSign i k),
    mul_comm (koszulSign i k) (koszulSign i j),
    mul_comm (koszulSign i j) (koszulSign j k)]
  abel

/-- The odd self-supercommutator `[x, x]_s` of parity `(1, 1)` equals `2 • x ^ 2`. -/
theorem supercommutator_one_self (x : A) : supercommutator 1 1 x x = 2 • x ^ 2 := by
  rw [supercommutator_one_one, ← sq, two_nsmul]

end SupercommutatorIdentities

section SupercommutatorSMul
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Left `R`-linearity of the Koszul supercommutator on an `R`-algebra `A`. -/
theorem supercommutator_smul_left (i j : ZMod 2) (r : R) (x y : A) :
    supercommutator i j (r • x) y = r • supercommutator i j x y := by
  rw [supercommutator_def, supercommutator_def, smul_mul_assoc, mul_smul_comm]
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, smul_sub]

/-- Right `R`-linearity of the Koszul supercommutator on an `R`-algebra `A`. -/
theorem supercommutator_smul_right (i j : ZMod 2) (r : R) (x y : A) :
    supercommutator i j x (r • y) = r • supercommutator i j x y := by
  rw [supercommutator_def, supercommutator_def, mul_smul_comm, smul_mul_assoc]
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, smul_sub]

end SupercommutatorSMul

section SupercommutatorGrading

/-- In a `ZMod 2`-graded ring whose homogeneous pieces are additive subgroups, the supercommutator
of homogeneous elements of parities `i` and `j` lies in the homogeneous piece of parity `i + j`. -/
theorem supercommutator_mem {A σ : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ZMod 2 → σ} [SetLike.GradedMul 𝒜] {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    supercommutator i j x y ∈ 𝒜 (i + j) := by
  rw [supercommutator_def, koszulSign_smul_eq_ite]
  have hxy : x * y ∈ 𝒜 (i + j) := SetLike.mul_mem_graded hx hy
  have hyx : y * x ∈ 𝒜 (i + j) := add_comm j i ▸ SetLike.mul_mem_graded hy hx
  split_ifs
  · exact sub_mem hxy (neg_mem hyx)
  · exact sub_mem hxy hyx

/-- The endomorphism supercommutator of homogeneous `R`-linear endomorphisms of degrees `d₁` and
`d₂` is homogeneous of degree `d₁ + d₂`. -/
theorem isHomogeneous_supercommutator {R M σ : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [SetLike σ M] [AddSubgroupClass σ M] {ℳ : ZMod 2 → σ} {d₁ d₂ : ZMod 2} {D₁ D₂ : M →ₗ[R] M}
    (hD₁ : LinearMap.IsHomogeneous D₁ ℳ ℳ d₁)
    (hD₂ : LinearMap.IsHomogeneous D₂ ℳ ℳ d₂) :
    LinearMap.IsHomogeneous (supercommutator d₁ d₂ D₁ D₂) ℳ ℳ (d₁ + d₂) := by
  rw [LinearMap.isHomogeneous_def]
  intro i x hx
  rw [supercommutator_linearMap_apply, koszulSign_smul_eq_ite]
  have h12 : D₁ (D₂ x) ∈ ℳ (i + (d₁ + d₂)) := by
    simpa only [LinearMap.comp_apply, add_comm d₂ d₁] using (hD₁.comp hD₂).map_mem hx
  have h21 : D₂ (D₁ x) ∈ ℳ (i + (d₁ + d₂)) := (hD₂.comp hD₁).map_mem hx
  split_ifs
  · exact sub_mem h12 (neg_mem h21)
  · exact sub_mem h12 h21

/-- For any `R`-linear endomorphism `D`, its odd self-supercommutator `[D, D]_s` equals
`2 • (D ∘ₗ D)`. -/
theorem supercommutator_one_self_linearMap {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (D : M →ₗ[R] M) :
    supercommutator 1 1 D D = 2 • (D.comp D) := by
  rw [supercommutator_one_self, sq]
  rfl

/-- Any square-zero `R`-linear endomorphism `d` satisfies `supercommutator 1 1 d d = 0`. -/
theorem supercommutator_one_self_eq_zero_of_sq_zero {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {d : M →ₗ[R] M} (hd : ∀ x, d (d x) = 0) :
    supercommutator 1 1 d d = 0 := by
  have hcomp : d.comp d = 0 := LinearMap.ext hd
  rw [supercommutator_one_self_linearMap, hcomp, smul_zero]

end SupercommutatorGrading

/-! ### Superderivations, inner superderivations, bracket closure, and DG parity reduction -/

section SuperderivationClosure

/-- The zero linear endomorphism is a superderivation of every parity `d : ZMod 2`. -/
theorem isSuperderivation_zero {R A : Type*} [Semiring R] [Ring A] [Module R A]
    (𝒜 : ZMod 2 → Submodule R A) (d : ZMod 2) :
    IsSuperderivation 𝒜 d (0 : A →ₗ[R] A) := by
  rw [isSuperderivation_iff]
  exact ⟨LinearMap.isHomogeneous_zero 𝒜 𝒜 d, fun _ _ _ _ ↦ by simp⟩

/-- Sum of two superderivations of the same parity `d : ZMod 2`. -/
theorem IsSuperderivation.add {R A : Type*} [Semiring R] [Ring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} {d : ZMod 2} {D₁ D₂ : A →ₗ[R] A}
    (hD₁ : IsSuperderivation 𝒜 d D₁) (hD₂ : IsSuperderivation 𝒜 d D₂) :
    IsSuperderivation 𝒜 d (D₁ + D₂) := by
  rw [isSuperderivation_iff]
  refine ⟨hD₁.isHomogeneous.add hD₂.isHomogeneous, fun i a ha b ↦ ?_⟩
  simp only [LinearMap.add_apply, hD₁.leibniz ha b, hD₂.leibniz ha b, add_mul, mul_add, smul_add]
  abel

/-- Negation of a superderivation of parity `d : ZMod 2`. -/
theorem IsSuperderivation.neg {R A : Type*} [Ring R] [Ring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} {d : ZMod 2} {D : A →ₗ[R] A}
    (hD : IsSuperderivation 𝒜 d D) :
    IsSuperderivation 𝒜 d (-D) := by
  rw [isSuperderivation_iff]
  refine ⟨hD.isHomogeneous.neg, fun i a ha b ↦ ?_⟩
  simp only [LinearMap.neg_apply, hD.leibniz ha b, neg_add_rev, neg_mul, mul_neg, smul_neg]
  abel

/-- Difference of two superderivations of the same parity `d : ZMod 2`. -/
theorem IsSuperderivation.sub {R A : Type*} [Ring R] [Ring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} {d : ZMod 2} {D₁ D₂ : A →ₗ[R] A}
    (hD₁ : IsSuperderivation 𝒜 d D₁) (hD₂ : IsSuperderivation 𝒜 d D₂) :
    IsSuperderivation 𝒜 d (D₁ - D₂) := by
  simpa only [sub_eq_add_neg] using hD₁.add hD₂.neg

/-- Scalar multiple of a superderivation of parity `d : ZMod 2` over a commutative base
semiring `R` acting compatibly with multiplication on `A`. -/
theorem IsSuperderivation.smul {R A : Type*} [CommSemiring R] [Ring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {𝒜 : ZMod 2 → Submodule R A} {d : ZMod 2}
    {D : A →ₗ[R] A} (hD : IsSuperderivation 𝒜 d D) (r : R) :
    IsSuperderivation 𝒜 d (r • D) := by
  rw [isSuperderivation_iff]
  refine ⟨hD.isHomogeneous.smul r, fun i a ha b ↦ ?_⟩
  simp only [LinearMap.smul_apply, hD.leibniz ha b, smul_add, smul_mul_assoc, mul_smul_comm]
  rcases Int.units_eq_one_or (koszulSign d i) with h | h <;> simp [h]

/-- The `R`-submodule of parity-`d` superderivations inside `A →ₗ[R] A`. -/
def superderivationSubmodule {R A : Type*} [CommSemiring R] [Ring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    (𝒜 : ZMod 2 → Submodule R A) (d : ZMod 2) : Submodule R (A →ₗ[R] A) where
  carrier := {D | IsSuperderivation 𝒜 d D}
  zero_mem' := isSuperderivation_zero 𝒜 d
  add_mem' hD₁ hD₂ := hD₁.add hD₂
  smul_mem' r _ hD := hD.smul r

/-- Membership in `superderivationSubmodule 𝒜 d` is equivalent to `IsSuperderivation 𝒜 d D`. -/
@[simp, grind =] theorem mem_superderivationSubmodule_iff {R A : Type*} [CommSemiring R] [Ring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {𝒜 : ZMod 2 → Submodule R A} {d : ZMod 2} {D : A →ₗ[R] A} :
    D ∈ superderivationSubmodule 𝒜 d ↔ IsSuperderivation 𝒜 d D :=
  Iff.rfl

/-- Every parity-`d` superderivation submodule lies inside the submodule of degree-`d`
homogeneous linear endomorphisms. -/
theorem superderivationSubmodule_le_homogeneousSubmodule {R A : Type*} [CommSemiring R] [Ring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (𝒜 : ZMod 2 → Submodule R A) (d : ZMod 2) :
    superderivationSubmodule 𝒜 d ≤ LinearMap.homogeneousSubmodule 𝒜 𝒜 d :=
  fun _ hD ↦ LinearMap.mem_homogeneousSubmodule.mpr hD.isHomogeneous

/-- Every superderivation on a graded ring with `1 ∈ 𝒜 0` annihilates `1`. -/
theorem IsSuperderivation.map_one {R A : Type*} [Semiring R] [Ring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedOne 𝒜] {d : ZMod 2} {D : A →ₗ[R] A}
    (hD : IsSuperderivation 𝒜 d D) :
    D 1 = 0 := by
  have key := hD.leibniz (SetLike.one_mem_graded 𝒜) 1
  simp only [mul_one, one_mul, koszulSign_zero_right, one_smul] at key
  exact left_eq_add.mp key

/-- Every `R`-linear superderivation on an `R`-algebra with `1 ∈ 𝒜 0` annihilates the scalar
image `algebraMap R A r`. -/
theorem IsSuperderivation.map_algebraMap {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedOne 𝒜] {d : ZMod 2} {D : A →ₗ[R] A}
    (hD : IsSuperderivation 𝒜 d D) (r : R) :
    D (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hD.map_one, smul_zero]

end SuperderivationClosure

section InnerSuperderivation
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- The inner (adjoint) `R`-linear map `b ↦ x * b - τ_d(b) * x` associated to a parity `d : ZMod 2`
and an element `x : A` on an internally `ZMod 2`-decomposed `R`-algebra `A`. -/
def innerSuperderivation (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (d : ZMod 2) (x : A) : A →ₗ[R] A :=
  LinearMap.mulLeft R x - (LinearMap.mulRight R x).comp (parityTwist 𝒜 d)

/-- Definitional unfolding of `innerSuperderivation 𝒜 d x`. -/
theorem innerSuperderivation_def (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (d : ZMod 2) (x : A) :
    innerSuperderivation 𝒜 d x =
      LinearMap.mulLeft R x - (LinearMap.mulRight R x).comp (parityTwist 𝒜 d) := rfl

/-- Pointwise evaluation of `innerSuperderivation 𝒜 d x` as `x * b - parityTwist 𝒜 d b * x`. -/
@[simp, grind =] theorem innerSuperderivation_apply (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (d : ZMod 2) (x b : A) :
    innerSuperderivation 𝒜 d x b = x * b - parityTwist 𝒜 d b * x := rfl

/-- The inner superderivation associated to `0 : A` is the zero linear endomorphism. -/
@[simp, grind =] theorem innerSuperderivation_zero (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] (d : ZMod 2) :
    innerSuperderivation 𝒜 d (0 : A) = 0 := by
  ext b
  simp

/-- Additivity of `innerSuperderivation 𝒜 d x` in the adjoint element `x`. -/
theorem innerSuperderivation_add (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (d : ZMod 2) (x y : A) :
    innerSuperderivation 𝒜 d (x + y) = innerSuperderivation 𝒜 d x + innerSuperderivation 𝒜 d y := by
  ext b
  simp only [innerSuperderivation_apply, LinearMap.add_apply, add_mul, mul_add]
  abel

/-- Scalar linearity of `innerSuperderivation 𝒜 d x` in the adjoint element `x`. -/
theorem innerSuperderivation_smul (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (d : ZMod 2) (r : R) (x : A) :
    innerSuperderivation 𝒜 d (r • x) = r • innerSuperderivation 𝒜 d x := by
  ext b
  simp [smul_sub]

/-- On a homogeneous argument `b ∈ 𝒜 j`, `innerSuperderivation 𝒜 d x b` coincides with the
supercommutator `supercommutator d j x b`. -/
theorem innerSuperderivation_apply_of_mem (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    (d : ZMod 2) (x : A) {j : ZMod 2} {b : A} (hb : b ∈ 𝒜 j) :
    innerSuperderivation 𝒜 d x b = supercommutator d j x b := by
  rw [innerSuperderivation_apply, supercommutator_def, parityTwist_apply]
  rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [proj_of_mem_same 𝒜 hb, proj_of_mem_ne 𝒜 hb (by decide), smul_zero, add_zero,
      koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne 𝒜 hb (by decide), proj_of_mem_same 𝒜 hb, zero_add, koszulSign_comm 1 d,
      koszulSign_smul_mul_assoc]

end InnerSuperderivation

section InnerSuperderivationProof

/-- For every homogeneous element `x ∈ 𝒜 d` of an internally `ZMod 2`-graded `R`-algebra over a
commutative ring `R`, the inner adjoint map `innerSuperderivation 𝒜 d x` is a superderivation of
parity `d`. -/
theorem isSuperderivation_innerSuperderivation {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
    {d : ZMod 2} {x : A} (hx : x ∈ 𝒜 d) :
    IsSuperderivation 𝒜 d (innerSuperderivation 𝒜 d x) := by
  rw [isSuperderivation_iff]
  refine ⟨LinearMap.isHomogeneous_def.mpr fun j b hb ↦ ?_, fun i a ha b ↦ ?_⟩
  · rw [innerSuperderivation_apply_of_mem 𝒜 d x hb, add_comm j d]
    exact supercommutator_mem hx hb
  · have hhom : ∀ (j : ZMod 2) {c : A}, c ∈ 𝒜 j →
        innerSuperderivation 𝒜 d x (a * c) =
          innerSuperderivation 𝒜 d x a * c +
            koszulSign d i • (a * innerSuperderivation 𝒜 d x c) := by
      intro j c hc
      have hac : a * c ∈ 𝒜 (i + j) := SetLike.mul_mem_graded ha hc
      rw [innerSuperderivation_apply_of_mem 𝒜 d x hac,
        innerSuperderivation_apply_of_mem 𝒜 d x ha,
        innerSuperderivation_apply_of_mem 𝒜 d x hc]
      exact supercommutator_mul_right d i j x a c
    conv_lhs => rw [← proj_zero_add_proj_one 𝒜 b, mul_add, map_add]
    rw [hhom 0 (proj_mem 𝒜 0 b), hhom 1 (proj_mem 𝒜 1 b)]
    conv_rhs => rw [← proj_zero_add_proj_one 𝒜 b]
    simp only [map_add, mul_add, smul_add]
    abel

/-- The endomorphism supercommutator of superderivations of parities `d₁` and `d₂` is a
superderivation of parity `d₁ + d₂`. -/
theorem IsSuperderivation.supercommutator {R A : Type*} [Ring R] [Ring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} {d₁ d₂ : ZMod 2} {D₁ D₂ : A →ₗ[R] A}
    (hD₁ : IsSuperderivation 𝒜 d₁ D₁) (hD₂ : IsSuperderivation 𝒜 d₂ D₂) :
    IsSuperderivation 𝒜 (d₁ + d₂) (Superalgebra.supercommutator d₁ d₂ D₁ D₂) := by
  rw [isSuperderivation_iff]
  refine ⟨isHomogeneous_supercommutator hD₁.isHomogeneous hD₂.isHomogeneous, fun i a ha b ↦ ?_⟩
  have h12 : D₁ (D₂ (a * b)) =
      D₁ (D₂ a) * b + koszulSign d₁ (i + d₂) • (D₂ a * D₁ b) +
        koszulSign d₂ i • (D₁ a * D₂ b) +
        koszulSign (d₁ + d₂) i • (a * D₁ (D₂ b)) := by
    rw [hD₂.leibniz ha b, map_add, LinearMap.map_smul_of_tower,
      hD₁.leibniz (hD₂.map_mem ha) b, hD₁.leibniz ha (D₂ b),
      smul_add, smul_smul, ← koszulSign_add_left, add_comm d₂ d₁]
    abel
  have h21 : koszulSign d₁ d₂ • D₂ (D₁ (a * b)) =
      koszulSign d₁ d₂ • (D₂ (D₁ a) * b) + koszulSign d₂ i • (D₁ a * D₂ b) +
        koszulSign d₁ (i + d₂) • (D₂ a * D₁ b) +
        koszulSign (d₁ + d₂) i • (a * (koszulSign d₁ d₂ • D₂ (D₁ b))) := by
    rw [hD₁.leibniz ha b, map_add, LinearMap.map_smul_of_tower,
      hD₂.leibniz (hD₁.map_mem ha) b, hD₂.leibniz ha (D₁ b)]
    simp only [smul_add, smul_smul]
    have hs1 : koszulSign d₁ d₂ * koszulSign d₂ (i + d₁) = koszulSign d₂ i := by
      rw [koszulSign_add_right, koszulSign_comm d₂ d₁, mul_left_comm, koszulSign_mul_self, mul_one]
    have hs2 : koszulSign d₁ d₂ * koszulSign d₁ i = koszulSign d₁ (i + d₂) := by
      rw [← koszulSign_add_right, add_comm]
    have hs3 : (koszulSign d₁ d₂ * (koszulSign d₁ i * koszulSign d₂ i)) • (a * D₂ (D₁ b)) =
        koszulSign (d₁ + d₂) i • (a * (koszulSign d₁ d₂ • D₂ (D₁ b))) := by
      rw [← koszulSign_add_left, mul_comm (koszulSign d₁ d₂), ← smul_smul,
        mul_koszulSign_smul_comm]
    rw [hs1, hs2, hs3]
    abel
  rw [supercommutator_linearMap_apply, supercommutator_linearMap_apply,
    supercommutator_linearMap_apply, h12, h21, sub_mul, koszulSign_smul_mul_assoc,
    mul_sub, smul_sub]
  abel

end InnerSuperderivationProof

section ParityReduction

/-- Any `R`-linear map `d : B →ₗ[R] B` of odd integer degree `q` (`(q : ZMod 2) = 1`, including
both cohomological degree `+1` and homological degree `-1`) satisfying the `ℤ`-graded Leibniz rule
becomes an odd superderivation of parity `1` under `TauCeti.parityGrading ℬ`. -/
theorem isSuperderivation_parityGrading_of_isHomogeneous_of_leibniz
    {R B : Type*} [Semiring R] [Ring B] [Module R B]
    {ℬ : ℤ → Submodule R B} {q : ℤ} {d : B →ₗ[R] B}
    (hd : LinearMap.IsHomogeneous d ℬ ℬ q) (hq : (q : ZMod 2) = 1)
    (hl : ∀ ⦃p : ℤ⦄ ⦃a : B⦄, a ∈ ℬ p → ∀ b : B,
      d (a * b) = d a * b + p.negOnePow • (a * d b)) :
    IsSuperderivation (TauCeti.parityGrading ℬ) 1 d := by
  rw [isSuperderivation_iff]
  refine ⟨?_, fun i a ha b ↦ ?_⟩
  · have hq' : (Int.castAddHom (ZMod 2)) q = 1 := hq
    have hc := hd.coarsenGrading (Int.castAddHom (ZMod 2))
    rwa [hq'] at hc
  · simpa only [koszulSign_def, one_mul] using
      TauCeti.leibniz_parityGrading_of_leibniz (fun ha ↦ hl ha) ha b

/-- A `ℤ`-graded `R`-linear derivation of homological degree `-1` (`d (ℬ p) ⊆ ℬ (p - 1)`)
becomes an odd superderivation of parity `1` under `TauCeti.parityGrading ℬ`. -/
theorem isSuperderivation_parityGrading_of_map_mem_sub_one
    {R B : Type*} [Semiring R] [Ring B] [Module R B]
    {ℬ : ℤ → Submodule R B} {d : B →ₗ[R] B}
    (hd : ∀ ⦃p : ℤ⦄ ⦃a : B⦄, a ∈ ℬ p → d a ∈ ℬ (p - 1))
    (hl : ∀ ⦃p : ℤ⦄ ⦃a : B⦄, a ∈ ℬ p → ∀ b : B,
      d (a * b) = d a * b + p.negOnePow • (a * d b)) :
    IsSuperderivation (TauCeti.parityGrading ℬ) 1 d :=
  isSuperderivation_parityGrading_of_isHomogeneous_of_leibniz
    (q := -1)
    (LinearMap.isHomogeneous_def.mpr fun p a ha ↦ by
      simpa only [← sub_eq_add_neg] using hd ha)
    (by decide)
    hl

/-- Parity coarsening sends the differential of a `ℤ`-graded `TauCeti.IsNonUnitalDGAlgebra` on a
ring `B` to an odd superderivation of parity `1`. -/
theorem isSuperderivation_parityGrading_of_isNonUnitalDGAlgebra
    {R B : Type*} [CommRing R] [Ring B] [Module R B] [IsScalarTower R B B]
    [SMulCommClass R B B] {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ]
    [DirectSum.Decomposition ℬ] {d : B →ₗ[R] B}
    (h : TauCeti.IsNonUnitalDGAlgebra ℬ d) :
    IsSuperderivation (TauCeti.parityGrading ℬ) 1 d :=
  isSuperderivation_parityGrading_of_isHomogeneous_of_leibniz
    (LinearMap.isHomogeneous_def.mpr fun _ _ ha ↦ h.map_mem ha) Int.cast_one
    fun _ _ ha ↦ h.leibniz ha

/-- Parity coarsening sends the differential of a unital `ℤ`-graded `TauCeti.IsDGAlgebra` to an
odd superderivation of parity `1`. -/
theorem isSuperderivation_parityGrading_of_isDGAlgebra
    {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B}
    [GradedAlgebra ℬ] {d : B →ₗ[R] B} (h : TauCeti.IsDGAlgebra ℬ d) :
    IsSuperderivation (TauCeti.parityGrading ℬ) 1 d :=
  isSuperderivation_parityGrading_of_isNonUnitalDGAlgebra h.toIsNonUnitalDGAlgebra

/-- The differential of any `TauCeti.IsNonUnitalDGAlgebra` has vanishing odd self-supercommutator
`[d, d]_s = 0`. -/
theorem supercommutator_eq_zero_of_isNonUnitalDGAlgebra
    {R B : Type*} [CommRing R] [NonUnitalRing B] [Module R B] [IsScalarTower R B B]
    [SMulCommClass R B B] {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ]
    [DirectSum.Decomposition ℬ] {d : B →ₗ[R] B}
    (h : TauCeti.IsNonUnitalDGAlgebra ℬ d) :
    supercommutator 1 1 d d = 0 :=
  supercommutator_one_self_eq_zero_of_sq_zero h.sq_zero

/-- The differential of any unital `TauCeti.IsDGAlgebra` has vanishing odd self-supercommutator
`[d, d]_s = 0`. -/
theorem supercommutator_eq_zero_of_isDGAlgebra
    {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B}
    [GradedAlgebra ℬ] {d : B →ₗ[R] B} (h : TauCeti.IsDGAlgebra ℬ d) :
    supercommutator 1 1 d d = 0 :=
  supercommutator_eq_zero_of_isNonUnitalDGAlgebra h.toIsNonUnitalDGAlgebra

end ParityReduction

/-! ### Endomorphism supercommutator and superderivation witnesses -/

section Witnesses

/-- The square-zero odd `R`-linear endomorphism `(x, y) ↦ (y, 0)` on the binary product superspace
`R × R`. -/
def oddNilpotentProdMap (R : Type*) [Semiring R] : (R × R) →ₗ[R] (R × R) :=
  (LinearMap.inl R R R).comp (LinearMap.snd R R R)

/-- Definitional unfolding of `oddNilpotentProdMap R`. -/
theorem oddNilpotentProdMap_def (R : Type*) [Semiring R] :
    oddNilpotentProdMap R = (LinearMap.inl R R R).comp (LinearMap.snd R R R) := rfl

/-- Pointwise evaluation of `oddNilpotentProdMap R` as `(x.2, 0)`. -/
@[simp, grind =] theorem oddNilpotentProdMap_apply {R : Type*} [Semiring R] (x : R × R) :
    oddNilpotentProdMap R x = (x.2, 0) := rfl

/-- `oddNilpotentProdMap R` is square-zero under linear-map composition. -/
@[simp, grind =] theorem oddNilpotentProdMap_comp_self (R : Type*) [Semiring R] :
    (oddNilpotentProdMap R).comp (oddNilpotentProdMap R) = 0 := by
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  ext <;> simp

/-- `oddNilpotentProdMap R` is homogeneous of odd degree `1` on `(R × R, prodGrading R R R)`. -/
theorem isHomogeneous_one_oddNilpotentProdMap (R : Type*) [Semiring R] :
    LinearMap.IsHomogeneous (oddNilpotentProdMap R)
      (prodGrading R R R) (prodGrading R R R) 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro i x hx
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simp_all
  · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    simp [h11]

/-- On `R × R`, the odd endomorphism supercommutator of `oddNilpotentProdMap R` and the coordinate
swap `LinearEquiv.prodComm R R R` equals the identity map `LinearMap.id`. -/
theorem supercommutator_oddNilpotentProdMap_prodComm (R : Type*) [Ring R] :
    supercommutator 1 1 (oddNilpotentProdMap R) (LinearEquiv.prodComm R R R).toLinearMap =
      LinearMap.id := by
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  ext <;> simp

/-- Over a nontrivial ring `R`, the odd endomorphism supercommutator of `oddNilpotentProdMap R`
and `LinearEquiv.prodComm R R R` is nonzero. -/
theorem supercommutator_oddNilpotentProdMap_prodComm_ne_zero (R : Type*) [Ring R] [Nontrivial R] :
    supercommutator 1 1 (oddNilpotentProdMap R) (LinearEquiv.prodComm R R R).toLinearMap ≠ 0 := by
  rw [supercommutator_oddNilpotentProdMap_prodComm]
  intro h
  have h10 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  simp at h10

/-- Over a nontrivial ring `R` equipped with its purely even grading, the identity endomorphism
`LinearMap.id` is not a superderivation of any parity `d : ZMod 2`. -/
theorem not_isSuperderivation_id_purelyEvenGrading (R : Type*) [Ring R] [Nontrivial R]
    (d : ZMod 2) :
    ¬ IsSuperderivation (purelyEvenGrading R R) d LinearMap.id := by
  intro h
  have h1 := h.leibniz (mem_purelyEvenGrading_zero R R (1 : R)) 1
  simp only [LinearMap.id_apply, mul_one, koszulSign_zero_right, one_smul] at h1
  exact one_ne_zero (left_eq_add.mp h1)

end Witnesses

end Superalgebra
