module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Supertrace
public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Universal Enveloping Superalgebras, Invariant Superforms, and Kac's Quadratic Casimir

This module constructs the universal enveloping superalgebra of a Lie superalgebra over an
arbitrary commutative ring, equips it with a computable characteristic-free `ZMod 2`-graded algebra
structure, develops invariant supersymmetric bilinear forms and representation supertrace pairings,
and proves Kac's centrality theorem for the quadratic Casimir element together with concrete
non-vacuity and order-sensitivity witnesses on `End_ℚ(ℚ × ℚ)`.

## Main declarations

- `LieSuperalgebra.IsLieSuperHom`, `LieSuperalgebra.isLieSuperHom_id`,
  `LieSuperalgebra.isLieSuperHom_bracket`, `LieSuperalgebra.IsLieSuperHom.comp_algHom`:
  parity-preserving linear morphisms from a Lie superalgebra into an associative superalgebra
  intertwining the superbracket with the Koszul supercommutator.
- `LieSuperalgebra.EnvelopingRel`, `LieSuperalgebra.UniversalEnveloping`,
  `LieSuperalgebra.mkAlgHom`, `LieSuperalgebra.ι`, `LieSuperalgebra.supercommutator_ι`,
  `LieSuperalgebra.lift`, `LieSuperalgebra.algHom_ext`,
  `LieSuperalgebra.mem_center_iff_forall_comm_ι`:
  the universal enveloping superalgebra, its universal property, and generator-level centrality.
- `LieSuperalgebra.envelopingGrading`, `LieSuperalgebra.instDecompositionEnvelopingGrading`,
  `LieSuperalgebra.instGradedAlgebraEnvelopingGrading`, `LieSuperalgebra.ι_mem_envelopingGrading`,
  `LieSuperalgebra.isLieSuperHom_ι`, `LieSuperalgebra.lift_mem_grading`:
  computable `ZMod 2` `GradedAlgebra` structure over any commutative ring `R` (without requiring
  `Invertible (2 : R)`), built via the `ZMod 2` double algebra.
- `LieSuperalgebra.IsInvariantSuperBilin`, `LieSuperalgebra.supertraceBilin`,
  `LieSuperalgebra.isInvariantSuperBilin_supertraceBilin`:
  even supersymmetric `ad`-invariant bilinear forms and supertrace forms of representations on
  finitely generated free modules.
- `LieSuperalgebra.quadraticCasimir`,
  `LieSuperalgebra.quadraticCasimir_mem_envelopingGrading_zero`,
  `LieSuperalgebra.comm_quadraticCasimir`, `LieSuperalgebra.quadraticCasimir_mem_center`,
  `LieSuperalgebra.dualBasis_mem_grading`:
  the quadratic Casimir element and Kac's centrality theorem.
- `LieSuperalgebra.gl11Grading`, `LieSuperalgebra.gl11Basis`, `LieSuperalgebra.gl11DualBasis`,
  `LieSuperalgebra.gl11Casimir`, `LieSuperalgebra.gl11Casimir_ne_zero`,
  `LieSuperalgebra.gl11Casimir_mem_center`,
  `LieSuperalgebra.gl11ReversedCasimir_not_mem_center`:
  concrete non-vacuity and factor-order sharpness witnesses over `ℚ` on `End_ℚ(ℚ × ℚ)`.
-/

@[expose] public section

namespace LieSuperalgebra

open Superalgebra PaperLib PaperLib.Superalgebra

private lemma map_units_smul_ring {A B F : Type*} [Ring A] [Ring B] [FunLike F A B]
    [RingHomClass F A B] (g : F) (u : ℤˣ) (a : A) : g (u • a) = u • g a := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul_linear {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma zmod2_add_self (i : ZMod 2) : i + i = 0 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma zmod2_odd_of_add_ne_zero {i j : ZMod 2} (h : i + j ≠ 0) : j + i = 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd (by decide) h

/-! ### 1. Morphisms of Lie superalgebras into associative superalgebras -/

section IsLieSuperHom
variable {R L A : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)

/-- An `R`-linear map `f : L →ₗ[R] A` from a Lie superalgebra `(L, ℒ)` into an associative `R`-ring
`A` equipped with submodules `𝒜 : ZMod 2 → Submodule R A` is a Lie superalgebra morphism if `f`
preserves parity (`f (ℒ i) ⊆ 𝒜 i`) and sends homogeneous brackets to Koszul supercommutators. -/
def IsLieSuperHom (f : L →ₗ[R] A) : Prop :=
  (∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i) ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      f (bracket ℒ x y) = Superalgebra.supercommutator i j (f x) (f y)

theorem isLieSuperHom_def (f : L →ₗ[R] A) :
    IsLieSuperHom ℒ 𝒜 f =
      ((∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i) ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
          f (bracket ℒ x y) = Superalgebra.supercommutator i j (f x) (f y)) := rfl

@[simp, grind =] theorem isLieSuperHom_iff {f : L →ₗ[R] A} :
    IsLieSuperHom ℒ 𝒜 f ↔
      (∀ (i : ZMod 2) (x : L), x ∈ ℒ i → f x ∈ 𝒜 i) ∧
        ∀ (i j : ZMod 2) (x y : L), x ∈ ℒ i → y ∈ ℒ j →
          f (bracket ℒ x y) = Superalgebra.supercommutator i j (f x) (f y) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun _ _ hx ↦ h₁ hx, fun _ _ _ _ hx hy ↦ h₂ hx hy⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨fun _ _ hx ↦ h₁ _ _ hx, fun _ _ _ _ hx hy ↦ h₂ _ _ _ _ hx hy⟩⟩

/-- The zero `R`-linear map is trivially a Lie superalgebra morphism. -/
theorem isLieSuperHom_zero : IsLieSuperHom ℒ 𝒜 (0 : L →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ zero_mem _, fun _ _ _ _ _ _ ↦ by simp⟩

end IsLieSuperHom

section IsLieSuperHomDot
variable {R L A B : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable [Ring A] [Algebra R A] {𝒜 : ZMod 2 → Submodule R A}
variable [Ring B] [Algebra R B] {ℬ : ZMod 2 → Submodule R B}
variable {f : L →ₗ[R] A}

/-- Parity preservation of a Lie superalgebra morphism `f : L →ₗ[R] A`. -/
theorem IsLieSuperHom.map_mem (hf : IsLieSuperHom ℒ 𝒜 f) {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    f x ∈ 𝒜 i := hf.1 hx

/-- Every `IsLieSuperHom` is a homogeneous `R`-linear map of even degree `0`. -/
theorem IsLieSuperHom.isHomogeneous_zero (hf : IsLieSuperHom ℒ 𝒜 f) :
    LinearMap.IsHomogeneous f ℒ 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by rw [add_zero]; exact hf.map_mem hx

/-- Superbracket-to-supercommutator intertwining of a Lie superalgebra morphism on homogeneous
elements. -/
theorem IsLieSuperHom.map_bracket (hf : IsLieSuperHom ℒ 𝒜 f) {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    f (bracket ℒ x y) = Superalgebra.supercommutator i j (f x) (f y) := hf.2 hx hy

/-- Composing a Lie superalgebra morphism `f : L →ₗ[R] A` with a parity-preserving `R`-algebra
homomorphism `g : A →ₐ[R] B` yields a Lie superalgebra morphism `g.toLinearMap.comp f`. -/
theorem IsLieSuperHom.comp_algHom (hf : IsLieSuperHom ℒ 𝒜 f) (g : A →ₐ[R] B)
    (hg : ∀ ⦃i : ZMod 2⦄ ⦃a : A⦄, a ∈ 𝒜 i → g a ∈ ℬ i) :
    IsLieSuperHom ℒ ℬ (g.toLinearMap.comp f) := by
  refine ⟨fun i x hx ↦ hg (hf.map_mem hx), fun i j x y hx hy ↦ ?_⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf.map_bracket hx hy,
    supercommutator_def, map_sub, map_mul, map_units_smul_ring]

end IsLieSuperHomDot

/-- For any associative `R`-superalgebra `(A, 𝒜)`, the identity map is a Lie superalgebra morphism
from `ofGradedAlgebra 𝒜` into `(A, 𝒜)`. -/
theorem isLieSuperHom_id {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    @IsLieSuperHom R A A _ _ _ 𝒜 _ (ofGradedAlgebra 𝒜) _ _ 𝒜 LinearMap.id :=
  ⟨fun _ _ hx ↦ hx, fun _ _ _ _ hx hy ↦ ofGradedAlgebra_bracket_apply_of_mem 𝒜 hx hy⟩

/-- The adjoint representation `x ↦ bracket ℒ x` of any Lie superalgebra `(L, ℒ)` is a Lie
superalgebra morphism into `(Module.End R L, LinearMap.homogeneousSubmodule ℒ ℒ)`. -/
theorem isLieSuperHom_bracket {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsLieSuperHom ℒ (LinearMap.homogeneousSubmodule (R := R) (S := R) ℒ ℒ)
      (bracket ℒ) := by
  refine ⟨fun i x hx ↦ LinearMap.mem_homogeneousSubmodule.mpr ?_, fun i j x y hx hy ↦ ?_⟩
  · exact LinearMap.isHomogeneous_def.mpr fun k z hz ↦ by
      rw [add_comm k i]; exact bracket_mem_grading hx hz
  · refine LinearMap.ext fun z ↦ ?_
    rw [supercommutator_linearMap_apply, bracket_bracket_left ℒ z hx hy]

/-! ### 2. Universal enveloping superalgebra and universal property -/

/-- Defining relation on `TensorAlgebra R L` identifying the Koszul supercommutator of homogeneous
generators `x ∈ ℒ i` and `y ∈ ℒ j` with the image of `bracket ℒ x y`. -/
inductive EnvelopingRel {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    TensorAlgebra R L → TensorAlgebra R L → Prop
  | supercommutator_eq {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
      EnvelopingRel ℒ
        (TensorAlgebra.ι R x * TensorAlgebra.ι R y -
          Superalgebra.koszulSign i j • (TensorAlgebra.ι R y * TensorAlgebra.ι R x))
        (TensorAlgebra.ι R (bracket ℒ x y))

/-- The universal enveloping superalgebra `U(L)` of a Lie superalgebra `(L, ℒ)` over a commutative
ring `R`, constructed as `RingQuot (EnvelopingRel ℒ)`. -/
def UniversalEnveloping (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] : Type _ :=
  RingQuot (EnvelopingRel ℒ)

section EnvelopingInstances
variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
/-- Associative unital ring structure on `UniversalEnveloping R ℒ`. -/
instance instRingUniversalEnveloping : Ring (UniversalEnveloping R ℒ) :=
  inferInstanceAs (Ring (RingQuot (EnvelopingRel ℒ)))

/-- Default `0` inhabitant on `UniversalEnveloping R ℒ`. -/
instance instInhabitedUniversalEnveloping : Inhabited (UniversalEnveloping R ℒ) :=
  inferInstanceAs (Inhabited (RingQuot (EnvelopingRel ℒ)))

/-- Canonical `R`-algebra structure on `UniversalEnveloping R ℒ`. -/
instance instAlgebraUniversalEnveloping : Algebra R (UniversalEnveloping R ℒ) :=
  inferInstanceAs (Algebra R (RingQuot (EnvelopingRel ℒ)))
end EnvelopingInstances

section EnvelopingUniversalProperty
variable {R L A : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Canonical `R`-algebra quotient homomorphism
`TensorAlgebra R L →ₐ[R] UniversalEnveloping R ℒ`. -/
def mkAlgHom : TensorAlgebra R L →ₐ[R] UniversalEnveloping R ℒ :=
  RingQuot.mkAlgHom R (EnvelopingRel ℒ)

theorem mkAlgHom_def : mkAlgHom ℒ = RingQuot.mkAlgHom R (EnvelopingRel ℒ) := rfl

/-- Canonical `R`-linear map `ι ℒ : L →ₗ[R] UniversalEnveloping R ℒ` embedding `L` into its
universal enveloping superalgebra. -/
def ι : L →ₗ[R] UniversalEnveloping R ℒ := (mkAlgHom ℒ).toLinearMap.comp (TensorAlgebra.ι R)

theorem ι_def : ι ℒ = (mkAlgHom ℒ).toLinearMap.comp (TensorAlgebra.ι R) := rfl

/-- In `UniversalEnveloping R ℒ`, the Koszul supercommutator of homogeneous generators `x ∈ ℒ i`
and `y ∈ ℒ j` equals `ι ℒ (bracket ℒ x y)`. -/
theorem supercommutator_ι {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    Superalgebra.supercommutator i j (ι ℒ x) (ι ℒ y) = ι ℒ (bracket ℒ x y) := by
  have hrel : mkAlgHom ℒ
      (TensorAlgebra.ι R x * TensorAlgebra.ι R y -
        koszulSign i j • (TensorAlgebra.ι R y * TensorAlgebra.ι R x)) =
      mkAlgHom ℒ (TensorAlgebra.ι R (bracket ℒ x y)) :=
    RingQuot.mkAlgHom_rel R (EnvelopingRel.supercommutator_eq hx hy)
  simpa only [supercommutator_def, ι_def, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_sub,
    map_mul, map_units_smul_ring] using hrel

/-- When `x ∈ ℒ 0` is even, the ordinary commutator `ι ℒ x * ι ℒ y - ι ℒ y * ι ℒ x` equals
`ι ℒ (bracket ℒ x y)` for every `y : L`. -/
theorem commutator_ι_of_mem_zero_left {x : L} (hx : x ∈ ℒ 0) (y : L) :
    ι ℒ x * ι ℒ y - ι ℒ y * ι ℒ x = ι ℒ (bracket ℒ x y) := by
  have hhom : ∀ {j : ZMod 2} {z : L}, z ∈ ℒ j →
      ι ℒ x * ι ℒ z - ι ℒ z * ι ℒ x = ι ℒ (bracket ℒ x z) := fun hz ↦ by
    simpa only [supercommutator_zero_left] using supercommutator_ι ℒ hx hz
  rw [← proj_zero_add_proj_one ℒ y, map_add, map_add, map_add, mul_add, add_mul,
    add_sub_add_comm, hhom (proj_mem ℒ 0 y), hhom (proj_mem ℒ 1 y)]

/-- When `y ∈ ℒ 0` is even, the ordinary commutator `ι ℒ x * ι ℒ y - ι ℒ y * ι ℒ x` equals
`ι ℒ (bracket ℒ x y)` for every `x : L`. -/
theorem commutator_ι_of_mem_zero_right (x : L) {y : L} (hy : y ∈ ℒ 0) :
    ι ℒ x * ι ℒ y - ι ℒ y * ι ℒ x = ι ℒ (bracket ℒ x y) := by
  rw [← neg_sub (ι ℒ y * ι ℒ x), commutator_ι_of_mem_zero_left ℒ hy x, ← map_neg,
    ← bracket_skew_of_mem_zero_right ℒ x hy]

/-- When `x ∈ ℒ 1` and `y ∈ ℒ 1` are odd, the anticommutator `ι ℒ x * ι ℒ y + ι ℒ y * ι ℒ x`
equals `ι ℒ (bracket ℒ x y)`. -/
theorem anticommutator_ι_of_mem_one {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1) :
    ι ℒ x * ι ℒ y + ι ℒ y * ι ℒ x = ι ℒ (bracket ℒ x y) := by
  simpa only [supercommutator_one_one] using supercommutator_ι ℒ hx hy

/-- `UniversalEnveloping R ℒ` is generated as an `R`-algebra by `Set.range (ι ℒ)`. -/
theorem adjoin_range_ι :
    Algebra.adjoin R (Set.range (ι ℒ)) = (⊤ : Subalgebra R (UniversalEnveloping R ℒ)) := by
  have hcomp : ⇑(ι ℒ) = ⇑(mkAlgHom ℒ) ∘ ⇑(TensorAlgebra.ι R) := funext fun _ ↦ rfl
  have hsurj : Function.Surjective (mkAlgHom ℒ) :=
    RingQuot.mkAlgHom_surjective R (EnvelopingRel ℒ)
  rw [hcomp, Set.range_comp, ← AlgHom.map_adjoin, TensorAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr hsurj

/-- Induction principle on `UniversalEnveloping R ℒ`: any predicate containing `algebraMap` scalars
and `ι ℒ x` generators and closed under addition and multiplication holds everywhere. -/
@[elab_as_elim]
theorem induction_ι {P : UniversalEnveloping R ℒ → Prop}
    (h_alg : ∀ r : R, P (algebraMap R (UniversalEnveloping R ℒ) r)) (h_ι : ∀ x : L, P (ι ℒ x))
    (h_add : ∀ u v, P u → P v → P (u + v)) (h_mul : ∀ u v, P u → P v → P (u * v))
    (u : UniversalEnveloping R ℒ) : P u := by
  have hu : u ∈ Algebra.adjoin R (Set.range (ι ℒ)) := by
    rw [adjoin_range_ι ℒ]; exact Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem _ hx => rcases hx with ⟨x, rfl⟩; exact h_ι x
  | algebraMap r => exact h_alg r
  | add _ _ _ _ hu hv => exact h_add _ _ hu hv
  | mul _ _ _ _ hu hv => exact h_mul _ _ hu hv

section Lift
variable [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)

/-- Universal property of `UniversalEnveloping R ℒ`: every Lie superalgebra morphism
`f : L →ₗ[R] A` lifts to an `R`-algebra homomorphism `UniversalEnveloping R ℒ →ₐ[R] A`. -/
def lift (f : L →ₗ[R] A) (hf : IsLieSuperHom ℒ 𝒜 f) : UniversalEnveloping R ℒ →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨TensorAlgebra.lift R f, by
      rintro _ _ ⟨hx, hy⟩
      rw [map_sub, map_mul, map_units_smul_ring, map_mul, TensorAlgebra.lift_ι_apply,
        TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply, hf.map_bracket hx hy,
        supercommutator_def]⟩

theorem lift_def (f : L →ₗ[R] A) (hf : IsLieSuperHom ℒ 𝒜 f) :
    lift ℒ 𝒜 f hf =
      RingQuot.liftAlgHom R
        ⟨TensorAlgebra.lift R f, by
          rintro _ _ ⟨hx, hy⟩
          rw [map_sub, map_mul, map_units_smul_ring, map_mul, TensorAlgebra.lift_ι_apply,
            TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply, hf.map_bracket hx hy,
            supercommutator_def]⟩ := rfl

@[simp, grind =] theorem lift_ι_apply (f : L →ₗ[R] A) (hf : IsLieSuperHom ℒ 𝒜 f) (x : L) :
    lift ℒ 𝒜 f hf (ι ℒ x) = f x := by
  change RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R f, _⟩
    (RingQuot.mkAlgHom R (EnvelopingRel ℒ) (TensorAlgebra.ι R x)) = f x
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

@[simp, grind =] theorem lift_comp_ι (f : L →ₗ[R] A) (hf : IsLieSuperHom ℒ 𝒜 f) :
    (lift ℒ 𝒜 f hf).toLinearMap.comp (ι ℒ) = f :=
  LinearMap.ext (lift_ι_apply ℒ 𝒜 f hf)

end Lift

/-- Two `R`-algebra homomorphisms out of `UniversalEnveloping R ℒ` are equal as soon as they agree
after precomposition with `ι ℒ`. -/
theorem algHom_ext [Semiring A] [Algebra R A] {g₁ g₂ : UniversalEnveloping R ℒ →ₐ[R] A}
    (h : g₁.toLinearMap.comp (ι ℒ) = g₂.toLinearMap.comp (ι ℒ)) : g₁ = g₂ :=
  RingQuot.ringQuot_ext' R g₁ g₂ (TensorAlgebra.hom_ext h)

/-- Uniqueness of the universal lift `lift ℒ 𝒜 f hf`. -/
theorem lift_unique [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) (f : L →ₗ[R] A)
    (hf : IsLieSuperHom ℒ 𝒜 f) {g : UniversalEnveloping R ℒ →ₐ[R] A}
    (hg : g.toLinearMap.comp (ι ℒ) = f) : g = lift ℒ 𝒜 f hf :=
  algHom_ext ℒ (hg.trans (lift_comp_ι ℒ 𝒜 f hf).symm)

/-- An element `z : UniversalEnveloping R ℒ` lies in the associative center
`Subalgebra.center R (UniversalEnveloping R ℒ)` if and only if it commutes with `ι ℒ x` for every
`x : L`. -/
theorem mem_center_iff_forall_comm_ι {z : UniversalEnveloping R ℒ} :
    z ∈ Subalgebra.center R (UniversalEnveloping R ℒ) ↔
      ∀ x : L, ι ℒ x * z = z * ι ℒ x := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun hz x ↦ hz (ι ℒ x), fun hz u ↦ ?_⟩
  induction u using induction_ι ℒ with
  | h_alg r => exact Algebra.commutes r z
  | h_ι x => exact hz x
  | h_add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | h_mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end EnvelopingUniversalProperty

/-! ### 3. Characteristic-free `ZMod 2` `GradedAlgebra` via the `ZMod 2` double algebra -/

section SuperDouble

/-- Private `ZMod 2`-group-ring double `B × B` with multiplication
`⟨a₀, a₁⟩ * ⟨b₀, b₁⟩ = ⟨a₀ * b₀ + a₁ * b₁, a₀ * b₁ + a₁ * b₀⟩`. -/
@[ext]
private structure SuperDouble (B : Type*) where
  fst : B
  snd : B

private instance {B : Type*} [Zero B] : Zero (SuperDouble B) := ⟨⟨0, 0⟩⟩

private instance {B : Type*} [Zero B] [One B] : One (SuperDouble B) := ⟨⟨1, 0⟩⟩

private instance {B : Type*} [Add B] : Add (SuperDouble B) :=
  ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩

private instance {B : Type*} [Neg B] : Neg (SuperDouble B) := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩

private instance {B : Type*} [Sub B] : Sub (SuperDouble B) :=
  ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩

private instance {B : Type*} [Add B] [Mul B] : Mul (SuperDouble B) :=
  ⟨fun p q ↦ ⟨p.fst * q.fst + p.snd * q.snd, p.fst * q.snd + p.snd * q.fst⟩⟩

private instance {S B : Type*} [SMul S B] : SMul S (SuperDouble B) :=
  ⟨fun s p ↦ ⟨s • p.fst, s • p.snd⟩⟩

private instance {B : Type*} [Zero B] [NatCast B] : NatCast (SuperDouble B) := ⟨fun n ↦ ⟨n, 0⟩⟩

private instance {B : Type*} [Zero B] [IntCast B] : IntCast (SuperDouble B) := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp] private lemma superDouble_zero_fst {B : Type*} [Zero B] : (0 : SuperDouble B).fst = 0 := rfl

@[simp] private lemma superDouble_zero_snd {B : Type*} [Zero B] : (0 : SuperDouble B).snd = 0 := rfl

@[simp] private lemma superDouble_one_fst {B : Type*} [Zero B] [One B] :
    (1 : SuperDouble B).fst = 1 := rfl

@[simp] private lemma superDouble_one_snd {B : Type*} [Zero B] [One B] :
    (1 : SuperDouble B).snd = 0 := rfl

@[simp] private lemma superDouble_add_fst {B : Type*} [Add B] (p q : SuperDouble B) :
    (p + q).fst = p.fst + q.fst := rfl

@[simp] private lemma superDouble_add_snd {B : Type*} [Add B] (p q : SuperDouble B) :
    (p + q).snd = p.snd + q.snd := rfl

@[simp] private lemma superDouble_neg_fst {B : Type*} [Neg B] (p : SuperDouble B) :
    (-p).fst = -p.fst := rfl

@[simp] private lemma superDouble_neg_snd {B : Type*} [Neg B] (p : SuperDouble B) :
    (-p).snd = -p.snd := rfl

@[simp] private lemma superDouble_sub_fst {B : Type*} [Sub B] (p q : SuperDouble B) :
    (p - q).fst = p.fst - q.fst := rfl

@[simp] private lemma superDouble_sub_snd {B : Type*} [Sub B] (p q : SuperDouble B) :
    (p - q).snd = p.snd - q.snd := rfl

@[simp] private lemma superDouble_mul_fst {B : Type*} [Add B] [Mul B] (p q : SuperDouble B) :
    (p * q).fst = p.fst * q.fst + p.snd * q.snd := rfl

@[simp] private lemma superDouble_mul_snd {B : Type*} [Add B] [Mul B] (p q : SuperDouble B) :
    (p * q).snd = p.fst * q.snd + p.snd * q.fst := rfl

@[simp] private lemma superDouble_smul_fst {S B : Type*} [SMul S B] (s : S) (p : SuperDouble B) :
    (s • p).fst = s • p.fst := rfl

@[simp] private lemma superDouble_smul_snd {S B : Type*} [SMul S B] (s : S) (p : SuperDouble B) :
    (s • p).snd = s • p.snd := rfl

@[simp] private lemma superDouble_natCast_fst {B : Type*} [Zero B] [NatCast B] (n : ℕ) :
    (n : SuperDouble B).fst = n := rfl

@[simp] private lemma superDouble_natCast_snd {B : Type*} [Zero B] [NatCast B] (n : ℕ) :
    (n : SuperDouble B).snd = 0 := rfl

@[simp] private lemma superDouble_intCast_fst {B : Type*} [Zero B] [IntCast B] (z : ℤ) :
    (z : SuperDouble B).fst = z := rfl

@[simp] private lemma superDouble_intCast_snd {B : Type*} [Zero B] [IntCast B] (z : ℤ) :
    (z : SuperDouble B).snd = 0 := rfl

private instance {B : Type*} [Ring B] : Ring (SuperDouble B) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  nsmul n p := n • p
  nsmul_zero _ := by ext <;> exact zero_smul _ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul z p := z • p
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by
    ext <;> simp only [superDouble_mul_fst, superDouble_mul_snd] <;> noncomm_ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by
    ext <;> simp only [superDouble_mul_fst, superDouble_mul_snd, superDouble_add_fst,
      superDouble_add_snd] <;> noncomm_ring
  right_distrib _ _ _ := by
    ext <;> simp only [superDouble_mul_fst, superDouble_mul_snd, superDouble_add_fst,
      superDouble_add_snd] <;> noncomm_ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.cast_negSucc]

private instance {R B : Type*} [CommRing R] [Ring B] [Algebra R B] : Algebra R (SuperDouble B) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R B r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' _ _ := by ext <;> simp [Algebra.commutes]
  smul_def' _ _ := by ext <;> simp [Algebra.smul_def]

@[simp] private lemma superDouble_algebraMap_fst {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (r : R) : (algebraMap R (SuperDouble B) r).fst = algebraMap R B r := rfl

@[simp] private lemma superDouble_algebraMap_snd {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (r : R) : (algebraMap R (SuperDouble B) r).snd = 0 := rfl

private def superDoubleFstLinear {R B : Type*} [CommRing R] [Ring B] [Algebra R B] :
    SuperDouble B →ₗ[R] B := ⟨⟨SuperDouble.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def superDoubleSndLinear {R B : Type*} [CommRing R] [Ring B] [Algebra R B] :
    SuperDouble B →ₗ[R] B := ⟨⟨SuperDouble.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def superDoubleGrading (R B : Type*) [CommRing R] [Ring B] [Algebra R B]
    (i : ZMod 2) : Submodule R (SuperDouble B) :=
  if i = 0 then LinearMap.ker superDoubleSndLinear else LinearMap.ker superDoubleFstLinear

private def superDoubleSumHom {R B : Type*} [CommRing R] [Ring B] [Algebra R B] :
    SuperDouble B →ₐ[R] B where
  toFun p := p.fst + p.snd
  map_one' := by simp
  map_mul' _ _ := by simp only [superDouble_mul_fst, superDouble_mul_snd]; noncomm_ring
  map_zero' := by simp
  map_add' _ _ := by simp only [superDouble_add_fst, superDouble_add_snd]; abel
  commutes' _ := by simp

section EnvelopingGradingConstruction
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

private def toSuperDoubleLinear : L →ₗ[R] SuperDouble (UniversalEnveloping R ℒ) where
  toFun x := ⟨ι ℒ (proj ℒ 0 x), ι ℒ (proj ℒ 1 x)⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private lemma isLieSuperHom_toSuperDoubleLinear :
    IsLieSuperHom ℒ (superDoubleGrading R (UniversalEnveloping R ℒ))
      (toSuperDoubleLinear ℒ) := by
  refine ⟨fun i x hx ↦ ?_, fun i j x y hx hy ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · change (ι ℒ) (proj ℒ 1 x) = 0
      rw [proj_of_mem_ne ℒ hx (by decide : (0 : ZMod 2) ≠ 1), map_zero]
    · change (ι ℒ) (proj ℒ 0 x) = 0
      rw [proj_of_mem_ne ℒ hx (by decide : (1 : ZMod 2) ≠ 0), map_zero]
  · have hbr := bracket_mem_grading hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hbr0 : bracket ℒ x y ∈ ℒ 0 := by simpa using hbr
      ext
      · simp only [toSuperDoubleLinear, LinearMap.coe_mk, AddHom.coe_mk, proj_of_mem_same ℒ hbr0,
          proj_of_mem_same ℒ hx, proj_of_mem_same ℒ hy,
          proj_of_mem_ne ℒ hx (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_ne ℒ hy (by decide : (0 : ZMod 2) ≠ 1), map_zero, supercommutator_zero_left,
          superDouble_sub_fst, superDouble_mul_fst, mul_zero, add_zero,
          commutator_ι_of_mem_zero_left ℒ hx]
      · simp [toSuperDoubleLinear, proj_of_mem_ne ℒ hbr0 (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_ne ℒ hx (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_ne ℒ hy (by decide : (0 : ZMod 2) ≠ 1)]
    · have hbr1 : bracket ℒ x y ∈ ℒ 1 := by simpa using hbr
      ext
      · simp [toSuperDoubleLinear, proj_of_mem_ne ℒ hbr1 (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne ℒ hx (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_ne ℒ hy (by decide : (1 : ZMod 2) ≠ 0)]
      · simp only [toSuperDoubleLinear, LinearMap.coe_mk, AddHom.coe_mk, proj_of_mem_same ℒ hbr1,
          proj_of_mem_same ℒ hx, proj_of_mem_same ℒ hy,
          proj_of_mem_ne ℒ hx (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_ne ℒ hy (by decide : (1 : ZMod 2) ≠ 0), map_zero, supercommutator_zero_left,
          superDouble_sub_snd, superDouble_mul_snd, mul_zero, add_zero, zero_add,
          commutator_ι_of_mem_zero_left ℒ hx]
    · have hbr1 : bracket ℒ x y ∈ ℒ 1 := by simpa using hbr
      ext
      · simp [toSuperDoubleLinear, proj_of_mem_ne ℒ hbr1 (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne ℒ hx (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne ℒ hy (by decide : (0 : ZMod 2) ≠ 1)]
      · simp only [toSuperDoubleLinear, LinearMap.coe_mk, AddHom.coe_mk, proj_of_mem_same ℒ hbr1,
          proj_of_mem_same ℒ hx, proj_of_mem_same ℒ hy,
          proj_of_mem_ne ℒ hx (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne ℒ hy (by decide : (0 : ZMod 2) ≠ 1), map_zero, supercommutator_zero_right,
          superDouble_sub_snd, superDouble_mul_snd, mul_zero, add_zero, zero_add,
          commutator_ι_of_mem_zero_right ℒ x hy]
    · have hbr0 : bracket ℒ x y ∈ ℒ 0 := (show (1 : ZMod 2) + 1 = 0 by decide) ▸ hbr
      ext
      · simp only [toSuperDoubleLinear, LinearMap.coe_mk, AddHom.coe_mk, proj_of_mem_same ℒ hbr0,
          proj_of_mem_same ℒ hx, proj_of_mem_same ℒ hy,
          proj_of_mem_ne ℒ hx (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne ℒ hy (by decide : (1 : ZMod 2) ≠ 0), map_zero, supercommutator_one_one,
          superDouble_add_fst, superDouble_mul_fst, zero_mul, zero_add,
          anticommutator_ι_of_mem_one ℒ hx hy]
      · simp [toSuperDoubleLinear, proj_of_mem_ne ℒ hbr0 (by decide : (0 : ZMod 2) ≠ 1),
          proj_of_mem_ne ℒ hx (by decide : (1 : ZMod 2) ≠ 0),
          proj_of_mem_ne ℒ hy (by decide : (1 : ZMod 2) ≠ 0)]

private def envelopingDoubleHom :
    UniversalEnveloping R ℒ →ₐ[R] SuperDouble (UniversalEnveloping R ℒ) :=
  lift ℒ (superDoubleGrading R (UniversalEnveloping R ℒ))
    (toSuperDoubleLinear ℒ) (isLieSuperHom_toSuperDoubleLinear ℒ)

private def envelopingFst : UniversalEnveloping R ℒ →ₗ[R] UniversalEnveloping R ℒ :=
  superDoubleFstLinear.comp (envelopingDoubleHom ℒ).toLinearMap

private def envelopingSnd : UniversalEnveloping R ℒ →ₗ[R] UniversalEnveloping R ℒ :=
  superDoubleSndLinear.comp (envelopingDoubleHom ℒ).toLinearMap

@[simp] private lemma envelopingFst_apply (u : UniversalEnveloping R ℒ) :
    envelopingFst ℒ u = (envelopingDoubleHom ℒ u).fst := rfl

@[simp] private lemma envelopingSnd_apply (u : UniversalEnveloping R ℒ) :
    envelopingSnd ℒ u = (envelopingDoubleHom ℒ u).snd := rfl

private lemma envelopingFst_add_envelopingSnd (u : UniversalEnveloping R ℒ) :
    envelopingFst ℒ u + envelopingSnd ℒ u = u := by
  have hid : superDoubleSumHom.comp (envelopingDoubleHom ℒ) =
      AlgHom.id R (UniversalEnveloping R ℒ) := by
    refine algHom_ext ℒ (LinearMap.ext fun x ↦ ?_)
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      envelopingDoubleHom, lift_ι_apply, superDoubleSumHom, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, toSuperDoubleLinear, LinearMap.coe_mk, AddHom.coe_mk,
      ← map_add, proj_zero_add_proj_one, AlgHom.id_apply]
  exact AlgHom.congr_fun hid u

private lemma envelopingDoubleHom_components (u : UniversalEnveloping R ℒ) :
    envelopingDoubleHom ℒ (envelopingFst ℒ u) = ⟨envelopingFst ℒ u, 0⟩ ∧
      envelopingDoubleHom ℒ (envelopingSnd ℒ u) = ⟨0, envelopingSnd ℒ u⟩ := by
  induction u using induction_ι ℒ with
  | h_alg r =>
    have hf : envelopingFst ℒ (algebraMap R _ r) = algebraMap R _ r := by simp [envelopingDoubleHom]
    have hs : envelopingSnd ℒ (algebraMap R _ r) = 0 := by simp [envelopingDoubleHom]
    rw [hf, hs, AlgHom.commutes, map_zero]; exact ⟨rfl, rfl⟩
  | h_ι x =>
    have hf : envelopingFst ℒ (ι ℒ x) = ι ℒ (proj ℒ 0 x) := by
      simp [envelopingDoubleHom, toSuperDoubleLinear]
    have hs : envelopingSnd ℒ (ι ℒ x) = ι ℒ (proj ℒ 1 x) := by
      simp [envelopingDoubleHom, toSuperDoubleLinear]
    rw [hf, hs]
    exact ⟨by simp [envelopingDoubleHom, toSuperDoubleLinear, proj_proj_self,
        proj_proj_of_ne ℒ (by decide : (1 : ZMod 2) ≠ 0)],
      by simp [envelopingDoubleHom, toSuperDoubleLinear, proj_proj_self,
        proj_proj_of_ne ℒ (by decide : (0 : ZMod 2) ≠ 1)]⟩
  | h_add a b ha hb =>
    exact ⟨by rw [map_add, map_add, ha.1, hb.1]; ext <;> simp,
      by rw [map_add, map_add, ha.2, hb.2]; ext <;> simp⟩
  | h_mul a b ha hb =>
    have hf : envelopingFst ℒ (a * b) =
        envelopingFst ℒ a * envelopingFst ℒ b + envelopingSnd ℒ a * envelopingSnd ℒ b := by simp
    have hs : envelopingSnd ℒ (a * b) =
        envelopingFst ℒ a * envelopingSnd ℒ b + envelopingSnd ℒ a * envelopingFst ℒ b := by simp
    exact ⟨by rw [hf, map_add, map_mul, map_mul, ha.1, hb.1, ha.2, hb.2]; ext <;> simp,
      by rw [hs, map_add, map_mul, map_mul, ha.1, hb.2, ha.2, hb.1]; ext <;> simp⟩

end EnvelopingGradingConstruction

section EnvelopingGradingAPI
variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Canonical `ZMod 2`-grading on `UniversalEnveloping R ℒ` over any commutative ring `R`, defined
via the kernels of the odd and even components of the `ZMod 2`-double lift. -/
@[no_expose] def envelopingGrading (i : ZMod 2) : Submodule R (UniversalEnveloping R ℒ) :=
  if i = 0 then LinearMap.ker (envelopingSnd ℒ) else LinearMap.ker (envelopingFst ℒ)

private lemma mem_envelopingGrading_zero_iff_double {u : UniversalEnveloping R ℒ} :
    u ∈ envelopingGrading R ℒ 0 ↔ envelopingDoubleHom ℒ u = ⟨u, 0⟩ := by
  rw [envelopingGrading, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, LinearMap.mem_ker]
  refine ⟨fun hs ↦ ?_, fun h ↦ congrArg SuperDouble.snd h⟩
  have hsum := envelopingFst_add_envelopingSnd ℒ u
  rw [hs, add_zero] at hsum
  ext <;> assumption

private lemma mem_envelopingGrading_one_iff_double {u : UniversalEnveloping R ℒ} :
    u ∈ envelopingGrading R ℒ 1 ↔ envelopingDoubleHom ℒ u = ⟨0, u⟩ := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rw [envelopingGrading, ite_eq_right_iff.mpr fun h ↦ absurd h h1, LinearMap.mem_ker]
  refine ⟨fun hf ↦ ?_, fun h ↦ congrArg SuperDouble.fst h⟩
  have hsum := envelopingFst_add_envelopingSnd ℒ u
  rw [hf, zero_add] at hsum
  ext <;> assumption

/-- Computable internal `ZMod 2`-direct-sum decomposition of `UniversalEnveloping R ℒ` over any
commutative ring `R`. -/
@[no_expose] instance instDecompositionEnvelopingGrading :
    DirectSum.Decomposition (envelopingGrading R ℒ) :=
  let p₀ : UniversalEnveloping R ℒ →ₗ[R] ↥(envelopingGrading R ℒ 0) :=
    (envelopingFst ℒ).codRestrict (envelopingGrading R ℒ 0) fun u ↦
      (mem_envelopingGrading_zero_iff_double R ℒ).mpr (envelopingDoubleHom_components ℒ u).1
  let p₁ : UniversalEnveloping R ℒ →ₗ[R] ↥(envelopingGrading R ℒ 1) :=
    (envelopingSnd ℒ).codRestrict (envelopingGrading R ℒ 1) fun u ↦
      (mem_envelopingGrading_one_iff_double R ℒ).mpr (envelopingDoubleHom_components ℒ u).2
  DirectSum.Decomposition.ofLinearMap (envelopingGrading R ℒ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(envelopingGrading R ℒ i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(envelopingGrading R ℒ i)) 1).comp p₁)
    (LinearMap.ext fun u ↦ by
      simp only [p₀, p₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact envelopingFst_add_envelopingSnd ℒ u)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy := (mem_envelopingGrading_zero_iff_double R ℒ).mp y.property
        have h0 : p₀ (y : UniversalEnveloping R ℒ) = y := Subtype.ext (congrArg SuperDouble.fst hy)
        have h1 : p₁ (y : UniversalEnveloping R ℒ) = 0 := Subtype.ext (congrArg SuperDouble.snd hy)
        rw [h0, h1, map_zero, add_zero]
      · have hy := (mem_envelopingGrading_one_iff_double R ℒ).mp y.property
        have h0 : p₀ (y : UniversalEnveloping R ℒ) = 0 := Subtype.ext (congrArg SuperDouble.fst hy)
        have h1 : p₁ (y : UniversalEnveloping R ℒ) = y := Subtype.ext (congrArg SuperDouble.snd hy)
        rw [h0, h1, map_zero, zero_add])

/-- Computable `ZMod 2`-graded `R`-algebra structure on `UniversalEnveloping R ℒ` over any
commutative ring `R`. -/
@[no_expose] instance instGradedAlgebraEnvelopingGrading :
    GradedAlgebra (envelopingGrading R ℒ) :=
  { instDecompositionEnvelopingGrading R ℒ with
    one_mem := (mem_envelopingGrading_zero_iff_double R ℒ).mpr (map_one _)
    mul_mem := fun {i j _ _} hu hv ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [zero_add, mem_envelopingGrading_zero_iff_double, map_mul,
          (mem_envelopingGrading_zero_iff_double R ℒ).mp hu,
          (mem_envelopingGrading_zero_iff_double R ℒ).mp hv]; ext <;> simp
      · rw [zero_add, mem_envelopingGrading_one_iff_double, map_mul,
          (mem_envelopingGrading_zero_iff_double R ℒ).mp hu,
          (mem_envelopingGrading_one_iff_double R ℒ).mp hv]; ext <;> simp
      · rw [add_zero, mem_envelopingGrading_one_iff_double, map_mul,
          (mem_envelopingGrading_one_iff_double R ℒ).mp hu,
          (mem_envelopingGrading_zero_iff_double R ℒ).mp hv]; ext <;> simp
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_envelopingGrading_zero_iff_double, map_mul,
          (mem_envelopingGrading_one_iff_double R ℒ).mp hu,
          (mem_envelopingGrading_one_iff_double R ℒ).mp hv]; ext <;> simp }

variable {R ℒ}

/-- The canonical generator map `ι ℒ` sends `ℒ i` into `envelopingGrading R ℒ i`. -/
theorem ι_mem_envelopingGrading {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    ι ℒ x ∈ envelopingGrading R ℒ i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_envelopingGrading_zero_iff_double]
    simp [envelopingDoubleHom, toSuperDoubleLinear, proj_of_mem_same ℒ hx,
      proj_of_mem_ne ℒ hx (by decide : (0 : ZMod 2) ≠ 1)]
  · rw [mem_envelopingGrading_one_iff_double]
    simp [envelopingDoubleHom, toSuperDoubleLinear, proj_of_mem_same ℒ hx,
      proj_of_mem_ne ℒ hx (by decide : (1 : ZMod 2) ≠ 0)]

/-- Homogeneous projections on `UniversalEnveloping R ℒ` intertwine `ι ℒ` with `proj ℒ i`. -/
@[simp, grind =] theorem proj_envelopingGrading_ι (i : ZMod 2) (x : L) :
    proj (envelopingGrading R ℒ) i (ι ℒ x) = ι ℒ (proj ℒ i x) := by
  have hx : ι ℒ (proj ℒ 0 x) + ι ℒ (proj ℒ 1 x) = ι ℒ x := by
    rw [← map_add, proj_zero_add_proj_one]
  have h0 := ι_mem_envelopingGrading (proj_mem ℒ 0 x)
  have h1 := ι_mem_envelopingGrading (proj_mem ℒ 1 x)
  conv_lhs => rw [← hx]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

/-- The canonical map `ι ℒ : L →ₗ[R] UniversalEnveloping R ℒ` is a morphism of Lie superalgebras
into `(UniversalEnveloping R ℒ, envelopingGrading R ℒ)`. -/
theorem isLieSuperHom_ι : IsLieSuperHom ℒ (envelopingGrading R ℒ) (ι ℒ) :=
  ⟨fun _ _ hx ↦ ι_mem_envelopingGrading hx, fun _ _ _ _ hx hy ↦ (supercommutator_ι ℒ hx hy).symm⟩

private lemma proj_envelopingGrading_mul (u v : UniversalEnveloping R ℒ) :
    proj (envelopingGrading R ℒ) 0 (u * v) =
      proj (envelopingGrading R ℒ) 0 u * proj (envelopingGrading R ℒ) 0 v +
        proj (envelopingGrading R ℒ) 1 u * proj (envelopingGrading R ℒ) 1 v ∧
    proj (envelopingGrading R ℒ) 1 (u * v) =
      proj (envelopingGrading R ℒ) 0 u * proj (envelopingGrading R ℒ) 1 v +
        proj (envelopingGrading R ℒ) 1 u * proj (envelopingGrading R ℒ) 0 v := by
  let U := envelopingGrading R ℒ
  have h0 : proj U 0 u * proj U 0 v + proj U 1 u * proj U 1 v ∈ U 0 :=
    add_mem (SetLike.mul_mem_graded (proj_mem U 0 u) (proj_mem U 0 v))
      ((show (1 : ZMod 2) + 1 = 0 by decide) ▸
        SetLike.mul_mem_graded (proj_mem U 1 u) (proj_mem U 1 v))
  have h1 : proj U 0 u * proj U 1 v + proj U 1 u * proj U 0 v ∈ U 1 :=
    add_mem ((zero_add (1 : ZMod 2)) ▸ SetLike.mul_mem_graded (proj_mem U 0 u) (proj_mem U 1 v))
      ((add_zero (1 : ZMod 2)) ▸ SetLike.mul_mem_graded (proj_mem U 1 u) (proj_mem U 0 v))
  have hexp : u * v = (proj U 0 u * proj U 0 v + proj U 1 u * proj U 1 v) +
      (proj U 0 u * proj U 1 v + proj U 1 u * proj U 0 v) := by
    conv_lhs => rw [← proj_zero_add_proj_one U u, ← proj_zero_add_proj_one U v]
    noncomm_ring
  refine ⟨?_, ?_⟩ <;> rw [hexp, map_add]
  · rw [proj_of_mem_same U h0, proj_of_mem_ne U h1 (by decide), add_zero]
  · rw [proj_of_mem_ne U h0 (by decide), proj_of_mem_same U h1, zero_add]

/-- Every universal lift `lift ℒ 𝒜 f hf` into an associative `R`-algebra with graded multiplication
maps `envelopingGrading R ℒ i` into `𝒜 i`. -/
theorem lift_mem_grading {A : Type*} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)
    [SetLike.GradedMonoid 𝒜] (f : L →ₗ[R] A) (hf : IsLieSuperHom ℒ 𝒜 f) {i : ZMod 2}
    {u : UniversalEnveloping R ℒ} (hu : u ∈ envelopingGrading R ℒ i) :
    lift ℒ 𝒜 f hf u ∈ 𝒜 i := by
  let U := envelopingGrading R ℒ
  let G := lift ℒ 𝒜 f hf
  have hall : ∀ w : UniversalEnveloping R ℒ,
      G (proj U 0 w) ∈ 𝒜 0 ∧ G (proj U 1 w) ∈ 𝒜 1 := fun w ↦ by
    induction w using induction_ι ℒ with
    | h_alg r =>
      have hr : algebraMap R (UniversalEnveloping R ℒ) r ∈ U 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (SetLike.one_mem_graded U)
      rw [proj_of_mem_same U hr, proj_of_mem_ne U hr (by decide), map_zero, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one]
      exact ⟨Submodule.smul_mem _ r (SetLike.one_mem_graded 𝒜), zero_mem _⟩
    | h_ι x =>
      rw [proj_envelopingGrading_ι, proj_envelopingGrading_ι, lift_ι_apply, lift_ι_apply]
      exact ⟨hf.map_mem (proj_mem ℒ 0 x), hf.map_mem (proj_mem ℒ 1 x)⟩
    | h_add a b ha hb =>
      rw [map_add, map_add, map_add, map_add]
      exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    | h_mul a b ha hb =>
      obtain ⟨hm0, hm1⟩ := proj_envelopingGrading_mul a b
      rw [hm0, hm1, map_add, map_mul, map_mul, map_add, map_mul, map_mul]
      refine ⟨add_mem (SetLike.mul_mem_graded ha.1 hb.1)
        ((show (1 : ZMod 2) + 1 = 0 by decide) ▸ SetLike.mul_mem_graded ha.2 hb.2),
        add_mem ((zero_add (1 : ZMod 2)) ▸ SetLike.mul_mem_graded ha.1 hb.2)
          ((add_zero (1 : ZMod 2)) ▸ SetLike.mul_mem_graded ha.2 hb.1)⟩
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simpa only [proj_of_mem_same U hu] using (hall u).1
  · simpa only [proj_of_mem_same U hu] using (hall u).2

/-- When `(A, 𝒜)` is an `R`-superalgebra (`[GradedAlgebra 𝒜]`), `lift ℒ 𝒜 f hf` is homogeneous of
even degree `0`. -/
theorem isHomogeneous_zero_lift {A : Type*} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)
    [GradedAlgebra 𝒜] (f : L →ₗ[R] A) (hf : IsLieSuperHom ℒ 𝒜 f) :
    LinearMap.IsHomogeneous (lift ℒ 𝒜 f hf).toLinearMap (envelopingGrading R ℒ) 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hu ↦ by
    rw [add_zero]; exact lift_mem_grading 𝒜 f hf hu

end EnvelopingGradingAPI
end SuperDouble

/-! ### 4. Invariant supersymmetric bilinear forms and representation supertrace pairings -/

section IsInvariantSuperBilin
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- An `R`-bilinear form `B : L →ₗ[R] L →ₗ[R] R` on a Lie superalgebra `(L, ℒ)` is an invariant
supersymmetric bilinear form if it is even (`B (ℒ i) (ℒ j) = 0` whenever `i + j ≠ 0`),
supersymmetric (`B x y = (-1)^(i*j) • B y x`), and associative/`ad`-invariant
(`B [x, y] z = B x [y, z]`). -/
def IsInvariantSuperBilin (B : L →ₗ[R] L →ₗ[R] R) : Prop :=
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → i + j ≠ 0 → B x y = 0) ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
      B x y = Superalgebra.koszulSign i j • B y x) ∧
    ∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z)

theorem isInvariantSuperBilin_def (B : L →ₗ[R] L →ₗ[R] R) :
    IsInvariantSuperBilin ℒ B =
      ((∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → i + j ≠ 0 → B x y = 0) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
          B x y = Superalgebra.koszulSign i j • B y x) ∧
        ∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z)) := rfl

@[simp, grind =] theorem isInvariantSuperBilin_iff {B : L →ₗ[R] L →ₗ[R] R} :
    IsInvariantSuperBilin ℒ B ↔
      (∀ (i j : ZMod 2) (x y : L), x ∈ ℒ i → y ∈ ℒ j → i + j ≠ 0 → B x y = 0) ∧
        (∀ (i j : ZMod 2) (x y : L), x ∈ ℒ i → y ∈ ℒ j →
          B x y = Superalgebra.koszulSign i j • B y x) ∧
        ∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦
    ⟨fun _ _ _ _ hx hy hij ↦ h₁ hx hy hij, fun _ _ _ _ hx hy ↦ h₂ hx hy, h₃⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦
    ⟨fun _ _ _ _ hx hy hij ↦ h₁ _ _ _ _ hx hy hij, fun _ _ _ _ hx hy ↦ h₂ _ _ _ _ hx hy, h₃⟩⟩

/-- The zero bilinear form is an invariant supersymmetric bilinear form. -/
theorem isInvariantSuperBilin_zero : IsInvariantSuperBilin ℒ (0 : L →ₗ[R] L →ₗ[R] R) :=
  ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩

end IsInvariantSuperBilin

section IsInvariantSuperBilinDot
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {B B₁ B₂ : L →ₗ[R] L →ₗ[R] R}

/-- Parity orthogonality `B x y = 0` when `x ∈ ℒ i`, `y ∈ ℒ j`, and `i + j ≠ 0`. -/
theorem IsInvariantSuperBilin.orthog_of_add_ne_zero (hB : IsInvariantSuperBilin ℒ B)
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hij : i + j ≠ 0) : B x y = 0 :=
  hB.1 hx hy hij

/-- Parity orthogonality `B x y = 0` when `x ∈ ℒ i`, `y ∈ ℒ j`, and `i ≠ j`. -/
theorem IsInvariantSuperBilin.orthog_of_ne (hB : IsInvariantSuperBilin ℒ B)
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hij : i ≠ j) : B x y = 0 :=
  hB.orthog_of_add_ne_zero hx hy fun h ↦
    hij (by rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;> simp_all)

/-- Koszul supersymmetry `B x y = (-1)^(i*j) • B y x` on homogeneous elements. -/
theorem IsInvariantSuperBilin.supersymm (hB : IsInvariantSuperBilin ℒ B)
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    B x y = Superalgebra.koszulSign i j • B y x := hB.2.1 hx hy

/-- Associativity (`ad`-invariance) `B [x, y] z = B x [y, z]` of `B`. -/
theorem IsInvariantSuperBilin.invariant (hB : IsInvariantSuperBilin ℒ B) (x y z : L) :
    B (bracket ℒ x y) z = B x (bracket ℒ y z) := hB.2.2 x y z

/-- Superderivation skew-adjointness `B [z, x] y = -((-1)^(k*i) • B x [z, y])` for `z ∈ ℒ k`,
`x ∈ ℒ i`, and arbitrary `y : L`. -/
theorem IsInvariantSuperBilin.bracket_left_skew (hB : IsInvariantSuperBilin ℒ B)
    {k i : ZMod 2} {z x : L} (hz : z ∈ ℒ k) (hx : x ∈ ℒ i) (y : L) :
    B (bracket ℒ z x) y = -(Superalgebra.koszulSign k i • B x (bracket ℒ z y)) := by
  rw [bracket_skew hz hx, map_neg, LinearMap.neg_apply, map_units_smul_linear,
    LinearMap.smul_apply, hB.invariant]

/-- Sum of two invariant supersymmetric bilinear forms. -/
theorem IsInvariantSuperBilin.add (h₁ : IsInvariantSuperBilin ℒ B₁)
    (h₂ : IsInvariantSuperBilin ℒ B₂) : IsInvariantSuperBilin ℒ (B₁ + B₂) :=
  ⟨fun _ _ _ _ hx hy hij ↦ by simp [h₁.orthog_of_add_ne_zero hx hy hij,
      h₂.orthog_of_add_ne_zero hx hy hij],
   fun _ _ _ _ hx hy ↦ by simp [h₁.supersymm hx hy, h₂.supersymm hx hy, smul_add],
   fun x y z ↦ by simp [h₁.invariant x y z, h₂.invariant x y z]⟩

/-- Negation of an invariant supersymmetric bilinear form. -/
theorem IsInvariantSuperBilin.neg (hB : IsInvariantSuperBilin ℒ B) :
    IsInvariantSuperBilin ℒ (-B) :=
  ⟨fun _ _ _ _ hx hy hij ↦ by simp [hB.orthog_of_add_ne_zero hx hy hij],
   fun _ _ _ _ hx hy ↦ by simp [hB.supersymm hx hy],
   fun x y z ↦ by simp [hB.invariant x y z]⟩

/-- Difference of two invariant supersymmetric bilinear forms. -/
theorem IsInvariantSuperBilin.sub (h₁ : IsInvariantSuperBilin ℒ B₁)
    (h₂ : IsInvariantSuperBilin ℒ B₂) : IsInvariantSuperBilin ℒ (B₁ - B₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Scalar multiple `c • B` of an invariant supersymmetric bilinear form by `c : R`. -/
theorem IsInvariantSuperBilin.smul (hB : IsInvariantSuperBilin ℒ B) (c : R) :
    IsInvariantSuperBilin ℒ (c • B) :=
  ⟨fun _ _ _ _ hx hy hij ↦ by simp [hB.orthog_of_add_ne_zero hx hy hij],
   fun i j _ _ hx hy ↦ by
     simp only [LinearMap.smul_apply, hB.supersymm hx hy]
     rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h],
   fun x y z ↦ by simp [hB.invariant x y z]⟩

end IsInvariantSuperBilinDot

section SupertraceBilin

private lemma supertrace_eq_zero_of_isHomogeneous_one_unconditional {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    {f : V →ₗ[R] V} (hf : LinearMap.IsHomogeneous f 𝒱 𝒱 1) :
    Superalgebra.supertrace 𝒱 f = 0 := by
  let p₀ : Module.End R V := proj 𝒱 0
  let p₁ : Module.End R V := proj 𝒱 1
  have hdecomp : (parityInvolution 𝒱).comp f = p₀ * (f * p₁) - p₁ * (f * p₀) := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : p₀ v + p₁ v = v := proj_zero_add_proj_one 𝒱 v
    have hf0 : f (p₀ v) ∈ 𝒱 1 := by simpa using hf.map_mem (proj_mem 𝒱 0 v)
    have hf1 : f (p₁ v) ∈ 𝒱 0 := by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hf.map_mem (proj_mem 𝒱 1 v)
    change parityInvolution 𝒱 (f v) = p₀ (f (p₁ v)) - p₁ (f (p₀ v))
    rw [parityInvolution_apply]
    conv_lhs => rw [← hv, map_add, map_add, map_add]
    rw [proj_of_mem_ne 𝒱 hf0 (by decide : (1 : ZMod 2) ≠ 0),
      proj_of_mem_ne 𝒱 hf1 (by decide : (0 : ZMod 2) ≠ 1), zero_add, add_zero]
  have hp10 : p₁ * p₀ = 0 := LinearMap.ext (proj_proj_of_ne 𝒱 (by decide : (1 : ZMod 2) ≠ 0))
  have hp01 : p₀ * p₁ = 0 := LinearMap.ext (proj_proj_of_ne 𝒱 (by decide : (0 : ZMod 2) ≠ 1))
  have ht0 : LinearMap.trace R V (p₀ * (f * p₁)) = 0 := by
    rw [LinearMap.trace_mul_comm R p₀ (f * p₁), mul_assoc, hp10, mul_zero, map_zero]
  have ht1 : LinearMap.trace R V (p₁ * (f * p₀)) = 0 := by
    rw [LinearMap.trace_mul_comm R p₁ (f * p₀), mul_assoc, hp01, mul_zero, map_zero]
  rw [supertrace_apply, hdecomp, map_sub, ht0, ht1, sub_self]

/-- The supertrace bilinear form `(x, y) ↦ Superalgebra.supertrace 𝒱 (ρ x ∘ₗ ρ y)` associated to a
representation `ρ : L →ₗ[R] Module.End R V` on a finitely generated free `R`-module `V` equipped
with an `R`-superspace decomposition `𝒱`. -/
@[nolint unusedArguments]
noncomputable def supertraceBilin {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (ρ : L →ₗ[R] Module.End R V) : L →ₗ[R] L →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ Superalgebra.supertrace 𝒱 ((ρ x).comp (ρ y)))
    (fun _ _ _ ↦ by rw [map_add, LinearMap.add_comp, map_add])
    (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_comp, map_smul])
    (fun _ _ _ ↦ by rw [map_add, LinearMap.comp_add, map_add])
    (fun _ _ _ ↦ by rw [map_smul, LinearMap.comp_smul, map_smul])

theorem supertraceBilin_def {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] (ρ : L →ₗ[R] Module.End R V) :
    supertraceBilin 𝒱 ρ =
      LinearMap.mk₂ R (fun x y ↦ Superalgebra.supertrace 𝒱 ((ρ x).comp (ρ y)))
        (fun _ _ _ ↦ by rw [map_add, LinearMap.add_comp, map_add])
        (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_comp, map_smul])
        (fun _ _ _ ↦ by rw [map_add, LinearMap.comp_add, map_add])
        (fun _ _ _ ↦ by rw [map_smul, LinearMap.comp_smul, map_smul]) := rfl

@[simp, grind =] theorem supertraceBilin_apply {R L V : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (ρ : L →ₗ[R] Module.End R V) (x y : L) :
    supertraceBilin 𝒱 ρ x y = Superalgebra.supertrace 𝒱 ((ρ x).comp (ρ y)) := rfl

/-- For any Lie superalgebra representation `ρ : L →ₗ[R] Module.End R V` on a finitely generated
free `R`-module `V` with superspace decomposition `𝒱`, `supertraceBilin 𝒱 ρ` is an invariant
supersymmetric bilinear form on `(L, ℒ)`. -/
theorem isInvariantSuperBilin_supertraceBilin {R L V : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {ρ : L →ₗ[R] Module.End R V}
    (hρ : IsLieSuperHom ℒ (LinearMap.homogeneousSubmodule (R := R) (S := R) 𝒱 𝒱) ρ) :
    IsInvariantSuperBilin ℒ (supertraceBilin 𝒱 ρ) := by
  have hhom : ∀ {i : ZMod 2} {x : L}, x ∈ ℒ i → LinearMap.IsHomogeneous (ρ x) 𝒱 𝒱 i :=
    fun hx ↦ LinearMap.mem_homogeneousSubmodule.mp (hρ.map_mem hx)
  refine ⟨fun i j x y hx hy hij ↦ ?_, fun i j x y hx hy ↦ ?_, fun x y z ↦ ?_⟩
  · rw [supertraceBilin_apply]
    exact supertrace_eq_zero_of_isHomogeneous_one_unconditional 𝒱
      (zmod2_odd_of_add_ne_zero hij ▸ (hhom hx).comp (hhom hy))
  · rw [supertraceBilin_apply, supertraceBilin_apply]
    exact supertrace_comp_of_isHomogeneous 𝒱 (hhom hx) (hhom hy)
  · have hinv_hom : ∀ {i j k : ZMod 2} {a b c : L}, a ∈ ℒ i → b ∈ ℒ j → c ∈ ℒ k →
        supertraceBilin 𝒱 ρ (bracket ℒ a b) c = supertraceBilin 𝒱 ρ a (bracket ℒ b c) := by
      intro i j k a b c ha hb hc
      have hmul : ∀ f g : Module.End R V, f.comp g = f * g := fun _ _ ↦ rfl
      simp only [supertraceBilin_apply, hmul, hρ.map_bracket ha hb, hρ.map_bracket hb hc,
        supercommutator]
      have hsmul_l : (koszulSign i j • (ρ b * ρ a)) * ρ c =
          koszulSign i j • ((ρ b * ρ a) * ρ c) := by
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]
      have hsmul_r : ρ a * (koszulSign j k • (ρ c * ρ b)) =
          koszulSign j k • (ρ a * (ρ c * ρ b)) := by
        rcases Int.units_eq_one_or (koszulSign j k) with h | h <;> simp [h]
      rw [sub_mul, mul_sub, hsmul_l, hsmul_r, map_sub, map_sub, map_units_smul_linear,
        map_units_smul_linear, mul_assoc]
      congr 1
      have hcyc1 : supertrace 𝒱 (ρ a * (ρ c * ρ b)) =
          koszulSign i (j + k) • supertrace 𝒱 ((ρ c * ρ b) * ρ a) :=
        supertrace_comp_of_isHomogeneous 𝒱 (hhom ha) ((hhom hc).comp (hhom hb))
      have hcyc2 : supertrace 𝒱 (ρ c * (ρ b * ρ a)) =
          koszulSign k (i + j) • supertrace 𝒱 ((ρ b * ρ a) * ρ c) :=
        supertrace_comp_of_isHomogeneous 𝒱 (hhom hc) ((hhom hb).comp (hhom ha))
      rw [hcyc1, show (ρ c * ρ b) * ρ a = ρ c * (ρ b * ρ a) from mul_assoc _ _ _, hcyc2,
        smul_smul, smul_smul]
      have hsign : koszulSign j k * koszulSign i (j + k) * koszulSign k (i + j) =
          koszulSign i j := by
        rw [koszulSign_add_right, koszulSign_add_right, koszulSign_comm k i, koszulSign_comm k j]
        rcases eq_zero_or_eq_one i with rfl | rfl <;>
          rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
      rw [hsign]
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y,
      ← proj_zero_add_proj_one ℒ z]
    simp only [map_add, LinearMap.add_apply]
    rw [hinv_hom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (proj_mem ℒ 0 z),
      hinv_hom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (proj_mem ℒ 1 z),
      hinv_hom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (proj_mem ℒ 0 z),
      hinv_hom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (proj_mem ℒ 1 z),
      hinv_hom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (proj_mem ℒ 0 z),
      hinv_hom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (proj_mem ℒ 1 z),
      hinv_hom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (proj_mem ℒ 0 z),
      hinv_hom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (proj_mem ℒ 1 z)]

end SupertraceBilin

/-! ### 5. Quadratic Casimir and Kac's Centrality Theorem -/

section QuadraticCasimir
variable {R L κ : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The quadratic Casimir element `∑ a : κ, ι ℒ (eDual a) * ι ℒ (e a)` in
`UniversalEnveloping R ℒ` associated to finite families `e, eDual : κ → L`. -/
def quadraticCasimir [Fintype κ] (e eDual : κ → L) : UniversalEnveloping R ℒ :=
  ∑ a : κ, ι ℒ (eDual a) * ι ℒ (e a)

theorem quadraticCasimir_def [Fintype κ] (e eDual : κ → L) :
    quadraticCasimir ℒ e eDual = ∑ a : κ, ι ℒ (eDual a) * ι ℒ (e a) := rfl

private lemma basis_repr_eq_bilin_right [Finite κ] [DecidableEq κ] {B : L →ₗ[R] L →ₗ[R] R}
    {b bDual : Module.Basis κ R L} (hdual : ∀ a c : κ, B (b a) (bDual c) = if a = c then 1 else 0)
    (v : L) (c : κ) : b.repr v c = B v (bDual c) := by
  cases nonempty_fintype κ
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hdual,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma basis_repr_eq_bilin_left [Finite κ] [DecidableEq κ] {B : L →ₗ[R] L →ₗ[R] R}
    {b bDual : Module.Basis κ R L} (hdual : ∀ a c : κ, B (b a) (bDual c) = if a = c then 1 else 0)
    (v : L) (a : κ) : bDual.repr v a = B (b a) v := by
  cases nonempty_fintype κ
  conv_rhs => rw [← bDual.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, hdual, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_bilin_right_smul_eq [Fintype κ] [DecidableEq κ] {B : L →ₗ[R] L →ₗ[R] R}
    {b bDual : Module.Basis κ R L} (hdual : ∀ a c : κ, B (b a) (bDual c) = if a = c then 1 else 0)
    (v : L) : (∑ c : κ, B v (bDual c) • b c) = v := by
  simp_rw [fun c ↦ (basis_repr_eq_bilin_right hdual v c).symm]; exact b.sum_repr v

private lemma sum_bilin_left_smul_eq [Fintype κ] [DecidableEq κ] {B : L →ₗ[R] L →ₗ[R] R}
    {b bDual : Module.Basis κ R L} (hdual : ∀ a c : κ, B (b a) (bDual c) = if a = c then 1 else 0)
    (v : L) : (∑ a : κ, B (b a) v • bDual a) = v := by
  simp_rw [fun a ↦ (basis_repr_eq_bilin_left hdual v a).symm]; exact bDual.sum_repr v

/-- Under an invariant supersymmetric bilinear form `B`, any finite `R`-basis `bDual` dual on the
right to a `deg`-homogeneous basis `b` (`B (b a) (bDual c) = δ_{a,c}`) is automatically
`deg`-homogeneous of the exact same parities. -/
theorem dualBasis_mem_grading [Finite κ] [DecidableEq κ] {B : L →ₗ[R] L →ₗ[R] R}
    (hB : IsInvariantSuperBilin ℒ B) {b bDual : Module.Basis κ R L} {deg : κ → ZMod 2}
    (hb : ∀ a : κ, b a ∈ ℒ (deg a))
    (hdual : ∀ a c : κ, B (b a) (bDual c) = if a = c then 1 else 0) (c : κ) :
    bDual c ∈ ℒ (deg c) := by
  cases nonempty_fintype κ
  let w := proj ℒ (deg c + 1) (bDual c)
  have hw_decomp : proj ℒ (deg c) (bDual c) + w = bDual c := by
    dsimp only [w]
    rcases eq_zero_or_eq_one (deg c) with h | h
    · rw [h, zero_add]; exact proj_zero_add_proj_one ℒ (bDual c)
    · rw [h, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      exact proj_zero_add_proj_one ℒ (bDual c)
  have hBw : ∀ a : κ, B (b a) w = 0 := fun a ↦ by
    by_cases hdeg : deg a = deg c
    · exact hB.orthog_of_ne (hb a) (proj_mem ℒ (deg c + 1) (bDual c))
        (hdeg ▸ zmod2_ne_add_one (deg c))
    · have hac : a ≠ c := fun h ↦ hdeg (congrArg deg h)
      have hp0 := hB.orthog_of_ne (hb a) (proj_mem ℒ (deg c) (bDual c)) hdeg
      have htot : B (b a) (bDual c) = 0 := by simp [hdual a c, hac]
      rwa [← hw_decomp, map_add, hp0, zero_add] at htot
  have hw_zero : w = 0 := by rw [← sum_bilin_left_smul_eq hdual w]; simp [hBw]
  rw [← hw_decomp, hw_zero, add_zero]; exact proj_mem ℒ (deg c) (bDual c)

/-- Supersymmetric dual-basis flip law: if `B (b a) (bDual c) = δ_{a,c}`, then
`B (bDual c) (b a) = koszulSign (deg c) (deg a) • δ_{a,c}` (equal to `-1` on diagonal odd indices
and `+1` on diagonal even indices). -/
theorem dualBasis_supersymm_apply [DecidableEq κ] {B : L →ₗ[R] L →ₗ[R] R}
    (hB : IsInvariantSuperBilin ℒ B) {b bDual : Module.Basis κ R L} {deg : κ → ZMod 2}
    (hb : ∀ a : κ, b a ∈ ℒ (deg a)) (hbDual : ∀ a : κ, bDual a ∈ ℒ (deg a))
    (hdual : ∀ a c : κ, B (b a) (bDual c) = if a = c then 1 else 0) (c a : κ) :
    B (bDual c) (b a) = Superalgebra.koszulSign (deg c) (deg a) • (if a = c then (1 : R) else 0) :=
  by rw [hB.supersymm (hbDual c) (hb a), hdual a c]

/-- **Kac's Quadratic Casimir Theorem (part 1 — even parity)**: for any `deg`-homogeneous families
`e, eDual : κ → L`, `quadraticCasimir ℒ e eDual` belongs to the even subalgebra
`envelopingGrading R ℒ 0`. -/
theorem quadraticCasimir_mem_envelopingGrading_zero [Fintype κ] (e eDual : κ → L)
    (deg : κ → ZMod 2) (he : ∀ a : κ, e a ∈ ℒ (deg a)) (heDual : ∀ a : κ, eDual a ∈ ℒ (deg a)) :
    quadraticCasimir ℒ e eDual ∈ envelopingGrading R ℒ 0 := by
  rw [quadraticCasimir_def]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  simpa only [zmod2_add_self] using
    SetLike.mul_mem_graded (ι_mem_envelopingGrading (heDual a)) (ι_mem_envelopingGrading (he a))

private lemma units_smul_neg_units_smul {M : Type*} [AddCommGroup M] (u : ℤˣ) (r : R)
    [Module R M] (m : M) : u • ((-(u • r)) • m) = -(r • m) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- **Kac's Quadratic Casimir Theorem (part 2 — generator commutation)**: for an invariant
supersymmetric bilinear form `B` and dual `deg`-homogeneous bases `b, bDual : Module.Basis κ R L`
satisfying `B (b a) (bDual c) = δ_{a,c}`, every generator `ι ℒ x` commutes with
`quadraticCasimir ℒ b bDual`. -/
theorem comm_quadraticCasimir [Fintype κ] [DecidableEq κ] {B : L →ₗ[R] L →ₗ[R] R}
    (hB : IsInvariantSuperBilin ℒ B) (b bDual : Module.Basis κ R L) (deg : κ → ZMod 2)
    (hb : ∀ a : κ, b a ∈ ℒ (deg a)) (hbDual : ∀ a : κ, bDual a ∈ ℒ (deg a))
    (hdual : ∀ a c : κ, B (b a) (bDual c) = if a = c then 1 else 0) (x : L) :
    ι ℒ x * quadraticCasimir ℒ b bDual = quadraticCasimir ℒ b bDual * ι ℒ x := by
  have hhom : ∀ {k : ZMod 2} {z : L}, z ∈ ℒ k →
      ι ℒ z * quadraticCasimir ℒ b bDual - quadraticCasimir ℒ b bDual * ι ℒ z = 0 := by
    intro k z hz
    rw [quadraticCasimir_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hstep : ∀ a : κ,
        ι ℒ z * (ι ℒ (bDual a) * ι ℒ (b a)) - (ι ℒ (bDual a) * ι ℒ (b a)) * ι ℒ z =
          ι ℒ (bracket ℒ z (bDual a)) * ι ℒ (b a) +
            koszulSign k (deg a) • (ι ℒ (bDual a) * ι ℒ (bracket ℒ z (b a))) := fun a ↦ by
      rw [← supercommutator_zero_right k (ι ℒ z) (ι ℒ (bDual a) * ι ℒ (b a)),
        ← zmod2_add_self (deg a),
        supercommutator_mul_right k (deg a) (deg a) (ι ℒ z) (ι ℒ (bDual a)) (ι ℒ (b a)),
        supercommutator_ι ℒ hz (hbDual a), supercommutator_ι ℒ hz (hb a)]
    have hsum_step :
        (∑ a : κ, (ι ℒ z * (ι ℒ (bDual a) * ι ℒ (b a)) - (ι ℒ (bDual a) * ι ℒ (b a)) * ι ℒ z)) =
          (∑ a : κ, ι ℒ (bracket ℒ z (bDual a)) * ι ℒ (b a)) +
            ∑ c : κ, koszulSign k (deg c) • (ι ℒ (bDual c) * ι ℒ (bracket ℒ z (b c))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ hstep a
    rw [hsum_step]
    have hS1 : (∑ a : κ, ι ℒ (bracket ℒ z (bDual a)) * ι ℒ (b a)) =
        ∑ a : κ, ∑ c : κ, B (b c) (bracket ℒ z (bDual a)) • (ι ℒ (bDual c) * ι ℒ (b a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_lhs => rw [← sum_bilin_left_smul_eq hdual (bracket ℒ z (bDual a))]
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    have hS2 : (∑ c : κ, koszulSign k (deg c) • (ι ℒ (bDual c) * ι ℒ (bracket ℒ z (b c)))) =
        -(∑ a : κ, ∑ c : κ, B (b c) (bracket ℒ z (bDual a)) • (ι ℒ (bDual c) * ι ℒ (b a))) := by
      have hexp : (∑ c : κ, koszulSign k (deg c) • (ι ℒ (bDual c) * ι ℒ (bracket ℒ z (b c)))) =
          ∑ c : κ, ∑ a : κ, koszulSign k (deg c) •
            (B (bracket ℒ z (b c)) (bDual a) • (ι ℒ (bDual c) * ι ℒ (b a))) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        conv_lhs => rw [← sum_bilin_right_smul_eq hdual (bracket ℒ z (b c))]
        simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
      rw [hexp, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hB.bracket_left_skew hz (hb c) (bDual a), units_smul_neg_units_smul]
    rw [hS1, hS2, add_neg_cancel]
  rw [← sub_eq_zero, ← proj_zero_add_proj_one ℒ x, map_add, add_mul, mul_add, add_sub_add_comm,
    hhom (proj_mem ℒ 0 x), hhom (proj_mem ℒ 1 x), add_zero]

/-- **Kac's Quadratic Casimir Centrality Theorem**: for an invariant supersymmetric bilinear form
`B` and dual `deg`-homogeneous bases `b, bDual : Module.Basis κ R L` satisfying
`B (b a) (bDual c) = δ_{a,c}`, `quadraticCasimir ℒ b bDual` lies in the associative center
`Subalgebra.center R (UniversalEnveloping R ℒ)`. -/
theorem quadraticCasimir_mem_center [Fintype κ] [DecidableEq κ] {B : L →ₗ[R] L →ₗ[R] R}
    (hB : IsInvariantSuperBilin ℒ B) (b bDual : Module.Basis κ R L) (deg : κ → ZMod 2)
    (hb : ∀ a : κ, b a ∈ ℒ (deg a)) (hbDual : ∀ a : κ, bDual a ∈ ℒ (deg a))
    (hdual : ∀ a c : κ, B (b a) (bDual c) = if a = c then 1 else 0) :
    quadraticCasimir ℒ b bDual ∈ Subalgebra.center R (UniversalEnveloping R ℒ) :=
  (mem_center_iff_forall_comm_ι ℒ).mpr (comm_quadraticCasimir ℒ hB b bDual deg hb hbDual hdual)

end QuadraticCasimir

/-! ### 6. Concrete non-vacuity and factor-order sharpness witnesses on `End_ℚ(ℚ × ℚ)` -/

section Gl11Witnesses

/-- The `ZMod 2`-grading on `gl(1|1) = Module.End ℚ (ℚ × ℚ)` induced by `prodGrading ℚ ℚ ℚ`. -/
def gl11Grading : ZMod 2 → Submodule ℚ (Module.End ℚ (ℚ × ℚ)) :=
  LinearMap.homogeneousSubmodule (R := ℚ) (S := ℚ)
    (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ)

theorem gl11Grading_def :
    gl11Grading =
      LinearMap.homogeneousSubmodule (R := ℚ) (S := ℚ)
        (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ) := rfl

/-- Computable `ℚ`-superspace decomposition on `Module.End ℚ (ℚ × ℚ)` via `gl11Grading`. -/
instance instDecompositionGl11Grading : DirectSum.Decomposition gl11Grading :=
  inferInstanceAs (DirectSum.Decomposition
    (LinearMap.homogeneousSubmodule (R := ℚ) (S := ℚ)
      (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ)))

/-- Computable `ℚ`-superalgebra structure on `Module.End ℚ (ℚ × ℚ)` via `gl11Grading`. -/
instance instGradedAlgebraGl11Grading : GradedAlgebra gl11Grading :=
  inferInstanceAs (GradedAlgebra
    (LinearMap.homogeneousSubmodule (R := ℚ) (S := ℚ)
      (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ)))

/-- Canonical Lie superalgebra structure on `gl(1|1) = Module.End ℚ (ℚ × ℚ)`. -/
instance instLieSuperalgebraGl11Grading : LieSuperalgebra ℚ gl11Grading :=
  ofGradedAlgebra gl11Grading

private def gl11EndOfVec (c : Fin 4 → ℚ) : Module.End ℚ (ℚ × ℚ) where
  toFun p := (c 0 * p.1 + c 2 * p.2, c 3 * p.1 + c 1 * p.2)
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

private def gl11VecEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] Module.End ℚ (ℚ × ℚ) :=
  LinearEquiv.ofLinearMap
    { toFun := gl11EndOfVec
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> dsimp [gl11EndOfVec] <;> ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> dsimp [gl11EndOfVec] <;> ring }
    { toFun := fun f i ↦
        if i = 0 then (f (1, 0)).1 else if i = 1 then (f (0, 1)).2
        else if i = 2 then (f (0, 1)).1 else (f (1, 0)).2
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }
    (LinearMap.ext fun f ↦ LinearMap.ext fun ⟨x, y⟩ ↦ by
      have hxy : (x, y) = x • ((1 : ℚ), (0 : ℚ)) + y • ((0 : ℚ), (1 : ℚ)) := by ext <;> simp
      conv_rhs => rw [hxy, map_add, map_smul, map_smul]
      ext <;> dsimp [gl11EndOfVec] <;> ring)
    (LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [gl11EndOfVec])

private def gl11DualPermEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearEquiv.ofLinearMap
    { toFun := fun c i ↦
        if i = 0 then c 0 else if i = 1 then -c 1 else if i = 2 then -c 3 else c 2
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> dsimp <;> ring }
    { toFun := fun c i ↦
        if i = 0 then c 0 else if i = 1 then -c 1 else if i = 2 then c 3 else -c 2
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> dsimp <;> ring }
    (LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp)
    (LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp)

/-- Homogeneous `ℚ`-basis `(E₀₀, E₁₁, E₀₁, E₁₀)` of `gl(1|1) = Module.End ℚ (ℚ × ℚ)`. -/
@[no_expose] noncomputable def gl11Basis : Module.Basis (Fin 4) ℚ (Module.End ℚ (ℚ × ℚ)) :=
  (Pi.basisFun ℚ (Fin 4)).map gl11VecEquiv

/-- Supertrace-dual `ℚ`-basis `(E₀₀, -E₁₁, E₁₀, -E₀₁)` of `gl(1|1) = Module.End ℚ (ℚ × ℚ)`. -/
@[no_expose] noncomputable def gl11DualBasis : Module.Basis (Fin 4) ℚ (Module.End ℚ (ℚ × ℚ)) :=
  (Pi.basisFun ℚ (Fin 4)).map (gl11DualPermEquiv.trans gl11VecEquiv)

/-- Homogeneous parities `(0, 0, 1, 1)` of `gl11Basis` and `gl11DualBasis`. -/
def gl11Deg (a : Fin 4) : ZMod 2 := if a.val < 2 then 0 else 1

theorem gl11Deg_def (a : Fin 4) : gl11Deg a = if a.val < 2 then 0 else 1 := rfl

private lemma gl11Basis_apply_eval (a : Fin 4) (p : ℚ × ℚ) :
    gl11Basis a p = gl11EndOfVec (Pi.single a 1) p := by
  simp [gl11Basis, gl11VecEquiv, Pi.basisFun_apply]

private lemma gl11DualBasis_apply_eval (a : Fin 4) (p : ℚ × ℚ) :
    gl11DualBasis a p = gl11EndOfVec (gl11DualPermEquiv (Pi.single a 1)) p := by
  simp [gl11DualBasis, gl11VecEquiv, Pi.basisFun_apply]

private lemma supertrace_prodGrading_rat_apply (f : Module.End ℚ (ℚ × ℚ)) :
    Superalgebra.supertrace (prodGrading ℚ ℚ ℚ) f = (f (1, 0)).1 - (f (0, 1)).2 := by
  let e₀ := prodGradingZeroEquiv ℚ ℚ ℚ
  let e₁ := prodGradingOneEquiv ℚ ℚ ℚ
  have h0 : e₀.symm.conj (diagEnd (prodGrading ℚ ℚ ℚ) 0 f) = (f (1, 0)).1 • LinearMap.id :=
    LinearMap.ext_ring (by simp [e₀, LinearEquiv.conj_apply, diagEnd_apply])
  have h1 : e₁.symm.conj (diagEnd (prodGrading ℚ ℚ ℚ) 1 f) = (f (0, 1)).2 • LinearMap.id :=
    LinearMap.ext_ring (by simp [e₁, LinearEquiv.conj_apply, diagEnd_apply])
  rw [supertrace_eq_sub_trace_diagEnd,
    ← LinearMap.trace_conj' (diagEnd (prodGrading ℚ ℚ ℚ) 0 f) e₀.symm,
    ← LinearMap.trace_conj' (diagEnd (prodGrading ℚ ℚ ℚ) 1 f) e₁.symm,
    h0, h1, map_smul, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one]

/-- Every element of `gl11Basis` is homogeneous of parity `gl11Deg a`. -/
theorem gl11Basis_mem_grading (a : Fin 4) : gl11Basis a ∈ gl11Grading (gl11Deg a) := by
  rw [gl11Grading_def, LinearMap.mem_homogeneousSubmodule,
    LinearMap.isHomogeneous_def]
  intro i ⟨x, y⟩ hp
  fin_cases a <;> rcases eq_zero_or_eq_one i with rfl | rfl
  all_goals
    simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hp
    subst hp
    simp [gl11Deg, gl11Basis_apply_eval, gl11EndOfVec, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Every element of `gl11DualBasis` is homogeneous of parity `gl11Deg a`. -/
theorem gl11DualBasis_mem_grading (a : Fin 4) : gl11DualBasis a ∈ gl11Grading (gl11Deg a) := by
  rw [gl11Grading_def, LinearMap.mem_homogeneousSubmodule,
    LinearMap.isHomogeneous_def]
  intro i ⟨x, y⟩ hp
  fin_cases a <;> rcases eq_zero_or_eq_one i with rfl | rfl
  all_goals
    simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff] at hp
    subst hp
    simp [gl11Deg, gl11DualBasis_apply_eval, gl11DualPermEquiv, gl11EndOfVec,
      show (1 : ZMod 2) + 1 = 0 by decide]

/-- Duality pairing `supertraceBilin (prodGrading ℚ ℚ ℚ) id (gl11Basis a) (gl11DualBasis c) =
δ_{a,c}` on `gl(1|1)`. -/
theorem gl11SupertraceBilin_dual (a c : Fin 4) :
    supertraceBilin (prodGrading ℚ ℚ ℚ)
        (LinearMap.id : Module.End ℚ (ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ))
        (gl11Basis a) (gl11DualBasis c) =
      if a = c then 1 else 0 := by
  rw [supertraceBilin_apply, LinearMap.id_apply, LinearMap.id_apply,
    supertrace_prodGrading_rat_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    gl11DualBasis_apply_eval, gl11DualBasis_apply_eval, gl11Basis_apply_eval, gl11Basis_apply_eval]
  fin_cases a <;> fin_cases c <;> simp [gl11DualPermEquiv, gl11EndOfVec]

/-- The defining supertrace bilinear form on `gl(1|1) = Module.End ℚ (ℚ × ℚ)` is nonzero and
satisfies `IsInvariantSuperBilin`. -/
theorem gl11SupertraceBilin_ne_zero :
    IsInvariantSuperBilin gl11Grading
        (supertraceBilin (prodGrading ℚ ℚ ℚ)
          (LinearMap.id : Module.End ℚ (ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ))) ∧
      supertraceBilin (prodGrading ℚ ℚ ℚ)
        (LinearMap.id : Module.End ℚ (ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ)) ≠ 0 := by
  refine ⟨isInvariantSuperBilin_supertraceBilin (prodGrading ℚ ℚ ℚ)
    (isLieSuperHom_id gl11Grading), fun h ↦ ?_⟩
  have h00 := gl11SupertraceBilin_dual 0 0
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply] at h00
  simp at h00

/-- Concrete quadratic Casimir element of `gl(1|1)` in `UniversalEnveloping ℚ gl11Grading`. -/
noncomputable def gl11Casimir : UniversalEnveloping ℚ gl11Grading :=
  quadraticCasimir gl11Grading gl11Basis gl11DualBasis

theorem gl11Casimir_def : gl11Casimir = quadraticCasimir gl11Grading gl11Basis gl11DualBasis := rfl

/-- `gl11Casimir` is even (`∈ envelopingGrading ℚ gl11Grading 0`) and central in
`UniversalEnveloping ℚ gl11Grading`. -/
theorem gl11Casimir_mem_center :
    gl11Casimir ∈ envelopingGrading ℚ gl11Grading 0 ∧
      gl11Casimir ∈ Subalgebra.center ℚ (UniversalEnveloping ℚ gl11Grading) :=
  ⟨quadraticCasimir_mem_envelopingGrading_zero gl11Grading gl11Basis gl11DualBasis gl11Deg
      gl11Basis_mem_grading gl11DualBasis_mem_grading,
   quadraticCasimir_mem_center gl11Grading
      (isInvariantSuperBilin_supertraceBilin (prodGrading ℚ ℚ ℚ) (isLieSuperHom_id gl11Grading))
      gl11Basis gl11DualBasis gl11Deg gl11Basis_mem_grading gl11DualBasis_mem_grading
      gl11SupertraceBilin_dual⟩

private noncomputable def gl11ShiftedRep :
    Module.End ℚ (ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ) :=
  LinearMap.id +
    (Superalgebra.supertrace (prodGrading ℚ ℚ ℚ)).smulRight (1 : Module.End ℚ (ℚ × ℚ))

private lemma gl11ShiftedRep_apply (X : Module.End ℚ (ℚ × ℚ)) :
    gl11ShiftedRep X =
      X + Superalgebra.supertrace (prodGrading ℚ ℚ ℚ) X • (1 : Module.End ℚ (ℚ × ℚ)) := rfl

private lemma gl11ShiftedRep_eval (f : Module.End ℚ (ℚ × ℚ)) (p : ℚ × ℚ) :
    gl11ShiftedRep f p = f p + ((f (1, 0)).1 - (f (0, 1)).2) • p := by
  change f p + Superalgebra.supertrace (prodGrading ℚ ℚ ℚ) f • p =
    f p + ((f (1, 0)).1 - (f (0, 1)).2) • p
  rw [supertrace_prodGrading_rat_apply]

private lemma comm_add_smul_one_end (X Y : Module.End ℚ (ℚ × ℚ)) (r s : ℚ) :
    (X + r • (1 : Module.End ℚ (ℚ × ℚ))) * (Y + s • (1 : Module.End ℚ (ℚ × ℚ))) -
      (Y + s • (1 : Module.End ℚ (ℚ × ℚ))) * (X + r • (1 : Module.End ℚ (ℚ × ℚ))) =
    X * Y - Y * X := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_add,
    smul_smul, mul_comm s r]
  abel

private lemma isLieSuperHom_gl11ShiftedRep :
    IsLieSuperHom gl11Grading gl11Grading gl11ShiftedRep := by
  refine ⟨fun i X hX ↦ ?_, fun i j X Y hX hY ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [gl11ShiftedRep_apply]
      exact add_mem hX (Submodule.smul_mem _ _ (SetLike.one_mem_graded gl11Grading))
    · have hstr := supertrace_eq_zero_of_isHomogeneous_one (prodGrading ℚ ℚ ℚ)
        (LinearMap.mem_homogeneousSubmodule.mp hX)
      simpa [gl11ShiftedRep_apply, hstr] using hX
  · have hX' := LinearMap.mem_homogeneousSubmodule.mp hX
    have hY' := LinearMap.mem_homogeneousSubmodule.mp hY
    have hbr := ofGradedAlgebra_bracket_apply_of_mem gl11Grading hX hY
    have hstr_br : Superalgebra.supertrace (prodGrading ℚ ℚ ℚ) (bracket gl11Grading X Y) = 0 := by
      rw [hbr]; exact supertrace_supercommutator (prodGrading ℚ ℚ ℚ) hX' hY'
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [gl11ShiftedRep_apply, hstr_br, zero_smul, add_zero, hbr, supercommutator_zero_left,
        supercommutator_zero_left, gl11ShiftedRep_apply, gl11ShiftedRep_apply,
        comm_add_smul_one_end]
    · rw [gl11ShiftedRep_apply, hstr_br, zero_smul, add_zero, hbr, supercommutator_zero_left,
        supercommutator_zero_left, gl11ShiftedRep_apply, gl11ShiftedRep_apply,
        comm_add_smul_one_end]
    · rw [gl11ShiftedRep_apply, hstr_br, zero_smul, add_zero, hbr, supercommutator_zero_right,
        supercommutator_zero_right, gl11ShiftedRep_apply, gl11ShiftedRep_apply,
        comm_add_smul_one_end]
    · have hstrX := supertrace_eq_zero_of_isHomogeneous_one (prodGrading ℚ ℚ ℚ) hX'
      have hstrY := supertrace_eq_zero_of_isHomogeneous_one (prodGrading ℚ ℚ ℚ) hY'
      rw [gl11ShiftedRep_apply, hstr_br, zero_smul, add_zero, hbr, supercommutator_one_one,
        supercommutator_one_one, gl11ShiftedRep_apply, gl11ShiftedRep_apply, hstrX, hstrY,
        zero_smul, add_zero, add_zero]

/-- Non-vanishing of `gl11Casimir`: in `UniversalEnveloping ℚ gl11Grading`, `gl11Casimir ≠ 0`. -/
theorem gl11Casimir_ne_zero : gl11Casimir ≠ 0 := by
  intro hzero
  let Φ := lift gl11Grading gl11Grading gl11ShiftedRep isLieSuperHom_gl11ShiftedRep
  have hΦ : Φ gl11Casimir =
      ∑ a : Fin 4, gl11ShiftedRep (gl11DualBasis a) * gl11ShiftedRep (gl11Basis a) := by
    rw [gl11Casimir_def, quadraticCasimir_def, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, lift_ι_apply, lift_ι_apply]
  have hterm : ∀ a : Fin 4,
      ((gl11ShiftedRep (gl11DualBasis a) * gl11ShiftedRep (gl11Basis a)) (1, 0)).1 =
        if a = 0 then 4 else if a = 1 then -1 else if a = 2 then 0 else -1 := fun a ↦ by
    change (gl11ShiftedRep (gl11DualBasis a) (gl11ShiftedRep (gl11Basis a) (1, 0))).1 = _
    fin_cases a <;>
      norm_num [gl11ShiftedRep_eval, gl11Basis_apply_eval, gl11DualBasis_apply_eval,
        gl11DualPermEquiv, gl11EndOfVec, Pi.single_apply]
  have hval : (Φ gl11Casimir (1, 0)).1 = 2 := by
    rw [hΦ, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      Prod.fst_add, Prod.fst_add, Prod.fst_add, hterm 0, hterm 1, hterm 2, hterm 3]
    norm_num
  rw [hzero, map_zero, LinearMap.zero_apply] at hval
  norm_num at hval

/-- `UniversalEnveloping ℚ gl11Grading` is a nontrivial `ℚ`-algebra. -/
instance instNontrivialUniversalEnvelopingGl11 :
    Nontrivial (UniversalEnveloping ℚ gl11Grading) :=
  ⟨⟨gl11Casimir, 0, gl11Casimir_ne_zero⟩⟩

/-- **Factor-order sharpness witness**: reversing the order of factors in `quadraticCasimir` to
`∑ a, ι (gl11Basis a) * ι (gl11DualBasis a)` produces a non-central element of
`UniversalEnveloping ℚ gl11Grading` because odd dual basis vectors satisfy
`B (bDual a) (b a) = -1`. -/
theorem gl11ReversedCasimir_not_mem_center :
    (∑ a : Fin 4, ι gl11Grading (gl11Basis a) * ι gl11Grading (gl11DualBasis a)) ∉
      Subalgebra.center ℚ (UniversalEnveloping ℚ gl11Grading) := by
  intro hmem
  let Ψ := lift gl11Grading gl11Grading LinearMap.id (isLieSuperHom_id gl11Grading)
  have hΨ_sum : Ψ (∑ a : Fin 4, ι gl11Grading (gl11Basis a) * ι gl11Grading (gl11DualBasis a)) =
      ∑ a : Fin 4, gl11Basis a * gl11DualBasis a := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, lift_ι_apply, lift_ι_apply, LinearMap.id_apply, LinearMap.id_apply]
  have hcomm := (mem_center_iff_forall_comm_ι gl11Grading).mp hmem (gl11Basis 2)
  have hΨ := congrArg (fun u ↦ (Ψ u (0, 1)).1) hcomm
  rw [map_mul, map_mul, hΨ_sum, lift_ι_apply, LinearMap.id_apply] at hΨ
  have hmul : ∀ f g : Module.End ℚ (ℚ × ℚ), ∀ p : ℚ × ℚ, (f * g) p = f (g p) := fun _ _ _ ↦ rfl
  have hlhs : ((gl11Basis 2 * ∑ a : Fin 4, gl11Basis a * gl11DualBasis a) (0, 1)).1 = -2 := by
    change (gl11Basis 2 ((∑ a : Fin 4, gl11Basis a * gl11DualBasis a) (0, 1))).1 = -2
    rw [Fin.sum_univ_four, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply]
    norm_num [hmul, gl11Basis_apply_eval, gl11DualBasis_apply_eval,
      gl11DualPermEquiv, gl11EndOfVec, Pi.single_apply]
  have hrhs : (((∑ a : Fin 4, gl11Basis a * gl11DualBasis a) * gl11Basis 2) (0, 1)).1 = 2 := by
    change ((∑ a : Fin 4, gl11Basis a * gl11DualBasis a) (gl11Basis 2 (0, 1))).1 = 2
    rw [Fin.sum_univ_four, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply]
    norm_num [hmul, gl11Basis_apply_eval, gl11DualBasis_apply_eval,
      gl11DualPermEquiv, gl11EndOfVec, Pi.single_apply]
  rw [hlhs, hrhs] at hΨ
  norm_num at hΨ

end Gl11Witnesses

end LieSuperalgebra
