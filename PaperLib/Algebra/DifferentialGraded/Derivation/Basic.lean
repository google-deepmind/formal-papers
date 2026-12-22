module

public import TauCeti.Algebra.Homology.Curved.Algebra.ConnectionChange.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.KoszulTwist

import TauCeti.Algebra.Ring.NegOnePow

/-!
# Graded Derivations, Endomorphism Brackets, and Cohomology Descent

This module develops the homological and Lie-theoretic calculus of homogeneous graded derivations
on internally `ℤ`-graded algebras and differential graded algebras over a commutative ring `R`:

- **Graded derivations and inner graded commutators**: `TauCeti.IsGradedDerivation` characterizes
  differential graded algebra differentials
  (`TauCeti.isDGAlgebra_iff_isGradedDerivation_and_sq_zero`), satisfies unit/scalar vanishing and
  the global Koszul-twisted Leibniz law (`TauCeti.IsGradedDerivation.leibniz_koszulTwist`), forms an
  `R`-submodule `TauCeti.gradedDerivationSubmodule`, and includes inner graded commutator
  endomorphisms `TauCeti.innerGradedDerivation`
  (`TauCeti.isGradedDerivation_innerGradedDerivation`), extending `TauCeti.oddInnerDerivation` at
  degree `1`.
- **Graded endomorphism Lie brackets, adjoint differential, and cohomology descent**:
  `TauCeti.gradedEndBracket` satisfies Koszul skew-symmetry, the graded Jacobi identity, and
  even/odd diagonal formulas, closes on graded derivations
  (`TauCeti.IsGradedDerivation.gradedEndBracket`), induces the square-zero adjoint differential
  `TauCeti.adjointDifferential` on all linear endomorphisms and its restriction
  `TauCeti.IsDGAlgebra.derivationDifferential` on graded derivations, and descends closed
  derivations (`TauCeti.IsDGDerivation`) to graded derivations on cohomology
  (`TauCeti.IsDGDerivation.cohomologyDerivation`,
  `TauCeti.IsDGDerivation.isGradedDerivation_cohomologyDerivation`).

## Main declarations

- `TauCeti.IsGradedDerivation`, `TauCeti.isGradedDerivation_iff`,
  `TauCeti.isDGAlgebra_iff_isGradedDerivation_and_sq_zero`,
  `TauCeti.IsGradedDerivation.leibniz_koszulTwist`, `TauCeti.gradedDerivationSubmodule`.
- `TauCeti.innerGradedDerivation`, `TauCeti.innerGradedDerivation_one_eq_oddInnerDerivation`,
  `TauCeti.isGradedDerivation_innerGradedDerivation`.
- `TauCeti.gradedEndBracket`, `TauCeti.gradedEndBracket_skew`, `TauCeti.gradedEndBracket_jacobi`,
  `TauCeti.gradedEndBracket_self_of_even`, `TauCeti.gradedEndBracket_self_of_odd`,
  `TauCeti.IsGradedDerivation.gradedEndBracket`.
- `TauCeti.adjointDifferential`, `TauCeti.IsDGAlgebra.adjointDifferential_sq_zero`,
  `TauCeti.IsDGAlgebra.derivationDifferential`,
  `TauCeti.IsDGAlgebra.derivationDifferential_sq_zero`,
  `TauCeti.IsDGDerivation`, `TauCeti.isDGDerivation_iff_map_d_eq`,
  `TauCeti.IsDGDerivation.cohomologyDerivation`,
  `TauCeti.IsDGDerivation.isGradedDerivation_cohomologyDerivation`.
-/

@[expose] public section

open DirectSum

namespace TauCeti

private lemma units_smul_mul_assoc {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma mul_units_smul_comm {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-! ### 1. Graded derivations and inner graded commutators -/

section GradedDerivationSemiring

variable {R A : Type*} [Semiring R] [Ring A] [Module R A]

/-- An `R`-linear endomorphism `D : A →ₗ[R] A` is a **graded derivation of degree `k`** with
respect to `𝒜 : ℤ → Submodule R A` if `D` maps `𝒜 p` into `𝒜 (p + k)` for every `p : ℤ` and
satisfies the Koszul-signed graded Leibniz identity
`D (a * b) = D a * b + (k * p).negOnePow • (a * D b)` for every `a ∈ 𝒜 p` and `b : A`. -/
class IsGradedDerivation (𝒜 : ℤ → Submodule R A) (k : ℤ) (D : A →ₗ[R] A) : Prop where
  /-- A graded derivation of degree `k` shifts homogeneous degrees by `k`. -/
  map_mem : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → D a ∈ 𝒜 (p + k)
  /-- Koszul-signed graded Leibniz rule on homogeneous left factors. -/
  leibniz : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
    D (a * b) = D a * b + (k * p).negOnePow • (a * D b)

attribute [grind =>] IsGradedDerivation.map_mem

/-- Characterization of `IsGradedDerivation` by degree shift `k` and the Koszul Leibniz rule. -/
@[simp, grind =]
theorem isGradedDerivation_iff {𝒜 : ℤ → Submodule R A} {k : ℤ} {D : A →ₗ[R] A} :
    IsGradedDerivation 𝒜 k D ↔
      (∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → D a ∈ 𝒜 (p + k)) ∧
        ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
          D (a * b) = D a * b + (k * p).negOnePow • (a * D b) :=
  ⟨fun h ↦ ⟨h.map_mem, h.leibniz⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every graded derivation of degree `k` is a homogeneous linear endomorphism of degree `k`. -/
theorem IsGradedDerivation.isHomogeneous {𝒜 : ℤ → Submodule R A} {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsGradedDerivation 𝒜 k D) : LinearMap.IsHomogeneous D 𝒜 𝒜 k :=
  LinearMap.isHomogeneous_def.mpr fun _ _ ha ↦ hD.map_mem ha

/-- A graded derivation commutes with homogeneous projections up to its degree shift `k`. -/
@[simp]
theorem IsGradedDerivation.map_decompose {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {k : ℤ} {D : A →ₗ[R] A} (hD : IsGradedDerivation 𝒜 k D) (p : ℤ) (a : A) :
    D (DirectSum.decompose 𝒜 a p : A) = (DirectSum.decompose 𝒜 (D a) (p + k) : A) :=
  hD.isHomogeneous.map_decompose p a

/-- Every graded derivation on a graded ring with `1 ∈ 𝒜 0` annihilates `1`. -/
theorem IsGradedDerivation.map_one {𝒜 : ℤ → Submodule R A} [SetLike.GradedOne 𝒜] {k : ℤ}
    {D : A →ₗ[R] A} (hD : IsGradedDerivation 𝒜 k D) : D 1 = 0 := by
  have key := hD.leibniz (SetLike.one_mem_graded 𝒜) 1
  rw [mul_one, mul_one, one_mul, mul_zero, Int.negOnePow_zero, one_smul] at key
  exact left_eq_add.mp key

/-- The zero endomorphism is a graded derivation of every integer degree `k`. -/
theorem isGradedDerivation_zero (𝒜 : ℤ → Submodule R A) (k : ℤ) :
    IsGradedDerivation 𝒜 k (0 : A →ₗ[R] A) where
  map_mem {_ _} _ := zero_mem _
  leibniz {_ _} _ _ := by simp

/-- Graded derivations of a fixed degree `k` are closed under addition. -/
theorem IsGradedDerivation.add {𝒜 : ℤ → Submodule R A} {k : ℤ} {D₁ D₂ : A →ₗ[R] A}
    (hD₁ : IsGradedDerivation 𝒜 k D₁) (hD₂ : IsGradedDerivation 𝒜 k D₂) :
    IsGradedDerivation 𝒜 k (D₁ + D₂) where
  map_mem {_ _} ha := add_mem (hD₁.map_mem ha) (hD₂.map_mem ha)
  leibniz {_ _} ha b := by
    simp only [LinearMap.add_apply, hD₁.leibniz ha b, hD₂.leibniz ha b, add_mul, mul_add, smul_add]
    abel

end GradedDerivationSemiring

section GradedDerivationRing

variable {R A : Type*} [Ring R] [Ring A] [Module R A]

/-- Graded derivations of a fixed degree `k` are closed under negation. -/
theorem IsGradedDerivation.neg {𝒜 : ℤ → Submodule R A} {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsGradedDerivation 𝒜 k D) :
    IsGradedDerivation 𝒜 k (-D) where
  map_mem {_ _} ha := neg_mem (hD.map_mem ha)
  leibniz {_ _} ha b := by
    simp only [LinearMap.neg_apply, hD.leibniz ha b, neg_mul, mul_neg, smul_neg]
    abel

/-- Graded derivations of a fixed degree `k` are closed under subtraction. -/
theorem IsGradedDerivation.sub {𝒜 : ℤ → Submodule R A} {k : ℤ} {D₁ D₂ : A →ₗ[R] A}
    (hD₁ : IsGradedDerivation 𝒜 k D₁) (hD₂ : IsGradedDerivation 𝒜 k D₂) :
    IsGradedDerivation 𝒜 k (D₁ - D₂) := by
  simpa only [sub_eq_add_neg] using hD₁.add hD₂.neg

end GradedDerivationRing

section GradedDerivationSubmodule

variable {R A : Type*} [CommSemiring R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Graded derivations of degree `k` are closed under scalar multiplication over a commutative
base semiring `R`. -/
theorem IsGradedDerivation.smul {𝒜 : ℤ → Submodule R A} {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsGradedDerivation 𝒜 k D) (r : R) :
    IsGradedDerivation 𝒜 k (r • D) where
  map_mem {_ _} ha := Submodule.smul_mem _ r (hD.map_mem ha)
  leibniz {p a} ha b := by
    simp only [LinearMap.smul_apply, hD.leibniz ha b, smul_add, smul_mul_assoc, mul_smul_comm]
    rcases Int.units_eq_one_or (k * p).negOnePow with h | h <;> simp [h]

/-- The `R`-submodule `Der_R^k(A) ⊆ End_R(A)` of homogeneous graded derivations of degree `k`. -/
def gradedDerivationSubmodule (𝒜 : ℤ → Submodule R A) (k : ℤ) : Submodule R (A →ₗ[R] A) where
  carrier := {D | IsGradedDerivation 𝒜 k D}
  zero_mem' := isGradedDerivation_zero 𝒜 k
  add_mem' hD₁ hD₂ := hD₁.add hD₂
  smul_mem' r _ hD := hD.smul r

/-- Definitional carrier equality for `gradedDerivationSubmodule`. -/
theorem gradedDerivationSubmodule_def (𝒜 : ℤ → Submodule R A) (k : ℤ) :
    (gradedDerivationSubmodule 𝒜 k : Set (A →ₗ[R] A)) = {D | IsGradedDerivation 𝒜 k D} :=
  rfl

/-- Membership in `gradedDerivationSubmodule 𝒜 k` is equivalent to `IsGradedDerivation 𝒜 k`. -/
@[simp, grind =]
theorem mem_gradedDerivationSubmodule {𝒜 : ℤ → Submodule R A} {k : ℤ} {D : A →ₗ[R] A} :
    D ∈ gradedDerivationSubmodule 𝒜 k ↔ IsGradedDerivation 𝒜 k D :=
  Iff.rfl

end GradedDerivationSubmodule

section GradedDerivationAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Every `R`-linear graded derivation on an `R`-algebra with `1 ∈ 𝒜 0` annihilates scalars
`algebraMap R A r`. -/
theorem IsGradedDerivation.map_algebraMap {𝒜 : ℤ → Submodule R A} [SetLike.GradedOne 𝒜] {k : ℤ}
    {D : A →ₗ[R] A} (hD : IsGradedDerivation 𝒜 k D) (r : R) :
    D (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hD.map_one, smul_zero]

/-- **Global Koszul-twisted Leibniz rule**: for every graded derivation `D` of degree `k` on an
internally `ℤ`-decomposed `R`-algebra and arbitrary (not necessarily homogeneous) `a, b : A`,
`D (a * b) = D a * b + σ_k(a) * D b` where `σ_k` is the Koszul degree twist. -/
theorem IsGradedDerivation.leibniz_koszulTwist {𝒜 : ℤ → Submodule R A}
    [DirectSum.Decomposition 𝒜] {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsGradedDerivation 𝒜 k D) (a b : A) :
    D (a * b) = D a * b + (InternalGrading.ofDecomposition 𝒜).koszulTwist k a * D b := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' ha ha' =>
    rw [add_mul, map_add, ha, ha', map_add, map_add, add_mul, add_mul]
    abel
  | homogeneous a =>
    obtain ⟨a, hap⟩ := a
    rw [hD.leibniz hap, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hap,
      smul_mul_assoc, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- An `R`-linear endomorphism `d` of an internally `ℤ`-graded `R`-algebra `A` defines a
differential graded algebra if and only if `d` is a graded derivation of degree `1` satisfying
`∀ a, d (d a) = 0`. -/
theorem isDGAlgebra_iff_isGradedDerivation_and_sq_zero {𝒜 : ℤ → Submodule R A}
    [GradedAlgebra 𝒜] {d : A →ₗ[R] A} :
    IsDGAlgebra 𝒜 d ↔ IsGradedDerivation 𝒜 1 d ∧ ∀ a : A, d (d a) = 0 := by
  constructor
  · rintro ⟨hm, hsq, hl⟩
    refine ⟨⟨fun {_ _} ha ↦ hm ha, fun {_ _} ha b ↦ ?_⟩, hsq⟩
    simpa only [one_mul] using hl ha b
  · rintro ⟨⟨hm, hl⟩, hsq⟩
    refine ⟨fun {_ _} ha ↦ hm ha, hsq, fun {_ _} ha b ↦ ?_⟩
    simpa only [one_mul] using hl ha b

/-- The differential of any differential graded algebra is a graded derivation of degree `1`. -/
theorem IsDGAlgebra.isGradedDerivation {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) : IsGradedDerivation 𝒜 1 d :=
  (isDGAlgebra_iff_isGradedDerivation_and_sq_zero.mp hA).1

/-- The **inner graded commutator endomorphism** `ad_k(x) : A →ₗ[R] A` sending `b` to
`x * b - σ_k(b) * x`, where `σ_k` is the Koszul degree twist of parameter `k`. -/
noncomputable def innerGradedDerivation (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (k : ℤ) (x : A) : A →ₗ[R] A :=
  LinearMap.mulLeft R x -
    (LinearMap.mulRight R x).comp ((InternalGrading.ofDecomposition 𝒜).koszulTwist k)

/-- Definitional formula for `innerGradedDerivation`. -/
theorem innerGradedDerivation_def (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (k : ℤ) (x : A) :
    innerGradedDerivation 𝒜 k x =
      LinearMap.mulLeft R x -
        (LinearMap.mulRight R x).comp ((InternalGrading.ofDecomposition 𝒜).koszulTwist k) :=
  rfl

/-- Pointwise evaluation of `innerGradedDerivation 𝒜 k x` via `koszulTwist`. -/
@[simp, grind =]
theorem innerGradedDerivation_apply (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (k : ℤ) (x b : A) :
    innerGradedDerivation 𝒜 k x b =
      x * b - (InternalGrading.ofDecomposition 𝒜).koszulTwist k b * x :=
  rfl

/-- Evaluation of `innerGradedDerivation 𝒜 k x` on a homogeneous element `b ∈ 𝒜 p`. -/
theorem innerGradedDerivation_apply_of_mem (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (k : ℤ) (x : A) {p : ℤ} {b : A} (hb : b ∈ 𝒜 p) :
    innerGradedDerivation 𝒜 k x b = x * b - (k * p).negOnePow • (b * x) := by
  rw [innerGradedDerivation_apply,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 hb k,
    smul_mul_assoc, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- At degree `k = 1`, `innerGradedDerivation 𝒜 1 x` coincides with `TauCeti.oddInnerDerivation`. -/
@[simp]
theorem innerGradedDerivation_one_eq_oddInnerDerivation (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] (x : A) :
    innerGradedDerivation 𝒜 1 x = oddInnerDerivation 𝒜 x := by
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun p b hb ↦ ?_
  have hb' : b ∈ 𝒜 p := by rwa [InternalGrading.ofDecomposition_piece] at hb
  rw [innerGradedDerivation_apply_of_mem 𝒜 1 x hb', oddInnerDerivation_apply_of_mem 𝒜 hb' x,
    one_mul]

/-- For every homogeneous element `x ∈ 𝒜 k`, the inner graded commutator
`innerGradedDerivation 𝒜 k x` is a graded derivation of degree `k`. -/
theorem isGradedDerivation_innerGradedDerivation {𝒜 : ℤ → Submodule R A}
    [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜] {k : ℤ} {x : A} (hx : x ∈ 𝒜 k) :
    IsGradedDerivation 𝒜 k (innerGradedDerivation 𝒜 k x) where
  map_mem {p b} hb := by
    rw [innerGradedDerivation_apply_of_mem 𝒜 k x hb, Units.smul_def]
    refine sub_mem ?_ (zsmul_mem (SetLike.mul_mem_graded hb hx) _)
    rw [add_comm]
    exact SetLike.mul_mem_graded hx hb
  leibniz {p a} ha b := by
    rw [innerGradedDerivation_apply, innerGradedDerivation_apply, innerGradedDerivation_apply,
      InternalGrading.koszulTwist_ofDecomposition_mul,
      InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 ha k,
      Units.smul_def, Int.cast_smul_eq_zsmul]
    rcases Int.units_eq_one_or (k * p).negOnePow with hkp | hkp <;>
      simp only [hkp, Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul] <;>
      noncomm_ring

end GradedDerivationAlgebra

/-! ### 2. Graded endomorphism commutator, adjoint differential, and cohomology descent -/

section GradedEndBracket

variable {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]

/-- The **graded endomorphism commutator** `[D₁, D₂]_{k, l} := D₁ ∘ₗ D₂ - (-1)^(k * l) • (D₂ ∘ₗ D₁)`
of `R`-linear endomorphisms `D₁, D₂ : A →ₗ[R] A` assigned integer degrees `k, l : ℤ`. -/
def gradedEndBracket (k l : ℤ) (D₁ D₂ : A →ₗ[R] A) : A →ₗ[R] A :=
  D₁ ∘ₗ D₂ - (k * l).negOnePow • (D₂ ∘ₗ D₁)

/-- Definitional formula for `gradedEndBracket`. -/
theorem gradedEndBracket_def (k l : ℤ) (D₁ D₂ : A →ₗ[R] A) :
    gradedEndBracket k l D₁ D₂ = D₁ ∘ₗ D₂ - (k * l).negOnePow • (D₂ ∘ₗ D₁) :=
  rfl

/-- Pointwise evaluation of the graded endomorphism commutator `gradedEndBracket`. -/
@[simp, grind =]
theorem gradedEndBracket_apply (k l : ℤ) (D₁ D₂ : A →ₗ[R] A) (a : A) :
    gradedEndBracket k l D₁ D₂ a = D₁ (D₂ a) - (k * l).negOnePow • D₂ (D₁ a) := by
  rw [gradedEndBracket_def, LinearMap.sub_apply, LinearMap.comp_apply,
    units_smul_linearMap_apply, LinearMap.comp_apply]

/-- Graded skew-symmetry of the graded endomorphism commutator:
`[D₁, D₂]_{k, l} = -((-1)^(k * l) • [D₂, D₁]_{l, k})`. -/
theorem gradedEndBracket_skew (k l : ℤ) (D₁ D₂ : A →ₗ[R] A) :
    gradedEndBracket k l D₁ D₂ = -((k * l).negOnePow • gradedEndBracket l k D₂ D₁) := by
  ext a
  rw [gradedEndBracket_apply, LinearMap.neg_apply, units_smul_linearMap_apply,
    gradedEndBracket_apply, smul_sub, smul_smul, mul_comm l k, Int.units_mul_self, one_smul,
    neg_sub]

/-- **Graded Jacobi identity** for the graded endomorphism commutator on `A →ₗ[R] A`. -/
theorem gradedEndBracket_jacobi (k l m : ℤ) (D₁ D₂ D₃ : A →ₗ[R] A) :
    (k * m).negOnePow • gradedEndBracket k (l + m) D₁ (gradedEndBracket l m D₂ D₃) +
      (l * k).negOnePow • gradedEndBracket l (m + k) D₂ (gradedEndBracket m k D₃ D₁) +
      (m * l).negOnePow • gradedEndBracket m (k + l) D₃ (gradedEndBracket k l D₁ D₂) = 0 := by
  have hc : ∀ (p q r : ℤ) (X : A),
      (p * r).negOnePow • X - (r * q).negOnePow • (r * (p + q)).negOnePow • X = 0 := by
    intro p q r X
    rw [smul_smul, ← Int.negOnePow_add]
    have hp : (r * q + r * (p + q)).negOnePow = (p * r).negOnePow :=
      (Int.negOnePow_eq_iff _ _).mpr ⟨r * q, by ring⟩
    rw [hp, sub_self]
  have hd : ∀ (p q r : ℤ) (X : A),
      (q * p).negOnePow • (q * (r + p)).negOnePow • (r * p).negOnePow • X -
        (p * r).negOnePow • (q * r).negOnePow • X = 0 := by
    intro p q r X
    rw [smul_smul, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    have hp : (q * p + q * (r + p) + r * p).negOnePow = (p * r + q * r).negOnePow :=
      (Int.negOnePow_eq_iff _ _).mpr ⟨q * p, by ring⟩
    rw [hp, sub_self]
  ext a
  simp only [LinearMap.add_apply, LinearMap.zero_apply, units_smul_linearMap_apply,
    gradedEndBracket_apply, map_sub, LinearMap.map_smul_of_tower, smul_sub]
  calc
    (k * m).negOnePow • D₁ (D₂ (D₃ a)) - (k * m).negOnePow • (l * m).negOnePow • D₁ (D₃ (D₂ a)) -
        ((k * m).negOnePow • (k * (l + m)).negOnePow • D₂ (D₃ (D₁ a)) -
          (k * m).negOnePow • (k * (l + m)).negOnePow • (l * m).negOnePow • D₃ (D₂ (D₁ a))) +
      ((l * k).negOnePow • D₂ (D₃ (D₁ a)) - (l * k).negOnePow • (m * k).negOnePow • D₂ (D₁ (D₃ a)) -
        ((l * k).negOnePow • (l * (m + k)).negOnePow • D₃ (D₁ (D₂ a)) -
          (l * k).negOnePow • (l * (m + k)).negOnePow • (m * k).negOnePow • D₁ (D₃ (D₂ a)))) +
      ((m * l).negOnePow • D₃ (D₁ (D₂ a)) - (m * l).negOnePow • (k * l).negOnePow • D₃ (D₂ (D₁ a)) -
        ((m * l).negOnePow • (m * (k + l)).negOnePow • D₁ (D₂ (D₃ a)) -
          (m * l).negOnePow • (m * (k + l)).negOnePow • (k * l).negOnePow • D₂ (D₁ (D₃ a))))
      = ((k * m).negOnePow • D₁ (D₂ (D₃ a)) -
          (m * l).negOnePow • (m * (k + l)).negOnePow • D₁ (D₂ (D₃ a))) +
        ((l * k).negOnePow • D₂ (D₃ (D₁ a)) -
          (k * m).negOnePow • (k * (l + m)).negOnePow • D₂ (D₃ (D₁ a))) +
        ((m * l).negOnePow • D₃ (D₁ (D₂ a)) -
          (l * k).negOnePow • (l * (m + k)).negOnePow • D₃ (D₁ (D₂ a))) +
        ((l * k).negOnePow • (l * (m + k)).negOnePow • (m * k).negOnePow • D₁ (D₃ (D₂ a)) -
          (k * m).negOnePow • (l * m).negOnePow • D₁ (D₃ (D₂ a))) +
        ((m * l).negOnePow • (m * (k + l)).negOnePow • (k * l).negOnePow • D₂ (D₁ (D₃ a)) -
          (l * k).negOnePow • (m * k).negOnePow • D₂ (D₁ (D₃ a))) +
        ((k * m).negOnePow • (k * (l + m)).negOnePow • (l * m).negOnePow • D₃ (D₂ (D₁ a)) -
          (m * l).negOnePow • (k * l).negOnePow • D₃ (D₂ (D₁ a))) := by abel
    _ = 0 := by
      rw [hc k l m, hc l m k, hc m k l, hd k l m, hd l m k, hd m k l]
      abel

/-- When `k` is even, the self-bracket `[D, D]_{k, k}` vanishes identically. -/
theorem gradedEndBracket_self_of_even {k : ℤ} (hk : Even k) (D : A →ₗ[R] A) :
    gradedEndBracket k k D D = 0 := by
  rw [gradedEndBracket_def, Int.negOnePow_even _ (hk.mul_right k), one_smul, sub_self]

/-- When `k` is odd, the self-bracket `[D, D]_{k, k}` equals `2 • (D ∘ₗ D)`. -/
theorem gradedEndBracket_self_of_odd {k : ℤ} (hk : Odd k) (D : A →ₗ[R] A) :
    gradedEndBracket k k D D = 2 • (D ∘ₗ D) := by
  rw [gradedEndBracket_def, Int.negOnePow_odd _ (hk.mul hk), Units.neg_smul, one_smul,
    sub_neg_eq_add, two_nsmul]

end GradedEndBracket

section GradedDerivationBracketClosure

variable {R A : Type*} [Ring R] [Ring A] [Module R A]

/-- **Graded Lie bracket closure of graded derivations**: if `D₁` has degree `k` and `D₂` has
degree `l`, then `gradedEndBracket k l D₁ D₂` is a graded derivation of degree `k + l`. -/
theorem IsGradedDerivation.gradedEndBracket {𝒜 : ℤ → Submodule R A} {k l : ℤ}
    {D₁ D₂ : A →ₗ[R] A} (hD₁ : IsGradedDerivation 𝒜 k D₁) (hD₂ : IsGradedDerivation 𝒜 l D₂) :
    IsGradedDerivation 𝒜 (k + l) (TauCeti.gradedEndBracket k l D₁ D₂) where
  map_mem {p a} ha := by
    rw [gradedEndBracket_apply, Units.smul_def]
    have h12 : D₁ (D₂ a) ∈ 𝒜 (p + (k + l)) := by
      rw [← add_assoc, add_right_comm p k l]
      exact hD₁.map_mem (hD₂.map_mem ha)
    have h21 : D₂ (D₁ a) ∈ 𝒜 (p + (k + l)) := by
      rw [← add_assoc]
      exact hD₂.map_mem (hD₁.map_mem ha)
    exact sub_mem h12 (zsmul_mem h21 _)
  leibniz {p a} ha b := by
    have h12 : D₁ (D₂ (a * b)) =
        D₁ (D₂ a) * b + (k * (p + l)).negOnePow • (D₂ a * D₁ b) +
          (l * p).negOnePow • (D₁ a * D₂ b) +
          ((k + l) * p).negOnePow • (a * D₁ (D₂ b)) := by
      rw [hD₂.leibniz ha b, map_add, LinearMap.map_smul_of_tower,
        hD₁.leibniz (hD₂.map_mem ha) b, hD₁.leibniz ha (D₂ b), smul_add, smul_smul,
        ← Int.negOnePow_add, show l * p + k * p = (k + l) * p by ring]
      abel
    have h21 : (k * l).negOnePow • D₂ (D₁ (a * b)) =
        (k * l).negOnePow • (D₂ (D₁ a) * b) + (l * p).negOnePow • (D₁ a * D₂ b) +
          (k * (p + l)).negOnePow • (D₂ a * D₁ b) +
          ((k + l) * p).negOnePow • (a * ((k * l).negOnePow • D₂ (D₁ b))) := by
      rw [hD₁.leibniz ha b, map_add, LinearMap.map_smul_of_tower,
        hD₂.leibniz (hD₁.map_mem ha) b, hD₂.leibniz ha (D₁ b)]
      simp only [smul_add, smul_smul]
      have hs1 : (k * l).negOnePow * (l * (p + k)).negOnePow = (l * p).negOnePow :=
        negOnePow_mul_negOnePow_of_even ⟨k * l, by ring⟩
      have hs2 : (k * l).negOnePow * (k * p).negOnePow = (k * (p + l)).negOnePow := by
        rw [← Int.negOnePow_add]
        congr 1
        ring
      have hs3 : ((k * l).negOnePow * ((k * p).negOnePow * (l * p).negOnePow)) • (a * D₂ (D₁ b)) =
          ((k + l) * p).negOnePow • (a * ((k * l).negOnePow • D₂ (D₁ b))) := by
        rw [← Int.negOnePow_add, show k * p + l * p = (k + l) * p by ring,
          mul_comm (k * l).negOnePow, ← smul_smul, mul_units_smul_comm]
      rw [hs1, hs2, hs3]
      abel
    rw [gradedEndBracket_apply, gradedEndBracket_apply, gradedEndBracket_apply,
      h12, h21, sub_mul, units_smul_mul_assoc, mul_sub, smul_sub]
    abel

end GradedDerivationBracketClosure

section AdjointDifferential

variable {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]

/-- The degree-`k` **adjoint commutator endomorphism** `δ_k(D) := [dA, D]_{1, k}` on `A →ₗ[R] A`
associated to an `R`-linear endomorphism `dA : A →ₗ[R] A`, bundled as an `R`-linear endomorphism of
`A →ₗ[R] A`. -/
def adjointDifferential (dA : A →ₗ[R] A) (k : ℤ) :
    (A →ₗ[R] A) →ₗ[R] (A →ₗ[R] A) where
  toFun D := gradedEndBracket 1 k dA D
  map_add' D₁ D₂ := by
    ext a
    simp only [gradedEndBracket_apply, LinearMap.add_apply, map_add, smul_add]
    abel
  map_smul' r D := by
    ext a
    simp only [gradedEndBracket_apply, one_mul, RingHom.id_apply, LinearMap.smul_apply, map_smul,
      smul_sub]
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]

/-- Definitional evaluation of `adjointDifferential` as `gradedEndBracket 1 k dA D`. -/
theorem adjointDifferential_def (dA : A →ₗ[R] A) (k : ℤ) (D : A →ₗ[R] A) :
    adjointDifferential dA k D = gradedEndBracket 1 k dA D :=
  rfl

/-- Pointwise formula for `adjointDifferential dA k D` at `a`. -/
@[simp, grind =]
theorem adjointDifferential_apply (dA : A →ₗ[R] A) (k : ℤ) (D : A →ₗ[R] A) (a : A) :
    adjointDifferential dA k D a = dA (D a) - k.negOnePow • D (dA a) := by
  rw [adjointDifferential_def, gradedEndBracket_apply, one_mul]

/-- Whenever `dA` squares to zero (`∀ a, dA (dA a) = 0`), the adjoint commutator
`adjointDifferential dA` squares to zero on **every** `R`-linear endomorphism `D : A →ₗ[R] A`. -/
theorem adjointDifferential_sq_zero_of_sq_zero {dA : A →ₗ[R] A} (hdA : ∀ a : A, dA (dA a) = 0)
    (k : ℤ) (D : A →ₗ[R] A) :
    adjointDifferential dA (k + 1) (adjointDifferential dA k D) = 0 := by
  ext a
  simp only [adjointDifferential_apply, map_sub, LinearMap.map_smul_of_tower, hdA, map_zero,
    smul_zero, zero_sub, sub_zero, Int.negOnePow_succ, Units.neg_smul, LinearMap.zero_apply]
  abel

end AdjointDifferential

section DGDerivationGeneral

variable {R A : Type*} [Semiring R] [Ring A] [Module R A]

/-- A **closed graded derivation** (or **differential graded derivation**) of degree `k` on a
`ℤ`-graded `R`-algebra `(A, 𝒜)` equipped with an `R`-linear endomorphism `dA : A →ₗ[R] A` is a
graded derivation `D` of degree `k` satisfying `[dA, D]_{1, k} = 0`, equivalently
`dA (D a) = (-1)^k • D (dA a)` for all `a : A`. -/
class IsDGDerivation (𝒜 : ℤ → Submodule R A) (dA : A →ₗ[R] A) (k : ℤ) (D : A →ₗ[R] A) : Prop where
  /-- The underlying degree-`k` graded derivation property of `D`. -/
  toIsGradedDerivation : IsGradedDerivation 𝒜 k D
  /-- Vanishing of the graded endomorphism commutator `[dA, D]_{1, k} = 0`. -/
  ad_eq_zero : gradedEndBracket 1 k dA D = 0

/-- Characterization of `IsDGDerivation` by `IsGradedDerivation` and `[dA, D]_{1, k} = 0`. -/
@[simp, grind =]
theorem isDGDerivation_iff {𝒜 : ℤ → Submodule R A} {dA : A →ₗ[R] A} {k : ℤ} {D : A →ₗ[R] A} :
    IsDGDerivation 𝒜 dA k D ↔ IsGradedDerivation 𝒜 k D ∧ gradedEndBracket 1 k dA D = 0 :=
  ⟨fun h ↦ ⟨h.toIsGradedDerivation, h.ad_eq_zero⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Pointwise commutation `dA (D a) = (-1)^k • D (dA a)` of a closed graded derivation with `dA`. -/
theorem IsDGDerivation.map_d_eq {𝒜 : ℤ → Submodule R A} {dA : A →ₗ[R] A} {k : ℤ}
    {D : A →ₗ[R] A} (hD : IsDGDerivation 𝒜 dA k D) (a : A) :
    dA (D a) = k.negOnePow • D (dA a) := by
  have h := LinearMap.congr_fun hD.ad_eq_zero a
  rw [gradedEndBracket_apply, one_mul, LinearMap.zero_apply, sub_eq_zero] at h
  exact h

/-- Constructor for `IsDGDerivation` from pointwise graded commutation with `dA`. -/
theorem IsDGDerivation.of_map_d_eq {𝒜 : ℤ → Submodule R A} {dA : A →ₗ[R] A} {k : ℤ}
    {D : A →ₗ[R] A} (hgrad : IsGradedDerivation 𝒜 k D)
    (hd : ∀ a : A, dA (D a) = k.negOnePow • D (dA a)) :
    IsDGDerivation 𝒜 dA k D :=
  ⟨hgrad, LinearMap.ext fun a ↦ by rw [gradedEndBracket_apply, one_mul, hd a, sub_self]; rfl⟩

/-- Equivalence between `[dA, D]_{1, k} = 0` and pointwise Koszul commutation
`∀ a, dA (D a) = (-1)^k • D (dA a)` for graded derivations of degree `k`. -/
theorem isDGDerivation_iff_map_d_eq {𝒜 : ℤ → Submodule R A} {dA : A →ₗ[R] A} {k : ℤ}
    {D : A →ₗ[R] A} :
    IsDGDerivation 𝒜 dA k D ↔
      IsGradedDerivation 𝒜 k D ∧ ∀ a : A, dA (D a) = k.negOnePow • D (dA a) :=
  ⟨fun h ↦ ⟨h.toIsGradedDerivation, h.map_d_eq⟩, fun ⟨hg, hd⟩ ↦ .of_map_d_eq hg hd⟩

/-- A closed graded derivation maps `LinearMap.range dA` into `LinearMap.range dA`. -/
theorem IsDGDerivation.map_mem_range_d {𝒜 : ℤ → Submodule R A} {dA : A →ₗ[R] A} {k : ℤ}
    {D : A →ₗ[R] A} (hD : IsDGDerivation 𝒜 dA k D) {b : A} (hb : b ∈ _root_.LinearMap.range dA) :
    D b ∈ _root_.LinearMap.range dA := by
  obtain ⟨a, rfl⟩ := hb
  refine ⟨k.negOnePow • D a, ?_⟩
  rw [LinearMap.map_smul_of_tower, hD.map_d_eq, Int.negOnePow_smul_negOnePow_smul]

end DGDerivationGeneral

section AdjointAndCohomologyDescent

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}

/-- In a differential graded algebra `(A, dA)`, the adjoint differential `adjointDifferential dA`
squares to zero on **every** `R`-linear endomorphism `D : A →ₗ[R] A`. -/
theorem IsDGAlgebra.adjointDifferential_sq_zero (hA : IsDGAlgebra 𝒜 dA) (k : ℤ) (D : A →ₗ[R] A) :
    adjointDifferential dA (k + 1) (adjointDifferential dA k D) = 0 :=
  adjointDifferential_sq_zero_of_sq_zero hA.sq_zero k D

/-- The adjoint differential sends a graded derivation of degree `k` to a graded derivation of
degree `k + 1`. -/
theorem IsDGAlgebra.isGradedDerivation_adjointDifferential (hA : IsDGAlgebra 𝒜 dA) {k : ℤ}
    {D : A →ₗ[R] A} (hD : IsGradedDerivation 𝒜 k D) :
    IsGradedDerivation 𝒜 (k + 1) (adjointDifferential dA k D) := by
  rw [adjointDifferential_def, add_comm k 1]
  exact hA.isGradedDerivation.gradedEndBracket hD

/-- Preservation of `gradedDerivationSubmodule` under `adjointDifferential dA k`. -/
theorem IsDGAlgebra.adjointDifferential_mem_gradedDerivationSubmodule (hA : IsDGAlgebra 𝒜 dA)
    {k : ℤ} {D : A →ₗ[R] A} (hD : D ∈ gradedDerivationSubmodule 𝒜 k) :
    adjointDifferential dA k D ∈ gradedDerivationSubmodule 𝒜 (k + 1) :=
  hA.isGradedDerivation_adjointDifferential hD

/-- Restriction of the adjoint differential `adjointDifferential dA k` to an `R`-linear map
`Der_R^k(A) →ₗ[R] Der_R^{k+1}(A)` on graded derivations. -/
def IsDGAlgebra.derivationDifferential (hA : IsDGAlgebra 𝒜 dA) (k : ℤ) :
    gradedDerivationSubmodule 𝒜 k →ₗ[R] gradedDerivationSubmodule 𝒜 (k + 1) :=
  ((adjointDifferential dA k).comp (gradedDerivationSubmodule 𝒜 k).subtype).codRestrict
    (gradedDerivationSubmodule 𝒜 (k +
      1)) fun D ↦ hA.isGradedDerivation_adjointDifferential D.property

/-- Definitional formula for `IsDGAlgebra.derivationDifferential`. -/
theorem IsDGAlgebra.derivationDifferential_def (hA : IsDGAlgebra 𝒜 dA) (k : ℤ) :
    hA.derivationDifferential k =
      ((adjointDifferential dA k).comp (gradedDerivationSubmodule 𝒜 k).subtype).codRestrict
        (gradedDerivationSubmodule 𝒜 (k + 1))
        fun D ↦ hA.isGradedDerivation_adjointDifferential D.property :=
  rfl

/-- Coercion of `hA.derivationDifferential k D` to `A →ₗ[R] A` equals `adjointDifferential dA k D`.
-/
@[simp, grind =]
theorem IsDGAlgebra.coe_derivationDifferential_apply (hA : IsDGAlgebra 𝒜 dA) (k : ℤ)
    (D : gradedDerivationSubmodule 𝒜 k) :
    (hA.derivationDifferential k D : A →ₗ[R] A) = adjointDifferential dA k (D : A →ₗ[R] A) :=
  rfl

/-- The restricted differential `IsDGAlgebra.derivationDifferential` squares to zero on
`gradedDerivationSubmodule 𝒜 k`. -/
@[simp]
theorem IsDGAlgebra.derivationDifferential_sq_zero (hA : IsDGAlgebra 𝒜 dA) (k : ℤ)
    (D : gradedDerivationSubmodule 𝒜 k) :
    hA.derivationDifferential (k + 1) (hA.derivationDifferential k D) = 0 := by
  apply Subtype.ext
  exact hA.adjointDifferential_sq_zero k (D : A →ₗ[R] A)

/-- Every differential `dA` of a differential graded algebra is a closed graded derivation of
degree `1`. -/
theorem IsDGAlgebra.isDGDerivation_self (hA : IsDGAlgebra 𝒜 dA) :
    IsDGDerivation 𝒜 dA 1 dA :=
  IsDGDerivation.of_map_d_eq hA.isGradedDerivation fun a ↦ by simp [hA.sq_zero a]

/-- A closed graded derivation maps cycles into cycles (`D(ker dA) ⊆ ker dA`). -/
theorem IsDGDerivation.map_mem_cycles {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) {z : A} (hz : z ∈ hA.cycles) :
    D z ∈ hA.cycles := by
  rw [hA.mem_cycles] at hz ⊢
  rw [hD.map_d_eq, hz, map_zero, smul_zero]

/-- Restriction of a closed graded derivation `D` to the cycle subalgebra `hA.cycles`. -/
def IsDGDerivation.cyclesDerivation {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) : hA.cycles →ₗ[R] hA.cycles :=
  (D.comp hA.cycles.val.toLinearMap).codRestrict hA.cycles.toSubmodule fun z ↦
    hD.map_mem_cycles hA z.property

/-- Definitional formula for `IsDGDerivation.cyclesDerivation`. -/
theorem IsDGDerivation.cyclesDerivation_def {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) :
    hD.cyclesDerivation hA =
      (D.comp hA.cycles.val.toLinearMap).codRestrict hA.cycles.toSubmodule fun z ↦
        hD.map_mem_cycles hA z.property :=
  rfl

/-- Coercion of `hD.cyclesDerivation hA z` to `A` equals `D z`. -/
@[simp, grind =]
theorem IsDGDerivation.coe_cyclesDerivation_apply {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) (z : hA.cycles) :
    (hD.cyclesDerivation hA z : A) = D (z : A) :=
  rfl

/-- `IsDGDerivation.cyclesDerivation` preserves the two-sided ideal `hA.boundaries` of boundaries
inside `hA.cycles`. -/
theorem IsDGDerivation.cyclesDerivation_mem_boundaries {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) {z : hA.cycles}
    (hz : z ∈ hA.boundaries) :
    hD.cyclesDerivation hA z ∈ hA.boundaries := by
  rw [hA.mem_boundaries] at hz ⊢
  exact hD.map_mem_range_d hz

/-- The descended `R`-linear endomorphism `H(D) : H(A, dA) →ₗ[R] H(A, dA)` on cohomology induced
by a closed graded derivation `D`. -/
noncomputable def IsDGDerivation.cohomologyDerivation {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) : hA.Cohomology →ₗ[R] hA.Cohomology :=
  Submodule.mapQ (hA.boundaries.asIdeal.restrictScalars R)
    (hA.boundaries.asIdeal.restrictScalars R) (hD.cyclesDerivation hA) fun _ hz ↦
      TwoSidedIdeal.mem_asIdeal.mpr
        (hD.cyclesDerivation_mem_boundaries hA (TwoSidedIdeal.mem_asIdeal.mp hz))

/-- Definitional formula for `IsDGDerivation.cohomologyDerivation`. -/
theorem IsDGDerivation.cohomologyDerivation_def {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) :
    hD.cohomologyDerivation hA =
      Submodule.mapQ (hA.boundaries.asIdeal.restrictScalars R)
        (hA.boundaries.asIdeal.restrictScalars R) (hD.cyclesDerivation hA) fun _ hz ↦
          TwoSidedIdeal.mem_asIdeal.mpr
            (hD.cyclesDerivation_mem_boundaries hA (TwoSidedIdeal.mem_asIdeal.mp hz)) :=
  rfl

/-- Evaluation of `IsDGDerivation.cohomologyDerivation` on a cohomology class of a cycle. -/
@[simp, grind =]
theorem IsDGDerivation.cohomologyDerivation_mk {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) (z : hA.cycles) :
    hD.cohomologyDerivation hA (Ideal.Quotient.mk hA.boundaries.asIdeal z) =
      Ideal.Quotient.mk hA.boundaries.asIdeal (hD.cyclesDerivation hA z) :=
  rfl

/-- Uniqueness of cohomology descent: any map `L : hA.Cohomology →ₗ[R] hA.Cohomology` agreeing with
`D` on cycle classes equals `hD.cohomologyDerivation hA`. -/
theorem IsDGDerivation.eq_cohomologyDerivation {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) {L : hA.Cohomology →ₗ[R] hA.Cohomology}
    (hL : ∀ z : hA.cycles, L (Ideal.Quotient.mk hA.boundaries.asIdeal z) =
      Ideal.Quotient.mk hA.boundaries.asIdeal (hD.cyclesDerivation hA z)) :
    L = hD.cohomologyDerivation hA := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hL z, hD.cohomologyDerivation_mk]

/-- **Cohomology descent of closed graded derivations**: for every closed graded derivation `D` of
degree `k` on `(A, dA)`, the induced map `hD.cohomologyDerivation hA` is a graded derivation of
degree `k` on the graded cohomology algebra `(hA.Cohomology, hA.cohomologyGrading)`. -/
theorem IsDGDerivation.isGradedDerivation_cohomologyDerivation {k : ℤ} {D : A →ₗ[R] A}
    (hD : IsDGDerivation 𝒜 dA k D) (hA : IsDGAlgebra 𝒜 dA) :
    IsGradedDerivation hA.cohomologyGrading k (hD.cohomologyDerivation hA) where
  map_mem {p x} hx := by
    obtain ⟨z, hz, rfl⟩ := hA.mem_cohomologyGrading.mp hx
    exact hA.mem_cohomologyGrading.mpr
      ⟨hD.cyclesDerivation hA z, hD.toIsGradedDerivation.map_mem hz, rfl⟩
  leibniz {p x} hx y := by
    obtain ⟨z, hz, rfl⟩ := hA.mem_cohomologyGrading.mp hx
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    let q : hA.cycles →+* hA.Cohomology := Ideal.Quotient.mk hA.boundaries.asIdeal
    have hsmul : ∀ (u : ℤˣ) (c : hA.cycles), q (u • c) = u • q c := by
      intro u c
      rcases Int.units_eq_one_or u with hu | hu <;> simp [hu, q]
    change hD.cohomologyDerivation hA (q z * q w) =
      hD.cohomologyDerivation hA (q z) * q w +
        (k * p).negOnePow • (q z * hD.cohomologyDerivation hA (q w))
    rw [← map_mul q z w, hD.cohomologyDerivation_mk, hD.cohomologyDerivation_mk,
      hD.cohomologyDerivation_mk, ← map_mul q, ← map_mul q, ← hsmul, ← map_add q]
    congr 1
    apply Subtype.ext
    exact hD.toIsGradedDerivation.leibniz hz (w : A)

end AdjointAndCohomologyDescent

end TauCeti
