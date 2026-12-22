module

public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module

/-!
# Algebraic Poisson Algebras, Classical Comomentum Maps, and the Lie-Poisson Algebra

To avoid `Bracket` diamonds with `Ring.instBracket` (`⁅f, g⁆ = 0` on commutative rings) while
working over arbitrary commutative rings `R` (including characteristic `2`), an algebraic Poisson
bracket on a commutative `R`-algebra `P` is modeled as `B : P →ₗ[R] P →ₗ[R] P` satisfying
`LinearMap.IsPoissonBracket` (alternating diagonal, Jacobi identity, and right Leibniz rule).

We develop Hamiltonian derivations, the Poisson center, Poisson morphisms, Poisson and coisotropic
ideals, Marsden-Weinstein-Meyer coisotropic reduction, classical comomentum maps, the Lie-Poisson
bracket on `SymmetricAlgebra R L`, and `[Nontrivial R]` Heisenberg separation witnesses.

## Main declarations

- `LinearMap.IsPoissonBracket`, `LinearMap.IsPoissonBracket.hamiltonianDerivation`,
  `LinearMap.IsPoissonBracket.commutator_hamiltonianDerivation`,
  `LinearMap.IsPoissonBracket.poissonCenter`,
  `LinearMap.IsPoissonBracket.poissonCenter_toSubmodule_eq_ker`: Poisson brackets, Hamiltonian
  derivations, and the Poisson center as `LinearMap.ker`.
- `LinearMap.IsPoissonAlgHom`, `LinearMap.IsPoissonIdeal`, `LinearMap.IsPoissonBracket.quotient`,
  `LinearMap.IsPoissonBracket.eq_quotient_iff_isPoissonAlgHom_mkₐ`: Poisson morphisms, Poisson
  ideals, and unique quotient Poisson brackets.
- `LinearMap.IsCoisotropicIdeal`, `LinearMap.IsPoissonBracket.poissonIdealizer`,
  `LinearMap.IsPoissonBracket.restrictIdealizer`,
  `LinearMap.IsPoissonBracket.coisotropicReduction`: coisotropic ideals, Poisson idealizers, and
  algebraic Marsden-Weinstein-Meyer coisotropic reduction.
- `LinearMap.IsClassicalComomentumMap`, `LinearMap.IsPoissonBracket.comomentAction`,
  `LinearMap.IsClassicalComomentumMap.isCoisotropicIdeal_span_range`,
  `LinearMap.IsClassicalComomentumMap.mem_poissonIdealizer_span_range_iff`: classical comomentum
  maps, induced Hamiltonian Lie actions, and comomentum-ideal reduction criteria.
- `SymmetricAlgebra.liePoissonBracket`, `SymmetricAlgebra.isPoissonBracket_liePoissonBracket`,
  `SymmetricAlgebra.eq_liePoissonBracket_of_ι_ι`, `SymmetricAlgebra.isClassicalComomentumMap_ι`:
  the Lie-Poisson bracket on `SymmetricAlgebra R L`, uniqueness, and comomentum property of `ι`.

## References

* Zhou Mai, *From Kontsevich Graphs to Feynman graphs, a Viewpoint from the Star Products of
  Scalar Fields*, arXiv:1908.09666 (2019) (source licensed under CC0 1.0).
-/

public section

namespace LinearMap

section PoissonCalculus

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- An `R`-bilinear map `B : P →ₗ[R] P →ₗ[R] P` on a commutative `R`-algebra `P` is an algebraic
Poisson bracket if it is alternating (`B f f = 0`), satisfies the Jacobi identity, and acts as a
derivation in its second argument. -/
def IsPoissonBracket (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∀ f : P, B f f = 0) ∧
    (∀ f g h : P, B f (B g h) + B g (B h f) + B h (B f g) = 0) ∧
    (∀ f g h : P, B f (g * h) = B f g * h + g * B f h)

/-- Definitional unfolding of `LinearMap.IsPoissonBracket`. -/
theorem isPoissonBracket_def (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsPoissonBracket =
      ((∀ f : P, B f f = 0) ∧
        (∀ f g h : P, B f (B g h) + B g (B h f) + B h (B f g) = 0) ∧
        (∀ f g h : P, B f (g * h) = B f g * h + g * B f h)) := by rfl

/-- Characterization of `LinearMap.IsPoissonBracket`: `B` is a Poisson bracket on `P` if and only
if it is alternating, satisfies the Jacobi identity, and obeys the right Leibniz rule. -/
@[simp, grind =]
theorem isPoissonBracket_iff (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsPoissonBracket ↔
      (∀ f : P, B f f = 0) ∧
        (∀ f g h : P, B f (B g h) + B g (B h f) + B h (B f g) = 0) ∧
        (∀ f g h : P, B f (g * h) = B f g * h + g * B f h) :=
  Iff.rfl

/-- Alternating property `B f f = 0` of a Poisson bracket. -/
theorem IsPoissonBracket.apply_self {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f : P) :
    B f f = 0 := hB.1 f

/-- Jacobi identity `B f (B g h) + B g (B h f) + B h (B f g) = 0` for a Poisson bracket. -/
theorem IsPoissonBracket.jacobi {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f g h : P) :
    B f (B g h) + B g (B h f) + B h (B f g) = 0 := hB.2.1 f g h

/-- Right Leibniz rule `B f (g * h) = B f g * h + g * B f h` for a Poisson bracket. -/
theorem IsPoissonBracket.leibniz_right {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (f g h : P) : B f (g * h) = B f g * h + g * B f h := hB.2.2 f g h

/-- Skew-symmetry `B f g = -B g f` of a Poisson bracket, valid in arbitrary characteristic via
`B (f + g) (f + g) = 0`. -/
theorem IsPoissonBracket.skew {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (f g : P) :
    B f g = -B g f := by
  have h := hB.apply_self (f + g)
  simp only [map_add, LinearMap.add_apply, hB.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Left Leibniz rule `B (f * g) h = f * B g h + B f h * g` for a Poisson bracket. -/
theorem IsPoissonBracket.leibniz_left {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (f g h : P) : B (f * g) h = f * B g h + B f h * g := by
  rw [hB.skew (f * g) h, hB.leibniz_right h f g, hB.skew h f, hB.skew h g]
  ring

/-- Adjoint derivation form of the Jacobi identity: `B f (B g h) = B (B f g) h + B g (B f h)`. -/
theorem IsPoissonBracket.leibniz_bracket {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (f g h : P) : B f (B g h) = B (B f g) h + B g (B f h) := by
  calc
    B f (B g h) = B f (B g h) + B g (B h f) + B h (B f g) - B g (B h f) - B h (B f g) := by abel
    _ = 0 - B g (-B f h) - -B (B f g) h := by
      rw [hB.jacobi f g h, hB.skew h f, hB.skew h (B f g)]
    _ = B (B f g) h + B g (B f h) := by simp only [map_neg]; abel

/-- A Poisson bracket vanishes on `1` in its right argument. -/
theorem IsPoissonBracket.apply_one_right {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (f : P) : B f 1 = 0 := by
  have h := hB.leibniz_right f 1 1
  rw [mul_one, mul_one, one_mul] at h
  calc
    B f 1 = (B f 1 + B f 1) - B f 1 := by abel
    _ = B f 1 - B f 1 := by rw [← h]
    _ = 0 := sub_self _

/-- A Poisson bracket vanishes on `1` in its left argument. -/
theorem IsPoissonBracket.apply_one_left {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (f : P) : B 1 f = 0 := by
  rw [hB.skew 1 f, hB.apply_one_right f, neg_zero]

/-- A Poisson bracket vanishes on scalars `algebraMap R P r` in its right argument. -/
theorem IsPoissonBracket.apply_algebraMap_right {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (f : P) (r : R) : B f (algebraMap R P r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hB.apply_one_right, smul_zero]

/-- A Poisson bracket vanishes on scalars `algebraMap R P r` in its left argument. -/
theorem IsPoissonBracket.apply_algebraMap_left {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (r : R) (f : P) : B (algebraMap R P r) f = 0 := by
  rw [hB.skew, hB.apply_algebraMap_right, neg_zero]

/-- The zero `R`-bilinear map is a Poisson bracket on any commutative `R`-algebra. -/
theorem isPoissonBracket_zero : (0 : P →ₗ[R] P →ₗ[R] P).IsPoissonBracket :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Over a nontrivial commutative `R`-algebra `P`, ring multiplication fails to be a Poisson
bracket since `1 * 1 = 1 ≠ 0`. -/
theorem not_isPoissonBracket_mul [Nontrivial P] : ¬ (LinearMap.mul R P).IsPoissonBracket :=
  fun h ↦ one_ne_zero (α := P) (by simpa using h.apply_self 1)

/-- The `R`-linear map assigning to each `f : P` its Hamiltonian derivation `g ↦ B f g`. -/
def IsPoissonBracket.hamiltonianDerivation {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    P →ₗ[R] Derivation R P P where
  toFun f :=
    { toLinearMap := B f
      map_one_eq_zero' := hB.apply_one_right f
      leibniz' a b := by simp only [smul_eq_mul, hB.leibniz_right]; ring }
  map_add' f₁ f₂ := by ext g; simp
  map_smul' r f := by ext g; simp

/-- Definitional characterization of `IsPoissonBracket.hamiltonianDerivation` via its underlying
linear map. -/
theorem IsPoissonBracket.hamiltonianDerivation_def {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (f : P) :
    (hB.hamiltonianDerivation f).toLinearMap = B f := by rfl

/-- Pointwise evaluation of the Hamiltonian derivation `hB.hamiltonianDerivation f` on `g : P`. -/
@[simp, grind =]
theorem IsPoissonBracket.hamiltonianDerivation_apply {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (f g : P) :
    hB.hamiltonianDerivation f g = B f g := by rfl

/-- The commutator of two Hamiltonian derivations is the Hamiltonian derivation of their Poisson
bracket. -/
theorem IsPoissonBracket.commutator_hamiltonianDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (f g : P) :
    ⁅hB.hamiltonianDerivation f, hB.hamiltonianDerivation g⁆ =
      hB.hamiltonianDerivation (B f g) := by
  ext h
  rw [Derivation.commutator_apply, hamiltonianDerivation_apply, hamiltonianDerivation_apply,
    hamiltonianDerivation_apply, hamiltonianDerivation_apply, hamiltonianDerivation_apply,
    hB.leibniz_bracket f g h]
  abel

/-- The Poisson center (Casimir subalgebra) `{f : P | ∀ g : P, B f g = 0}` of `(P, B)`. -/
def IsPoissonBracket.poissonCenter {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    Subalgebra R P where
  carrier := {f : P | ∀ g : P, B f g = 0}
  mul_mem' {f₁ f₂} hf₁ hf₂ g := by
    rw [hB.leibniz_left, hf₁ g, hf₂ g, mul_zero, zero_mul, add_zero]
  add_mem' {f₁ f₂} hf₁ hf₂ g := by
    simp only [map_add, LinearMap.add_apply, hf₁ g, hf₂ g, add_zero]
  algebraMap_mem' r g := hB.apply_algebraMap_left r g

/-- Definitional carrier equality for `IsPoissonBracket.poissonCenter`. -/
theorem IsPoissonBracket.poissonCenter_def {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    (hB.poissonCenter : Set P) = {f : P | ∀ g : P, B f g = 0} := by rfl

/-- Membership in the Poisson center `hB.poissonCenter` holds iff `B f g = 0` for all `g : P`. -/
@[simp, grind =]
theorem IsPoissonBracket.mem_poissonCenter_iff {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    {f : P} : f ∈ hB.poissonCenter ↔ ∀ g : P, B f g = 0 := Iff.rfl

/-- An element `f : P` lies in `hB.poissonCenter` iff its Hamiltonian derivation vanishes. -/
theorem IsPoissonBracket.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) {f : P} :
    f ∈ hB.poissonCenter ↔ hB.hamiltonianDerivation f = 0 := by
  simp [Derivation.ext_iff]

/-- The underlying `R`-submodule of `hB.poissonCenter` equals the kernel of
`hB.hamiltonianDerivation`. -/
theorem IsPoissonBracket.poissonCenter_toSubmodule_eq_ker {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) :
    hB.poissonCenter.toSubmodule = LinearMap.ker hB.hamiltonianDerivation :=
  Submodule.ext fun _ ↦ hB.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero

end PoissonCalculus

section MorphismsAndReduction

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- An `R`-algebra homomorphism `φ : P₁ →ₐ[R] P₂` is a Poisson algebra morphism with respect to
bilinear brackets `B₁` and `B₂` if `φ (B₁ f g) = B₂ (φ f) (φ g)` for all `f, g : P₁`. -/
def IsPoissonAlgHom {P₁ P₂ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂] [Algebra R P₂]
    (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) (φ : P₁ →ₐ[R] P₂) : Prop :=
  ∀ f g : P₁, φ (B₁ f g) = B₂ (φ f) (φ g)

/-- Definitional unfolding of `LinearMap.IsPoissonAlgHom`. -/
theorem isPoissonAlgHom_def {P₁ P₂ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂]
    [Algebra R P₂] (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) (φ : P₁ →ₐ[R] P₂) :
    IsPoissonAlgHom B₁ B₂ φ = (∀ f g : P₁, φ (B₁ f g) = B₂ (φ f) (φ g)) := by rfl

/-- Characterization of `LinearMap.IsPoissonAlgHom`: `φ` is a Poisson algebra morphism from
`(P₁, B₁)` to `(P₂, B₂)` if and only if `φ (B₁ f g) = B₂ (φ f) (φ g)` for all `f, g : P₁`. -/
@[simp, grind =]
theorem isPoissonAlgHom_iff {P₁ P₂ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂]
    [Algebra R P₂] (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) (φ : P₁ →ₐ[R] P₂) :
    IsPoissonAlgHom B₁ B₂ φ ↔ ∀ f g : P₁, φ (B₁ f g) = B₂ (φ f) (φ g) :=
  Iff.rfl

/-- The identity `R`-algebra morphism is a Poisson algebra morphism. -/
theorem isPoissonAlgHom_id (B : P →ₗ[R] P →ₗ[R] P) : IsPoissonAlgHom B B (AlgHom.id R P) :=
  fun _ _ ↦ rfl

/-- Composition of Poisson `R`-algebra morphisms is a Poisson `R`-algebra morphism. -/
theorem IsPoissonAlgHom.comp {P₁ P₂ P₃ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂]
    [Algebra R P₂] [CommRing P₃] [Algebra R P₃] {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁}
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {B₃ : P₃ →ₗ[R] P₃ →ₗ[R] P₃} {ψ : P₂ →ₐ[R] P₃} {φ : P₁ →ₐ[R] P₂}
    (hψ : IsPoissonAlgHom B₂ B₃ ψ) (hφ : IsPoissonAlgHom B₁ B₂ φ) :
    IsPoissonAlgHom B₁ B₃ (ψ.comp φ) :=
  fun f g ↦ by simp only [AlgHom.comp_apply, hφ f g, hψ (φ f) (φ g)]

/-- An ideal `I : Ideal P` is a Poisson ideal for `B` if `B f g ∈ I` whenever `g ∈ I`. -/
def IsPoissonIdeal (B : P →ₗ[R] P →ₗ[R] P) (I : Ideal P) : Prop :=
  ∀ f : P, ∀ g ∈ I, B f g ∈ I

/-- Definitional unfolding of `LinearMap.IsPoissonIdeal`. -/
theorem isPoissonIdeal_def (B : P →ₗ[R] P →ₗ[R] P) (I : Ideal P) :
    B.IsPoissonIdeal I = (∀ f : P, ∀ g ∈ I, B f g ∈ I) := by rfl

/-- Characterization of `LinearMap.IsPoissonIdeal`: `I` is a Poisson ideal for `B` if and only
if `B f g ∈ I` for all `f : P` and `g ∈ I`. -/
@[simp, grind =]
theorem isPoissonIdeal_iff (B : P →ₗ[R] P →ₗ[R] P) (I : Ideal P) :
    B.IsPoissonIdeal I ↔ ∀ f : P, ∀ g ∈ I, B f g ∈ I := Iff.rfl

/-- The zero ideal `⊥` is a Poisson ideal for any `R`-bilinear map `B`. -/
theorem isPoissonIdeal_bot (B : P →ₗ[R] P →ₗ[R] P) : B.IsPoissonIdeal ⊥ := by simp

private def quotientRight {B : P →ₗ[R] P →ₗ[R] P} (I : Ideal P) (hI : B.IsPoissonIdeal I) :
    P →ₗ[R] (P ⧸ I) →ₗ[R] P ⧸ I where
  toFun f :=
    ((I.restrictScalars R).liftQ ((Ideal.Quotient.mkₐ R I).toLinearMap ∘ₗ B f) fun g hg ↦ by
        rw [mem_ker, comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hI f g hg) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap
  map_add' f₁ f₂ := by
    ext x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (B (f₁ + f₂) g) =
      Ideal.Quotient.mk I (B f₁ g) + Ideal.Quotient.mk I (B f₂ g)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' r f := by
    ext x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (B (r • f) g) = r • Ideal.Quotient.mk I (B f g)
    rw [map_smul, LinearMap.smul_apply, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul,
      Ideal.Quotient.mkₐ_eq_mk]

/-- The quotient `R`-bilinear bracket on `P ⧸ I` induced by a Poisson bracket `B` and a Poisson
ideal `I`. -/
def IsPoissonBracket.quotient {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (I : Ideal P)
    (hI : B.IsPoissonIdeal I) : (P ⧸ I) →ₗ[R] (P ⧸ I) →ₗ[R] P ⧸ I :=
  ((I.restrictScalars R).liftQ (quotientRight I hI) fun f hf ↦ by
      ext x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I (B f g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hB.skew f g]
      exact I.neg_mem (hI g f hf)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap

/-- Evaluation of the quotient Poisson bracket `hB.quotient I hI` on quotient cosets. -/
@[simp, grind =]
theorem IsPoissonBracket.quotient_mk_mk {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (I : Ideal P) (hI : B.IsPoissonIdeal I) (f g : P) :
    hB.quotient I hI (Ideal.Quotient.mk I f) (Ideal.Quotient.mk I g) =
      Ideal.Quotient.mk I (B f g) := by rfl

/-- The quotient bracket on `P ⧸ I` modulo a Poisson ideal `I` is again a Poisson bracket. -/
theorem IsPoissonBracket.isPoissonBracket_quotient {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) (hI : B.IsPoissonIdeal I) :
    (hB.quotient I hI).IsPoissonBracket := by
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotient_mk_mk, hB.apply_self, map_zero]
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [quotient_mk_mk, ← map_add, hB.jacobi, map_zero]
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, quotient_mk_mk, quotient_mk_mk, quotient_mk_mk, hB.leibniz_right,
      map_add, map_mul, map_mul]

/-- The canonical quotient `R`-algebra map `Ideal.Quotient.mkₐ R I` is a Poisson algebra morphism
onto `(P ⧸ I, hB.quotient I hI)`. -/
theorem IsPoissonBracket.isPoissonAlgHom_mkₐ {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (I : Ideal P) (hI : B.IsPoissonIdeal I) :
    IsPoissonAlgHom B (hB.quotient I hI) (Ideal.Quotient.mkₐ R I) :=
  fun _ _ ↦ rfl

/-- A bilinear map on `P ⧸ I` equals `hB.quotient I hI` iff `Ideal.Quotient.mkₐ R I` is a Poisson
algebra morphism. -/
theorem IsPoissonBracket.eq_quotient_iff_isPoissonAlgHom_mkₐ {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) (hI : B.IsPoissonIdeal I)
    {B' : (P ⧸ I) →ₗ[R] (P ⧸ I) →ₗ[R] P ⧸ I} :
    B' = hB.quotient I hI ↔ IsPoissonAlgHom B B' (Ideal.Quotient.mkₐ R I) := by
  refine ⟨fun h ↦ h ▸ hB.isPoissonAlgHom_mkₐ I hI, fun hB' ↦ ?_⟩
  ext x y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (hB' f g).symm.trans (hB.quotient_mk_mk I hI f g).symm

/-- An ideal `I : Ideal P` is coisotropic with respect to `B` if `I` is closed under `B`, i.e.,
`B f g ∈ I` for all `f ∈ I` and `g ∈ I`. -/
def IsCoisotropicIdeal (B : P →ₗ[R] P →ₗ[R] P) (I : Ideal P) : Prop :=
  ∀ f ∈ I, ∀ g ∈ I, B f g ∈ I

/-- Definitional unfolding of `LinearMap.IsCoisotropicIdeal`. -/
theorem isCoisotropicIdeal_def (B : P →ₗ[R] P →ₗ[R] P) (I : Ideal P) :
    B.IsCoisotropicIdeal I = (∀ f ∈ I, ∀ g ∈ I, B f g ∈ I) := by rfl

/-- Characterization of `LinearMap.IsCoisotropicIdeal`: `I` is coisotropic for `B` if and only
if `B f g ∈ I` for all `f ∈ I` and `g ∈ I`. -/
@[simp, grind =]
theorem isCoisotropicIdeal_iff (B : P →ₗ[R] P →ₗ[R] P) (I : Ideal P) :
    B.IsCoisotropicIdeal I ↔ ∀ f ∈ I, ∀ g ∈ I, B f g ∈ I := Iff.rfl

/-- Every Poisson ideal is coisotropic. -/
theorem IsPoissonIdeal.isCoisotropicIdeal {B : P →ₗ[R] P →ₗ[R] P} {I : Ideal P}
    (hI : B.IsPoissonIdeal I) : B.IsCoisotropicIdeal I :=
  fun f _ g hg ↦ hI f g hg

/-- The Poisson idealizer (normalizer) subalgebra `{f : P | ∀ g ∈ I, B f g ∈ I}` of an ideal
`I : Ideal P`. -/
def IsPoissonBracket.poissonIdealizer {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (I : Ideal P) : Subalgebra R P where
  carrier := {f : P | ∀ g ∈ I, B f g ∈ I}
  mul_mem' {f₁ f₂} hf₁ hf₂ g hg := by
    rw [hB.leibniz_left]
    exact I.add_mem (I.mul_mem_left f₁ (hf₂ g hg)) (I.mul_mem_right f₂ (hf₁ g hg))
  add_mem' {f₁ f₂} hf₁ hf₂ g hg := by
    simp only [map_add, LinearMap.add_apply]
    exact I.add_mem (hf₁ g hg) (hf₂ g hg)
  algebraMap_mem' r g _ := by
    rw [hB.apply_algebraMap_left]
    exact I.zero_mem

/-- Definitional carrier equality for `IsPoissonBracket.poissonIdealizer`. -/
theorem IsPoissonBracket.poissonIdealizer_def {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (I : Ideal P) :
    (hB.poissonIdealizer I : Set P) = {f : P | ∀ g ∈ I, B f g ∈ I} := by rfl

/-- Membership in the Poisson idealizer `hB.poissonIdealizer I` holds iff `B f g ∈ I` for all
`g ∈ I`. -/
@[simp, grind =]
theorem IsPoissonBracket.mem_poissonIdealizer_iff {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {I : Ideal P} {f : P} :
    f ∈ hB.poissonIdealizer I ↔ ∀ g ∈ I, B f g ∈ I := Iff.rfl

/-- Membership in `hB.poissonIdealizer (Ideal.span s)` need only be checked on generators
`g ∈ s`. -/
theorem IsPoissonBracket.mem_poissonIdealizer_span_iff {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {s : Set P} {f : P} :
    f ∈ hB.poissonIdealizer (Ideal.span s) ↔ ∀ g ∈ s, B f g ∈ Ideal.span s := by
  rw [mem_poissonIdealizer_iff]
  refine ⟨fun hf g hg ↦ hf g (Ideal.subset_span hg), fun hf g hg ↦ ?_⟩
  induction hg using Submodule.span_induction with
  | mem g hg => exact hf g hg
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => rw [map_add]; exact Ideal.add_mem _ ih₁ ih₂
  | smul p g₁ hg₁ ih =>
    rw [smul_eq_mul, hB.leibniz_right]
    exact Ideal.add_mem _ ((Ideal.span s).mul_mem_left _ hg₁) ((Ideal.span s).mul_mem_left _ ih)

/-- An ideal `Ideal.span s` generated by `s : Set P` is coisotropic if and only if the Poisson
brackets of elements of `s` lie in `Ideal.span s`. -/
theorem IsPoissonBracket.isCoisotropicIdeal_span_iff {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (s : Set P) :
    B.IsCoisotropicIdeal (Ideal.span s) ↔ ∀ f ∈ s, ∀ g ∈ s, B f g ∈ Ideal.span s := by
  refine ⟨fun h f hf g hg ↦ h f (Ideal.subset_span hf) g (Ideal.subset_span hg),
    fun hs f hf g hg ↦ ?_⟩
  have hs' : ∀ a ∈ s, B a g ∈ Ideal.span s := fun a ha ↦
    (hB.mem_poissonIdealizer_span_iff.mpr (hs a ha)) g hg
  induction hf using Submodule.span_induction with
  | mem a ha => exact hs' a ha
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Ideal.zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply]; exact Ideal.add_mem _ ih₁ ih₂
  | smul p f₁ hf₁ ih =>
    rw [smul_eq_mul, hB.leibniz_left]
    exact Ideal.add_mem _ ((Ideal.span s).mul_mem_left p ih)
      ((Ideal.span s).mul_mem_left (B p g) hf₁)

/-- Every element of a coisotropic ideal `I` belongs to its Poisson idealizer. -/
theorem IsPoissonBracket.le_poissonIdealizer_of_isCoisotropicIdeal {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {I : Ideal P} (hI : B.IsCoisotropicIdeal I) :
    ∀ g ∈ I, g ∈ hB.poissonIdealizer I :=
  fun g hg k hk ↦ hI g hg k hk

/-- An ideal `I` is coisotropic if and only if `I` is contained in `hB.poissonIdealizer I`. -/
theorem IsPoissonBracket.isCoisotropicIdeal_iff_subset_poissonIdealizer {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) :
    B.IsCoisotropicIdeal I ↔ (I : Set P) ⊆ hB.poissonIdealizer I := Iff.rfl

/-- By the Jacobi identity, the Poisson idealizer `hB.poissonIdealizer I` is closed under `B`. -/
theorem IsPoissonBracket.apply_mem_poissonIdealizer {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {I : Ideal P} {f g : P} (hf : f ∈ hB.poissonIdealizer I)
    (hg : g ∈ hB.poissonIdealizer I) : B f g ∈ hB.poissonIdealizer I := by
  intro k hk
  have hjac : B (B f g) k = B f (B g k) - B g (B f k) := by rw [hB.leibniz_bracket f g k]; abel
  rw [hjac]
  exact I.sub_mem (hf (B g k) (hg k hk)) (hg (B f k) (hf k hk))

/-- The restricted `R`-bilinear Poisson bracket on the Poisson idealizer `hB.poissonIdealizer I`. -/
def IsPoissonBracket.restrictIdealizer {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (I : Ideal P) :
    hB.poissonIdealizer I →ₗ[R] hB.poissonIdealizer I →ₗ[R] hB.poissonIdealizer I where
  toFun f :=
    { toFun := fun g ↦ ⟨B f.val g.val, hB.apply_mem_poissonIdealizer f.property g.property⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext (by simp)
      map_smul' := fun r g ↦ Subtype.ext (by simp) }
  map_add' f₁ f₂ := by ext g; simp
  map_smul' r f := by ext g; simp

/-- Definitional equality for `IsPoissonBracket.restrictIdealizer`. -/
theorem IsPoissonBracket.restrictIdealizer_def {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (I : Ideal P) (f g : hB.poissonIdealizer I) :
    hB.restrictIdealizer I f g =
        ⟨B f.val g.val, hB.apply_mem_poissonIdealizer f.property g.property⟩ := by rfl

/-- Coercion to `P` of the restricted Poisson bracket `hB.restrictIdealizer I` recovers `B`. -/
@[simp, grind =]
theorem IsPoissonBracket.coe_restrictIdealizer_apply {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) (f g : hB.poissonIdealizer I) :
    ((hB.restrictIdealizer I f g : hB.poissonIdealizer I) : P) = B f g := by rfl

/-- The restricted bracket on `hB.poissonIdealizer I` is a Poisson bracket. -/
theorem IsPoissonBracket.isPoissonBracket_restrictIdealizer {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) :
    (hB.restrictIdealizer I).IsPoissonBracket := by
  refine ⟨fun f ↦ Subtype.ext (hB.apply_self f.val),
    fun f g h ↦ Subtype.ext ?_, fun f g h ↦ Subtype.ext ?_⟩
  · simpa using hB.jacobi f.val g.val h.val
  · simpa using hB.leibniz_right f.val g.val h.val

/-- The subalgebra inclusion `(hB.poissonIdealizer I).val` is a Poisson algebra morphism. -/
theorem IsPoissonBracket.isPoissonAlgHom_poissonIdealizer_val {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) :
    IsPoissonAlgHom (hB.restrictIdealizer I) B (hB.poissonIdealizer I).val :=
  fun _ _ ↦ rfl

/-- The trace ideal `I.comap (hB.poissonIdealizer I).val.toRingHom` inside `hB.poissonIdealizer I`
is a Poisson ideal for `hB.restrictIdealizer I`. -/
theorem IsPoissonBracket.isPoissonIdeal_comap_poissonIdealizer_val {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) :
    (hB.restrictIdealizer I).IsPoissonIdeal (I.comap (hB.poissonIdealizer I).val.toRingHom) :=
  fun f _ hg ↦ f.property _ hg

/-- Algebraic Marsden-Weinstein-Meyer reduced Poisson bracket on
`hB.poissonIdealizer I ⧸ I.comap (hB.poissonIdealizer I).val.toRingHom`. -/
def IsPoissonBracket.coisotropicReduction {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (I : Ideal P) :
    (hB.poissonIdealizer I ⧸ I.comap (hB.poissonIdealizer I).val.toRingHom) →ₗ[R]
      (hB.poissonIdealizer I ⧸ I.comap (hB.poissonIdealizer I).val.toRingHom) →ₗ[R]
        (hB.poissonIdealizer I ⧸ I.comap (hB.poissonIdealizer I).val.toRingHom) :=
  (hB.isPoissonBracket_restrictIdealizer I).quotient
    (I.comap (hB.poissonIdealizer I).val.toRingHom)
    (hB.isPoissonIdeal_comap_poissonIdealizer_val I)

/-- Definitional unfolding of `IsPoissonBracket.coisotropicReduction`. -/
theorem IsPoissonBracket.coisotropicReduction_def {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) :
    hB.coisotropicReduction I =
      (hB.isPoissonBracket_restrictIdealizer I).quotient
        (I.comap (hB.poissonIdealizer I).val.toRingHom)
        (hB.isPoissonIdeal_comap_poissonIdealizer_val I) := by rfl

/-- Evaluation of the Marsden-Weinstein-Meyer coisotropic reduction bracket
`hB.coisotropicReduction I` on quotient cosets of `hB.poissonIdealizer I`. -/
@[simp, grind =]
theorem IsPoissonBracket.coisotropicReduction_mk_mk {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) (f g : hB.poissonIdealizer I) :
    hB.coisotropicReduction I
        (Ideal.Quotient.mk (I.comap (hB.poissonIdealizer I).val.toRingHom) f)
        (Ideal.Quotient.mk (I.comap (hB.poissonIdealizer I).val.toRingHom) g) =
      Ideal.Quotient.mk (I.comap (hB.poissonIdealizer I).val.toRingHom)
        (hB.restrictIdealizer I f g) := by rfl

/-- The Marsden-Weinstein-Meyer coisotropic reduction bracket is a Poisson bracket. -/
theorem IsPoissonBracket.isPoissonBracket_coisotropicReduction {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (I : Ideal P) :
    (hB.coisotropicReduction I).IsPoissonBracket :=
  (hB.isPoissonBracket_restrictIdealizer I).isPoissonBracket_quotient
    (I.comap (hB.poissonIdealizer I).val.toRingHom)
    (hB.isPoissonIdeal_comap_poissonIdealizer_val I)

end MorphismsAndReduction

section ClassicalComomentum

variable {R P L : Type*} [CommRing R] [CommRing P] [Algebra R P] [LieRing L] [LieAlgebra R L]

/-- An `R`-linear map `μ : L →ₗ[R] P` from a Lie `R`-algebra `L` into `(P, B)` is a classical
comomentum map for a Lie algebra action `ρ : L →ₗ⁅R⁆ Derivation R P P` if `μ` intertwines the Lie
bracket with `B` and `B (μ x)` generates the derivation `ρ x` for every `x : L`. -/
def IsClassicalComomentumMap (B : P →ₗ[R] P →ₗ[R] P) (ρ : L →ₗ⁅R⁆ Derivation R P P)
    (μ : L →ₗ[R] P) : Prop :=
  (∀ x y : L, B (μ x) (μ y) = μ ⁅x, y⁆) ∧ ∀ (x : L) (f : P), B (μ x) f = ρ x f

/-- Definitional unfolding of `LinearMap.IsClassicalComomentumMap`. -/
theorem isClassicalComomentumMap_def (B : P →ₗ[R] P →ₗ[R] P) (ρ : L →ₗ⁅R⁆ Derivation R P P)
    (μ : L →ₗ[R] P) :
    IsClassicalComomentumMap B ρ μ =
      ((∀ x y : L, B (μ x) (μ y) = μ ⁅x, y⁆) ∧ ∀ (x : L) (f : P), B (μ x) f = ρ x f) := by rfl

/-- Characterization of `LinearMap.IsClassicalComomentumMap`: `μ` is a classical comomentum map
for `(B, ρ)` if and only if `B (μ x) (μ y) = μ ⁅x, y⁆` and `B (μ x) f = ρ x f` for all `x, y : L`
and `f : P`. -/
@[simp, grind =]
theorem isClassicalComomentumMap_iff (B : P →ₗ[R] P →ₗ[R] P) (ρ : L →ₗ⁅R⁆ Derivation R P P)
    (μ : L →ₗ[R] P) :
    IsClassicalComomentumMap B ρ μ ↔
      (∀ x y : L, B (μ x) (μ y) = μ ⁅x, y⁆) ∧ ∀ (x : L) (f : P), B (μ x) f = ρ x f :=
  Iff.rfl

/-- A classical comomentum map intertwines the Lie bracket of `L` with the Poisson bracket `B`. -/
theorem IsClassicalComomentumMap.apply_apply_eq_map_lie {B : P →ₗ[R] P →ₗ[R] P}
    {ρ : L →ₗ⁅R⁆ Derivation R P P} {μ : L →ₗ[R] P} (hμ : IsClassicalComomentumMap B ρ μ)
    (x y : L) : B (μ x) (μ y) = μ ⁅x, y⁆ :=
  hμ.1 x y

/-- Hamiltonian generation `B (μ x) f = ρ x f` of a classical comomentum map. -/
theorem IsClassicalComomentumMap.apply_eq_action {B : P →ₗ[R] P →ₗ[R] P}
    {ρ : L →ₗ⁅R⁆ Derivation R P P} {μ : L →ₗ[R] P} (hμ : IsClassicalComomentumMap B ρ μ)
    (x : L) (f : P) : B (μ x) f = ρ x f :=
  hμ.2 x f

/-- Adjoint equivariance `ρ x (μ y) = μ ⁅x, y⁆` of a classical comomentum map. -/
theorem IsClassicalComomentumMap.equivariant {B : P →ₗ[R] P →ₗ[R] P}
    {ρ : L →ₗ⁅R⁆ Derivation R P P} {μ : L →ₗ[R] P} (hμ : IsClassicalComomentumMap B ρ μ)
    (x y : L) : ρ x (μ y) = μ ⁅x, y⁆ := by
  rw [← hμ.apply_eq_action, hμ.apply_apply_eq_map_lie]

/-- Any `R`-linear map `μ : L →ₗ[R] P` satisfying `B (μ x) (μ y) = μ ⁅x, y⁆` induces a canonical
Lie algebra homomorphism `L →ₗ⁅R⁆ Derivation R P P` via `x ↦ hB.hamiltonianDerivation (μ x)`. -/
def IsPoissonBracket.comomentAction {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (μ : L →ₗ[R] P) (hμ : ∀ x y : L, B (μ x) (μ y) = μ ⁅x, y⁆) :
    L →ₗ⁅R⁆ Derivation R P P where
  toLinearMap := hB.hamiltonianDerivation ∘ₗ μ
  map_lie' {x y} := by
    change hB.hamiltonianDerivation (μ ⁅x, y⁆) =
      ⁅hB.hamiltonianDerivation (μ x), hB.hamiltonianDerivation (μ y)⁆
    rw [← hμ x y, hB.commutator_hamiltonianDerivation]

/-- Definitional characterization of `IsPoissonBracket.comomentAction`. -/
theorem IsPoissonBracket.comomentAction_def {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (μ : L →ₗ[R] P) (hμ : ∀ x y : L, B (μ x) (μ y) = μ ⁅x, y⁆) (x : L) :
    hB.comomentAction μ hμ x = hB.hamiltonianDerivation (μ x) := by rfl

/-- Pointwise evaluation of the Hamiltonian Lie action `hB.comomentAction μ hμ` on `x : L` and
`f : P`. -/
@[simp, grind =]
theorem IsPoissonBracket.comomentAction_apply {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (μ : L →ₗ[R] P) (hμ : ∀ x y : L, B (μ x) (μ y) = μ ⁅x, y⁆) (x : L) (f : P) :
    hB.comomentAction μ hμ x f = B (μ x) f := by rfl

/-- Every bracket-preserving linear map `μ : L →ₗ[R] P` is a classical comomentum map for its
canonical Hamiltonian action `hB.comomentAction μ hμ`. -/
theorem IsPoissonBracket.isClassicalComomentumMap_comomentAction {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (μ : L →ₗ[R] P) (hμ : ∀ x y : L, B (μ x) (μ y) = μ ⁅x, y⁆) :
    IsClassicalComomentumMap B (hB.comomentAction μ hμ) μ :=
  ⟨hμ, fun _ _ ↦ rfl⟩

/-- Uniqueness of the Lie algebra action by derivations admitting `μ` as a classical comomentum
map. -/
theorem IsClassicalComomentumMap.eq_comomentAction {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {ρ : L →ₗ⁅R⁆ Derivation R P P} {μ : L →ₗ[R] P}
    (hμ : IsClassicalComomentumMap B ρ μ) :
    ρ = hB.comomentAction μ hμ.apply_apply_eq_map_lie := by
  ext x f
  exact (hμ.apply_eq_action x f).symm

/-- For any classical comomentum map `μ : L →ₗ[R] P`, the zero-level ideal
`Ideal.span (Set.range μ)` generated by the comomentum image is coisotropic. -/
theorem IsClassicalComomentumMap.isCoisotropicIdeal_span_range {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {ρ : L →ₗ⁅R⁆ Derivation R P P} {μ : L →ₗ[R] P}
    (hμ : IsClassicalComomentumMap B ρ μ) :
    B.IsCoisotropicIdeal (Ideal.span (Set.range μ)) := by
  rw [hB.isCoisotropicIdeal_span_iff]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [hμ.apply_apply_eq_map_lie]
  exact Ideal.subset_span ⟨⁅x, y⁆, rfl⟩

/-- An observable `f : P` lies in the Poisson idealizer of `Ideal.span (Set.range μ)` if and only
if `f` is `L`-invariant modulo `Ideal.span (Set.range μ)`, i.e., `ρ x f ∈ Ideal.span (Set.range μ)`
for every `x : L`. -/
theorem IsClassicalComomentumMap.mem_poissonIdealizer_span_range_iff {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {ρ : L →ₗ⁅R⁆ Derivation R P P} {μ : L →ₗ[R] P}
    (hμ : IsClassicalComomentumMap B ρ μ) {f : P} :
    f ∈ hB.poissonIdealizer (Ideal.span (Set.range μ)) ↔
      ∀ x : L, ρ x f ∈ Ideal.span (Set.range μ) := by
  rw [hB.mem_poissonIdealizer_span_iff, Set.forall_mem_range]
  refine forall_congr' fun x ↦ ?_
  rw [hB.skew f (μ x), hμ.apply_eq_action x f, Ideal.neg_mem_iff]

end ClassicalComomentum

end LinearMap

namespace SymmetricAlgebra

private def evalDerivationLinear {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (f : A) :
    Derivation R A A →ₗ[A] A where
  toFun D := D f
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

private lemma commutator_smul_derivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D E : Derivation R A A) (a : A) :
    ⁅D, a • E⁆ = (D a) • E + a • ⁅D, E⁆ := by
  ext b
  simp only [Derivation.commutator_apply, _root_.add_apply, _root_.smul_apply,
    Derivation.leibniz, smul_eq_mul]
  ring

private lemma commutator_add_right {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D E₁ E₂ : Derivation R A A) :
    ⁅D, E₁ + E₂⁆ = ⁅D, E₁⁆ + ⁅D, E₂⁆ := by
  ext b
  simp only [Derivation.commutator_apply, _root_.add_apply, map_add]
  abel

section LiePoisson

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

private noncomputable def liePoissonDerivation :
    Derivation R (SymmetricAlgebra R L)
      (Derivation R (SymmetricAlgebra R L) (SymmetricAlgebra R L)) :=
  SymmetricAlgebra.mkDerivation (TauCeti.SymmetricAlgebra.lieModuleDerivation R L L).toLinearMap

private noncomputable def liePoissonRightDerivation (f : SymmetricAlgebra R L) :
    Derivation R (SymmetricAlgebra R L) (SymmetricAlgebra R L) :=
  (evalDerivationLinear f).compDer (liePoissonDerivation R L)

/-- The Kirillov-Kostant-Souriau / Lie-Poisson `R`-bilinear bracket on `SymmetricAlgebra R L` for
any Lie `R`-algebra `L`, uniquely extending `B (ι R L x) (ι R L y) = ι R L ⁅x, y⁆` as a
biderivation. -/
noncomputable def liePoissonBracket :
    SymmetricAlgebra R L →ₗ[R] SymmetricAlgebra R L →ₗ[R] SymmetricAlgebra R L where
  toFun f := (liePoissonDerivation R L f).toLinearMap
  map_add' f g := by ext h; simp
  map_smul' r f := by ext h; simp

variable {R L}

/-- Definitional characterization of `SymmetricAlgebra.liePoissonBracket` via
`SymmetricAlgebra.mkDerivation` of `TauCeti.SymmetricAlgebra.lieModuleDerivation`. -/
theorem liePoissonBracket_def (f g : SymmetricAlgebra R L) :
    liePoissonBracket R L f g =
      SymmetricAlgebra.mkDerivation
        (TauCeti.SymmetricAlgebra.lieModuleDerivation R L L).toLinearMap f g := by rfl

/-- On a linear generator `SymmetricAlgebra.ι R L x`, `liePoissonBracket R L` acts as the adjoint
derivation `TauCeti.SymmetricAlgebra.lieModuleDerivation R L L x`. -/
theorem liePoissonBracket_ι_left (x : L) (f : SymmetricAlgebra R L) :
    liePoissonBracket R L (SymmetricAlgebra.ι R L x) f =
      TauCeti.SymmetricAlgebra.lieModuleDerivation R L L x f := by
  change (liePoissonDerivation R L (SymmetricAlgebra.ι R L x)) f = _
  rw [liePoissonDerivation, SymmetricAlgebra.mkDerivation_ι, LieHom.coe_toLinearMap]

/-- The Lie-Poisson bracket of two symmetric-algebra generators `SymmetricAlgebra.ι R L x` and
`SymmetricAlgebra.ι R L y` is `SymmetricAlgebra.ι R L ⁅x, y⁆`. -/
@[simp, grind =]
theorem liePoissonBracket_ι_ι (x y : L) :
    liePoissonBracket R L (SymmetricAlgebra.ι R L x) (SymmetricAlgebra.ι R L y) =
      SymmetricAlgebra.ι R L ⁅x, y⁆ := by
  rw [liePoissonBracket_ι_left, TauCeti.SymmetricAlgebra.lieModuleDerivation_ι]

private lemma liePoissonRightDerivation_apply (f g : SymmetricAlgebra R L) :
    liePoissonRightDerivation R L f g = liePoissonDerivation R L g f := by
  simp [liePoissonRightDerivation, evalDerivationLinear]

private lemma liePoissonBracket_skew (f g : SymmetricAlgebra R L) :
    liePoissonBracket R L f g = -liePoissonBracket R L g f := by
  have h_gen : ∀ x : L, liePoissonDerivation R L (SymmetricAlgebra.ι R L x) =
      -liePoissonRightDerivation R L (SymmetricAlgebra.ι R L x) := fun x ↦
    SymmetricAlgebra.derivation_ext fun y ↦ by
      rw [_root_.neg_apply, liePoissonRightDerivation_apply]
      change liePoissonBracket R L (SymmetricAlgebra.ι R L x) (SymmetricAlgebra.ι R L y) =
        -liePoissonBracket R L (SymmetricAlgebra.ι R L y) (SymmetricAlgebra.ι R L x)
      rw [liePoissonBracket_ι_ι, liePoissonBracket_ι_ι, ← lie_skew, map_neg]
  have h_all : liePoissonRightDerivation R L g = -liePoissonDerivation R L g :=
    SymmetricAlgebra.derivation_ext fun x ↦ by
      have hx := Derivation.congr_fun (h_gen x) g
      rw [_root_.neg_apply, liePoissonRightDerivation_apply] at hx
      rw [_root_.neg_apply, liePoissonRightDerivation_apply]
      exact hx
  have h_eval := Derivation.congr_fun h_all f
  rw [liePoissonRightDerivation_apply, _root_.neg_apply] at h_eval
  exact h_eval

private lemma commutator_liePoissonDerivation_of_ι_holds (f : SymmetricAlgebra R L)
    (hf : ∀ y : L,
      ⁅liePoissonDerivation R L f, liePoissonDerivation R L (SymmetricAlgebra.ι R L y)⁆ =
        liePoissonDerivation R L (liePoissonDerivation R L f (SymmetricAlgebra.ι R L y)))
    (g : SymmetricAlgebra R L) :
    ⁅liePoissonDerivation R L f, liePoissonDerivation R L g⁆ =
      liePoissonDerivation R L (liePoissonDerivation R L f g) := by
  induction g using SymmetricAlgebra.induction with
  | algebraMap r =>
    ext k
    simp
  | ι y => exact hf y
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, commutator_add_right, ih₁, ih₂]
  | mul g₁ g₂ ih₁ ih₂ =>
    have hfg : liePoissonDerivation R L f (g₁ * g₂) =
        g₁ * liePoissonDerivation R L f g₂ + g₂ * liePoissonDerivation R L f g₁ := by
      simpa only [smul_eq_mul] using (liePoissonDerivation R L f).leibniz g₁ g₂
    rw [hfg, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      commutator_add_right, commutator_smul_derivation, commutator_smul_derivation, ih₁, ih₂]
    abel

private lemma commutator_liePoissonDerivation (f g : SymmetricAlgebra R L) :
    ⁅liePoissonDerivation R L f, liePoissonDerivation R L g⁆ =
      liePoissonDerivation R L (liePoissonDerivation R L f g) := by
  refine commutator_liePoissonDerivation_of_ι_holds f (fun y ↦ ?_) g
  have h_yf : ⁅liePoissonDerivation R L (SymmetricAlgebra.ι R L y), liePoissonDerivation R L f⁆ =
      liePoissonDerivation R L
        (liePoissonDerivation R L (SymmetricAlgebra.ι R L y) f) := by
    refine commutator_liePoissonDerivation_of_ι_holds (SymmetricAlgebra.ι R L y) (fun z ↦ ?_) f
    simp only [liePoissonDerivation, SymmetricAlgebra.mkDerivation_ι, LieHom.coe_toLinearMap,
      TauCeti.SymmetricAlgebra.lieModuleDerivation_ι, ← LieHom.map_lie]
  rw [← lie_skew, h_yf, ← map_neg]
  congr 1
  exact (liePoissonBracket_skew f (SymmetricAlgebra.ι R L y)).symm

private lemma liePoissonBracket_mul_right (p q r : SymmetricAlgebra R L) :
    liePoissonBracket R L p (q * r) =
      liePoissonBracket R L p q * r + q * liePoissonBracket R L p r := by
  change liePoissonDerivation R L p (q * r) =
    liePoissonDerivation R L p q * r + q * liePoissonDerivation R L p r
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The Kirillov-Kostant-Souriau bracket `SymmetricAlgebra.liePoissonBracket R L` is an algebraic
Poisson bracket on `SymmetricAlgebra R L` over any commutative ring `R`. -/
theorem isPoissonBracket_liePoissonBracket : (liePoissonBracket R L).IsPoissonBracket := by
  refine ⟨fun f ↦ ?_, fun f g h ↦ ?_, liePoissonBracket_mul_right⟩
  · induction f using SymmetricAlgebra.induction with
    | algebraMap r =>
      change liePoissonDerivation R L (algebraMap R (SymmetricAlgebra R L) r)
        (algebraMap R (SymmetricAlgebra R L) r) = 0
      rw [← liePoissonRightDerivation_apply]
      exact (liePoissonRightDerivation R L (algebraMap R (SymmetricAlgebra R L) r)).map_algebraMap r
    | ι x =>
      rw [liePoissonBracket_ι_ι, lie_self, map_zero]
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb, zero_add, add_zero,
        liePoissonBracket_skew a b, add_neg_cancel]
    | mul a b ha hb =>
      have h_left : ∀ p q r : SymmetricAlgebra R L,
          liePoissonBracket R L (p * q) r =
            p * liePoissonBracket R L q r + liePoissonBracket R L p r * q := fun p q r ↦ by
        rw [liePoissonBracket_skew (p * q) r, liePoissonBracket_mul_right r p q,
          liePoissonBracket_skew r p, liePoissonBracket_skew r q]
        ring
      rw [h_left a b (a * b), liePoissonBracket_mul_right b a b,
        liePoissonBracket_mul_right a a b, ha, hb, liePoissonBracket_skew b a]
      ring
  · have hc := Derivation.congr_fun (commutator_liePoissonDerivation f g) h
    change liePoissonBracket R L f (liePoissonBracket R L g h) -
        liePoissonBracket R L g (liePoissonBracket R L f h) =
      liePoissonBracket R L (liePoissonBracket R L f g) h at hc
    rw [liePoissonBracket_skew h f, map_neg, liePoissonBracket_skew h (liePoissonBracket R L f g)]
    calc
      liePoissonBracket R L f (liePoissonBracket R L g h) +
          -liePoissonBracket R L g (liePoissonBracket R L f h) +
          -liePoissonBracket R L (liePoissonBracket R L f g) h =
        (liePoissonBracket R L f (liePoissonBracket R L g h) -
          liePoissonBracket R L g (liePoissonBracket R L f h)) -
          liePoissonBracket R L (liePoissonBracket R L f g) h := by abel
      _ = 0 := sub_eq_zero.mpr hc

/-- Uniqueness of the Lie-Poisson bracket: any Poisson bracket `B` on `SymmetricAlgebra R L`
satisfying `B (ι R L x) (ι R L y) = ι R L ⁅x, y⁆` on generators equals `liePoissonBracket R L`. -/
theorem eq_liePoissonBracket_of_ι_ι
    {B : SymmetricAlgebra R L →ₗ[R] SymmetricAlgebra R L →ₗ[R] SymmetricAlgebra R L}
    (hB : B.IsPoissonBracket)
    (hι : ∀ x y : L,
      B (SymmetricAlgebra.ι R L x) (SymmetricAlgebra.ι R L y) = SymmetricAlgebra.ι R L ⁅x, y⁆) :
    B = liePoissonBracket R L := by
  have h_gen : ∀ x : L,
      hB.hamiltonianDerivation (SymmetricAlgebra.ι R L x) =
        isPoissonBracket_liePoissonBracket.hamiltonianDerivation (SymmetricAlgebra.ι R L x) :=
    fun x ↦ SymmetricAlgebra.derivation_ext fun y ↦ by
      simp only [LinearMap.IsPoissonBracket.hamiltonianDerivation_apply, hι x y,
        liePoissonBracket_ι_ι]
  ext f g
  have h_all :
      (evalDerivationLinear g).compDer
        { toLinearMap := hB.hamiltonianDerivation
          map_one_eq_zero' := Derivation.ext fun k ↦ hB.apply_one_left k
          leibniz' := fun a b ↦ Derivation.ext fun k ↦ by
            simp only [LinearMap.IsPoissonBracket.hamiltonianDerivation_apply, _root_.add_apply,
              _root_.smul_apply, smul_eq_mul, hB.leibniz_left]
            ring } =
      (evalDerivationLinear g).compDer (liePoissonDerivation R L) :=
    SymmetricAlgebra.derivation_ext fun x ↦ by
      change B (SymmetricAlgebra.ι R L x) g = liePoissonBracket R L (SymmetricAlgebra.ι R L x) g
      exact Derivation.congr_fun (h_gen x) g
  exact Derivation.congr_fun h_all f

/-- The canonical inclusion `SymmetricAlgebra.ι R L` is a classical comomentum map for the
Lie-Poisson bracket and the adjoint derivation action
`TauCeti.SymmetricAlgebra.lieModuleDerivation R L L`. -/
theorem isClassicalComomentumMap_ι :
    LinearMap.IsClassicalComomentumMap (liePoissonBracket R L)
      (TauCeti.SymmetricAlgebra.lieModuleDerivation R L L) (SymmetricAlgebra.ι R L) :=
  ⟨liePoissonBracket_ι_ι, liePoissonBracket_ι_left⟩

end LiePoisson

section HeisenbergWitnesses

variable (R : Type*) [CommRing R]

/-- The principal ideal generated by `ι (heisenbergX R)` in
`SymmetricAlgebra R (TauCeti.heisenberg R)` is coisotropic for the Lie-Poisson bracket. -/
theorem isCoisotropicIdeal_span_ι_heisenbergX :
    (liePoissonBracket R (TauCeti.heisenberg R)).IsCoisotropicIdeal
      (Ideal.span
        {SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)}) := by
  rw [isPoissonBracket_liePoissonBracket.isCoisotropicIdeal_span_iff]
  rintro _ rfl _ rfl
  simp

variable [Nontrivial R]

private lemma ι_heisenbergZ_notMem_span_heisenbergXY :
    SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R) ∉
      Ideal.span
        {SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R),
         SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)} := by
  intro hz
  let φ : TauCeti.heisenberg R →ₗ[R] R :=
    LinearMap.proj (2 : Fin 3) ∘ₗ (TauCeti.heisenbergEquivFun R).toLinearMap
  have hle : Ideal.span
      {SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R),
       SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)} ≤
      RingHom.ker (SymmetricAlgebra.lift φ).toRingHom := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl) <;> simp [φ, RingHom.mem_ker]
  have h0 : SymmetricAlgebra.lift φ
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R)) = 0 := hle hz
  have h1 : SymmetricAlgebra.lift φ
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R)) = 1 := by simp [φ]
  exact one_ne_zero (h1.symm.trans h0)

/-- Over a nontrivial commutative ring `R`, the Lie-Poisson bracket of the Heisenberg generators
`ι X` and `ι Y` in `SymmetricAlgebra R (TauCeti.heisenberg R)` is nonzero. -/
theorem liePoissonBracket_heisenbergX_heisenbergY_ne_zero :
    liePoissonBracket R (TauCeti.heisenberg R)
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)) ≠ 0 := by
  rw [liePoissonBracket_ι_ι, TauCeti.lie_heisenbergX_heisenbergY]
  intro h
  apply ι_heisenbergZ_notMem_span_heisenbergXY R
  rw [h]
  exact Ideal.zero_mem _

/-- Over a nontrivial commutative ring `R`, the Lie-Poisson bracket on
`SymmetricAlgebra R (TauCeti.heisenberg R)` is nonzero. -/
theorem liePoissonBracket_heisenberg_ne_zero :
    liePoissonBracket R (TauCeti.heisenberg R) ≠ 0 := fun h ↦
  liePoissonBracket_heisenbergX_heisenbergY_ne_zero R (by rw [h]; rfl)

/-- Non-vacuity witness: over `[Nontrivial R]`, `SymmetricAlgebra R (TauCeti.heisenberg R)` admits
both a nonzero Poisson bracket and a bilinear map that is not a Poisson bracket. -/
theorem exists_isPoissonBracket_and_exists_not_isPoissonBracket :
    (∃ B : SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        SymmetricAlgebra R (TauCeti.heisenberg R), B ≠ 0 ∧ B.IsPoissonBracket) ∧
      ∃ B : SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        SymmetricAlgebra R (TauCeti.heisenberg R), ¬ B.IsPoissonBracket :=
  ⟨⟨liePoissonBracket R (TauCeti.heisenberg R), liePoissonBracket_heisenberg_ne_zero R,
      isPoissonBracket_liePoissonBracket⟩,
    ⟨LinearMap.mul R (SymmetricAlgebra R (TauCeti.heisenberg R)),
      LinearMap.not_isPoissonBracket_mul⟩⟩

/-- Non-tautology witness: over `[Nontrivial R]`, the zero Poisson bracket on
`SymmetricAlgebra R (TauCeti.heisenberg R)` does not admit `SymmetricAlgebra.ι` as a classical
comomentum map for the adjoint derivation action. -/
theorem not_isClassicalComomentumMap_zero_ι_heisenberg :
    ¬ LinearMap.IsClassicalComomentumMap
      (0 : SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        SymmetricAlgebra R (TauCeti.heisenberg R) →ₗ[R]
        SymmetricAlgebra R (TauCeti.heisenberg R))
      (TauCeti.SymmetricAlgebra.lieModuleDerivation R (TauCeti.heisenberg R)
        (TauCeti.heisenberg R))
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R)) := by
  intro h
  have hxy := h.apply_apply_eq_map_lie (TauCeti.heisenbergX R) (TauCeti.heisenbergY R)
  simp only [LinearMap.zero_apply, TauCeti.lie_heisenbergX_heisenbergY] at hxy
  exact liePoissonBracket_heisenbergX_heisenbergY_ne_zero R
    (by rw [liePoissonBracket_ι_ι, TauCeti.lie_heisenbergX_heisenbergY, ← hxy])

/-- Over `[Nontrivial R]`, the identity algebra map is not a Poisson morphism from
`liePoissonBracket R (TauCeti.heisenberg R)` to the zero bracket. -/
theorem not_isPoissonAlgHom_id_liePoissonBracket_zero :
    ¬ LinearMap.IsPoissonAlgHom (liePoissonBracket R (TauCeti.heisenberg R)) 0
      (AlgHom.id R (SymmetricAlgebra R (TauCeti.heisenberg R))) := fun h ↦
  liePoissonBracket_heisenbergX_heisenbergY_ne_zero R
    (h (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))
      (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)))

/-- Over `[Nontrivial R]`, the coisotropic ideal generated by `ι (heisenbergX R)` is not a Poisson
ideal, separating `LinearMap.IsCoisotropicIdeal` from `LinearMap.IsPoissonIdeal`. -/
theorem not_isPoissonIdeal_span_ι_heisenbergX :
    ¬ (liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonIdeal
      (Ideal.span
        {SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)}) := by
  intro h
  have hz := h (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)) _
    (Ideal.subset_span rfl)
  rw [liePoissonBracket_ι_ι, TauCeti.lie_heisenbergY_heisenbergX, map_neg, Ideal.neg_mem_iff] at hz
  exact ι_heisenbergZ_notMem_span_heisenbergXY R
    (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hz)

/-- Over `[Nontrivial R]`, the ideal generated by `ι (heisenbergX R)` and `ι (heisenbergY R)` is
not coisotropic for the Lie-Poisson bracket. -/
theorem not_isCoisotropicIdeal_span_ι_heisenbergXY :
    ¬ (liePoissonBracket R (TauCeti.heisenberg R)).IsCoisotropicIdeal
      (Ideal.span
        {SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R),
         SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)}) := by
  intro h
  have hz := h _ (Ideal.subset_span (Or.inl rfl)) _ (Ideal.subset_span (Or.inr rfl))
  rw [liePoissonBracket_ι_ι, TauCeti.lie_heisenbergX_heisenbergY] at hz
  exact ι_heisenbergZ_notMem_span_heisenbergXY R hz

end HeisenbergWitnesses

end SymmetricAlgebra
