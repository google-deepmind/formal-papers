module

public import PaperLib.Algebra.MonoidalHomHopf.Basic

/-!
# Modules and Bimodules over Monoidal Hom-Algebras

Representation and bimodule theory over monoidal Hom-algebras in the symmetric monoidal category
of Hom-modules over a commutative ring `R`, following Caenepeel–Goyvaerts
("Monoidal Hom-Hopf algebras", 2011):

1. **Left and right Hom-modules and Hom-bimodules (`HomLeftModule`, `HomRightModule`,
   `HomBimodule`)**: module and bimodule objects `(M, μ)` over monoidal Hom-algebras `(A, α)` and
   `(B, β)`, with twisted associativity `(a b) · μ(m) = α(a) · (b · m)`, unitality
   `1_A · m = μ(m)`, and bimodule compatibility `α(a) · (m · b) = (a · m) · β(b)`.
2. **Morphisms, Hom-submodules, quotients, regular and tensor actions (`IsHomLeftLinear`,
   `IsHomRightLinear`, `IsHomBilinear`, `IsHomLeftSubmodule`, `IsHomRightSubmodule`,
   `IsHomSubbimodule`)**: Hom-linear equivariant maps, invariant submodules, quotient Hom-modules
   `M ⧸ p`, regular actions on `A`, and external tensor product actions on `M₁ ⊗[R] M₂`.

## Main declarations

- `MonoidalHom.HomLeftModule`, `MonoidalHom.hsmulLeft`, `MonoidalHom.HomRightModule`,
  `MonoidalHom.hsmulRight`, `MonoidalHom.HomBimodule`.
- `MonoidalHom.IsHomLeftLinear`, `MonoidalHom.IsHomRightLinear`, `MonoidalHom.IsHomBilinear`,
  `MonoidalHom.IsHomLeftSubmodule`, `MonoidalHom.IsHomRightSubmodule`,
  `MonoidalHom.IsHomSubbimodule`, `MonoidalHom.instHomLeftModuleQuotient`,
  `MonoidalHom.instHomRightModuleQuotient`, `MonoidalHom.instHomBimoduleQuotient`,
  `MonoidalHom.instHomLeftModuleSelf`, `MonoidalHom.instHomRightModuleSelf`,
  `MonoidalHom.instHomBimoduleSelf`, `MonoidalHom.instHomLeftModuleTensorProduct`,
  `MonoidalHom.instHomRightModuleTensorProduct`, `MonoidalHom.instHomBimoduleTensorProduct`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Left Hom-modules -/

/-- A left Hom-module structure over a monoidal Hom-algebra `(A, α)` on a Hom-module `(M, μ)` is
an `R`-linear left action `hlact : A ⊗[R] M →ₗ[R] M` forming a left module object in the monoidal
category of Hom-modules. -/
class HomLeftModule (R A M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] where
  /-- The left Hom-action map `A ⊗[R] M →ₗ[R] M`. -/
  hlact : A ⊗[R] M →ₗ[R] M
  /-- Compatibility of `hlact` with the structural automorphisms `twist`. -/
  hlact_twist : ∀ (a : A) (m : M),
    hlact (twist (R := R) a ⊗ₜ[R] twist (R := R) m) = twist (R := R) (hlact (a ⊗ₜ[R] m))
  /-- Twisted left action associativity: `(a b) · μ(m) = α(a) · (b · m)`. -/
  hom_mul_hlact : ∀ (a b : A) (m : M),
    hlact (hmul R a b ⊗ₜ[R] twist (R := R) m) =
      hlact (twist (R := R) a ⊗ₜ[R] hlact (b ⊗ₜ[R] m))
  /-- Left Hom-unitality: `1_A · m = μ(m)`. -/
  one_hlact : ∀ (m : M), hlact (one (R := R) ⊗ₜ[R] m) = twist (R := R) m

export HomLeftModule (hlact)

/-- Elementwise left Hom-action `hsmulLeft R a m = hlact (a ⊗ₜ[R] m)`. -/
def hsmulLeft (R : Type*) {A M : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomLeftModule R A M] (a : A) (m : M) : M :=
  HomLeftModule.hlact (R := R) (a ⊗ₜ[R] m)

section HomLeftModuleAPI

variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomLeftModule R A M]

/-- Definitional unfolding of `hsmulLeft`. -/
theorem hsmulLeft_def (a : A) (m : M) : hsmulLeft R a m = hlact (R := R) (a ⊗ₜ[R] m) := by rfl

@[simp] theorem hlact_tmul (a : A) (m : M) : hlact (R := R) (a ⊗ₜ[R] m) = hsmulLeft R a m := by rfl

@[simp] theorem hsmulLeft_zero (a : A) : hsmulLeft R a (0 : M) = 0 := by
  rw [hsmulLeft_def, TensorProduct.tmul_zero, map_zero]

@[simp] theorem zero_hsmulLeft (m : M) : hsmulLeft R (0 : A) m = 0 := by
  rw [hsmulLeft_def, TensorProduct.zero_tmul, map_zero]

@[simp] theorem hsmulLeft_add (a : A) (m₁ m₂ : M) :
    hsmulLeft R a (m₁ + m₂) = hsmulLeft R a m₁ + hsmulLeft R a m₂ := by
  rw [hsmulLeft_def, TensorProduct.tmul_add, map_add, ← hsmulLeft_def, ← hsmulLeft_def]

@[simp] theorem add_hsmulLeft (a₁ a₂ : A) (m : M) :
    hsmulLeft R (a₁ + a₂) m = hsmulLeft R a₁ m + hsmulLeft R a₂ m := by
  rw [hsmulLeft_def, TensorProduct.add_tmul, map_add, ← hsmulLeft_def, ← hsmulLeft_def]

@[simp] theorem hsmulLeft_neg (a : A) (m : M) : hsmulLeft R a (-m) = -hsmulLeft R a m := by
  rw [hsmulLeft_def, TensorProduct.tmul_neg, map_neg, ← hsmulLeft_def]

@[simp] theorem neg_hsmulLeft (a : A) (m : M) : hsmulLeft R (-a) m = -hsmulLeft R a m := by
  rw [hsmulLeft_def, TensorProduct.neg_tmul, map_neg, ← hsmulLeft_def]

@[simp] theorem hsmulLeft_sub (a : A) (m₁ m₂ : M) :
    hsmulLeft R a (m₁ - m₂) = hsmulLeft R a m₁ - hsmulLeft R a m₂ := by
  rw [hsmulLeft_def, TensorProduct.tmul_sub, map_sub, ← hsmulLeft_def, ← hsmulLeft_def]

@[simp] theorem sub_hsmulLeft (a₁ a₂ : A) (m : M) :
    hsmulLeft R (a₁ - a₂) m = hsmulLeft R a₁ m - hsmulLeft R a₂ m := by
  rw [hsmulLeft_def, TensorProduct.sub_tmul, map_sub, ← hsmulLeft_def, ← hsmulLeft_def]

@[simp] theorem hsmulLeft_smul (r : R) (a : A) (m : M) :
    hsmulLeft R a (r • m) = r • hsmulLeft R a m := by
  rw [hsmulLeft_def, TensorProduct.tmul_smul, map_smul, ← hsmulLeft_def]

@[simp] theorem smul_hsmulLeft (r : R) (a : A) (m : M) :
    hsmulLeft R (r • a) m = r • hsmulLeft R a m := by
  rw [hsmulLeft_def, TensorProduct.smul_tmul, ← hsmulLeft_def, hsmulLeft_smul]

@[simp] theorem twist_hsmulLeft (a : A) (m : M) :
    hsmulLeft R (twist (R := R) a) (twist (R := R) m) = twist (R := R) (hsmulLeft R a m) := by
  simpa only [hsmulLeft_def] using HomLeftModule.hlact_twist (R := R) a m

@[simp] theorem twistInv_hsmulLeft (a : A) (m : M) :
    hsmulLeft R (twistInv (R := R) a) (twistInv (R := R) m) =
      twistInv (R := R) (hsmulLeft R a m) := by
  apply (twist (R := R) (M := M)).injective; rw [← twist_hsmulLeft]; simp

/-- The left action map `hlact : A ⊗[R] M →ₗ[R] M` is a Hom-linear map. -/
theorem isHomMap_hlact : IsHomMap (hlact (R := R) (A := A) (M := M)) := by
  rw [isHomMap_def]; apply TensorProduct.ext'; intro a m; simp

@[simp] theorem one_hsmulLeft (m : M) :
    hsmulLeft R (one (R := R) (A := A)) m = twist (R := R) m := by
  simpa only [hsmulLeft_def] using HomLeftModule.one_hlact (R := R) (A := A) m

/-- Left unitality against `twistInv`: `1_A · twistInv m = m`. -/
theorem one_hsmulLeft_twistInv (m : M) :
    hsmulLeft R (one (R := R) (A := A)) (twistInv (R := R) m) = m := by simp

/-- Twisted left action associativity: `(a b) · twist m = twist a · (b · m)`. -/
theorem hmul_hsmulLeft_twist (a b : A) (m : M) :
    hsmulLeft R (hmul R a b) (twist (R := R) m) =
      hsmulLeft R (twist (R := R) a) (hsmulLeft R b m) := by
  simpa only [hsmulLeft_def] using HomLeftModule.hom_mul_hlact (R := R) a b m

/-- Left-shifted Hom-module associativity: `(a b) · m = twist a · (b · twistInv m)`. -/
theorem hmul_hsmulLeft (a b : A) (m : M) :
    hsmulLeft R (hmul R a b) m =
      hsmulLeft R (twist (R := R) a) (hsmulLeft R b (twistInv (R := R) m)) := by
  simpa using hmul_hsmulLeft_twist (R := R) a b (twistInv (R := R) m)

/-- Right-shifted Hom-module associativity: `a · (b · m) = (twistInv a * b) · twist m`. -/
theorem hsmulLeft_hsmulLeft (a b : A) (m : M) :
    hsmulLeft R a (hsmulLeft R b m) =
      hsmulLeft R (hmul R (twistInv (R := R) a) b) (twist (R := R) m) := by
  simpa using (hmul_hsmulLeft_twist (R := R) (twistInv (R := R) a) b m).symm

end HomLeftModuleAPI

/-! ### 2. Right Hom-modules -/

/-- A right Hom-module structure over a monoidal Hom-algebra `(A, α)` on a Hom-module `(M, μ)` is
an `R`-linear right action `hract : M ⊗[R] A →ₗ[R] M` forming a right module object in the
monoidal category of Hom-modules. -/
class HomRightModule (R A M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] where
  /-- The right Hom-action map `M ⊗[R] A →ₗ[R] M`. -/
  hract : M ⊗[R] A →ₗ[R] M
  /-- Compatibility of `hract` with the structural automorphisms `twist`. -/
  hract_twist : ∀ (m : M) (a : A),
    hract (twist (R := R) m ⊗ₜ[R] twist (R := R) a) = twist (R := R) (hract (m ⊗ₜ[R] a))
  /-- Twisted right action associativity: `μ(m) · (a b) = (m · a) · α(b)`. -/
  hom_hract_mul : ∀ (m : M) (a b : A),
    hract (twist (R := R) m ⊗ₜ[R] hmul R a b) =
      hract (hract (m ⊗ₜ[R] a) ⊗ₜ[R] twist (R := R) b)
  /-- Right Hom-unitality: `m · 1_A = μ(m)`. -/
  hract_one : ∀ (m : M), hract (m ⊗ₜ[R] one (R := R)) = twist (R := R) m

export HomRightModule (hract)

/-- Elementwise right Hom-action `hsmulRight R m a = hract (m ⊗ₜ[R] a)`. -/
def hsmulRight (R : Type*) {A M : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M] (m : M) (a : A) : M :=
  HomRightModule.hract (R := R) (m ⊗ₜ[R] a)

section HomRightModuleAPI

variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]

/-- Definitional unfolding of `hsmulRight`. -/
theorem hsmulRight_def (m : M) (a : A) : hsmulRight R m a = hract (R := R) (m ⊗ₜ[R] a) := by rfl

@[simp] theorem hract_tmul (m : M) (a : A) : hract (R := R) (m ⊗ₜ[R] a) = hsmulRight R m a := by
  rfl

@[simp] theorem hsmulRight_zero (m : M) : hsmulRight R m (0 : A) = 0 := by
  rw [hsmulRight_def, TensorProduct.tmul_zero, map_zero]

@[simp] theorem zero_hsmulRight (a : A) : hsmulRight R (0 : M) a = 0 := by
  rw [hsmulRight_def, TensorProduct.zero_tmul, map_zero]

@[simp] theorem hsmulRight_add (m : M) (a₁ a₂ : A) :
    hsmulRight R m (a₁ + a₂) = hsmulRight R m a₁ + hsmulRight R m a₂ := by
  rw [hsmulRight_def, TensorProduct.tmul_add, map_add, ← hsmulRight_def, ← hsmulRight_def]

@[simp] theorem add_hsmulRight (m₁ m₂ : M) (a : A) :
    hsmulRight R (m₁ + m₂) a = hsmulRight R m₁ a + hsmulRight R m₂ a := by
  rw [hsmulRight_def, TensorProduct.add_tmul, map_add, ← hsmulRight_def, ← hsmulRight_def]

@[simp] theorem hsmulRight_neg (m : M) (a : A) : hsmulRight R m (-a) = -hsmulRight R m a := by
  rw [hsmulRight_def, TensorProduct.tmul_neg, map_neg, ← hsmulRight_def]

@[simp] theorem neg_hsmulRight (m : M) (a : A) : hsmulRight R (-m) a = -hsmulRight R m a := by
  rw [hsmulRight_def, TensorProduct.neg_tmul, map_neg, ← hsmulRight_def]

@[simp] theorem hsmulRight_sub (m : M) (a₁ a₂ : A) :
    hsmulRight R m (a₁ - a₂) = hsmulRight R m a₁ - hsmulRight R m a₂ := by
  rw [hsmulRight_def, TensorProduct.tmul_sub, map_sub, ← hsmulRight_def, ← hsmulRight_def]

@[simp] theorem sub_hsmulRight (m₁ m₂ : M) (a : A) :
    hsmulRight R (m₁ - m₂) a = hsmulRight R m₁ a - hsmulRight R m₂ a := by
  rw [hsmulRight_def, TensorProduct.sub_tmul, map_sub, ← hsmulRight_def, ← hsmulRight_def]

@[simp] theorem hsmulRight_smul (r : R) (m : M) (a : A) :
    hsmulRight R m (r • a) = r • hsmulRight R m a := by
  rw [hsmulRight_def, TensorProduct.tmul_smul, map_smul, ← hsmulRight_def]

@[simp] theorem smul_hsmulRight (r : R) (m : M) (a : A) :
    hsmulRight R (r • m) a = r • hsmulRight R m a := by
  rw [hsmulRight_def, TensorProduct.smul_tmul, ← hsmulRight_def, hsmulRight_smul]

@[simp] theorem twist_hsmulRight (m : M) (a : A) :
    hsmulRight R (twist (R := R) m) (twist (R := R) a) = twist (R := R) (hsmulRight R m a) := by
  simpa only [hsmulRight_def] using HomRightModule.hract_twist (R := R) m a

@[simp] theorem twistInv_hsmulRight (m : M) (a : A) :
    hsmulRight R (twistInv (R := R) m) (twistInv (R := R) a) =
      twistInv (R := R) (hsmulRight R m a) := by
  apply (twist (R := R) (M := M)).injective; rw [← twist_hsmulRight]; simp

/-- The right action map `hract : M ⊗[R] A →ₗ[R] M` is a Hom-linear map. -/
theorem isHomMap_hract : IsHomMap (hract (R := R) (A := A) (M := M)) := by
  rw [isHomMap_def]; apply TensorProduct.ext'; intro m a; simp

@[simp] theorem hsmulRight_one (m : M) :
    hsmulRight R m (one (R := R) (A := A)) = twist (R := R) m := by
  simpa only [hsmulRight_def] using HomRightModule.hract_one (R := R) (A := A) m

/-- Right unitality against `twistInv`: `twistInv m · 1_A = m`. -/
theorem twistInv_hsmulRight_one (m : M) :
    hsmulRight R (twistInv (R := R) m) (one (R := R) (A := A)) = m := by simp

/-- Twisted right action associativity: `twist m · (a b) = (m · a) · twist b`. -/
theorem twist_hsmulRight_hmul (m : M) (a b : A) :
    hsmulRight R (twist (R := R) m) (hmul R a b) =
      hsmulRight R (hsmulRight R m a) (twist (R := R) b) := by
  simpa only [hsmulRight_def] using HomRightModule.hom_hract_mul (R := R) m a b

/-- Right-shifted Hom-module associativity: `m · (a b) = (twistInv m · a) · twist b`. -/
theorem hsmulRight_hmul (m : M) (a b : A) :
    hsmulRight R m (hmul R a b) =
      hsmulRight R (hsmulRight R (twistInv (R := R) m) a) (twist (R := R) b) := by
  simpa using twist_hsmulRight_hmul (R := R) (twistInv (R := R) m) a b

/-- Left-shifted Hom-module associativity: `(m · a) · b = twist m · (a * twistInv b)`. -/
theorem hsmulRight_hsmulRight (m : M) (a b : A) :
    hsmulRight R (hsmulRight R m a) b =
      hsmulRight R (twist (R := R) m) (hmul R a (twistInv (R := R) b)) := by
  simpa using (twist_hsmulRight_hmul (R := R) m a (twistInv (R := R) b)).symm

end HomRightModuleAPI

/-! ### 3. Hom-bimodules -/

/-- An `(A, B)`-Hom-bimodule structure on a Hom-module `(M, μ)` combines a left `A`-Hom-module
structure and a right `B`-Hom-module structure satisfying the monoidal bimodule compatibility
`α(a) · (m · b) = (a · m) · β(b)`. -/
class HomBimodule (R A B M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
    [AddCommGroup M] [Module R M] [HomModule R M]
    extends HomLeftModule R A M, HomRightModule R B M where
  /-- Twisted bimodule associativity: `twist a · (m · b) = (a · m) · twist b`. -/
  hsmul_assoc : ∀ (a : A) (m : M) (b : B),
    hsmulLeft R (twist (R := R) a) (hsmulRight R m b) =
      hsmulRight R (hsmulLeft R a m) (twist (R := R) b)

section HomBimoduleAPI

variable {R A B M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R A B M]

/-- Twisted bimodule associativity: `twist a · (m · b) = (a · m) · twist b`. -/
theorem hsmul_assoc_apply (a : A) (m : M) (b : B) :
    hsmulLeft R (twist (R := R) a) (hsmulRight R m b) =
      hsmulRight R (hsmulLeft R a m) (twist (R := R) b) :=
  HomBimodule.hsmul_assoc a m b

/-- Left-shifted bimodule associativity: `(a · m) · b = twist a · (m · twistInv b)`. -/
theorem hsmulRight_hsmulLeft (a : A) (m : M) (b : B) :
    hsmulRight R (hsmulLeft R a m) b =
      hsmulLeft R (twist (R := R) a) (hsmulRight R m (twistInv (R := R) b)) := by
  simpa using (hsmul_assoc_apply (R := R) a m (twistInv (R := R) b)).symm

/-- Right-shifted bimodule associativity: `a · (m · b) = (twistInv a · m) · twist b`. -/
theorem hsmulLeft_hsmulRight (a : A) (m : M) (b : B) :
    hsmulLeft R a (hsmulRight R m b) =
      hsmulRight R (hsmulLeft R (twistInv (R := R) a) m) (twist (R := R) b) := by
  simpa using hsmul_assoc_apply (R := R) (twistInv (R := R) a) m b

end HomBimoduleAPI

/-! ### 4. Morphisms, submodules, quotients, regular and tensor product instances -/

/-- A morphism of left `A`-Hom-modules is a Hom-linear map `f : M →ₗ[R] N` commuting with the left
`A`-action. -/
def IsHomLeftLinear (R A : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    {M N : Type*} [AddCommGroup M] [Module R M] [HomModule R M] [HomLeftModule R A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N] (f : M →ₗ[R] N) : Prop :=
  IsHomMap f ∧ ∀ (a : A) (m : M), f (hsmulLeft R a m) = hsmulLeft R a (f m)

/-- A morphism of right `A`-Hom-modules is a Hom-linear map `f : M →ₗ[R] N` commuting with the
right `A`-action. -/
def IsHomRightLinear (R A : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    {M N : Type*} [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomRightModule R A N] (f : M →ₗ[R] N) : Prop :=
  IsHomMap f ∧ ∀ (m : M) (a : A), f (hsmulRight R m a) = hsmulRight R (f m) a

/-- A morphism of `(A, B)`-Hom-bimodules is a Hom-linear map `f : M →ₗ[R] N` commuting with both
the left `A`-action and the right `B`-action. -/
def IsHomBilinear (R A B : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
    {M N : Type*} [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R A B M]
    [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A B N] (f : M →ₗ[R] N) : Prop :=
  IsHomMap f ∧ (∀ (a : A) (m : M), f (hsmulLeft R a m) = hsmulLeft R a (f m)) ∧
    ∀ (m : M) (b : B), f (hsmulRight R m b) = hsmulRight R (f m) b

section HomLeftLinearAPI

variable {R A M N P : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomLeftModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N]
  [AddCommGroup P] [Module R P] [HomModule R P] [HomLeftModule R A P]

@[simp] theorem isHomLeftLinear_iff (f : M →ₗ[R] N) :
    IsHomLeftLinear R A f ↔
      IsHomMap f ∧ ∀ (a : A) (m : M), f (hsmulLeft R a m) = hsmulLeft R a (f m) := by rfl

theorem IsHomLeftLinear.isHomMap {f : M →ₗ[R] N} (hf : IsHomLeftLinear R A f) : IsHomMap f := hf.1

theorem IsHomLeftLinear.map_hsmulLeft {f : M →ₗ[R] N} (hf : IsHomLeftLinear R A f) (a : A) (m : M) :
    f (hsmulLeft R a m) = hsmulLeft R a (f m) := hf.2 a m

/-- The identity map on a left `A`-Hom-module is left `A`-Hom-linear. -/
theorem isHomLeftLinear_id : IsHomLeftLinear R A (LinearMap.id : M →ₗ[R] M) :=
  ⟨isHomMap_id, fun _ _ ↦ rfl⟩

/-- Composition of left `A`-Hom-linear maps is left `A`-Hom-linear. -/
theorem IsHomLeftLinear.comp {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : IsHomLeftLinear R A g) (hf : IsHomLeftLinear R A f) :
    IsHomLeftLinear R A (g.comp f) :=
  ⟨hg.isHomMap.comp hf.isHomMap, fun a m ↦ by simp [hf.map_hsmulLeft, hg.map_hsmulLeft]⟩

end HomLeftLinearAPI

section HomRightLinearAPI

variable {R A M N P : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomRightModule R A N]
  [AddCommGroup P] [Module R P] [HomModule R P] [HomRightModule R A P]

@[simp] theorem isHomRightLinear_iff (f : M →ₗ[R] N) :
    IsHomRightLinear R A f ↔
      IsHomMap f ∧ ∀ (m : M) (a : A), f (hsmulRight R m a) = hsmulRight R (f m) a := by rfl

theorem IsHomRightLinear.isHomMap {f : M →ₗ[R] N} (hf : IsHomRightLinear R A f) : IsHomMap f :=
  hf.1

theorem IsHomRightLinear.map_hsmulRight {f : M →ₗ[R] N} (hf : IsHomRightLinear R A f)
    (m : M) (a : A) : f (hsmulRight R m a) = hsmulRight R (f m) a := hf.2 m a

/-- The identity map on a right `A`-Hom-module is right `A`-Hom-linear. -/
theorem isHomRightLinear_id : IsHomRightLinear R A (LinearMap.id : M →ₗ[R] M) :=
  ⟨isHomMap_id, fun _ _ ↦ rfl⟩

/-- Composition of right `A`-Hom-linear maps is right `A`-Hom-linear. -/
theorem IsHomRightLinear.comp {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : IsHomRightLinear R A g) (hf : IsHomRightLinear R A f) :
    IsHomRightLinear R A (g.comp f) :=
  ⟨hg.isHomMap.comp hf.isHomMap, fun m a ↦ by simp [hf.map_hsmulRight, hg.map_hsmulRight]⟩

end HomRightLinearAPI

section HomBilinearAPI

variable {R A B M N P : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R A B M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A B N]
  [AddCommGroup P] [Module R P] [HomModule R P] [HomBimodule R A B P]

@[simp] theorem isHomBilinear_iff (f : M →ₗ[R] N) :
    IsHomBilinear R A B f ↔
      IsHomMap f ∧ (∀ (a : A) (m : M), f (hsmulLeft R a m) = hsmulLeft R a (f m)) ∧
        ∀ (m : M) (b : B), f (hsmulRight R m b) = hsmulRight R (f m) b := by rfl

/-- Characterization of `(A, B)`-Hom-bilinearity as simultaneous left `A`- and right
`B`-Hom-linearity. -/
theorem isHomBilinear_iff_left_and_right (f : M →ₗ[R] N) :
    IsHomBilinear R A B f ↔ IsHomLeftLinear R A f ∧ IsHomRightLinear R B f :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, ⟨h₁, h₃⟩⟩, fun ⟨⟨h₁, h₂⟩, ⟨_, h₃⟩⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

theorem IsHomBilinear.isHomMap {f : M →ₗ[R] N} (hf : IsHomBilinear R A B f) : IsHomMap f := hf.1

theorem IsHomBilinear.isHomLeftLinear {f : M →ₗ[R] N} (hf : IsHomBilinear R A B f) :
    IsHomLeftLinear R A f := ⟨hf.1, hf.2.1⟩

theorem IsHomBilinear.isHomRightLinear {f : M →ₗ[R] N} (hf : IsHomBilinear R A B f) :
    IsHomRightLinear R B f := ⟨hf.1, hf.2.2⟩

theorem IsHomBilinear.map_hsmulLeft {f : M →ₗ[R] N} (hf : IsHomBilinear R A B f) (a : A) (m : M) :
    f (hsmulLeft R a m) = hsmulLeft R a (f m) := hf.2.1 a m

theorem IsHomBilinear.map_hsmulRight {f : M →ₗ[R] N} (hf : IsHomBilinear R A B f) (m : M) (b : B) :
    f (hsmulRight R m b) = hsmulRight R (f m) b := hf.2.2 m b

/-- The identity map on an `(A, B)`-Hom-bimodule is `(A, B)`-Hom-bilinear. -/
theorem isHomBilinear_id : IsHomBilinear R A B (LinearMap.id : M →ₗ[R] M) :=
  ⟨isHomMap_id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of `(A, B)`-Hom-bilinear maps is `(A, B)`-Hom-bilinear. -/
theorem IsHomBilinear.comp {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : IsHomBilinear R A B g) (hf : IsHomBilinear R A B f) :
    IsHomBilinear R A B (g.comp f) :=
  (isHomBilinear_iff_left_and_right _).mpr
    ⟨hg.isHomLeftLinear.comp hf.isHomLeftLinear, hg.isHomRightLinear.comp hf.isHomRightLinear⟩

end HomBilinearAPI

/-- A left `A`-Hom-submodule of `M` is a Hom-submodule closed under `hsmulLeft R a` for all
`a : A`. -/
class IsHomLeftSubmodule (R A : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    {M : Type*} [AddCommGroup M] [Module R M] [HomModule R M] [HomLeftModule R A M]
    (p : Submodule R M) : Prop extends IsHomSubmodule R p where
  /-- Closure under left Hom-action by `A`. -/
  hsmulLeft_mem' : ∀ (a : A) ⦃m : M⦄, m ∈ p → hsmulLeft R a m ∈ p

/-- A right `A`-Hom-submodule of `M` is a Hom-submodule closed under `hsmulRight R · a` for all
`a : A`. -/
class IsHomRightSubmodule (R A : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    {M : Type*} [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
    (p : Submodule R M) : Prop extends IsHomSubmodule R p where
  /-- Closure under right Hom-action by `A`. -/
  hsmulRight_mem' : ∀ ⦃m : M⦄, m ∈ p → ∀ (a : A), hsmulRight R m a ∈ p

/-- An `(A, B)`-Hom-subbimodule of `M` is a Hom-submodule closed under both left `A`-action and
right `B`-action. -/
class IsHomSubbimodule (R A B : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
    {M : Type*} [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R A B M]
    (p : Submodule R M) : Prop extends IsHomLeftSubmodule R A p where
  /-- Closure under right Hom-action by `B`. -/
  hsmulRight_mem' : ∀ ⦃m : M⦄, m ∈ p → ∀ (b : B), hsmulRight R m b ∈ p

section LeftSubmodulesAndQuotients

variable {R A M N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomLeftModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomLeftModule R A N]

theorem isHomLeftSubmodule_iff (p : Submodule R M) :
    IsHomLeftSubmodule R A p ↔ IsHomSubmodule R p ∧ ∀ (a : A), ∀ m ∈ p, hsmulLeft R a m ∈ p :=
  ⟨fun h ↦ ⟨h.toIsHomSubmodule, fun a _ hm ↦ h.hsmulLeft_mem' a hm⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsHomSubmodule := h₁, hsmulLeft_mem' := fun a _ hm ↦ h₂ a _ hm }⟩

/-- Closure of a left `A`-Hom-submodule under `hsmulLeft`. -/
theorem hsmulLeft_mem {p : Submodule R M} [hp : IsHomLeftSubmodule R A p] (a : A) {m : M}
    (hm : m ∈ p) : hsmulLeft R a m ∈ p := hp.hsmulLeft_mem' a hm

/-- The kernel of a left `A`-Hom-linear map is a left `A`-Hom-submodule. -/
theorem isHomLeftSubmodule_ker {f : M →ₗ[R] N} (hf : IsHomLeftLinear R A f) :
    IsHomLeftSubmodule R A (LinearMap.ker f) where
  toIsHomSubmodule := isHomSubmodule_ker hf.isHomMap
  hsmulLeft_mem' a m hm := by
    rw [LinearMap.mem_ker, hf.map_hsmulLeft, LinearMap.mem_ker.mp hm, hsmulLeft_zero]

/-- Quotient left `A`-Hom-module structure on `M ⧸ p` for a left `A`-Hom-submodule `p`. -/
instance instHomLeftModuleQuotient (p : Submodule R M) [IsHomLeftSubmodule R A p] :
    HomLeftModule R A (M ⧸ p) where
  hlact := TensorProduct.lift
    { toFun := fun a ↦ p.liftQ (p.mkQ.comp ((TensorProduct.curry (hlact (R := R))) a))
        fun m hm ↦ by simpa only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          TensorProduct.curry_apply, hlact_tmul, Submodule.Quotient.mk_eq_zero]
          using hsmulLeft_mem (R := R) a hm
      map_add' := fun _ _ ↦ by ext m; simp
      map_smul' := fun _ _ ↦ by ext m; simp }
  hlact_twist a x := by
    induction x using Submodule.Quotient.induction_on with | _ m =>
    change Submodule.Quotient.mk (hsmulLeft R (twist (R := R) a) (twist (R := R) m)) =
      Submodule.Quotient.mk (twist (R := R) (hsmulLeft R a m))
    rw [twist_hsmulLeft]
  hom_mul_hlact a b x := by
    induction x using Submodule.Quotient.induction_on with | _ m =>
    change Submodule.Quotient.mk (hsmulLeft R (hmul R a b) (twist (R := R) m)) =
      Submodule.Quotient.mk (hsmulLeft R (twist (R := R) a) (hsmulLeft R b m))
    rw [hmul_hsmulLeft_twist]
  one_hlact x := by
    induction x using Submodule.Quotient.induction_on with | _ m =>
    change Submodule.Quotient.mk (hsmulLeft R (one (R := R)) m) =
      Submodule.Quotient.mk (twist (R := R) m)
    rw [one_hsmulLeft]

@[simp] theorem hsmulLeft_mk (p : Submodule R M) [IsHomLeftSubmodule R A p] (a : A) (m : M) :
    hsmulLeft R a (Submodule.Quotient.mk (p := p) m) =
      Submodule.Quotient.mk (hsmulLeft R a m) := by rfl

/-- The quotient projection `p.mkQ` is left `A`-Hom-linear for a left `A`-Hom-submodule `p`. -/
theorem isHomLeftLinear_mkQ (p : Submodule R M) [IsHomLeftSubmodule R A p] :
    IsHomLeftLinear R A p.mkQ := ⟨isHomMap_mkQ p, fun _ _ ↦ rfl⟩

end LeftSubmodulesAndQuotients

section RightSubmodulesAndQuotients

variable {R A M N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomRightModule R A M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomRightModule R A N]

theorem isHomRightSubmodule_iff (p : Submodule R M) :
    IsHomRightSubmodule R A p ↔ IsHomSubmodule R p ∧ ∀ m ∈ p, ∀ (a : A), hsmulRight R m a ∈ p :=
  ⟨fun h ↦ ⟨h.toIsHomSubmodule, fun _ hm a ↦ h.hsmulRight_mem' hm a⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsHomSubmodule := h₁, hsmulRight_mem' := fun _ hm a ↦ h₂ _ hm a }⟩

/-- Closure of a right `A`-Hom-submodule under `hsmulRight`. -/
theorem hsmulRight_mem {p : Submodule R M} [hp : IsHomRightSubmodule R A p] {m : M} (hm : m ∈ p)
    (a : A) : hsmulRight R m a ∈ p := hp.hsmulRight_mem' hm a

/-- The kernel of a right `A`-Hom-linear map is a right `A`-Hom-submodule. -/
theorem isHomRightSubmodule_ker {f : M →ₗ[R] N} (hf : IsHomRightLinear R A f) :
    IsHomRightSubmodule R A (LinearMap.ker f) where
  toIsHomSubmodule := isHomSubmodule_ker hf.isHomMap
  hsmulRight_mem' m hm a := by
    rw [LinearMap.mem_ker, hf.map_hsmulRight, LinearMap.mem_ker.mp hm, zero_hsmulRight]

/-- Quotient right `A`-Hom-module structure on `M ⧸ p` for a right `A`-Hom-submodule `p`. -/
instance instHomRightModuleQuotient (p : Submodule R M) [IsHomRightSubmodule R A p] :
    HomRightModule R A (M ⧸ p) where
  hract := TensorProduct.lift <| p.liftQ
    { toFun := fun m ↦ p.mkQ.comp ((TensorProduct.curry (hract (R := R))) m)
      map_add' := fun _ _ ↦ by ext a; simp
      map_smul' := fun _ _ ↦ by ext a; simp }
    fun m hm ↦ by
      ext a
      simpa only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        Submodule.mkQ_apply, TensorProduct.curry_apply, hract_tmul, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero] using hsmulRight_mem (R := R) hm a
  hract_twist x a := by
    induction x using Submodule.Quotient.induction_on with | _ m =>
    change Submodule.Quotient.mk (hsmulRight R (twist (R := R) m) (twist (R := R) a)) =
      Submodule.Quotient.mk (twist (R := R) (hsmulRight R m a))
    rw [twist_hsmulRight]
  hom_hract_mul x a b := by
    induction x using Submodule.Quotient.induction_on with | _ m =>
    change Submodule.Quotient.mk (hsmulRight R (twist (R := R) m) (hmul R a b)) =
      Submodule.Quotient.mk (hsmulRight R (hsmulRight R m a) (twist (R := R) b))
    rw [twist_hsmulRight_hmul]
  hract_one x := by
    induction x using Submodule.Quotient.induction_on with | _ m =>
    change Submodule.Quotient.mk (hsmulRight R m (one (R := R))) =
      Submodule.Quotient.mk (twist (R := R) m)
    rw [hsmulRight_one]

@[simp] theorem hsmulRight_mk (p : Submodule R M) [IsHomRightSubmodule R A p] (m : M) (a : A) :
    hsmulRight R (Submodule.Quotient.mk (p := p) m) a =
      Submodule.Quotient.mk (hsmulRight R m a) := by rfl

/-- The quotient projection `p.mkQ` is right `A`-Hom-linear for a right `A`-Hom-submodule `p`. -/
theorem isHomRightLinear_mkQ (p : Submodule R M) [IsHomRightSubmodule R A p] :
    IsHomRightLinear R A p.mkQ := ⟨isHomMap_mkQ p, fun _ _ ↦ rfl⟩

end RightSubmodulesAndQuotients

section SubbimodulesAndQuotients

variable {R A B M N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]
  [AddCommGroup M] [Module R M] [HomModule R M] [HomBimodule R A B M]
  [AddCommGroup N] [Module R N] [HomModule R N] [HomBimodule R A B N]

/-- Projection from `IsHomSubbimodule R A B p` to `IsHomRightSubmodule R B p`. -/
theorem IsHomSubbimodule.toIsHomRightSubmodule {p : Submodule R M}
    (hp : IsHomSubbimodule R A B p) : IsHomRightSubmodule R B p :=
  { toIsHomSubmodule := hp.toIsHomSubmodule, hsmulRight_mem' := hp.hsmulRight_mem' }

theorem isHomSubbimodule_iff (p : Submodule R M) :
    IsHomSubbimodule R A B p ↔
      IsHomSubmodule R p ∧ (∀ (a : A), ∀ m ∈ p, hsmulLeft R a m ∈ p) ∧
        ∀ m ∈ p, ∀ (b : B), hsmulRight R m b ∈ p :=
  ⟨fun h ↦ ⟨h.toIsHomSubmodule, fun a _ hm ↦ h.hsmulLeft_mem' a hm,
      fun _ hm b ↦ h.hsmulRight_mem' hm b⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦
      { toIsHomSubmodule := h₁
        hsmulLeft_mem' := fun a _ hm ↦ h₂ a _ hm
        hsmulRight_mem' := fun _ hm b ↦ h₃ _ hm b }⟩

/-- The kernel of an `(A, B)`-Hom-bilinear map is an `(A, B)`-Hom-subbimodule. -/
theorem isHomSubbimodule_ker {f : M →ₗ[R] N} (hf : IsHomBilinear R A B f) :
    IsHomSubbimodule R A B (LinearMap.ker f) where
  toIsHomLeftSubmodule := isHomLeftSubmodule_ker hf.isHomLeftLinear
  hsmulRight_mem' := (isHomRightSubmodule_ker hf.isHomRightLinear).hsmulRight_mem'

/-- Quotient `(A, B)`-Hom-bimodule structure on `M ⧸ p` for an `(A, B)`-Hom-subbimodule `p`. -/
instance instHomBimoduleQuotient (p : Submodule R M) [hp : IsHomSubbimodule R A B p] :
    HomBimodule R A B (M ⧸ p) where
  toHomRightModule :=
    have := hp.toIsHomRightSubmodule
    instHomRightModuleQuotient p
  hsmul_assoc a x b := by
    have := hp.toIsHomRightSubmodule
    induction x using Submodule.Quotient.induction_on with | _ m =>
    change Submodule.Quotient.mk (hsmulLeft R (twist (R := R) a) (hsmulRight R m b)) =
      Submodule.Quotient.mk (hsmulRight R (hsmulLeft R a m) (twist (R := R) b))
    rw [hsmul_assoc_apply]

/-- The quotient projection `p.mkQ` is `(A, B)`-Hom-bilinear for an `(A, B)`-Hom-subbimodule
`p`. -/
theorem isHomBilinear_mkQ (p : Submodule R M) [IsHomSubbimodule R A B p] :
    IsHomBilinear R A B p.mkQ := ⟨isHomMap_mkQ p, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end SubbimodulesAndQuotients

section SelfInstances

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Regular left `A`-Hom-module structure on a monoidal Hom-algebra `A`. -/
instance instHomLeftModuleSelf : HomLeftModule R A A where
  hlact := mul (R := R)
  hlact_twist a m := MonoidalHomAlgebra.mul_twist a m
  hom_mul_hlact a b m := (MonoidalHomAlgebra.hom_assoc a b m).symm
  one_hlact m := MonoidalHomAlgebra.one_mul m

@[simp] theorem hsmulLeft_self (a b : A) : hsmulLeft R a b = hmul R a b := by rfl

/-- Regular right `A`-Hom-module structure on a monoidal Hom-algebra `A`. -/
instance instHomRightModuleSelf : HomRightModule R A A where
  hract := mul (R := R)
  hract_twist m a := MonoidalHomAlgebra.mul_twist m a
  hom_hract_mul m a b := MonoidalHomAlgebra.hom_assoc m a b
  hract_one m := MonoidalHomAlgebra.mul_one m

@[simp] theorem hsmulRight_self (a b : A) : hsmulRight R a b = hmul R a b := by rfl

/-- Regular `(A, A)`-Hom-bimodule structure on a monoidal Hom-algebra `A`. -/
instance instHomBimoduleSelf : HomBimodule R A A A where
  hsmul_assoc a m b := by simp [hom_assoc]

end SelfInstances

section TensorProductInstances

/-- External tensor product of left Hom-modules `M₁` over `A₁` and `M₂` over `A₂` as a left
`(A₁ ⊗[R] A₂)`-Hom-module. -/
instance instHomLeftModuleTensorProduct {R A₁ A₂ M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup A₁] [Module R A₁] [MonoidalHomAlgebra R A₁]
    [AddCommGroup A₂] [Module R A₂] [MonoidalHomAlgebra R A₂]
    [AddCommGroup M₁] [Module R M₁] [HomModule R M₁] [HomLeftModule R A₁ M₁]
    [AddCommGroup M₂] [Module R M₂] [HomModule R M₂] [HomLeftModule R A₂ M₂] :
    HomLeftModule R (A₁ ⊗[R] A₂) (M₁ ⊗[R] M₂) where
  hlact := (TensorProduct.map (hlact (R := R)) (hlact (R := R))).comp
    (TensorProduct.tensorTensorTensorComm R A₁ A₂ M₁ M₂).toLinearMap
  hlact_twist x y := by
    let f := (TensorProduct.map (hlact (R := R) (A := A₁) (M := M₁))
      (hlact (R := R) (A := A₂) (M := M₂))).comp
      (TensorProduct.tensorTensorTensorComm R A₁ A₂ M₁ M₂).toLinearMap
    change f (twist (R := R) x ⊗ₜ[R] twist (R := R) y) = twist (R := R) (f (x ⊗ₜ[R] y))
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul m₁ m₂ => simp [f]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add,
          hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add,
        hx₁, hx₂]
  hom_mul_hlact x y z := by
    let f := (TensorProduct.map (hlact (R := R) (A := A₁) (M := M₁))
      (hlact (R := R) (A := A₂) (M := M₂))).comp
      (TensorProduct.tensorTensorTensorComm R A₁ A₂ M₁ M₂).toLinearMap
    change f (hmul R x y ⊗ₜ[R] twist (R := R) z) = f (twist (R := R) x ⊗ₜ[R] f (y ⊗ₜ[R] z))
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        induction z using TensorProduct.inductionOn with
        | tmul m₁ m₂ => simp [f, hmul_hsmulLeft_twist]
        | add z₁ z₂ hz₁ hz₂ =>
          rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add,
            TensorProduct.tmul_add, map_add, hz₁, hz₂]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [hmul_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add,
          TensorProduct.tmul_add, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [add_hmul, TensorProduct.add_tmul, map_add, map_add, TensorProduct.add_tmul, map_add,
        hx₁, hx₂]
  one_hlact z := by
    let f := (TensorProduct.map (hlact (R := R) (A := A₁) (M := M₁))
      (hlact (R := R) (A := A₂) (M := M₂))).comp
      (TensorProduct.tensorTensorTensorComm R A₁ A₂ M₁ M₂).toLinearMap
    change f (one (R := R) ⊗ₜ[R] z) = twist (R := R) z
    induction z using TensorProduct.inductionOn with
    | tmul m₁ m₂ => simp [f]
    | add z₁ z₂ hz₁ hz₂ => rw [TensorProduct.tmul_add, map_add, map_add, hz₁, hz₂]

@[simp] theorem hsmulLeft_tmul {R A₁ A₂ M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup A₁] [Module R A₁] [MonoidalHomAlgebra R A₁]
    [AddCommGroup A₂] [Module R A₂] [MonoidalHomAlgebra R A₂]
    [AddCommGroup M₁] [Module R M₁] [HomModule R M₁] [HomLeftModule R A₁ M₁]
    [AddCommGroup M₂] [Module R M₂] [HomModule R M₂] [HomLeftModule R A₂ M₂]
    (a₁ : A₁) (a₂ : A₂) (m₁ : M₁) (m₂ : M₂) :
    hsmulLeft R (a₁ ⊗ₜ[R] a₂) (m₁ ⊗ₜ[R] m₂) = hsmulLeft R a₁ m₁ ⊗ₜ[R] hsmulLeft R a₂ m₂ := by rfl

/-- External tensor product of right Hom-modules `M₁` over `B₁` and `M₂` over `B₂` as a right
`(B₁ ⊗[R] B₂)`-Hom-module. -/
instance instHomRightModuleTensorProduct {R B₁ B₂ M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup B₁] [Module R B₁] [MonoidalHomAlgebra R B₁]
    [AddCommGroup B₂] [Module R B₂] [MonoidalHomAlgebra R B₂]
    [AddCommGroup M₁] [Module R M₁] [HomModule R M₁] [HomRightModule R B₁ M₁]
    [AddCommGroup M₂] [Module R M₂] [HomModule R M₂] [HomRightModule R B₂ M₂] :
    HomRightModule R (B₁ ⊗[R] B₂) (M₁ ⊗[R] M₂) where
  hract := (TensorProduct.map (hract (R := R)) (hract (R := R))).comp
    (TensorProduct.tensorTensorTensorComm R M₁ M₂ B₁ B₂).toLinearMap
  hract_twist x y := by
    let f := (TensorProduct.map (hract (R := R) (A := B₁) (M := M₁))
      (hract (R := R) (A := B₂) (M := M₂))).comp
      (TensorProduct.tensorTensorTensorComm R M₁ M₂ B₁ B₂).toLinearMap
    change f (twist (R := R) x ⊗ₜ[R] twist (R := R) y) = twist (R := R) (f (x ⊗ₜ[R] y))
    induction x using TensorProduct.inductionOn with
    | tmul m₁ m₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp [f]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add,
          hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add,
        hx₁, hx₂]
  hom_hract_mul x y z := by
    let f := (TensorProduct.map (hract (R := R) (A := B₁) (M := M₁))
      (hract (R := R) (A := B₂) (M := M₂))).comp
      (TensorProduct.tensorTensorTensorComm R M₁ M₂ B₁ B₂).toLinearMap
    change f (twist (R := R) x ⊗ₜ[R] hmul R y z) = f (f (x ⊗ₜ[R] y) ⊗ₜ[R] twist (R := R) z)
    induction x using TensorProduct.inductionOn with
    | tmul m₁ m₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        induction z using TensorProduct.inductionOn with
        | tmul b₁ b₂ => simp [f, twist_hsmulRight_hmul]
        | add z₁ z₂ hz₁ hz₂ =>
          rw [hmul_add, TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, map_add,
            hz₁, hz₂]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [add_hmul, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add,
          TensorProduct.add_tmul, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add,
        TensorProduct.add_tmul, map_add, hx₁, hx₂]
  hract_one x := by
    let f := (TensorProduct.map (hract (R := R) (A := B₁) (M := M₁))
      (hract (R := R) (A := B₂) (M := M₂))).comp
      (TensorProduct.tensorTensorTensorComm R M₁ M₂ B₁ B₂).toLinearMap
    change f (x ⊗ₜ[R] one (R := R)) = twist (R := R) x
    induction x using TensorProduct.inductionOn with
    | tmul m₁ m₂ => simp [f]
    | add x₁ x₂ hx₁ hx₂ => rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]

@[simp] theorem hsmulRight_tmul {R B₁ B₂ M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup B₁] [Module R B₁] [MonoidalHomAlgebra R B₁]
    [AddCommGroup B₂] [Module R B₂] [MonoidalHomAlgebra R B₂]
    [AddCommGroup M₁] [Module R M₁] [HomModule R M₁] [HomRightModule R B₁ M₁]
    [AddCommGroup M₂] [Module R M₂] [HomModule R M₂] [HomRightModule R B₂ M₂]
    (m₁ : M₁) (m₂ : M₂) (b₁ : B₁) (b₂ : B₂) :
    hsmulRight R (m₁ ⊗ₜ[R] m₂) (b₁ ⊗ₜ[R] b₂) = hsmulRight R m₁ b₁ ⊗ₜ[R] hsmulRight R m₂ b₂ := by
  rfl

/-- External tensor product of Hom-bimodules `M₁` and `M₂` as an
`(A₁ ⊗[R] A₂, B₁ ⊗[R] B₂)`-Hom-bimodule. -/
instance instHomBimoduleTensorProduct {R A₁ A₂ B₁ B₂ M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup A₁] [Module R A₁] [MonoidalHomAlgebra R A₁]
    [AddCommGroup A₂] [Module R A₂] [MonoidalHomAlgebra R A₂]
    [AddCommGroup B₁] [Module R B₁] [MonoidalHomAlgebra R B₁]
    [AddCommGroup B₂] [Module R B₂] [MonoidalHomAlgebra R B₂]
    [AddCommGroup M₁] [Module R M₁] [HomModule R M₁] [HomBimodule R A₁ B₁ M₁]
    [AddCommGroup M₂] [Module R M₂] [HomModule R M₂] [HomBimodule R A₂ B₂ M₂] :
    HomBimodule R (A₁ ⊗[R] A₂) (B₁ ⊗[R] B₂) (M₁ ⊗[R] M₂) where
  hsmul_assoc x y z := by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul m₁ m₂ =>
        induction z using TensorProduct.inductionOn with
        | tmul b₁ b₂ => simp [hsmul_assoc_apply]
        | add z₁ z₂ hz₁ hz₂ =>
          rw [hsmulRight_add, hsmulLeft_add, map_add, hsmulRight_add, hz₁, hz₂]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [add_hsmulRight, hsmulLeft_add, hsmulLeft_add, add_hsmulRight, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, add_hsmulLeft, add_hsmulLeft, add_hsmulRight, hx₁, hx₂]

end TensorProductInstances


end MonoidalHom
