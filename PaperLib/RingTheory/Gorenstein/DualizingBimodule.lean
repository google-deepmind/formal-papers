module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.MatlisDuality.Basic
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange

import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The Dualizing Bimodule, Biduality, Base Change, and Coinduced Injective Dimension

Let `R` be a commutative ring and `A` an associative unital `R`-algebra. Building directly on the
canonical carrier `TauCeti.MatlisDual R F A` (`Hom_R(A, F)` with its left `A`-action
`(a • f) x = f (x * a)`, right `Aᵐᵒᵖ`-action `(op b • f) x = f (b * x)`, and compatible `R`-scalar
towers), this module develops the bimodule, adjunction, biduality, endomorphism, scalar-extension,
and homological theory of the relative dualizing bimodule `ω_{A/R} = Hom_R(A, R)`
(`TauCeti.MatlisDual R R A`).

## Main declarations

- `TauCeti.MatlisDual.instSMulCommClassOp`, `TauCeti.MatlisDual.ringEquivSelf`,
  `TauCeti.MatlisDual.exists_smul_ne_op_smul_matrix`: `(A, A)`-bimodule compatibility, evaluation
  at `1` on `MatlisDual R ω R`, and `2 × 2` matrix noncommutativity witness.
- `TauCeti.MatlisDual.homAdjEquiv`, `TauCeti.MatlisDual.piEquiv`,
  `TauCeti.MatlisDual.endLeftEquivDoubleDual`, `TauCeti.MatlisDual.endRightEquivDoubleDual`,
  `TauCeti.MatlisDual.endLeftEquiv`, `TauCeti.MatlisDual.endRightEquiv`: tensor–Hom adjunction,
  product compatibility, and biduality endomorphism identifications via `Module.evalEquiv`.
- `Algebra.dualizingBaseChangeHom`, `Algebra.dualizingBaseChangeEquiv`,
  `Algebra.dualizingBaseChangeLeftEquiv`, `Algebra.dualizingBaseChangeRightEquiv`,
  `Algebra.dualizingFibreBaseChangeEquiv`, `Algebra.dualizingFibreBaseChangeLeftEquiv`,
  `Algebra.dualizingFibreBaseChangeRightEquiv`: scalar-extension and fibrewise bimodule base change
  of `ω_{A/R}` via `TauCeti.Module.Dual.baseChangeEvaluationEquiv`.
- `TauCeti.MatlisDual.postcomp`, `TauCeti.MatlisDual.postcompOp`,
  `TauCeti.MatlisDual.hasInjectiveDimensionLE`, `TauCeti.MatlisDual.hasInjectiveDimensionLE_op`:
  covariant postcomposition and left/right coinduced injective dimension bounds.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory Abelian MulOpposite TauCeti TauCeti.MatlisDual

/-! ### Bimodule Actions, Self-Ring Identification, and Matrix Witness -/

namespace TauCeti.MatlisDual

section BimoduleActions

variable {R : Type*} [CommRing R] {F : Type*} [AddCommGroup F] [Module R F]
  {A : Type*} [Ring A] [Algebra R A]

/-- On `MatlisDual R F A`, the left `A`-action acts by right multiplication on arguments:
`(a • f) x = f (x * a)`. -/
theorem smul_algebra_apply (a : A) (f : MatlisDual R F A) (x : A) :
    equivLinearMap R F A (a • f) x = equivLinearMap R F A f (x * a) := by
  rw [MatlisDual.smul_apply, op_smul_eq_mul]

/-- On `MatlisDual R F A`, the right `A`-action (`Aᵐᵒᵖ`) acts by left multiplication on arguments:
`(op b • f) x = f (b * x)`. -/
@[grind =] theorem smul_op_algebra_apply (b : A) (f : MatlisDual R F A) (x : A) :
    equivLinearMap R F A (op b • f) x = equivLinearMap R F A f (b * x) := by
  rw [MatlisDual.smul_op_apply, unop_op, smul_eq_mul]

/-- Associativity of multiplication in `A` makes the left `A`-action and right `Aᵐᵒᵖ`-action on
`MatlisDual R F A` commute: `a • (b • f) = b • (a • f)`. -/
instance instSMulCommClassOp : SMulCommClass A Aᵐᵒᵖ (MatlisDual R F A) where
  smul_comm a b f := by
    ext x; rw [smul_algebra_apply, smul_op_apply, smul_op_apply, smul_algebra_apply,
      smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Symmetric commutativity of the right `Aᵐᵒᵖ`-action and left `A`-action on `MatlisDual R F A`. -/
instance instSMulCommClassOpSymm : SMulCommClass Aᵐᵒᵖ A (MatlisDual R F A) :=
  SMulCommClass.symm A Aᵐᵒᵖ (MatlisDual R F A)

variable (R F A) in
/-- Bundled `R`-linear left `A`-action homomorphism
`A →ₗ[R] (MatlisDual R F A →ₗ[R] MatlisDual R F A)` sending `a` to `f ↦ a • f`. -/
def leftActionLinear : A →ₗ[R] (MatlisDual R F A →ₗ[R] MatlisDual R F A) where
  toFun a := { toFun f := a • f, map_add' := smul_add a, map_smul' r f := smul_comm a r f }
  map_add' a₁ a₂ := by ext f x; simp [mul_add]
  map_smul' r a := by ext f x; simp

/-- Evaluation of `leftActionLinear R F A` on `a : A` and `f : MatlisDual R F A`. -/
@[simp, grind =] theorem leftActionLinear_apply (a : A) (f : MatlisDual R F A) :
    leftActionLinear R F A a f = a • f := rfl

variable (R F A) in
/-- Bundled `R`-linear right `Aᵐᵒᵖ`-action homomorphism
`Aᵐᵒᵖ →ₗ[R] (MatlisDual R F A →ₗ[R] MatlisDual R F A)` sending `b` to `f ↦ b • f`. -/
def rightActionLinear : Aᵐᵒᵖ →ₗ[R] (MatlisDual R F A →ₗ[R] MatlisDual R F A) where
  toFun b := { toFun f := b • f, map_add' := smul_add b, map_smul' r f := smul_comm b r f }
  map_add' b₁ b₂ := by ext f x; simp [add_smul]
  map_smul' r b := by ext f x; simp [smul_assoc]

/-- Evaluation of `rightActionLinear R F A` on `b : Aᵐᵒᵖ` and `f : MatlisDual R F A`. -/
@[simp, grind =] theorem rightActionLinear_apply (b : Aᵐᵒᵖ) (f : MatlisDual R F A) :
    rightActionLinear R F A b f = b • f := rfl
end BimoduleActions

section SelfRing
variable {R ω : Type*} [CommRing R] [AddCommGroup ω] [Module R ω]

/-- On `MatlisDual R ω R`, the base `R`-action agrees with precomposition by right multiplication:
`(r • f) x = f (x * r)`. -/
theorem smul_self_apply (r : R) (f : MatlisDual R ω R) (x : R) :
    equivLinearMap R ω R (r • f) x = equivLinearMap R ω R f (x * r) := by
  rw [map_smul, LinearMap.smul_apply, ← (equivLinearMap R ω R f).map_smul, smul_eq_mul, mul_comm]

/-- On `MatlisDual R ω R`, the right `Rᵐᵒᵖ`-action coincides with the base `R`-action:
`op r • f = r • f`. -/
theorem op_smul_self_eq_smul (r : R) (f : MatlisDual R ω R) :
    op r • f = r • f := by
  ext x; rw [smul_op_algebra_apply, mul_comm r x, ← smul_self_apply]

variable (R ω) in
/-- Evaluation at `1 : R` identifies `MatlisDual R ω R` `R`-linearly with `ω`
(`u ↦ (r ↦ r • u)`). -/
def ringEquivSelf : MatlisDual R ω R ≃ₗ[R] ω :=
  (equivLinearMap R ω R).trans (LinearMap.ringLmapEquivSelf R R ω)

/-- Evaluation of `ringEquivSelf R ω` on `f : MatlisDual R ω R` returns `f 1`. -/
@[simp, grind =] theorem ringEquivSelf_apply (f : MatlisDual R ω R) :
    ringEquivSelf R ω f = equivLinearMap R ω R f 1 := by simp [ringEquivSelf]

/-- Evaluation of `(ringEquivSelf R ω).symm u` at `r : R` equals `r • u`. -/
@[simp, grind =] theorem ringEquivSelf_symm_apply (u : ω) (r : R) :
    equivLinearMap R ω R ((ringEquivSelf R ω).symm u) r = r • u := by simp [ringEquivSelf]

/-- `ringEquivSelf R ω` intertwines the left `R`-action with scalar multiplication on `ω`. -/
theorem ringEquivSelf_smul (a : R) (f : MatlisDual R ω R) :
    ringEquivSelf R ω (a • f) = a • ringEquivSelf R ω f :=
  map_smul (ringEquivSelf R ω) a f

/-- `ringEquivSelf R ω` intertwines the right `Rᵐᵒᵖ`-action with scalar multiplication on `ω`. -/
theorem ringEquivSelf_op_smul (b : R) (f : MatlisDual R ω R) :
    ringEquivSelf R ω (op b • f) = b • ringEquivSelf R ω f := by
  rw [op_smul_self_eq_smul, ringEquivSelf_smul]
end SelfRing

section MatrixWitness

/-- Over any nontrivial commutative ring `R`, the left and right `M₂(R)`-actions on the dualizing
bimodule `MatlisDual R R (Matrix (Fin 2) (Fin 2) R)` are distinct: there exist a matrix
`a : Matrix (Fin 2) (Fin 2) R` and a functional `f` with `a • f ≠ op a • f`. -/
theorem exists_smul_ne_op_smul_matrix (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (a : Matrix (Fin 2) (Fin 2) R) (f : MatlisDual R R (Matrix (Fin 2) (Fin 2) R)),
      a • f ≠ op a • f := by
  let f₀ : Module.Dual R (Matrix (Fin 2) (Fin 2) R) :=
    { toFun X := X 0 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hf₀ (X : Matrix (Fin 2) (Fin 2) R) : f₀ X = X 0 0 := rfl
  refine ⟨Matrix.single 0 1 1, (equivLinearMap R R _).symm f₀, fun h ↦ ?_⟩
  have hx := congrArg (fun g : MatlisDual R R _ ↦ equivLinearMap R R _ g (Matrix.single 1 0 1)) h
  simp [hf₀] at hx
end MatrixWitness

/-! ### Tensor–Hom Adjunction and Product Compatibility -/

section AdjunctionAndPi

variable (R : Type*) [CommRing R] (F : Type*) [AddCommGroup F] [Module R F]
  (A : Type*) [Ring A] [Algebra R A]

section HomAdj

variable (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Tensor–Hom adjunction `(M →ₗ[A] MatlisDual R F A) ≃ₗ[R] (M →ₗ[R] F)` sending a left `A`-linear
map `φ` to `m ↦ φ m 1`, with inverse sending `ψ : M →ₗ[R] F` to `m ↦ (a ↦ ψ (a • m))`. -/
def homAdjEquiv : (M →ₗ[A] MatlisDual R F A) ≃ₗ[R] (M →ₗ[R] F) where
  toFun φ :=
    { toFun m := equivLinearMap R F A (φ m) 1
      map_add' _ _ := by simp
      map_smul' r m := by
        rw [← algebraMap_smul A r m, φ.map_smul, MatlisDual.smul_apply, op_smul_eq_mul, one_mul,
          Algebra.algebraMap_eq_smul_one, (equivLinearMap R F A (φ m)).map_smul, RingHom.id_apply] }
  invFun ψ :=
    { toFun m := (equivLinearMap R F A).symm
        { toFun a := ψ (a • m), map_add' _ _ := by rw [add_smul, ψ.map_add]
          map_smul' r a := by rw [smul_assoc, ψ.map_smul, RingHom.id_apply] }
      map_add' _ _ := by ext a; simp [smul_add]
      map_smul' a m := by ext x; simp [mul_smul] }
  left_inv φ := by
    ext m x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    rw [φ.map_smul, MatlisDual.smul_apply, op_smul_eq_mul, one_mul]
  right_inv ψ := by ext m; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Evaluation of `homAdjEquiv R F A M` on a left `A`-linear map `φ` and `m : M`. -/
@[simp, grind =] theorem homAdjEquiv_apply (φ : M →ₗ[A] MatlisDual R F A) (m : M) :
    homAdjEquiv R F A M φ m = equivLinearMap R F A (φ m) 1 := rfl

/-- Evaluation of `(homAdjEquiv R F A M).symm ψ m` at `a : A` equals `ψ (a • m)`. -/
@[simp, grind =] theorem homAdjEquiv_symm_apply (ψ : M →ₗ[R] F) (m : M) (a : A) :
    equivLinearMap R F A ((homAdjEquiv R F A M).symm ψ m) a = ψ (a • m) := by simp [homAdjEquiv]
end HomAdj

/-- Coordinate projection identifies `MatlisDual R (ι → F) A` left `A`-linearly with the product
`ι → MatlisDual R F A`. -/
def piEquiv (ι : Type*) :
    MatlisDual R (ι → F) A ≃ₗ[A] (ι → MatlisDual R F A) where
  toFun g j := (equivLinearMap R F A).symm ((LinearMap.proj j).comp (equivLinearMap R (ι → F) A g))
  invFun f := (equivLinearMap R (ι → F) A).symm (LinearMap.pi fun j ↦ equivLinearMap R F A (f j))
  left_inv g := by ext x j; simp
  right_inv f := by ext j x; simp
  map_add' g₁ g₂ := by ext j x; simp
  map_smul' a g := by ext j x; simp

/-- Evaluation of `piEquiv R F A ι g j` at `x : A` equals `(g x) j`. -/
@[simp, grind =] theorem piEquiv_apply (ι : Type*) (g : MatlisDual R (ι → F) A) (j : ι) (x : A) :
    equivLinearMap R F A (piEquiv R F A ι g j) x = equivLinearMap R (ι → F) A g x j := by
  simp [piEquiv]

/-- Evaluation of `(piEquiv R F A ι).symm f` at `x : A` and coordinate `j : ι` equals `f j x`. -/
@[simp, grind =] theorem piEquiv_symm_apply (ι : Type*) (f : ι → MatlisDual R F A) (x : A) (j : ι) :
    equivLinearMap R (ι → F) A ((piEquiv R F A ι).symm f) x j = equivLinearMap R F A (f j) x := by
  simp [piEquiv]
end AdjunctionAndPi

end TauCeti.MatlisDual

/-! ### Biduality and Endomorphism Identifications -/

namespace TauCeti.MatlisDual

section Endomorphisms

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Evaluation at `1 : A` identifies left `A`-linear endomorphisms of the dualizing bimodule
`MatlisDual R R A` with the double dual `Module.Dual R (Module.Dual R A)`. -/
def endLeftEquivDoubleDual :
    (MatlisDual R R A →ₗ[A] MatlisDual R R A) ≃ₗ[R] Module.Dual R (Module.Dual R A) where
  toFun Φ :=
    { toFun f := equivLinearMap R R A (Φ ((equivLinearMap R R A).symm f)) 1
      map_add' _ _ := by simp
      map_smul' r f := by
        rw [map_smul, ← algebraMap_smul A r, Φ.map_smul, MatlisDual.smul_apply, op_smul_eq_mul,
          one_mul, Algebra.algebraMap_eq_smul_one, map_smul, RingHom.id_apply] }
  invFun L :=
    { toFun f := (equivLinearMap R R A).symm
        { toFun x := L (equivLinearMap R R A (x • f))
          map_add' _ _ := by rw [add_smul, map_add, L.map_add]
          map_smul' r x := by rw [smul_assoc, map_smul, L.map_smul, RingHom.id_apply] }
      map_add' _ _ := by ext x; simp [smul_add]
      map_smul' a f := by ext x; simp [mul_smul] }
  left_inv Φ := by
    ext f x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
    rw [Φ.map_smul, MatlisDual.smul_apply, op_smul_eq_mul, one_mul]
  right_inv L := by ext f; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Evaluation of `endLeftEquivDoubleDual R A Φ` on a dual functional `f : Module.Dual R A`. -/
@[simp, grind =] theorem endLeftEquivDoubleDual_apply (Φ : MatlisDual R R A →ₗ[A] MatlisDual R R A)
    (f : Module.Dual R A) :
    endLeftEquivDoubleDual R A Φ f =
      equivLinearMap R R A (Φ ((equivLinearMap R R A).symm f)) 1 := rfl

/-- Evaluation of `(endLeftEquivDoubleDual R A).symm L f` at `x : A` equals `L (x • f)`. -/
@[simp, grind =] theorem endLeftEquivDoubleDual_symm_apply (L : Module.Dual R (Module.Dual R A))
    (f : MatlisDual R R A) (x : A) :
    equivLinearMap R R A ((endLeftEquivDoubleDual R A).symm L f) x =
      L (equivLinearMap R R A (x • f)) := by simp [endLeftEquivDoubleDual]

/-- Evaluation at `1 : A` identifies right `A`-linear (`Aᵐᵒᵖ`-linear) endomorphisms of the
dualizing bimodule `MatlisDual R R A` with the double dual `Module.Dual R (Module.Dual R A)`. -/
def endRightEquivDoubleDual :
    (MatlisDual R R A →ₗ[Aᵐᵒᵖ] MatlisDual R R A) ≃ₗ[R] Module.Dual R (Module.Dual R A) where
  toFun Φ :=
    { toFun f := equivLinearMap R R A (Φ ((equivLinearMap R R A).symm f)) 1
      map_add' _ _ := by simp
      map_smul' r f := by
        rw [map_smul, ← algebraMap_smul Aᵐᵒᵖ r, Φ.map_smul, MatlisDual.smul_op_apply,
          MulOpposite.algebraMap_apply, unop_op, smul_eq_mul, mul_one,
          Algebra.algebraMap_eq_smul_one, map_smul, RingHom.id_apply] }
  invFun L :=
    { toFun f := (equivLinearMap R R A).symm
        { toFun x := L (equivLinearMap R R A (op x • f))
          map_add' _ _ := by rw [MulOpposite.op_add, add_smul, map_add, L.map_add]
          map_smul' r x := by
            rw [MulOpposite.op_smul, smul_assoc, map_smul, L.map_smul, RingHom.id_apply] }
      map_add' _ _ := by ext x; simp [smul_add]
      map_smul' b f := by
        ext x; simp only [MatlisDual.smul_op_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.apply_symm_apply, RingHom.id_apply, smul_eq_mul]
        rw [MulOpposite.op_mul, op_unop, mul_smul] }
  left_inv Φ := by
    ext f x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
    rw [Φ.map_smul, MatlisDual.smul_op_apply, unop_op, smul_eq_mul, mul_one]
  right_inv L := by ext f; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Evaluation of `endRightEquivDoubleDual R A Φ` on a dual functional `f : Module.Dual R A`. -/
@[simp, grind =] theorem endRightEquivDoubleDual_apply
    (Φ : MatlisDual R R A →ₗ[Aᵐᵒᵖ] MatlisDual R R A)
    (f : Module.Dual R A) :
    endRightEquivDoubleDual R A Φ f =
      equivLinearMap R R A (Φ ((equivLinearMap R R A).symm f)) 1 := rfl

/-- Evaluation of `(endRightEquivDoubleDual R A).symm L f` at `x : A` equals `L (op x • f)`. -/
@[simp, grind =] theorem endRightEquivDoubleDual_symm_apply (L : Module.Dual R (Module.Dual R A))
    (f : MatlisDual R R A) (x : A) :
    equivLinearMap R R A ((endRightEquivDoubleDual R A).symm L f) x =
      L (equivLinearMap R R A (op x • f)) := by simp [endRightEquivDoubleDual]

variable [Module.Finite R A] [Module.Projective R A]

/-- Canonical `R`-linear isomorphism `A ≃ₗ[R] (MatlisDual R R A →ₗ[A] MatlisDual R R A)` for a
finite projective `R`-algebra `A`, sending `a` to right multiplication `f ↦ op a • f`. -/
noncomputable def endLeftEquiv : A ≃ₗ[R] (MatlisDual R R A →ₗ[A] MatlisDual R R A) :=
  (Module.evalEquiv R A).trans (endLeftEquivDoubleDual R A).symm

/-- Action of `endLeftEquiv R A a` on `f : MatlisDual R R A` equals `op a • f`. -/
@[simp, grind =] theorem endLeftEquiv_apply (a : A) (f : MatlisDual R R A) :
    endLeftEquiv R A a f = op a • f := by ext x; simp [endLeftEquiv]

/-- Evaluation of a dual functional `f` at `(endLeftEquiv R A).symm Φ` recovers `(Φ f) 1`. -/
@[simp, grind =] theorem apply_endLeftEquiv_symm_apply
    (Φ : MatlisDual R R A →ₗ[A] MatlisDual R R A) (f : MatlisDual R R A) :
    equivLinearMap R R A f ((endLeftEquiv R A).symm Φ) = equivLinearMap R R A (Φ f) 1 := by
  simp [endLeftEquiv]

/-- `endLeftEquiv R A` sends `1 : A` to the identity left `A`-linear endomorphism. -/
@[simp, grind =] theorem endLeftEquiv_one : endLeftEquiv R A 1 = LinearMap.id := by ext f x; simp

/-- `endLeftEquiv R A` reverses multiplication: `a * b` acts by `(endLeftEquiv R A b)` composed
with `(endLeftEquiv R A a)`. -/
theorem endLeftEquiv_mul (a b : A) :
    endLeftEquiv R A (a * b) = (endLeftEquiv R A b).comp (endLeftEquiv R A a) := by
  ext f x; simp [mul_assoc]

/-- Canonical `R`-linear isomorphism `A ≃ₗ[R] (MatlisDual R R A →ₗ[Aᵐᵒᵖ] MatlisDual R R A)` for a
finite projective `R`-algebra `A`, sending `a` to left multiplication `f ↦ a • f`. -/
noncomputable def endRightEquiv : A ≃ₗ[R] (MatlisDual R R A →ₗ[Aᵐᵒᵖ] MatlisDual R R A) :=
  (Module.evalEquiv R A).trans (endRightEquivDoubleDual R A).symm

/-- Action of `endRightEquiv R A a` on `f : MatlisDual R R A` equals `a • f`. -/
@[simp, grind =] theorem endRightEquiv_apply (a : A) (f : MatlisDual R R A) :
    endRightEquiv R A a f = a • f := by ext x; simp [endRightEquiv]

/-- Evaluation of a dual functional `f` at `(endRightEquiv R A).symm Φ` recovers `(Φ f) 1`. -/
@[simp, grind =] theorem apply_endRightEquiv_symm_apply
    (Φ : MatlisDual R R A →ₗ[Aᵐᵒᵖ] MatlisDual R R A) (f : MatlisDual R R A) :
    equivLinearMap R R A f ((endRightEquiv R A).symm Φ) = equivLinearMap R R A (Φ f) 1 := by
  simp [endRightEquiv]

/-- `endRightEquiv R A` sends `1 : A` to the identity `Aᵐᵒᵖ`-linear endomorphism. -/
@[simp, grind =] theorem endRightEquiv_one : endRightEquiv R A 1 = LinearMap.id := by ext f x; simp

/-- `endRightEquiv R A` preserves multiplication: `a * b` acts by `(endRightEquiv R A a)` composed
with `(endRightEquiv R A b)`. -/
theorem endRightEquiv_mul (a b : A) :
    endRightEquiv R A (a * b) = (endRightEquiv R A a).comp (endRightEquiv R A b) := by
  ext f x; simp [mul_assoc]
end Endomorphisms

end TauCeti.MatlisDual

/-! ### Scalar-Extension and Fibrewise Base Change -/

namespace Algebra

section BaseChange

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (S : Type*) [CommRing S] [Algebra R S]

/-- Canonical `S`-linear base-change homomorphism
`S ⊗[R] MatlisDual R R A →ₗ[S] MatlisDual S S (S ⊗[R] A)` sending `s₁ ⊗ f` to the `S`-linear
functional `s₂ ⊗ a ↦ (s₁ * s₂) * algebraMap R S (f a)`. -/
noncomputable def dualizingBaseChangeHom :
    S ⊗[R] MatlisDual R R A →ₗ[S] MatlisDual S S (S ⊗[R] A) :=
  (equivLinearMap S S (S ⊗[R] A)).symm.toLinearMap.comp
    ((TauCeti.Module.Dual.baseChangeEvaluation (R := R) (M := A) (A := S)).comp
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S)
        (equivLinearMap R R A).toLinearMap))

/-- Evaluation of `dualizingBaseChangeHom` on pure tensors `s₁ ⊗ f` and `s₂ ⊗ a`. -/
@[simp, grind =] theorem dualizingBaseChangeHom_tmul_apply
    (s₁ s₂ : S) (f : MatlisDual R R A) (a : A) :
    equivLinearMap S S (S ⊗[R] A) (dualizingBaseChangeHom S (s₁ ⊗ₜ[R] f)) (s₂ ⊗ₜ[R] a) =
      (s₁ * s₂) * algebraMap R S (equivLinearMap R R A f a) := by simp [dualizingBaseChangeHom]

/-- `dualizingBaseChangeHom` intertwines the left `(S ⊗[R] A)`-action:
`(s' ⊗ a') • Φ(s₁ ⊗ f) = Φ((s' * s₁) ⊗ (a' • f))`. -/
theorem dualizingBaseChangeHom_smul_left (s' s₁ : S) (a' : A) (f : MatlisDual R R A) :
    (s' ⊗ₜ[R] a') • dualizingBaseChangeHom S (s₁ ⊗ₜ[R] f) =
      dualizingBaseChangeHom S ((s' * s₁) ⊗ₜ[R] (a' • f)) := by
  refine (equivLinearMap S S (S ⊗[R] A)).injective <|
    TensorProduct.AlgebraTensorModule.ext fun s₂ y ↦ ?_
  rw [MatlisDual.smul_apply, op_smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
    dualizingBaseChangeHom_tmul_apply, dualizingBaseChangeHom_tmul_apply,
    MatlisDual.smul_apply, op_smul_eq_mul]; ring

/-- `dualizingBaseChangeHom` intertwines the right `(S ⊗[R] A)`-action (`(S ⊗[R] A)ᵐᵒᵖ`):
`op (s' ⊗ b') • Φ(s₁ ⊗ f) = Φ((s' * s₁) ⊗ (op b' • f))`. -/
theorem dualizingBaseChangeHom_smul_right (s' s₁ : S) (b' : A) (f : MatlisDual R R A) :
    op (s' ⊗ₜ[R] b') • dualizingBaseChangeHom S (s₁ ⊗ₜ[R] f) =
      dualizingBaseChangeHom S ((s' * s₁) ⊗ₜ[R] (op b' • f)) := by
  refine (equivLinearMap S S (S ⊗[R] A)).injective <|
    TensorProduct.AlgebraTensorModule.ext fun s₂ y ↦ ?_
  rw [MatlisDual.smul_op_apply, unop_op, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
    dualizingBaseChangeHom_tmul_apply, dualizingBaseChangeHom_tmul_apply,
    MatlisDual.smul_op_apply, unop_op, smul_eq_mul]; ring

/-- Fibrewise base-change homomorphism at `p : PrimeSpectrum R`:
`k(p) ⊗[R] MatlisDual R R A →ₗ[k(p)] MatlisDual k(p) k(p) (k(p) ⊗[R] A)`. -/
noncomputable def dualizingFibreBaseChangeHom (p : PrimeSpectrum R) :
    p.asIdeal.ResidueField ⊗[R] MatlisDual R R A →ₗ[p.asIdeal.ResidueField]
      MatlisDual p.asIdeal.ResidueField p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] A) :=
  dualizingBaseChangeHom p.asIdeal.ResidueField

/-- Evaluation of `dualizingFibreBaseChangeHom p` on pure tensors `s₁ ⊗ f` and `s₂ ⊗ a`. -/
@[simp, grind =] theorem dualizingFibreBaseChangeHom_tmul_apply (p : PrimeSpectrum R)
    (s₁ s₂ : p.asIdeal.ResidueField) (f : MatlisDual R R A) (a : A) :
    equivLinearMap p.asIdeal.ResidueField p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] A)
        (dualizingFibreBaseChangeHom p (s₁ ⊗ₜ[R] f)) (s₂ ⊗ₜ[R] a) =
      (s₁ * s₂) * algebraMap R p.asIdeal.ResidueField (equivLinearMap R R A f a) := by
  simp [dualizingFibreBaseChangeHom]

variable [Module.Finite R A] [Module.Projective R A]

/-- Base-change `S`-linear isomorphism `S ⊗[R] MatlisDual R R A ≃ₗ[S] MatlisDual S S (S ⊗[R] A)`
for a finitely generated projective `R`-algebra `A` and commutative `R`-algebra `S`. -/
noncomputable def dualizingBaseChangeEquiv :
    S ⊗[R] MatlisDual R R A ≃ₗ[S] MatlisDual S S (S ⊗[R] A) :=
  ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (equivLinearMap R R A)).trans
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (M := A) (A := S))).trans
    (equivLinearMap S S (S ⊗[R] A)).symm

/-- The underlying `S`-linear map of `dualizingBaseChangeEquiv S` is `dualizingBaseChangeHom S`. -/
@[simp, grind =] theorem dualizingBaseChangeEquiv_toLinearMap :
    (dualizingBaseChangeEquiv (R := R) (A := A) S).toLinearMap = dualizingBaseChangeHom S := by
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | tmul s₁ f =>
    apply (equivLinearMap S S (S ⊗[R] A)).injective
    apply TensorProduct.AlgebraTensorModule.ext; intro s₂ a
    simp [dualizingBaseChangeEquiv, dualizingBaseChangeHom]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- Pointwise agreement of `dualizingBaseChangeEquiv S` with `dualizingBaseChangeHom S`. -/
theorem dualizingBaseChangeEquiv_apply (x : S ⊗[R] MatlisDual R R A) :
    dualizingBaseChangeEquiv S x = dualizingBaseChangeHom S x :=
  LinearMap.congr_fun (dualizingBaseChangeEquiv_toLinearMap S) x

/-- Evaluation of `dualizingBaseChangeEquiv S` on pure tensors `s₁ ⊗ f` and `s₂ ⊗ a`. -/
@[simp, grind =] theorem dualizingBaseChangeEquiv_tmul_apply
    (s₁ s₂ : S) (f : MatlisDual R R A) (a : A) :
    equivLinearMap S S (S ⊗[R] A)
        (dualizingBaseChangeEquiv S (s₁ ⊗ₜ[R] f)) (s₂ ⊗ₜ[R] a) =
      (s₁ * s₂) * algebraMap R S (equivLinearMap R R A f a) := by
  simp [dualizingBaseChangeEquiv_apply]

/-- Right inverse identity for `dualizingBaseChangeHom S` and
`(dualizingBaseChangeEquiv S).symm`. -/
@[simp, grind =] theorem dualizingBaseChangeHom_dualizingBaseChangeEquiv_symm
    (g : MatlisDual S S (S ⊗[R] A)) :
    dualizingBaseChangeHom S ((dualizingBaseChangeEquiv S).symm g) = g := by
  rw [← dualizingBaseChangeEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Left inverse identity for `(dualizingBaseChangeEquiv S).symm` and `dualizingBaseChangeHom S`. -/
@[simp, grind =] theorem dualizingBaseChangeEquiv_symm_dualizingBaseChangeHom
    (x : S ⊗[R] MatlisDual R R A) :
    (dualizingBaseChangeEquiv S).symm (dualizingBaseChangeHom S x) = x := by
  rw [← dualizingBaseChangeEquiv_apply, LinearEquiv.symm_apply_apply]

/-- Fibrewise base-change `k(p)`-linear isomorphism at `p : PrimeSpectrum R` for a finitely
generated projective `R`-algebra `A`. -/
noncomputable def dualizingFibreBaseChangeEquiv (p : PrimeSpectrum R) :
    p.asIdeal.ResidueField ⊗[R] MatlisDual R R A ≃ₗ[p.asIdeal.ResidueField]
      MatlisDual p.asIdeal.ResidueField p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] A) :=
  dualizingBaseChangeEquiv p.asIdeal.ResidueField

/-- The underlying `k(p)`-linear map of `dualizingFibreBaseChangeEquiv p` is
`dualizingFibreBaseChangeHom p`. -/
@[simp, grind =] theorem dualizingFibreBaseChangeEquiv_toLinearMap (p : PrimeSpectrum R) :
    (dualizingFibreBaseChangeEquiv (A := A) p).toLinearMap = dualizingFibreBaseChangeHom p :=
  dualizingBaseChangeEquiv_toLinearMap p.asIdeal.ResidueField

/-- Evaluation of `dualizingFibreBaseChangeEquiv p` on pure tensors `s₁ ⊗ f` and `s₂ ⊗ a`. -/
@[simp, grind =] theorem dualizingFibreBaseChangeEquiv_tmul_apply (p : PrimeSpectrum R)
    (s₁ s₂ : p.asIdeal.ResidueField) (f : MatlisDual R R A) (a : A) :
    equivLinearMap p.asIdeal.ResidueField p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] A)
        (dualizingFibreBaseChangeEquiv p (s₁ ⊗ₜ[R] f)) (s₂ ⊗ₜ[R] a) =
      (s₁ * s₂) * algebraMap R p.asIdeal.ResidueField (equivLinearMap R R A f a) := by
  simp [dualizingFibreBaseChangeEquiv]

/-- Right inverse identity for `dualizingFibreBaseChangeHom p` and
`(dualizingFibreBaseChangeEquiv p).symm`. -/
@[simp, grind =] theorem dualizingFibreBaseChangeHom_dualizingFibreBaseChangeEquiv_symm
    (p : PrimeSpectrum R)
    (g : MatlisDual p.asIdeal.ResidueField p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] A)) :
    dualizingFibreBaseChangeHom p ((dualizingFibreBaseChangeEquiv p).symm g) = g :=
  dualizingBaseChangeHom_dualizingBaseChangeEquiv_symm p.asIdeal.ResidueField g
end BaseChange

section BimoduleBaseChange

attribute [local instance low]
  TauCeti.CentralBaseChange.module TauCeti.CentralBaseChange.rightModule

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Module.Finite R A]
  [Module.Projective R A]

/-- Left `(S ⊗[R] A)`-linear base-change isomorphism
`S ⊗[R] MatlisDual R R A ≃ₗ[S ⊗[R] A] MatlisDual S S (S ⊗[R] A)` for a finitely generated
projective `R`-algebra `A` and commutative `R`-algebra `S`. -/
noncomputable def dualizingBaseChangeLeftEquiv (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] MatlisDual R R A ≃ₗ[S ⊗[R] A] MatlisDual S S (S ⊗[R] A) := by
  let eS := dualizingBaseChangeEquiv (R := R) (A := A) S
  refine
    { toFun := eS, invFun := eS.symm, left_inv := eS.left_inv, right_inv := eS.right_inv,
      map_add' := eS.map_add, map_smul' := fun x y ↦ ?_ }
  rw [RingHom.id_apply]
  induction x using TensorProduct.inductionOn with
  | tmul s' a' =>
    induction y using TensorProduct.inductionOn with
    | tmul s₁ f =>
      rw [TauCeti.CentralBaseChange.tmul_smul_tmul]
      simp only [eS, dualizingBaseChangeEquiv_apply]
      exact (dualizingBaseChangeHom_smul_left S s' s₁ a' f).symm
    | add _ _ hy₁ hy₂ => rw [smul_add, map_add, map_add, smul_add, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => rw [add_smul, map_add, add_smul, hx₁, hx₂]

/-- The underlying function of `dualizingBaseChangeLeftEquiv S` agrees with
`dualizingBaseChangeEquiv S`. -/
@[simp, grind =] theorem coe_dualizingBaseChangeLeftEquiv (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] MatlisDual R R A) :
    dualizingBaseChangeLeftEquiv S x = dualizingBaseChangeEquiv S x := rfl

/-- The inverse of `dualizingBaseChangeLeftEquiv S` agrees with
`(dualizingBaseChangeEquiv S).symm`. -/
@[simp, grind =] theorem coe_dualizingBaseChangeLeftEquiv_symm (S : Type*) [CommRing S]
    [Algebra R S] (g : MatlisDual S S (S ⊗[R] A)) :
    (dualizingBaseChangeLeftEquiv S).symm g = (dualizingBaseChangeEquiv S).symm g := rfl

/-- Right `(S ⊗[R] A)ᵐᵒᵖ`-linear base-change isomorphism
`S ⊗[R] MatlisDual R R A ≃ₗ[(S ⊗[R] A)ᵐᵒᵖ] MatlisDual S S (S ⊗[R] A)` for a finitely generated
projective `R`-algebra `A` and commutative `R`-algebra `S`. -/
noncomputable def dualizingBaseChangeRightEquiv (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] MatlisDual R R A ≃ₗ[(S ⊗[R] A)ᵐᵒᵖ] MatlisDual S S (S ⊗[R] A) := by
  let eS := dualizingBaseChangeEquiv (R := R) (A := A) S
  refine
    { toFun := eS, invFun := eS.symm, left_inv := eS.left_inv, right_inv := eS.right_inv,
      map_add' := eS.map_add, map_smul' := fun b y ↦ ?_ }
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective b
  rw [RingHom.id_apply]
  induction x using TensorProduct.inductionOn with
  | tmul s' b' =>
    induction y using TensorProduct.inductionOn with
    | tmul s₁ f =>
      rw [TauCeti.CentralBaseChange.op_tmul_smul_tmul]
      simp only [eS, dualizingBaseChangeEquiv_apply]
      exact (dualizingBaseChangeHom_smul_right S s' s₁ b' f).symm
    | add _ _ hy₁ hy₂ => rw [smul_add, map_add, map_add, smul_add, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => rw [MulOpposite.op_add, add_smul, map_add, add_smul, hx₁, hx₂]

/-- The underlying function of `dualizingBaseChangeRightEquiv S` agrees with
`dualizingBaseChangeEquiv S`. -/
@[simp, grind =] theorem coe_dualizingBaseChangeRightEquiv (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] MatlisDual R R A) :
    dualizingBaseChangeRightEquiv S x = dualizingBaseChangeEquiv S x := rfl

/-- The inverse of `dualizingBaseChangeRightEquiv S` agrees with
`(dualizingBaseChangeEquiv S).symm`. -/
@[simp, grind =] theorem coe_dualizingBaseChangeRightEquiv_symm (S : Type*) [CommRing S]
    [Algebra R S] (g : MatlisDual S S (S ⊗[R] A)) :
    (dualizingBaseChangeRightEquiv S).symm g = (dualizingBaseChangeEquiv S).symm g := rfl

/-- Fibrewise left `(κ(p) ⊗[R] A)`-linear base-change isomorphism at `p : PrimeSpectrum R`. -/
noncomputable abbrev dualizingFibreBaseChangeLeftEquiv (p : PrimeSpectrum R) :
    p.asIdeal.ResidueField ⊗[R] MatlisDual R R A ≃ₗ[p.asIdeal.ResidueField ⊗[R] A]
      MatlisDual p.asIdeal.ResidueField p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] A) :=
  dualizingBaseChangeLeftEquiv p.asIdeal.ResidueField

/-- Fibrewise right `(κ(p) ⊗[R] A)ᵐᵒᵖ`-linear base-change isomorphism at `p : PrimeSpectrum R`. -/
noncomputable abbrev dualizingFibreBaseChangeRightEquiv (p : PrimeSpectrum R) :
    p.asIdeal.ResidueField ⊗[R] MatlisDual R R A ≃ₗ[(p.asIdeal.ResidueField ⊗[R] A)ᵐᵒᵖ]
      MatlisDual p.asIdeal.ResidueField p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] A) :=
  dualizingBaseChangeRightEquiv p.asIdeal.ResidueField
end BimoduleBaseChange

section FibreProjectiveDimension
universe u

attribute [local instance low] TauCeti.CentralBaseChange.module

/-- For a finite projective `R`-algebra `A` over `R : Type u` and `p : PrimeSpectrum R`, the
fibrewise base-change isomorphism preserves categorical projective dimension over the fibre algebra
`p.asIdeal.ResidueField ⊗[R] A`. -/
theorem dualizingFibreBaseChange_projectiveDimension_eq {R A : Type u} [CommRing R] [Ring A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] (p : PrimeSpectrum R) :
    CategoryTheory.projectiveDimension
      (ModuleCat.of (p.asIdeal.ResidueField ⊗[R] A)
        (p.asIdeal.ResidueField ⊗[R] MatlisDual R R A)) =
    CategoryTheory.projectiveDimension
      (ModuleCat.of (p.asIdeal.ResidueField ⊗[R] A)
        (MatlisDual p.asIdeal.ResidueField p.asIdeal.ResidueField
          (p.asIdeal.ResidueField ⊗[R] A))) :=
  ModuleCat.projectiveDimension_eq_of_linearEquiv (dualizingFibreBaseChangeLeftEquiv (A := A) p)
end FibreProjectiveDimension

end Algebra

/-! ### Covariant Postcomposition and Coinduced Injective Dimension -/

namespace TauCeti.MatlisDual

section Postcomp

variable {R A E₁ E₂ E₃ : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂] [AddCommGroup E₃] [Module R E₃]

/-- Covariant postcomposition with an `R`-linear map `φ : E₁ →ₗ[R] E₂` induces a left `A`-linear
map `MatlisDual R E₁ A →ₗ[A] MatlisDual R E₂ A`. -/
def postcomp (φ : E₁ →ₗ[R] E₂) : MatlisDual R E₁ A →ₗ[A] MatlisDual R E₂ A where
  toFun g := (equivLinearMap R E₂ A).symm (φ.comp (equivLinearMap R E₁ A g))
  map_add' g₁ g₂ := by ext x; simp
  map_smul' a g := by ext x; simp

/-- Evaluation of `postcomp φ g` at `x : A` equals `φ (g x)`. -/
@[simp, grind =] theorem postcomp_apply (φ : E₁ →ₗ[R] E₂) (g : MatlisDual R E₁ A) (x : A) :
    equivLinearMap R E₂ A (postcomp φ g) x = φ (equivLinearMap R E₁ A g x) := by simp [postcomp]

/-- Postcomposition with the identity `R`-linear map is the identity left `A`-linear map. -/
@[simp, grind =] theorem postcomp_id :
    postcomp (A := A) (LinearMap.id : E₁ →ₗ[R] E₁) = LinearMap.id := by ext g x; simp

/-- Postcomposition `postcomp` is functorial under composition of `R`-linear maps. -/
@[simp, grind =] theorem postcomp_comp (ψ : E₂ →ₗ[R] E₃) (φ : E₁ →ₗ[R] E₂) :
    postcomp (A := A) (ψ.comp φ) = (postcomp ψ).comp (postcomp φ) := by ext g x; simp

/-- Covariant postcomposition with an `R`-linear map `φ : E₁ →ₗ[R] E₂` induces a right `A`-linear
(`Aᵐᵒᵖ`-linear) map `MatlisDual R E₁ A →ₗ[Aᵐᵒᵖ] MatlisDual R E₂ A`. -/
def postcompOp (φ : E₁ →ₗ[R] E₂) : MatlisDual R E₁ A →ₗ[Aᵐᵒᵖ] MatlisDual R E₂ A where
  toFun g := (equivLinearMap R E₂ A).symm (φ.comp (equivLinearMap R E₁ A g))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Evaluation of `postcompOp φ g` at `x : A` equals `φ (g x)`. -/
@[simp, grind =] theorem postcompOp_apply (φ : E₁ →ₗ[R] E₂) (g : MatlisDual R E₁ A) (x : A) :
    equivLinearMap R E₂ A (postcompOp φ g) x = φ (equivLinearMap R E₁ A g x) := by
  simp [postcompOp]

/-- Postcomposition with the identity `R`-linear map is the identity right `A`-linear map. -/
@[simp, grind =] theorem postcompOp_id :
    postcompOp (A := A) (LinearMap.id : E₁ →ₗ[R] E₁) = LinearMap.id := by ext g x; simp

/-- Postcomposition `postcompOp` is functorial under composition of `R`-linear maps. -/
@[simp, grind =] theorem postcompOp_comp (ψ : E₂ →ₗ[R] E₃) (φ : E₁ →ₗ[R] E₂) :
    postcompOp (A := A) (ψ.comp φ) = (postcompOp ψ).comp (postcompOp φ) := by ext g x; simp

/-- Postcomposition with an injective `R`-linear map is injective on `MatlisDual R - A`. -/
theorem postcomp_injective_of_injective {φ : E₁ →ₗ[R] E₂} (hφ : Function.Injective φ) :
    Function.Injective (postcomp (A := A) φ) := fun g₁ g₂ h ↦ by
  ext x; exact hφ (by simpa using congrArg (fun w ↦ equivLinearMap R E₂ A w x) h)

/-- When `A` is projective as an `R`-module, postcomposition with a surjective `R`-linear map is
surjective on `MatlisDual R - A`. -/
theorem postcomp_surjective_of_projective [Module.Projective R A] {ψ : E₂ →ₗ[R] E₃}
    (hψ : Function.Surjective ψ) : Function.Surjective (postcomp (A := A) ψ) := fun w ↦ by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property ψ (equivLinearMap R E₃ A w) hψ
  refine ⟨(equivLinearMap R E₂ A).symm h, ?_⟩
  ext x; simpa using LinearMap.congr_fun hh x

/-- Left/middle exactness of `MatlisDual R - A` along an injective exact pair `E₁ → E₂ → E₃`. -/
theorem postcomp_exact_of_exact {φ : E₁ →ₗ[R] E₂} {ψ : E₂ →ₗ[R] E₃}
    (hφ : Function.Injective φ) (hex : Function.Exact φ ψ) :
    Function.Exact (postcomp (A := A) φ) (postcomp (A := A) ψ) := fun u ↦
  ⟨fun hu ↦ by
    have hmem : ∀ x : A, equivLinearMap R E₂ A u x ∈ LinearMap.range φ := fun x ↦
      (hex (equivLinearMap R E₂ A u x)).mp
        (by simpa using congrArg (fun w ↦ equivLinearMap R E₃ A w x) hu)
    let eR : E₁ ≃ₗ[R] LinearMap.range φ := LinearEquiv.ofInjective φ hφ
    refine ⟨(equivLinearMap R E₁ A).symm
      (eR.symm.toLinearMap.comp ((equivLinearMap R E₂ A u).codRestrict _ hmem)), ?_⟩
    ext x; simp [eR],
   fun ⟨v, hv⟩ ↦ by
    subst hv; ext x; simpa using hex.apply_apply_eq_zero (equivLinearMap R E₁ A v x)⟩
end Postcomp

section CoinducedInjectiveDimension
universe u v

private lemma exists_injective_embed_cokernel {R : Type u} [CommRing R] (E : Type u)
    [AddCommGroup E] [Module R E] (n : ℕ)
    [hE : HasInjectiveDimensionLE (ModuleCat.of R E) (n + 1)] :
    ∃ (I C : Type u) (_ : AddCommGroup I) (_ : Module R I) (_ : Module.Injective R I)
      (_ : AddCommGroup C) (_ : Module R C) (_ : HasInjectiveDimensionLE (ModuleCat.of R C) n)
      (f : E →ₗ[R] I) (g : I →ₗ[R] C),
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  let ⟨I, _, f, _⟩ := EnoughInjectives.presentation (ModuleCat.of R E)
  have hf_inj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp ‹_›
  let C : Type u := I ⧸ f.hom.range
  let g : I →ₗ[R] C := f.hom.range.mkQ
  have hfg_ex : Function.Exact f.hom g := f.hom.exact_map_mkQ_range
  let S := ModuleCat.shortComplexOfCompEqZero f.hom g hfg_ex.linearMap_comp_eq_zero
  have hS := ModuleCat.shortComplex_shortExact S hfg_ex hf_inj (Submodule.mkQ_surjective _)
  exact ⟨I, C, inferInstance, inferInstance,
    (Module.injective_iff_injective_object R I).mpr ‹_›, inferInstance, inferInstance,
    (hS.hasInjectiveDimensionLT_X₃_iff n inferInstance).mpr hE, f.hom, g, hf_inj,
    Submodule.mkQ_surjective _, hfg_ex⟩

/-- If `A` is a projective `R`-algebra over a commutative ring `R`, then coinduction
`MatlisDual R - A` preserves injective dimension bounds: whenever `E` satisfies
`HasInjectiveDimensionLE (ModuleCat.of R E) n`, the coinduced left `A`-module
`MatlisDual R E A` satisfies `HasInjectiveDimensionLE (ModuleCat.of A (MatlisDual R E A)) n`. -/
theorem hasInjectiveDimensionLE {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    [Module.Projective R A] (E : Type u) [AddCommGroup E] [Module R E] (n : ℕ)
    [hE : HasInjectiveDimensionLE (ModuleCat.of R E) n] :
    HasInjectiveDimensionLE (ModuleCat.of A (MatlisDual R E A)) n := by
  induction n generalizing E with
  | zero =>
    have : Module.Injective R E := (Module.injective_iff_injective_object R E).mpr
      ((injective_iff_hasInjectiveDimensionLE_zero _).mpr hE)
    exact (injective_iff_hasInjectiveDimensionLE_zero _).mp
      ((Module.injective_iff_injective_object A _).mp inferInstance)
  | succ n ih =>
    obtain ⟨I, C, _, _, _, _, _, _, f, g, hf_inj, hg_surj, hfg_ex⟩ :=
      exists_injective_embed_cokernel (R := R) E n
    have hfgA_ex := postcomp_exact_of_exact (A := A) hf_inj hfg_ex
    let SA := ModuleCat.shortComplexOfCompEqZero
      (postcomp (A := A) f) (postcomp (A := A) g) hfgA_ex.linearMap_comp_eq_zero
    exact ((ModuleCat.shortComplex_shortExact SA hfgA_ex
      (postcomp_injective_of_injective hf_inj) (postcomp_surjective_of_projective hg_surj)
      |>.hasInjectiveDimensionLT_X₃_iff n
        ((Module.injective_iff_injective_object A _).mp inferInstance)).mp (ih C))

/-- Right-module counterpart: if `A` is a projective `R`-algebra over a commutative ring `R` and
`E` satisfies `HasInjectiveDimensionLE (ModuleCat.of R E) n`, then the coinduced right `A`-module
`MatlisDual R E A` satisfies `HasInjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ (MatlisDual R E A)) n`. -/
theorem hasInjectiveDimensionLE_op {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    [Module.Projective R A] (E : Type u) [AddCommGroup E] [Module R E] (n : ℕ)
    [hE : HasInjectiveDimensionLE (ModuleCat.of R E) n] :
    HasInjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ (MatlisDual R E A)) n := by
  induction n generalizing E with
  | zero =>
    have : Module.Injective R E := (Module.injective_iff_injective_object R E).mpr
      ((injective_iff_hasInjectiveDimensionLE_zero _).mpr hE)
    exact (injective_iff_hasInjectiveDimensionLE_zero _).mp
      ((Module.injective_iff_injective_object Aᵐᵒᵖ _).mp inferInstance)
  | succ n ih =>
    obtain ⟨I, C, _, _, _, _, _, _, f, g, hf_inj, hg_surj, hfg_ex⟩ :=
      exists_injective_embed_cokernel (R := R) E n
    have hfgA_ex : Function.Exact (postcompOp (A := A) f) (postcompOp (A := A) g) :=
      postcomp_exact_of_exact (A := A) hf_inj hfg_ex
    let SA := ModuleCat.shortComplexOfCompEqZero
      (postcompOp (A := A) f) (postcompOp (A := A) g) hfgA_ex.linearMap_comp_eq_zero
    exact ((ModuleCat.shortComplex_shortExact SA hfgA_ex
      (postcomp_injective_of_injective hf_inj) (postcomp_surjective_of_projective hg_surj)
      |>.hasInjectiveDimensionLT_X₃_iff n
        ((Module.injective_iff_injective_object Aᵐᵒᵖ _).mp inferInstance)).mp (ih C))
end CoinducedInjectiveDimension
end TauCeti.MatlisDual
end
