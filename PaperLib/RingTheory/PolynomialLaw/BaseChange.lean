module

public import PaperLib.RingTheory.PolynomialLaw.Algebra
public import PaperLib.RingTheory.PolynomialLaw.Decomposition
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.PolynomialLaw.Multiplicative

/-!
# Scalar Extension of Polynomial Laws and Faithfully Flat Injectivity

Given a commutative semiring `R`, a commutative `R`-algebra `A`, and `R`-modules `M` and `N`, any
polynomial law `f : M →ₚₗ[R] N` extends canonically to an `A`-polynomial law
`f.baseChange A : (A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N)` by restricting `f` along `R → A → S` for every
commutative `A`-algebra `S` and conjugating by the tensor-product cancellation isomorphisms
`S ⊗[A] (A ⊗[R] M) ≃ₗ[S] S ⊗[R] M` and `S ⊗[A] (A ⊗[R] N) ≃ₗ[S] S ⊗[R] N`.

We also record the degree-zero bridge `PolynomialLaw.homogeneousComponent_zero_eq_const` connecting
`PolynomialLaw.homogeneousComponent` with `PolynomialLaw.const`, equip `A`-polynomial laws with
canonical `R`-module and `R`-algebra structures along `R → A`, establish functoriality of
`PolynomialLaw.baseChange` with respect to ground maps, identities, composition, constant laws,
linear polynomial laws, homogeneity, homogeneous components, bounded degree, algebra-valued
multiplication, and multiplicative polynomial laws, compute the generic coefficients of
`f.baseChange A` on `1 ⊗ₜ m_j`, and deduce injectivity of `PolynomialLaw.baseChange A` whenever
`n ↦ (1 : A) ⊗ₜ[R] n` is injective—in particular whenever `A` is faithfully flat over `R`.

## Main declarations

* `PolynomialLaw.homogeneousComponent_zero_eq_const`, `PolynomialLaw.homogeneousComponent_const`:
  bridge identifying `f.homogeneousComponent 0` with `PolynomialLaw.const R M (f.ground 0)`.
* `PolynomialLaw.instSMulOfAlgebra`, `PolynomialLaw.instModuleOfAlgebra`,
  `PolynomialLaw.instIsScalarTowerOfAlgebra`, `PolynomialLaw.instAlgebraOfAlgebra`: scalar-tower
  `R`-module and `R`-algebra structures on `A`-polynomial laws along `R → A`.
* `PolynomialLaw.baseChange`, `PolynomialLaw.baseChange_toFun`, `PolynomialLaw.baseChangeLinearMap`:
  universe-polymorphic scalar extension of polynomial laws along `R → A` and its `R`-linearity.
* `PolynomialLaw.ground_baseChange`, `PolynomialLaw.baseChange_id`, `PolynomialLaw.baseChange_comp`,
  `PolynomialLaw.baseChange_const`, `LinearMap.toPolynomialLaw_baseChange`: ground map and
  functoriality identities for `PolynomialLaw.baseChange`.
* `PolynomialLaw.IsHomogeneousOfDegree.baseChange`, `PolynomialLaw.homogeneousComponent_baseChange`,
  `PolynomialLaw.HasDegreeLe.baseChange`: compatibility with homogeneity, homogeneous components,
  and degree bounds.
* `PolynomialLaw.baseChange_one`, `PolynomialLaw.baseChange_mul`, `PolynomialLaw.baseChangeAlgHom`,
  `PolynomialLaw.IsMultiplicative.baseChange`: `R`-algebra homomorphism on algebra-valued laws and
  preservation of multiplicative polynomial laws.
* `PolynomialLaw.coeff_baseChange_one_tmul`,
  `PolynomialLaw.baseChange_injective_of_tmul_one_injective`,
  `PolynomialLaw.baseChange_injective_of_faithfullyFlat`: base change of generic coefficients and
  injectivity criteria (including faithfully flat descent of equality, homogeneity, and degree
  bounds).
* `PolynomialLaw.baseChange_rat_int_injective`,
  `PolynomialLaw.baseChange_polynomial_int_injective`,
  `PolynomialLaw.not_injective_baseChange_quotient_two_int`: domain-authentic positive and negative
  injectivity witnesses over `ℤ`.

## References

* Francesca Balestrieri, *Degrees of closed points on hypersurfaces*, arXiv:2304.04562 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v

open TensorProduct

namespace PolynomialLaw

/-! ### Bridge between degree-zero homogeneous components and constant laws -/

section DegreeZeroBridge

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]

/-- The degree-`0` homogeneous component of `f : M →ₚₗ[R] N` is the constant polynomial law with
value `f.ground 0`. -/
@[grind =]
theorem homogeneousComponent_zero_eq_const (f : M →ₚₗ[R] N) :
    f.homogeneousComponent 0 = const R M (f.ground 0) := by
  ext S _ _ x
  rw [toFun'_eq_toFun, homogeneousComponent_zero_toFun, const_toFun']

@[simp, grind =]
theorem homogeneousComponent_const (d : ℕ) (n : N) :
    (const R M n).homogeneousComponent d = if d = 0 then const R M n else 0 := by
  split_ifs with hd
  · subst hd
    exact (isHomogeneousOfDegree_const n).homogeneousComponent_self
  · exact (isHomogeneousOfDegree_const n).homogeneousComponent_of_ne hd

end DegreeZeroBridge

/-! ### Scalar-tower `R`-module and `R`-algebra structures on `A`-polynomial laws -/

section TowerInstances

variable {R : Type u} [CommSemiring R] {A : Type v} [CommSemiring A] [Algebra R A]
  {M' : Type*} [AddCommMonoid M'] [Module A M']
  {N' : Type*} [AddCommMonoid N'] [Module A N']

/-- Scalar action of `R` on `A`-polynomial laws `M' →ₚₗ[A] N'` along `algebraMap R A`. -/
instance instSMulOfAlgebra : SMul R (M' →ₚₗ[A] N') where
  smul r g := algebraMap R A r • g

/-- The restricted `R`-scalar action on `M' →ₚₗ[A] N'` acts via `algebraMap R A`. -/
theorem smul_eq_algebraMap_smul (r : R) (g : M' →ₚₗ[A] N') :
    r • g = algebraMap R A r • g :=
  (rfl)

/-- `R`-module structure on `M' →ₚₗ[A] N'` obtained by restriction of scalars along `R → A`. -/
instance instModuleOfAlgebra : Module R (M' →ₚₗ[A] N') :=
  Module.compHom (M' →ₚₗ[A] N') (algebraMap R A)

/-- Compatibility of the `R`- and `A`-actions on `M' →ₚₗ[A] N'`. -/
instance instIsScalarTowerOfAlgebra : IsScalarTower R A (M' →ₚₗ[A] N') where
  smul_assoc r a g := by
    rw [Algebra.smul_def]
    exact mul_smul (algebraMap R A r) a g

end TowerInstances

section TowerAlgebraInstance

variable {R : Type u} [CommSemiring R] {A : Type v} [CommSemiring A] [Algebra R A]
  {M' : Type*} [AddCommMonoid M'] [Module A M']
  {B' : Type*} [Semiring B'] [Algebra A B']

/-- `R`-algebra structure on `B'`-valued `A`-polynomial laws `M' →ₚₗ[A] B'` along `R → A`. -/
instance instAlgebraOfAlgebra : Algebra R (M' →ₚₗ[A] B') where
  smul r g := r • g
  algebraMap := (algebraMap A (M' →ₚₗ[A] B')).comp (algebraMap R A)
  commutes' r g := Algebra.commutes (algebraMap R A r) g
  smul_def' r g := Algebra.smul_def (algebraMap R A r) g

end TowerAlgebraInstance

/-! ### Definition and linearity of scalar extension -/

section TowerHelpers

@[instance_reducible]
private def compAlgebra {R : Type u} [CommSemiring R] (A : Type v) [CommSemiring A] [Algebra R A]
    (S : Type*) [CommSemiring S] [Algebra A S] : Algebra R S :=
  RingHom.toAlgebra ((algebraMap A S).comp (algebraMap R A))

private theorem compAlgebra_isScalarTower {R : Type u} [CommSemiring R] (A : Type v)
    [CommSemiring A] [Algebra R A] (S : Type*) [CommSemiring S] [Algebra A S] :
    @IsScalarTower R A S _ Algebra.toSMul (compAlgebra A S).toSMul :=
  @IsScalarTower.of_algebraMap_eq' R A S _ _ _ _ _ (compAlgebra A S) rfl

private theorem ext_of_isScalarTower (R : Type u) [CommSemiring R] (A : Type v) [CommSemiring A]
    [Algebra R A] {M' : Type*} [AddCommMonoid M'] [Module A M'] {N' : Type*} [AddCommMonoid N']
    [Module A N'] {g₁ g₂ : M' →ₚₗ[A] N'}
    (h : ∀ (S : Type v) [CommSemiring S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
      (z : S ⊗[A] M'), g₁.toFun S z = g₂.toFun S z) :
    g₁ = g₂ := by
  ext S _ _ z
  rw [toFun'_eq_toFun, toFun'_eq_toFun]
  exact @h S _ (compAlgebra A S) _ (compAlgebra_isScalarTower A S) z

private theorem isHomogeneousOfDegree_of_isScalarTower (R : Type u) [CommSemiring R] (A : Type v)
    [CommSemiring A] [Algebra R A] {M' : Type*} [AddCommMonoid M'] [Module A M'] {N' : Type*}
    [AddCommMonoid N'] [Module A N'] {d : ℕ} {g : M' →ₚₗ[A] N'}
    (h : ∀ (S : Type v) [CommSemiring S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
      (s : S) (z : S ⊗[A] M'), g.toFun S (s • z) = s ^ d • g.toFun S z) :
    g.IsHomogeneousOfDegree d := by
  rw [isHomogeneousOfDegree_iff]
  intro S _ _ s z
  rw [toFun'_eq_toFun]
  exact @h S _ (compAlgebra A S) _ (compAlgebra_isScalarTower A S) s z

private theorem isMultiplicative_of_isScalarTower (R : Type u) [CommSemiring R] (A : Type v)
    [CommSemiring A] [Algebra R A] {B' : Type*} [Semiring B'] [Algebra A B'] {C' : Type*}
    [Semiring C'] [Algebra A C'] {g : B' →ₚₗ[A] C'}
    (hone : ∀ (S : Type v) [CommSemiring S] [Algebra R S] [Algebra A S] [IsScalarTower R A S],
      g.toFun S 1 = 1)
    (hmul : ∀ (S : Type v) [CommSemiring S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
      (x y : S ⊗[A] B'), g.toFun S (x * y) = g.toFun S x * g.toFun S y) :
    g.IsMultiplicative where
  toFun'_one S _ _ := by
    rw [toFun'_eq_toFun]
    exact @hone S _ (compAlgebra A S) _ (compAlgebra_isScalarTower A S)
  toFun'_mul {S} _ _ x y := by
    rw [toFun'_eq_toFun]
    exact @hmul S _ (compAlgebra A S) _ (compAlgebra_isScalarTower A S) x y

end TowerHelpers

section BaseChangeDef

variable {R : Type u} [CommSemiring R] (A : Type v) [CommSemiring A] [Algebra R A]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {P : Type*} [AddCommMonoid P] [Module R P]

private def baseChangeFun (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S] [Algebra R S]
    [Algebra A S] [IsScalarTower R A S] : S ⊗[A] (A ⊗[R] M) → S ⊗[A] (A ⊗[R] N) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S N).symm ∘
    f.toFun S ∘ TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S M

private theorem cancelBaseChange_rTensor {S : Type*} [CommSemiring S] [Algebra R S] [Algebra A S]
    [IsScalarTower R A S] {S' : Type*} [CommSemiring S'] [Algebra R S'] [Algebra A S']
    [IsScalarTower R A S'] (φ : S →ₐ[A] S') (z : S ⊗[A] (A ⊗[R] M)) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange R A S' S' M
        (φ.toLinearMap.rTensor (A ⊗[R] M) z) =
      (φ.restrictScalars R).toLinearMap.rTensor M
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S M z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    induction y using TensorProduct.inductionOn with
    | tmul a m => simp
    | add y₁ y₂ hy₁ hy₂ =>
      rw [tmul_add, map_add, map_add, hy₁, hy₂, ← map_add, ← map_add]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

private theorem rTensor_cancelBaseChange_symm {S : Type*} [CommSemiring S] [Algebra R S]
    [Algebra A S] [IsScalarTower R A S] {S' : Type*} [CommSemiring S'] [Algebra R S']
    [Algebra A S'] [IsScalarTower R A S'] (φ : S →ₐ[A] S') (y : S ⊗[R] N) :
    φ.toLinearMap.rTensor (A ⊗[R] N)
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S N).symm y) =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S' S' N).symm
        ((φ.restrictScalars R).toLinearMap.rTensor N y) := by
  apply (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S' S' N).injective
  rw [cancelBaseChange_rTensor A φ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem rTensor_baseChangeFun (f : M →ₚₗ[R] N) {S : Type*} [CommSemiring S] [Algebra R S]
    [Algebra A S] [IsScalarTower R A S] {S' : Type*} [CommSemiring S'] [Algebra R S']
    [Algebra A S'] [IsScalarTower R A S'] (φ : S →ₐ[A] S') (z : S ⊗[A] (A ⊗[R] M)) :
    φ.toLinearMap.rTensor (A ⊗[R] N) (baseChangeFun A f S z) =
      baseChangeFun A f S' (φ.toLinearMap.rTensor (A ⊗[R] M) z) := by
  simp only [baseChangeFun, Function.comp_apply, rTensor_cancelBaseChange_symm A φ,
    f.isCompat_apply (φ.restrictScalars R), cancelBaseChange_rTensor A φ]

/-- Scalar extension of a polynomial law `f : M →ₚₗ[R] N` along a commutative `R`-algebra `A`,
producing `f.baseChange A : (A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N)` via tensor-product cancellation
`S ⊗[A] (A ⊗[R] -) ≃ₗ[S] S ⊗[R] -`. -/
def baseChange (f : M →ₚₗ[R] N) : (A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N) where
  toFun' S _ _ :=
    @baseChangeFun R _ A _ _ M _ _ N _ _ f S _ (compAlgebra A S) _
      (compAlgebra_isScalarTower A S)
  isCompat' {S} _ _ {S'} _ _ φ := by
    ext z
    exact @rTensor_baseChangeFun R _ A _ _ M _ _ N _ _ f S _ (compAlgebra A S) _
      (compAlgebra_isScalarTower A S) S' _ (compAlgebra A S') _
      (compAlgebra_isScalarTower A S') φ z

/-- Universe-polymorphic evaluation of `PolynomialLaw.baseChange`: for any commutative `A`-algebra
`S` forming a scalar tower `R → A → S`, `(f.baseChange A).toFun S` is obtained by conjugating
`f.toFun S` with `TensorProduct.AlgebraTensorModule.cancelBaseChange`. -/
@[simp, grind =]
theorem baseChange_toFun (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S] [Algebra R S] [Algebra A S]
    [IsScalarTower R A S] (z : S ⊗[A] (A ⊗[R] M)) :
    (f.baseChange A).toFun S z =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S N).symm
        (f.toFun S (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S M z)) := by
  obtain ⟨n, ψ, p, rfl⟩ := exists_lift z
  rw [← isCompat_apply, ← toFun'_eq_toFun]
  exact @rTensor_baseChangeFun R _ A _ _ M _ _ N _ _ f (MvPolynomial (Fin n) A) _
    (compAlgebra A (MvPolynomial (Fin n) A)) _
    (compAlgebra_isScalarTower A (MvPolynomial (Fin n) A)) S _ _ _ _ ψ p

theorem baseChange_def (f : M →ₚₗ[R] N) (S : Type v) [CommSemiring S] [Algebra R S] [Algebra A S]
    [IsScalarTower R A S] :
    (f.baseChange A).toFun' S =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S N).symm ∘ f.toFun S ∘
        TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S M := by
  ext z
  rw [toFun'_eq_toFun, baseChange_toFun, Function.comp_apply, Function.comp_apply]

/-- Evaluation of `PolynomialLaw.baseChange` at a commutative `A`-algebra `S : Type v` forming a
scalar tower `R → A → S`, conjugating `f.toFun S` by
`TensorProduct.AlgebraTensorModule.cancelBaseChange`. -/
@[grind =]
theorem baseChange_toFun' (f : M →ₚₗ[R] N) (S : Type v) [CommSemiring S] [Algebra R S]
    [Algebra A S] [IsScalarTower R A S] (z : S ⊗[A] (A ⊗[R] M)) :
    (f.baseChange A).toFun' S z =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S N).symm
        (f.toFun S (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S M z)) := by
  rw [toFun'_eq_toFun, baseChange_toFun]

@[simp, grind =]
theorem baseChange_zero : (0 : M →ₚₗ[R] N).baseChange A = 0 := by
  refine ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  simp

@[simp, grind =]
theorem baseChange_add (f g : M →ₚₗ[R] N) :
    (f + g).baseChange A = f.baseChange A + g.baseChange A := by
  refine ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  simp [toFun_add_apply]

@[simp, grind =]
theorem baseChange_smul (r : R) (f : M →ₚₗ[R] N) :
    (r • f).baseChange A = r • f.baseChange A := by
  refine ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  rw [baseChange_toFun, toFun_smul, Pi.smul_apply, smul_eq_algebraMap_smul r (f.baseChange A),
    toFun_smul, Pi.smul_apply, baseChange_toFun, ← algebraMap_smul S r,
    IsScalarTower.algebraMap_apply R A S, map_smul, algebraMap_smul]

variable (R M N) in
/-- Scalar extension `PolynomialLaw.baseChange A`, bundled as an `R`-linear map
`(M →ₚₗ[R] N) →ₗ[R] ((A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N))`. -/
def baseChangeLinearMap : (M →ₚₗ[R] N) →ₗ[R] ((A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N)) where
  toFun := baseChange A
  map_add' := baseChange_add A
  map_smul' := baseChange_smul A

@[simp, grind =]
theorem baseChangeLinearMap_apply (f : M →ₚₗ[R] N) :
    baseChangeLinearMap R A M N f = f.baseChange A :=
  (rfl)

/-! ### Ground map, functoriality, homogeneity, and homogeneous components -/

@[grind =]
theorem ground_baseChange_apply (f : M →ₚₗ[R] N) (x : A ⊗[R] M) :
    (f.baseChange A).ground x = f.toFun A x := by
  rw [ground_apply, toFun'_eq_toFun, baseChange_toFun,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_self_eq_lid,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_self_eq_lid,
    TensorProduct.lid_tmul, _root_.one_smul, LinearEquiv.apply_symm_apply]

/-- The ground map over `A` of the scalar extension `f.baseChange A` coincides with `f.toFun A`. -/
@[simp, grind =]
theorem ground_baseChange (f : M →ₚₗ[R] N) : (f.baseChange A).ground = f.toFun A :=
  funext (ground_baseChange_apply A f)

@[simp, grind =]
theorem baseChange_id : (id : M →ₚₗ[R] M).baseChange A = id := by
  refine ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  simp

/-- Scalar extension of polynomial laws commutes with composition. -/
@[simp, grind =]
theorem baseChange_comp (g : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) :
    (g.comp f).baseChange A = (g.baseChange A).comp (f.baseChange A) := by
  refine ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  simp

/-- Scalar extension sends `const R M n` to `const A (A ⊗[R] M) (1 ⊗ₜ[R] n)`. -/
@[simp, grind =]
theorem baseChange_const (n : N) :
    (const R M n).baseChange A = const A (A ⊗[R] M) ((1 : A) ⊗ₜ[R] n) := by
  refine ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  simp

/-- Scalar extension preserves homogeneity of every degree `d : ℕ`. -/
theorem IsHomogeneousOfDegree.baseChange {d : ℕ} {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree d) : (f.baseChange A).IsHomogeneousOfDegree d := by
  refine isHomogeneousOfDegree_of_isScalarTower R A fun S _ _ _ _ s z ↦ ?_
  rw [baseChange_toFun, baseChange_toFun, map_smul, hf.toFun_smul, map_smul]

private theorem rTensor_lcoeff_cancelBaseChange_symm {S : Type*} [CommSemiring S] [Algebra R S]
    [Algebra A S] [IsScalarTower R A S] (d : ℕ) (w : Polynomial S ⊗[R] N) :
    have : IsScalarTower R A (Polynomial S) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by simp [← IsScalarTower.algebraMap_apply R A S]
    ((Polynomial.lcoeff S d).restrictScalars A).rTensor (A ⊗[R] N)
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Polynomial S)
          (Polynomial S) N).symm w) =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S N).symm
        (((Polynomial.lcoeff S d).restrictScalars R).rTensor N w) := by
  have : IsScalarTower R A (Polynomial S) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by simp [← IsScalarTower.algebraMap_apply R A S]
  induction w using TensorProduct.inductionOn with
  | tmul p n => simp
  | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]

/-- Scalar extension commutes with extracting degree-`d` homogeneous components. -/
@[simp, grind =]
theorem homogeneousComponent_baseChange (d : ℕ) (f : M →ₚₗ[R] N) :
    (f.homogeneousComponent d).baseChange A = (f.baseChange A).homogeneousComponent d := by
  refine ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  have : IsScalarTower R A (Polynomial S) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by simp [← IsScalarTower.algebraMap_apply R A S]
  have hι : (IsScalarTower.toAlgHom A S (Polynomial S)).restrictScalars R =
      IsScalarTower.toAlgHom R S (Polynomial S) := by
    ext s
    rfl
  rw [baseChange_toFun, homogeneousComponent_toFun, homogeneousComponent_toFun, baseChange_toFun,
    rTensor_lcoeff_cancelBaseChange_symm A d, map_smul, cancelBaseChange_rTensor A, hι]

/-- Scalar extension preserves degree bounds `PolynomialLaw.HasDegreeLe`. -/
theorem HasDegreeLe.baseChange {n : ℕ} {f : M →ₚₗ[R] N} (hf : f.HasDegreeLe n) :
    (f.baseChange A).HasDegreeLe n := by
  rw [hasDegreeLe_iff] at hf ⊢
  intro d hd
  rw [← homogeneousComponent_baseChange, hf hd, baseChange_zero]

end BaseChangeDef

section BaseChangeCommRing

variable {R : Type u} [CommRing R] (A : Type v) [CommRing A] [Algebra R A]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

@[simp, grind =]
theorem baseChange_neg (f : M →ₚₗ[R] N) : (-f).baseChange A = -f.baseChange A :=
  map_neg (baseChangeLinearMap R A M N) f

@[simp, grind =]
theorem baseChange_sub (f g : M →ₚₗ[R] N) :
    (f - g).baseChange A = f.baseChange A - g.baseChange A :=
  map_sub (baseChangeLinearMap R A M N) f g

end BaseChangeCommRing

end PolynomialLaw

namespace LinearMap

variable {R : Type u} [CommSemiring R] (A : Type v) [CommSemiring A] [Algebra R A]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]

/-- The polynomial law induced by the base-changed linear map `u.baseChange A` coincides with the
scalar extension of `u.toPolynomialLaw`. -/
@[simp, grind =]
theorem toPolynomialLaw_baseChange (u : M →ₗ[R] N) :
    (u.baseChange A).toPolynomialLaw = u.toPolynomialLaw.baseChange A := by
  refine PolynomialLaw.ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  rw [toPolynomialLaw_toFun, PolynomialLaw.baseChange_toFun, toPolynomialLaw_toFun,
    baseChange_baseChange, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap]

end LinearMap

namespace PolynomialLaw

/-! ### Algebra-valued and multiplicative polynomial laws under scalar extension -/

section BaseChangeAlgebra

variable {R : Type u} [CommSemiring R] (A : Type v) [CommSemiring A] [Algebra R A]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {B : Type*} [Semiring B] [Algebra R B]
  {C : Type*} [Semiring C] [Algebra R C]

private theorem cancelBaseChange_one {S : Type*} [CommSemiring S] [Algebra R S] [Algebra A S]
    [IsScalarTower R A S] :
    TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, _root_.one_smul,
    Algebra.TensorProduct.one_def]

private theorem cancelBaseChange_symm_one {S : Type*} [CommSemiring S] [Algebra R S] [Algebra A S]
    [IsScalarTower R A S] :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B).symm 1 = 1 := by
  apply (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B).injective
  rw [LinearEquiv.apply_symm_apply, cancelBaseChange_one A]

private theorem cancelBaseChange_mul {S : Type*} [CommSemiring S] [Algebra R S] [Algebra A S]
    [IsScalarTower R A S] (x y : S ⊗[A] (A ⊗[R] B)) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B (x * y) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B x *
        TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B y := by
  refine LinearMap.map_mul_of_map_mul_tmul (fun s₁ s₂ u₁ u₂ ↦ ?_) x y
  induction u₁ using TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction u₂ using TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      simp only [LinearEquiv.coe_toLinearMap, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, map_mul]
      congr 1
      exact mul_mul_mul_comm _ _ _ _
    | add v₁ v₂ hv₁ hv₂ =>
      rw [mul_add, tmul_add, map_add, hv₁, hv₂, ← mul_add, ← map_add, ← tmul_add]
  | add v₁ v₂ hv₁ hv₂ =>
    rw [add_mul, tmul_add, map_add, hv₁, hv₂, ← add_mul, ← map_add, ← tmul_add]

private theorem cancelBaseChange_symm_mul {S : Type*} [CommSemiring S] [Algebra R S] [Algebra A S]
    [IsScalarTower R A S] (u v : S ⊗[R] B) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B).symm (u * v) =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B).symm u *
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B).symm v := by
  apply (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S B).injective
  rw [cancelBaseChange_mul A, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem baseChange_one : (1 : M →ₚₗ[R] B).baseChange A = 1 := by
  rw [one_def, baseChange_const, ← Algebra.TensorProduct.one_def, const_one_eq_one]

@[simp, grind =]
theorem baseChange_mul (f g : M →ₚₗ[R] B) :
    (f * g).baseChange A = f.baseChange A * g.baseChange A := by
  refine ext_of_isScalarTower R A fun S _ _ _ _ z ↦ ?_
  rw [baseChange_toFun, toFun_mul_apply, cancelBaseChange_symm_mul A, toFun_mul_apply,
    baseChange_toFun, baseChange_toFun]

variable (R M B) in
/-- Scalar extension on algebra-valued polynomial laws, bundled as an `R`-algebra homomorphism
`(M →ₚₗ[R] B) →ₐ[R] ((A ⊗[R] M) →ₚₗ[A] (A ⊗[R] B))`. -/
def baseChangeAlgHom : (M →ₚₗ[R] B) →ₐ[R] ((A ⊗[R] M) →ₚₗ[A] (A ⊗[R] B)) where
  toFun := baseChange A
  map_one' := baseChange_one A
  map_mul' := baseChange_mul A
  map_zero' := baseChange_zero A
  map_add' := baseChange_add A
  commutes' r := by
    change (const R M (algebraMap R B r)).baseChange A =
      const A (A ⊗[R] M) (algebraMap A (A ⊗[R] B) (algebraMap R A r))
    rw [baseChange_const, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]

@[simp, grind =]
theorem baseChangeAlgHom_apply (f : M →ₚₗ[R] B) :
    baseChangeAlgHom R A M B f = f.baseChange A :=
  (rfl)

@[simp, grind =]
theorem baseChange_pow (f : M →ₚₗ[R] B) (d : ℕ) :
    (f ^ d).baseChange A = f.baseChange A ^ d :=
  map_pow (baseChangeAlgHom R A M B) f d

/-- Scalar extension preserves multiplicative polynomial laws between associative unital
algebras. -/
theorem IsMultiplicative.baseChange {h : B →ₚₗ[R] C} (hh : h.IsMultiplicative) :
    (h.baseChange A).IsMultiplicative :=
  isMultiplicative_of_isScalarTower R A
    (fun S _ _ _ _ ↦ by
      rw [baseChange_toFun, cancelBaseChange_one A, hh.toFun_one, cancelBaseChange_symm_one A])
    (fun S _ _ _ _ x y ↦ by
      rw [baseChange_toFun, baseChange_toFun, baseChange_toFun, cancelBaseChange_mul A,
        hh.toFun_mul, cancelBaseChange_symm_mul A])

end BaseChangeAlgebra

/-! ### Generic coefficients under scalar extension and faithfully flat injectivity -/

section BaseChangeCoeffAndInjective

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]

/-- Base change of generic coefficients: for any finite family `m : ι → M`, the `k`-th generic
coefficient of `f.baseChange A` at `j ↦ (1 : A) ⊗ₜ[R] m j` equals
`(1 : A) ⊗ₜ[R] coeff R N m f k`. -/
@[simp]
theorem coeff_baseChange_one_tmul (A : Type v) [CommSemiring A] [Algebra R A]
    {ι : Type*} [Fintype ι] (m : ι → M) (f : M →ₚₗ[R] N) (k : ι →₀ ℕ) :
    coeff A (A ⊗[R] N) (fun j ↦ (1 : A) ⊗ₜ[R] m j) (f.baseChange A) k =
      (1 : A) ⊗ₜ[R] coeff R N m f k := by
  classical
  rw [coeff_apply, baseChange_toFun]
  have hsum : TensorProduct.AlgebraTensorModule.cancelBaseChange R A (MvPolynomial ι A)
      (MvPolynomial ι A) M (∑ j, MvPolynomial.X j ⊗ₜ[A] ((1 : A) ⊗ₜ[R] m j)) =
      ∑ j, (MvPolynomial.X j : MvPolynomial ι A) ⊗ₜ[R] m j := by
    simp
  rw [hsum, toFun_sum_tmul_eq_coeff_sum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  have hterm (l : ι →₀ ℕ) (n : N) :
      TensorProduct.lid A (A ⊗[R] N) ((MvPolynomial.lcoeff A k).rTensor (A ⊗[R] N)
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A (MvPolynomial ι A)
          (MvPolynomial ι A) N).symm
            ((∏ j, (MvPolynomial.X j : MvPolynomial ι A) ^ l j) ⊗ₜ[R] n))) =
        if k = l then (1 : A) ⊗ₜ[R] n else 0 := by
    have hmon : ∏ j, (MvPolynomial.X j : MvPolynomial ι A) ^ l j = MvPolynomial.monomial l 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    rw [hmon]
    simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.rTensor_tmul,
      MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, TensorProduct.lid_tmul]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finsupp.sum, Finset.sum_ite_eq]
  by_cases hk : k ∈ (coeff R N m f).support
  · simp [hk]
  · rw [ite_eq_right hk, Finsupp.notMem_support_iff.mp hk, tmul_zero]

/-- Over any commutative semiring `R`, if `n ↦ (1 : A) ⊗ₜ[R] n` is injective on `N`, then scalar
extension `baseChange A : (M →ₚₗ[R] N) → ((A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N))` is injective. -/
theorem baseChange_injective_of_tmul_one_injective {A : Type v} [CommSemiring A] [Algebra R A]
    (hinj : Function.Injective fun n : N ↦ (1 : A) ⊗ₜ[R] n) :
    Function.Injective (baseChange A : (M →ₚₗ[R] N) → ((A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N))) := by
  intro f g hfg
  refine ext_coeff fun r m ↦ Finsupp.ext fun k ↦ hinj ?_
  have hk := congr(coeff A (A ⊗[R] N) (fun j ↦ (1 : A) ⊗ₜ[R] m j) $hfg k)
  rwa [coeff_baseChange_one_tmul, coeff_baseChange_one_tmul] at hk

/-- Descent of degree-`d` homogeneity along scalar extensions where `n ↦ (1 : A) ⊗ₜ[R] n` is
injective. -/
theorem isHomogeneousOfDegree_baseChange_iff_of_tmul_one_injective {A : Type v} [CommSemiring A]
    [Algebra R A] (hinj : Function.Injective fun n : N ↦ (1 : A) ⊗ₜ[R] n) {d : ℕ}
    {f : M →ₚₗ[R] N} :
    (f.baseChange A).IsHomogeneousOfDegree d ↔ f.IsHomogeneousOfDegree d := by
  refine ⟨fun h ↦ ?_, IsHomogeneousOfDegree.baseChange A⟩
  rw [isHomogeneousOfDegree_iff_homogeneousComponent_eq] at h ⊢
  apply baseChange_injective_of_tmul_one_injective hinj
  rwa [homogeneousComponent_baseChange]

/-- Descent of degree bounds `HasDegreeLe` along scalar extensions where `n ↦ (1 : A) ⊗ₜ[R] n` is
injective. -/
theorem hasDegreeLe_baseChange_iff_of_tmul_one_injective {A : Type v} [CommSemiring A]
    [Algebra R A] (hinj : Function.Injective fun n : N ↦ (1 : A) ⊗ₜ[R] n) {n : ℕ}
    {f : M →ₚₗ[R] N} :
    (f.baseChange A).HasDegreeLe n ↔ f.HasDegreeLe n := by
  refine ⟨fun h ↦ ?_, HasDegreeLe.baseChange A⟩
  rw [hasDegreeLe_iff] at h ⊢
  intro d hd
  apply baseChange_injective_of_tmul_one_injective hinj
  rw [homogeneousComponent_baseChange, h hd, baseChange_zero]

end BaseChangeCoeffAndInjective

section FaithfullyFlat

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
  [Module.FaithfullyFlat R A]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- Faithfully flat descent of equality for polynomial laws: if `A` is a faithfully flat
commutative `R`-algebra, then `baseChange A : (M →ₚₗ[R] N) → ((A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N))` is
injective. -/
theorem baseChange_injective_of_faithfullyFlat :
    Function.Injective (baseChange A : (M →ₚₗ[R] N) → ((A ⊗[R] M) →ₚₗ[A] (A ⊗[R] N))) := by
  refine baseChange_injective_of_tmul_one_injective fun n₁ n₂ h ↦ sub_eq_zero.mp ?_
  dsimp only at h
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff R N (A := A) (n₁ - n₂)).mp
    (by rw [tmul_sub, h, sub_self])

@[simp, grind =]
theorem baseChange_inj_of_faithfullyFlat {f g : M →ₚₗ[R] N} :
    f.baseChange A = g.baseChange A ↔ f = g :=
  baseChange_injective_of_faithfullyFlat.eq_iff

@[simp, grind =]
theorem isHomogeneousOfDegree_baseChange_iff_of_faithfullyFlat {d : ℕ} {f : M →ₚₗ[R] N} :
    (f.baseChange A).IsHomogeneousOfDegree d ↔ f.IsHomogeneousOfDegree d := by
  refine ⟨fun h ↦ ?_, IsHomogeneousOfDegree.baseChange A⟩
  rw [isHomogeneousOfDegree_iff_homogeneousComponent_eq] at h ⊢
  apply baseChange_injective_of_faithfullyFlat (A := A)
  rwa [homogeneousComponent_baseChange]

/-- Faithfully flat descent of degree bounds `PolynomialLaw.HasDegreeLe`. -/
@[grind =]
theorem hasDegreeLe_baseChange_iff_of_faithfullyFlat {n : ℕ} {f : M →ₚₗ[R] N} :
    (f.baseChange A).HasDegreeLe n ↔ f.HasDegreeLe n := by
  refine ⟨fun h ↦ ?_, HasDegreeLe.baseChange A⟩
  rw [hasDegreeLe_iff] at h ⊢
  intro d hd
  apply baseChange_injective_of_faithfullyFlat (A := A)
  rw [homogeneousComponent_baseChange, h hd, baseChange_zero]

end FaithfullyFlat

/-! ### Non-vacuity and sharpness witnesses over `ℤ` -/

section Witnesses

/-- Non-vacuity witness on `ℤ → ℚ`: scalar extension from `ℤ →ₚₗ[ℤ] ℤ` to
`(ℚ ⊗[ℤ] ℤ) →ₚₗ[ℚ] (ℚ ⊗[ℤ] ℤ)` is injective (even though `ℚ` is flat but not faithfully flat over
`ℤ`). -/
theorem baseChange_rat_int_injective :
    Function.Injective (baseChange ℚ : (ℤ →ₚₗ[ℤ] ℤ) → ((ℚ ⊗[ℤ] ℤ) →ₚₗ[ℚ] (ℚ ⊗[ℤ] ℤ))) := by
  refine baseChange_injective_of_tmul_one_injective fun z₁ z₂ hz ↦ Int.cast_injective (α := ℚ) ?_
  have h := congrArg (TensorProduct.rid ℤ ℚ) hz
  simpa [zsmul_one] using h

/-- Active non-vacuity witness for `baseChange_injective_of_faithfullyFlat`: scalar extension along
the faithfully flat `ℤ`-algebra `Polynomial ℤ` is injective on `ℤ →ₚₗ[ℤ] ℤ`. -/
theorem baseChange_polynomial_int_injective :
    Function.Injective (baseChange (Polynomial ℤ) :
      (ℤ →ₚₗ[ℤ] ℤ) → ((Polynomial ℤ ⊗[ℤ] ℤ) →ₚₗ[Polynomial ℤ] (Polynomial ℤ ⊗[ℤ] ℤ))) :=
  baseChange_injective_of_faithfullyFlat

/-- Sharpness witness: scalar extension along `ℤ → ℤ ⧸ Ideal.span {(2 : ℤ)}` is not injective on
`ℤ →ₚₗ[ℤ] ℤ`, because `(2 : ℤ) • PolynomialLaw.id ≠ 0` becomes `0` modulo `2`. -/
theorem not_injective_baseChange_quotient_two_int :
    ¬ Function.Injective (baseChange (ℤ ⧸ Ideal.span {(2 : ℤ)}) :
      (ℤ →ₚₗ[ℤ] ℤ) →
        (((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℤ) →ₚₗ[ℤ ⧸ Ideal.span {(2 : ℤ)}]
          ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℤ))) := by
  intro hinj
  let Q := ℤ ⧸ Ideal.span {(2 : ℤ)}
  have h2Q : algebraMap ℤ Q 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (2 : ℤ))
  have hbc : ((2 : ℤ) • (id : ℤ →ₚₗ[ℤ] ℤ)).baseChange Q = (0 : ℤ →ₚₗ[ℤ] ℤ).baseChange Q := by
    rw [baseChange_smul, baseChange_zero, smul_eq_algebraMap_smul, h2Q, _root_.zero_smul]
  have hzero : (2 : ℤ) • (id : ℤ →ₚₗ[ℤ] ℤ) = 0 := hinj hbc
  have hg := congr(ground $hzero (1 : ℤ))
  rw [ground_smul, Pi.smul_apply, ground_id_apply, smul_eq_mul, mul_one, ground_zero,
    Pi.zero_apply] at hg
  omega

end Witnesses

end PolynomialLaw
