module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Hom-Modules, Multiplicative Hom-Algebras, and Hom-Associativity

Foundational theory of Hom-modules and multiplicative Hom-algebras over a commutative ring `R`,
including Hom-module morphisms, Hom-algebras, Hom-algebra morphisms, the Hom-associator,
Hom-associative, Hom-alternative, and Hom-Jordan algebras, the anticommutator plus Hom-algebra,
and Yau twisting of ordinary algebras along algebra endomorphisms.

## Main declarations

- `HomModule`, `HomModuleHom`, `HomModuleEquiv`: `R`-modules equipped with an `R`-linear
  self-map, together with their morphisms and equivalences.
- `HomAlgebra`, `HomAlgebraHom`: multiplicative Hom-algebras `(A, μ, α)` over `R` and their
  morphisms.
- `HomAlgebra.homAssociator`: the Hom-associator
  $\mathrm{as}_A(x, y, z) = \mu(\mu(x, y), \alpha(z)) - \mu(\alpha(x), \mu(y, z))$.
- `HomAlgebra.IsHomAssociative`, `HomAlgebra.IsLeftHomAlternative`,
  `HomAlgebra.IsRightHomAlternative`, `HomAlgebra.IsHomAlternative`,
  `HomAlgebra.IsCommutative`, `HomAlgebra.IsHomJordan`: defining predicates for Hom-associative,
  Hom-alternative, and Hom-Jordan algebras.
- `HomAlgebra.plus`: the plus Hom-algebra $A^+ = (A, x \ast y = x y + y x, \alpha)$ and the
  theorems that `A.plus` is Hom-Jordan whenever `A` is Hom-alternative (in particular, whenever
  `A` is Hom-associative).
- `HomAlgebra.ofNonUnitalAlg`, `HomAlgebra.yauTwist`, `HomAlgebra.ofNonUnitalAlgTwist`:
  untwisted Hom-algebras from ordinary non-unital algebras and Yau's twisting deformation
  $A_\alpha = (A, \alpha \circ \mu, \alpha)$ along an algebra endomorphism $\alpha$.

## References

* Sylvain Attan, *Bimodules over Hom-Jordan and Hom-alternative algebras*, arXiv:1804.00835
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### 1. Hom-Modules and Morphisms -/

section HomModule

/-- A *Hom-module* over a commutative ring `R` is an `R`-module `M` equipped with an `R`-linear
self-map `α : M →ₗ[R] M`. -/
@[ext]
structure HomModule (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The twisting `R`-linear endomorphism of `M`. -/
  twist : M →ₗ[R] M

namespace HomModule

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

variable (R M) in
/-- The trivial Hom-module `(M, id_M)` with identity twisting map. -/
def id : HomModule R M where
  twist := LinearMap.id

/-- Definitional unfolding of `HomModule.id`. -/
theorem id_def : (HomModule.id R M).twist = LinearMap.id := rfl

/-- Evaluation of the twist map on `HomModule.id`. -/
@[simp, grind =]
theorem id_twist (m : M) : (HomModule.id R M).twist m = m := rfl

/-- Inhabited instance on `HomModule R M` given by the identity twist. -/
instance instInhabited : Inhabited (HomModule R M) := ⟨HomModule.id R M⟩

/-- The `n`-fold iterate of the twisting endomorphism of a Hom-module. -/
def twistPow (V : HomModule R M) (n : ℕ) : Module.End R M := V.twist ^ n

/-- Definitional unfolding of `HomModule.twistPow`. -/
theorem twistPow_def (V : HomModule R M) (n : ℕ) : V.twistPow n = V.twist ^ n := rfl

/-- The `0`-th iterate of the twist map is the identity. -/
@[simp, grind =]
theorem twistPow_zero (V : HomModule R M) : V.twistPow 0 = LinearMap.id := rfl

/-- The `1`-st iterate of the twist map is `V.twist`. -/
@[simp, grind =]
theorem twistPow_one (V : HomModule R M) : V.twistPow 1 = V.twist := pow_one _

/-- Recursive step for `twistPow`: `α^(n+1)(m) = α(α^n(m))`. -/
@[simp, grind =]
theorem twistPow_succ_apply (V : HomModule R M) (n : ℕ) (m : M) :
    V.twistPow (n + 1) m = V.twist (V.twistPow n m) := by
  simp only [twistPow_def, pow_succ', mul_apply_eq_comp]

/-- Alternate recursive step `α^(n+1)(m) = α^n(α(m))`. -/
theorem twistPow_succ_apply' (V : HomModule R M) (n : ℕ) (m : M) :
    V.twistPow (n + 1) m = V.twistPow n (V.twist m) := by
  simp only [twistPow_def, pow_succ, mul_apply_eq_comp]

/-- Additivity of exponents for `twistPow`. -/
theorem twistPow_add_apply (V : HomModule R M) (m n : ℕ) (x : M) :
    V.twistPow (m + n) x = V.twistPow m (V.twistPow n x) := by
  simp only [twistPow_def, pow_add, mul_apply_eq_comp]

/-- Evaluation of `twistPow` on `HomModule.id` is the identity. -/
@[simp, grind =]
theorem id_twistPow_apply (n : ℕ) (m : M) : (HomModule.id R M).twistPow n m = m := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- Direct sum (product) Hom-module `(M × N, α_M × α_N)`. -/
def prod (V : HomModule R M) (W : HomModule R N) : HomModule R (M × N) where
  twist :=
    { toFun := fun x ↦ (V.twist x.1, W.twist x.2)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp }

/-- Evaluation of the twist map on a product Hom-module. -/
@[simp, grind =]
theorem prod_twist_apply (V : HomModule R M) (W : HomModule R N) (x : M × N) :
    (V.prod W).twist x = (V.twist x.1, W.twist x.2) := rfl

end HomModule

/-- A morphism of Hom-modules `f : (M, α_M) → (N, α_N)` is an `R`-linear map commuting with the
twisting endomorphisms: `f ∘ α_M = α_N ∘ f`. -/
@[ext]
structure HomModuleHom {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (V : HomModule R M) (W : HomModule R N) where
  /-- The underlying `R`-linear map. -/
  toLinearMap : M →ₗ[R] N
  /-- Commutation with the twisting endomorphisms: `f (α_M m) = α_N (f m)`. -/
  map_twist' : ∀ m : M, toLinearMap (V.twist m) = W.twist (toLinearMap m)

namespace HomModuleHom

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {V : HomModule R M} {W : HomModule R N} {U : HomModule R P}

/-- Coercion of a Hom-module morphism to a function `M → N`. -/
instance : FunLike (HomModuleHom V W) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

/-- Coercion to `M →ₗ[R] N` agrees with `toLinearMap`. -/
@[simp, grind =]
theorem coe_toLinearMap (f : HomModuleHom V W) (m : M) : f.toLinearMap m = f m := rfl

/-- A Hom-module morphism preserves addition. -/
@[simp]
theorem map_add (f : HomModuleHom V W) (x y : M) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

/-- A Hom-module morphism preserves zero. -/
@[simp]
theorem map_zero (f : HomModuleHom V W) : f 0 = 0 := f.toLinearMap.map_zero

/-- A Hom-module morphism preserves negation. -/
@[simp]
theorem map_neg (f : HomModuleHom V W) (x : M) : f (-x) = -f x := f.toLinearMap.map_neg x

/-- A Hom-module morphism preserves subtraction. -/
@[simp]
theorem map_sub (f : HomModuleHom V W) (x y : M) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

/-- A Hom-module morphism preserves scalar multiplication. -/
@[simp]
theorem map_smul (f : HomModuleHom V W) (r : R) (x : M) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- A Hom-module morphism commutes with the twisting endomorphisms. -/
@[simp, grind =]
theorem map_twist (f : HomModuleHom V W) (m : M) : f (V.twist m) = W.twist (f m) :=
  f.map_twist' m

/-- Composition form of `map_twist`: `f ∘ α_M = α_N ∘ f`. -/
theorem comp_twist (f : HomModuleHom V W) :
    f.toLinearMap.comp V.twist = W.twist.comp f.toLinearMap :=
  LinearMap.ext fun m ↦ f.map_twist m

/-- A Hom-module morphism commutes with all iterates of the twisting endomorphisms. -/
@[simp, grind =]
theorem map_twistPow (f : HomModuleHom V W) (n : ℕ) (m : M) :
    f (V.twistPow n m) = W.twistPow n (f m) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- The identity morphism on a Hom-module. -/
def id (V : HomModule R M) : HomModuleHom V V where
  toLinearMap := LinearMap.id
  map_twist' _ := rfl

/-- Evaluation of the identity Hom-module morphism. -/
@[simp, grind =]
theorem id_apply (V : HomModule R M) (m : M) : HomModuleHom.id V m = m := rfl

/-- Composition of Hom-module morphisms. -/
def comp (g : HomModuleHom W U) (f : HomModuleHom V W) : HomModuleHom V U where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_twist' m := by simp

/-- Evaluation of a composition of Hom-module morphisms. -/
@[simp, grind =]
theorem comp_apply (g : HomModuleHom W U) (f : HomModuleHom V W) (m : M) :
    (g.comp f) m = g (f m) := rfl

end HomModuleHom

/-- An equivalence (isomorphism) of Hom-modules. -/
@[ext]
structure HomModuleEquiv {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (V : HomModule R M) (W : HomModule R N) where
  /-- The underlying `R`-linear equivalence. -/
  toLinearEquiv : M ≃ₗ[R] N
  /-- Commutation with the twisting endomorphisms. -/
  map_twist' : ∀ m : M, toLinearEquiv (V.twist m) = W.twist (toLinearEquiv m)

namespace HomModuleEquiv

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {V : HomModule R M} {W : HomModule R N}

/-- Coercion of a Hom-module equivalence to a function `M → N`. -/
instance : FunLike (HomModuleEquiv V W) M N where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂
    congr
    exact DFunLike.coe_injective h

/-- Inverse of a Hom-module equivalence. -/
def symm (e : HomModuleEquiv V W) : HomModuleEquiv W V where
  toLinearEquiv := e.toLinearEquiv.symm
  map_twist' n := e.toLinearEquiv.injective (by simp [e.map_twist'])

/-- Evaluation of `e.symm (e m)`. -/
@[simp, grind =]
theorem symm_apply_apply (e : HomModuleEquiv V W) (m : M) : e.symm (e m) = m :=
  e.toLinearEquiv.symm_apply_apply m

/-- Evaluation of `e (e.symm n)`. -/
@[simp, grind =]
theorem apply_symm_apply (e : HomModuleEquiv V W) (n : N) : e (e.symm n) = n :=
  e.toLinearEquiv.apply_symm_apply n

/-- Commutation with the twisting endomorphisms. -/
@[simp, grind =]
theorem map_twist (e : HomModuleEquiv V W) (m : M) : e (V.twist m) = W.twist (e m) :=
  e.map_twist' m

/-- Underlying Hom-module morphism of a Hom-module equivalence. -/
def toHomModuleHom (e : HomModuleEquiv V W) : HomModuleHom V W where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_twist' := e.map_twist'

/-- Evaluation of `toHomModuleHom`. -/
@[simp, grind =]
theorem toHomModuleHom_apply (e : HomModuleEquiv V W) (m : M) : e.toHomModuleHom m = e m := rfl

end HomModuleEquiv

end HomModule

/-! ### 2. Multiplicative Hom-Algebras and Morphisms -/

section HomAlgebra

/-- A *multiplicative Hom-algebra* over a commutative ring `R` is an `R`-module `A` equipped with
an `R`-bilinear multiplication `mul : A →ₗ[R] A →ₗ[R] A` and an `R`-linear twisting map
`twist : A →ₗ[R] A` satisfying multiplicativity `twist (mul x y) = mul (twist x) (twist y)`. -/
@[ext]
structure HomAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomModule R A where
  /-- The `R`-bilinear multiplication map `A × A → A`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- Multiplicativity: `α (x * y) = α x * α y`. -/
  map_mul' : ∀ x y : A, twist (mul x y) = mul (twist x) (twist y)

namespace HomAlgebra

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- Multiplicativity of the twisting map on a multiplicative Hom-algebra. -/
@[simp, grind =]
theorem map_mul (H : HomAlgebra R A) (x y : A) :
    H.twist (H.mul x y) = H.mul (H.twist x) (H.twist y) :=
  H.map_mul' x y

/-- Multiplicativity of all iterates `α^n` of the twisting map. -/
@[simp, grind =]
theorem map_twistPow_mul (H : HomAlgebra R A) (n : ℕ) (x y : A) :
    H.twistPow n (H.mul x y) = H.mul (H.twistPow n x) (H.twistPow n y) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- Tensor-product form of the multiplication `A ⊗[R] A →ₗ[R] A`. -/
noncomputable def mulTensor (H : HomAlgebra R A) : TensorProduct R A A →ₗ[R] A :=
  TensorProduct.lift H.mul

/-- Evaluation of `mulTensor` on pure tensors. -/
@[simp, grind =]
theorem mulTensor_tmul (H : HomAlgebra R A) (x y : A) :
    H.mulTensor (TensorProduct.tmul R x y) = H.mul x y := rfl

/-- Tensor-product multiplicativity: `α ∘ μ = μ ∘ (α ⊗ α)`. -/
theorem twist_comp_mulTensor (H : HomAlgebra R A) :
    H.twist.comp H.mulTensor = H.mulTensor.comp (TensorProduct.map H.twist H.twist) := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp

/-- The *Hom-associator* of a Hom-algebra `H`:
`as_H(x, y, z) = (x * y) * α(z) - α(x) * (y * z)`. -/
def homAssociator (H : HomAlgebra R A) (x y z : A) : A :=
  H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z)

/-- Definitional unfolding of `HomAlgebra.homAssociator`. -/
theorem homAssociator_def (H : HomAlgebra R A) (x y z : A) :
    H.homAssociator x y z = H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z) := rfl

/-- The Hom-associator is additive in its first argument. -/
theorem homAssociator_add_left (H : HomAlgebra R A) (x₁ x₂ y z : A) :
    H.homAssociator (x₁ + x₂) y z = H.homAssociator x₁ y z + H.homAssociator x₂ y z := by
  simp only [homAssociator_def, map_add, LinearMap.add_apply]
  abel

/-- The Hom-associator is additive in its second argument. -/
theorem homAssociator_add_mid (H : HomAlgebra R A) (x y₁ y₂ z : A) :
    H.homAssociator x (y₁ + y₂) z = H.homAssociator x y₁ z + H.homAssociator x y₂ z := by
  simp only [homAssociator_def, map_add, LinearMap.add_apply]
  abel

/-- The Hom-associator is additive in its third argument. -/
theorem homAssociator_add_right (H : HomAlgebra R A) (x y z₁ z₂ : A) :
    H.homAssociator x y (z₁ + z₂) = H.homAssociator x y z₁ + H.homAssociator x y z₂ := by
  simp only [homAssociator_def, map_add]
  abel

/-- The Hom-associator vanishes when any argument is `0`. -/
@[simp]
theorem homAssociator_zero_left (H : HomAlgebra R A) (y z : A) :
    H.homAssociator 0 y z = 0 := by simp [homAssociator_def]

/-- The Hom-associator vanishes when its second argument is `0`. -/
@[simp]
theorem homAssociator_zero_mid (H : HomAlgebra R A) (x z : A) :
    H.homAssociator x 0 z = 0 := by simp [homAssociator_def]

/-- The Hom-associator vanishes when its third argument is `0`. -/
@[simp]
theorem homAssociator_zero_right (H : HomAlgebra R A) (x y : A) :
    H.homAssociator x y 0 = 0 := by simp [homAssociator_def]

/-- The Hom-associator commutes with the twisting map. -/
theorem map_twist_homAssociator (H : HomAlgebra R A) (x y z : A) :
    H.twist (H.homAssociator x y z) = H.homAssociator (H.twist x) (H.twist y) (H.twist z) := by
  simp [homAssociator_def]

/-- The Hom-associator commutes with iterates of the twisting map. -/
theorem map_twistPow_homAssociator (H : HomAlgebra R A) (n : ℕ) (x y z : A) :
    H.twistPow n (H.homAssociator x y z) =
      H.homAssociator (H.twistPow n x) (H.twistPow n y) (H.twistPow n z) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih, map_twist_homAssociator]

variable (R A) in
/-- The zero Hom-algebra on an `R`-module `A` with identity twist and zero multiplication. -/
def zero : HomAlgebra R A where
  twist := LinearMap.id
  mul := 0
  map_mul' _ _ := by simp

/-- Evaluation of the twist map on `HomAlgebra.zero`. -/
@[simp, grind =]
theorem zero_twist (x : A) : (HomAlgebra.zero R A).twist x = x := rfl

/-- Evaluation of multiplication on `HomAlgebra.zero`. -/
@[simp, grind =]
theorem zero_mul_apply (x y : A) : (HomAlgebra.zero R A).mul x y = 0 := rfl

/-- Inhabited instance on `HomAlgebra R A`. -/
instance instInhabited : Inhabited (HomAlgebra R A) := ⟨HomAlgebra.zero R A⟩

/-! ### 3. Hom-Associative, Hom-Alternative, and Hom-Jordan Algebras -/

/-- A multiplicative Hom-algebra `H` is *Hom-associative* if its Hom-associator vanishes
identically: `as_H(x, y, z) = 0` for all `x, y, z`. -/
class IsHomAssociative (H : HomAlgebra R A) : Prop where
  /-- Vanishing of the Hom-associator. -/
  homAssociator_eq_zero : ∀ x y z : A, H.homAssociator x y z = 0

/-- Characterization of `IsHomAssociative` via vanishing of `homAssociator`. -/
@[simp, grind =]
theorem isHomAssociative_iff (H : HomAlgebra R A) :
    H.IsHomAssociative ↔ ∀ x y z : A, H.homAssociator x y z = 0 :=
  ⟨fun h ↦ h.homAssociator_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Equality form of Hom-associativity: `(x * y) * α(z) = α(x) * (y * z)`. -/
theorem IsHomAssociative.mul_mul_twist {H : HomAlgebra R A} [H.IsHomAssociative] (x y z : A) :
    H.mul (H.mul x y) (H.twist z) = H.mul (H.twist x) (H.mul y z) :=
  sub_eq_zero.mp (IsHomAssociative.homAssociator_eq_zero x y z)

/-- A multiplicative Hom-algebra `H` is *left Hom-alternative* if `as_H(x, x, y) = 0` for all
`x, y`. -/
class IsLeftHomAlternative (H : HomAlgebra R A) : Prop where
  /-- Left Hom-alternativity: `as_H(x, x, y) = 0`. -/
  left_hom_alt : ∀ x y : A, H.homAssociator x x y = 0

/-- Characterization of `IsLeftHomAlternative`. -/
@[simp, grind =]
theorem isLeftHomAlternative_iff (H : HomAlgebra R A) :
    H.IsLeftHomAlternative ↔ ∀ x y : A, H.homAssociator x x y = 0 :=
  ⟨fun h ↦ h.left_hom_alt, fun h ↦ ⟨h⟩⟩

/-- A multiplicative Hom-algebra `H` is *right Hom-alternative* if `as_H(x, y, y) = 0` for all
`x, y`. -/
class IsRightHomAlternative (H : HomAlgebra R A) : Prop where
  /-- Right Hom-alternativity: `as_H(x, y, y) = 0`. -/
  right_hom_alt : ∀ x y : A, H.homAssociator x y y = 0

/-- Characterization of `IsRightHomAlternative`. -/
@[simp, grind =]
theorem isRightHomAlternative_iff (H : HomAlgebra R A) :
    H.IsRightHomAlternative ↔ ∀ x y : A, H.homAssociator x y y = 0 :=
  ⟨fun h ↦ h.right_hom_alt, fun h ↦ ⟨h⟩⟩

/-- A multiplicative Hom-algebra `H` is *Hom-alternative* if it is both left and right
Hom-alternative. -/
class IsHomAlternative (H : HomAlgebra R A) : Prop extends
    H.IsLeftHomAlternative, H.IsRightHomAlternative

/-- Characterization of `IsHomAlternative` as left and right Hom-alternativity. -/
theorem isHomAlternative_iff (H : HomAlgebra R A) :
    H.IsHomAlternative ↔ H.IsLeftHomAlternative ∧ H.IsRightHomAlternative :=
  ⟨fun h ↦ ⟨h.toIsLeftHomAlternative, h.toIsRightHomAlternative⟩, fun ⟨hl, hr⟩ ↦ { hl, hr with }⟩

/-- Every Hom-associative algebra is Hom-alternative. -/
instance (priority := 100) IsHomAssociative.toIsHomAlternative {H : HomAlgebra R A}
    [H.IsHomAssociative] : H.IsHomAlternative where
  left_hom_alt x y := IsHomAssociative.homAssociator_eq_zero x x y
  right_hom_alt x y := IsHomAssociative.homAssociator_eq_zero x y y

/-- Linearized left Hom-alternativity: `as_H(x, y, z) = -as_H(y, x, z)`. -/
theorem IsLeftHomAlternative.homAssociator_swap_left {H : HomAlgebra R A}
    [H.IsLeftHomAlternative] (x y z : A) :
    H.homAssociator x y z = -H.homAssociator y x z := by
  have h := IsLeftHomAlternative.left_hom_alt (H := H) (x + y) z
  rw [homAssociator_add_left, homAssociator_add_mid, homAssociator_add_mid,
    IsLeftHomAlternative.left_hom_alt (H := H) x z,
    IsLeftHomAlternative.left_hom_alt (H := H) y z, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Linearized right Hom-alternativity: `as_H(x, y, z) = -as_H(x, z, y)`. -/
theorem IsRightHomAlternative.homAssociator_swap_right {H : HomAlgebra R A}
    [H.IsRightHomAlternative] (x y z : A) :
    H.homAssociator x y z = -H.homAssociator x z y := by
  have h := IsRightHomAlternative.right_hom_alt (H := H) x (y + z)
  rw [homAssociator_add_mid, homAssociator_add_right, homAssociator_add_right,
    IsRightHomAlternative.right_hom_alt (H := H) x y,
    IsRightHomAlternative.right_hom_alt (H := H) x z, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Outer swap in a Hom-alternative algebra: `as_H(x, y, z) = -as_H(z, y, x)`. -/
theorem IsHomAlternative.homAssociator_swap_outer {H : HomAlgebra R A}
    [H.IsHomAlternative] (x y z : A) :
    H.homAssociator x y z = -H.homAssociator z y x := by
  rw [IsLeftHomAlternative.homAssociator_swap_left,
    IsRightHomAlternative.homAssociator_swap_right,
    IsLeftHomAlternative.homAssociator_swap_left]
  abel

/-- Every Hom-alternative algebra satisfies `2 • as_H(x, y, x) = 0`. -/
theorem IsHomAlternative.two_nsmul_homAssociator_diag {H : HomAlgebra R A}
    [H.IsHomAlternative] (x y : A) :
    2 • H.homAssociator x y x = 0 := by
  have h := IsHomAlternative.homAssociator_swap_outer (H := H) x y x
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr h

/-- Hom-flexibility `as_H(x, y, x) = 0` of a Hom-alternative algebra when `2` is invertible
in `R`. -/
theorem IsHomAlternative.homAssociator_diag {H : HomAlgebra R A}
    [H.IsHomAlternative] [Invertible (2 : R)] (x y : A) :
    H.homAssociator x y x = 0 := by
  have h : (2 : R) • H.homAssociator x y x = 0 := by
    simpa [two_smul, two_nsmul] using IsHomAlternative.two_nsmul_homAssociator_diag (H := H) x y
  simpa [smul_smul] using congrArg (⅟(2 : R) • ·) h

/-- A multiplicative Hom-algebra `H` is *commutative* if `H.mul x y = H.mul y x` for all `x, y`. -/
class IsCommutative (H : HomAlgebra R A) : Prop where
  /-- Commutativity of multiplication: `x * y = y * x`. -/
  mul_comm : ∀ x y : A, H.mul x y = H.mul y x

/-- Characterization of `IsCommutative`. -/
@[simp, grind =]
theorem isCommutative_iff (H : HomAlgebra R A) :
    H.IsCommutative ↔ ∀ x y : A, H.mul x y = H.mul y x :=
  ⟨fun h ↦ h.mul_comm, fun h ↦ ⟨h⟩⟩

/-- A multiplicative Hom-algebra `H` is *Hom-Jordan* (in Yau's sense) if it is commutative and
satisfies the Hom-Jordan identity `as_H(x * x, α(y), α(x)) = 0` for all `x, y`. -/
class IsHomJordan (H : HomAlgebra R A) : Prop extends H.IsCommutative where
  /-- The Hom-Jordan identity `as_H(x^2, α(y), α(x)) = 0`. -/
  hom_jordan : ∀ x y : A, H.homAssociator (H.mul x x) (H.twist y) (H.twist x) = 0

/-- Characterization of `IsHomJordan`. -/
theorem isHomJordan_iff (H : HomAlgebra R A) :
    H.IsHomJordan ↔ H.IsCommutative ∧
      ∀ x y : A, H.homAssociator (H.mul x x) (H.twist y) (H.twist x) = 0 :=
  ⟨fun h ↦ ⟨h.toIsCommutative, h.hom_jordan⟩, fun ⟨hc, hj⟩ ↦ { hc with hom_jordan := hj }⟩

/-- Makhlouf's Hom-Jordan identity `as_H(x^2, y, α(x)) = 0` implies Yau's Hom-Jordan identity
`as_H(x^2, α(y), α(x)) = 0` (by substituting `α(y)` for `y`). -/
theorem IsHomJordan.ofMakhlouf {H : HomAlgebra R A} [H.IsCommutative]
    (hM : ∀ x y : A, H.homAssociator (H.mul x x) y (H.twist x) = 0) :
    H.IsHomJordan where
  mul_comm := IsCommutative.mul_comm
  hom_jordan x y := hM x (H.twist y)

end HomAlgebra

/-! ### 4. Morphisms of Hom-Algebras -/

/-- A morphism of multiplicative Hom-algebras `f : H₁ → H₂` is a Hom-module morphism preserving
multiplication: `f (x * y) = f x * f y`. -/
@[ext]
structure HomAlgebraHom {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A]
    {B : Type w} [AddCommGroup B] [Module R B]
    (H₁ : HomAlgebra R A) (H₂ : HomAlgebra R B) extends
    HomModuleHom H₁.toHomModule H₂.toHomModule where
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : A, toLinearMap (H₁.mul x y) = H₂.mul (toLinearMap x) (toLinearMap y)

namespace HomAlgebraHom

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B} {H₃ : HomAlgebra R C}

/-- Coercion of a Hom-algebra morphism to a function `A → B`. -/
instance : FunLike (HomAlgebraHom H₁ H₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- Evaluation of `toHomModuleHom` on a Hom-algebra morphism. -/
@[simp, grind =]
theorem coe_toHomModuleHom (f : HomAlgebraHom H₁ H₂) (x : A) : f.toHomModuleHom x = f x := rfl

/-- A Hom-algebra morphism preserves addition. -/
@[simp]
theorem map_add (f : HomAlgebraHom H₁ H₂) (x y : A) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

/-- A Hom-algebra morphism preserves zero. -/
@[simp]
theorem map_zero (f : HomAlgebraHom H₁ H₂) : f 0 = 0 := f.toLinearMap.map_zero

/-- A Hom-algebra morphism preserves negation. -/
@[simp]
theorem map_neg (f : HomAlgebraHom H₁ H₂) (x : A) : f (-x) = -f x := f.toLinearMap.map_neg x

/-- A Hom-algebra morphism preserves subtraction. -/
@[simp]
theorem map_sub (f : HomAlgebraHom H₁ H₂) (x y : A) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

/-- A Hom-algebra morphism preserves scalar multiplication. -/
@[simp]
theorem map_smul (f : HomAlgebraHom H₁ H₂) (r : R) (x : A) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- A Hom-algebra morphism commutes with twisting maps. -/
@[simp, grind =]
theorem map_twist (f : HomAlgebraHom H₁ H₂) (x : A) : f (H₁.twist x) = H₂.twist (f x) :=
  f.map_twist' x

/-- A Hom-algebra morphism preserves multiplication. -/
@[simp, grind =]
theorem map_mul (f : HomAlgebraHom H₁ H₂) (x y : A) : f (H₁.mul x y) = H₂.mul (f x) (f y) :=
  f.map_mul' x y

/-- A Hom-algebra morphism preserves the Hom-associator. -/
theorem map_homAssociator (f : HomAlgebraHom H₁ H₂) (x y z : A) :
    f (H₁.homAssociator x y z) = H₂.homAssociator (f x) (f y) (f z) := by
  simp [HomAlgebra.homAssociator_def]

/-- Identity Hom-algebra morphism. -/
def id (H : HomAlgebra R A) : HomAlgebraHom H H where
  toHomModuleHom := HomModuleHom.id H.toHomModule
  map_mul' _ _ := rfl

/-- Evaluation of the identity Hom-algebra morphism. -/
@[simp, grind =]
theorem id_apply (H : HomAlgebra R A) (x : A) : HomAlgebraHom.id H x = x := rfl

/-- Composition of Hom-algebra morphisms. -/
def comp (g : HomAlgebraHom H₂ H₃) (f : HomAlgebraHom H₁ H₂) : HomAlgebraHom H₁ H₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_mul' x y := by change g (f (H₁.mul x y)) = _; simp

/-- Evaluation of a composition of Hom-algebra morphisms. -/
@[simp, grind =]
theorem comp_apply (g : HomAlgebraHom H₂ H₃) (f : HomAlgebraHom H₁ H₂) (x : A) :
    (g.comp f) x = g (f x) := rfl

end HomAlgebraHom

/-! ### 5. The Plus Hom-Algebra `A⁺` -/

namespace HomAlgebra

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- The anticommutator *plus Hom-algebra* `A⁺ = (A, *, α)` of a multiplicative Hom-algebra
`H = (A, μ, α)`, with product `x * y = μ(x, y) + μ(y, x)` and the same twisting map `α`. -/
def plus (H : HomAlgebra R A) : HomAlgebra R A where
  twist := H.twist
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ H.mul x y + H.mul y x
          map_add' := fun y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun r y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_add]; rfl }
  map_mul' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, H.map_mul]

/-- The twisting map of `H.plus` is `H.twist`. -/
@[simp, grind =]
theorem plus_twist (H : HomAlgebra R A) : H.plus.twist = H.twist := rfl

/-- Evaluation of the plus product: `(H.plus).mul x y = H.mul x y + H.mul y x`. -/
@[simp, grind =]
theorem plus_mul_apply (H : HomAlgebra R A) (x y : A) :
    H.plus.mul x y = H.mul x y + H.mul y x := rfl

/-- The plus Hom-algebra is always commutative. -/
instance instIsCommutativePlus (H : HomAlgebra R A) : H.plus.IsCommutative where
  mul_comm x y := by simp only [plus_mul_apply, add_comm]

/-- **Hom-Teichmüller identity**: for every multiplicative Hom-algebra `H` and all `a, b, c, d`,
`as(a b, α(c), α(d)) - as(α(a), b c, α(d)) + as(α(a), α(b), c d) =
  as(a, b, c) α²(d) + α²(a) as(b, c, d)`. -/
theorem homTeichmuller (H : HomAlgebra R A) (a b c d : A) :
    H.homAssociator (H.mul a b) (H.twist c) (H.twist d) -
      H.homAssociator (H.twist a) (H.mul b c) (H.twist d) +
      H.homAssociator (H.twist a) (H.twist b) (H.mul c d) =
    H.mul (H.homAssociator a b c) (H.twist (H.twist d)) +
      H.mul (H.twist (H.twist a)) (H.homAssociator b c d) := by
  simp only [homAssociator_def, map_sub, LinearMap.sub_apply, H.map_mul]
  abel

/-- In any Hom-alternative algebra, `2 • as_H(x * x, α(y), α(x)) = 0` (characteristic-free). -/
theorem IsHomAlternative.two_nsmul_homAssociator_sq {H : HomAlgebra R A} [H.IsHomAlternative]
    (x y : A) :
    2 • H.homAssociator (H.mul x x) (H.twist y) (H.twist x) = 0 := by
  have ht := H.homTeichmuller x x y x
  rw [IsLeftHomAlternative.left_hom_alt (H := H) x y,
    IsLeftHomAlternative.left_hom_alt (H := H) (H.twist x) (H.mul y x),
    add_zero, map_zero, LinearMap.zero_apply, zero_add] at ht
  have h1 : H.homAssociator (H.mul x x) (H.twist y) (H.twist x) =
      H.homAssociator (H.twist x) (H.mul x y) (H.twist x) +
        H.mul (H.twist (H.twist x)) (H.homAssociator x y x) :=
    eq_add_of_sub_eq' ht
  rw [h1, smul_add, IsHomAlternative.two_nsmul_homAssociator_diag (H := H), zero_add,
    ← map_nsmul, IsHomAlternative.two_nsmul_homAssociator_diag (H := H), map_zero]

/-- **Yau's Theorem**: the plus Hom-algebra `A⁺ = (A, x * y + y * x, α)` of any Hom-alternative
algebra `A` is a Hom-Jordan algebra (over any commutative ring `R`). -/
instance IsHomAlternative.instIsHomJordanPlus {H : HomAlgebra R A} [H.IsHomAlternative] :
    H.plus.IsHomJordan where
  mul_comm := (instIsCommutativePlus H).mul_comm
  hom_jordan x y := by
    have hL : H.mul (H.twist (H.mul x x)) (H.mul (H.twist x) (H.twist y)) =
        H.mul (H.twist (H.twist x)) (H.mul (H.mul x x) (H.twist y)) := by
      have h1 : H.mul (H.mul (H.twist x) (H.twist x)) (H.twist (H.mul x y)) =
          H.mul (H.twist (H.twist x)) (H.mul (H.twist x) (H.mul x y)) :=
        sub_eq_zero.mp (IsLeftHomAlternative.left_hom_alt (H := H) (H.twist x) (H.mul x y))
      have h2 : H.mul (H.mul x x) (H.twist y) = H.mul (H.twist x) (H.mul x y) :=
        sub_eq_zero.mp (IsLeftHomAlternative.left_hom_alt (H := H) x y)
      rw [H.map_mul, ← H.map_mul x y, h1, h2]
    have hR : H.mul (H.mul (H.twist y) (H.twist x)) (H.twist (H.mul x x)) =
        H.mul (H.mul (H.twist y) (H.mul x x)) (H.twist (H.twist x)) := by
      have h1 : H.mul (H.mul (H.mul y x) (H.twist x)) (H.twist (H.twist x)) =
          H.mul (H.twist (H.mul y x)) (H.mul (H.twist x) (H.twist x)) :=
        sub_eq_zero.mp (IsRightHomAlternative.right_hom_alt (H := H) (H.mul y x) (H.twist x))
      have h2 : H.mul (H.mul y x) (H.twist x) = H.mul (H.twist y) (H.mul x x) :=
        sub_eq_zero.mp (IsRightHomAlternative.right_hom_alt (H := H) y x)
      rw [← H.map_mul y x, H.map_mul x x, ← h1, h2]
    have hA : H.homAssociator (H.mul x x) (H.twist y) (H.twist x) =
        -H.homAssociator (H.twist x) (H.twist y) (H.mul x x) :=
      IsHomAlternative.homAssociator_swap_outer (H := H) (H.mul x x) (H.twist y) (H.twist x)
    have h2sq : 2 • H.homAssociator (H.mul x x) (H.twist y) (H.twist x) = 0 :=
      IsHomAlternative.two_nsmul_homAssociator_sq (H := H) x y
    have h1term :
        H.mul (H.mul (H.mul x x) (H.twist y)) (H.twist (H.twist x)) +
          H.mul (H.mul (H.twist y) (H.mul x x)) (H.twist (H.twist x)) +
          H.mul (H.twist (H.twist x)) (H.mul (H.mul x x) (H.twist y)) +
          H.mul (H.twist (H.twist x)) (H.mul (H.twist y) (H.mul x x)) -
        (H.mul (H.twist (H.mul x x)) (H.mul (H.twist y) (H.twist x)) +
          H.mul (H.twist (H.mul x x)) (H.mul (H.twist x) (H.twist y)) +
          H.mul (H.mul (H.twist y) (H.twist x)) (H.twist (H.mul x x)) +
          H.mul (H.mul (H.twist x) (H.twist y)) (H.twist (H.mul x x))) =
        2 • H.homAssociator (H.mul x x) (H.twist y) (H.twist x) := by
      rw [hL, hR, two_nsmul]
      nth_rw 2 [hA]
      simp only [homAssociator_def]
      abel
    have hgoal :
        H.plus.homAssociator (H.plus.mul x x) (H.plus.twist y) (H.plus.twist x) =
          2 • (H.mul (H.mul (H.mul x x) (H.twist y)) (H.twist (H.twist x)) +
            H.mul (H.mul (H.twist y) (H.mul x x)) (H.twist (H.twist x)) +
            H.mul (H.twist (H.twist x)) (H.mul (H.mul x x) (H.twist y)) +
            H.mul (H.twist (H.twist x)) (H.mul (H.twist y) (H.mul x x)) -
          (H.mul (H.twist (H.mul x x)) (H.mul (H.twist y) (H.twist x)) +
            H.mul (H.twist (H.mul x x)) (H.mul (H.twist x) (H.twist y)) +
            H.mul (H.mul (H.twist y) (H.twist x)) (H.twist (H.mul x x)) +
            H.mul (H.mul (H.twist x) (H.twist y)) (H.twist (H.mul x x)))) := by
      simp only [homAssociator_def, plus_mul_apply, plus_twist, map_add, LinearMap.add_apply,
        two_nsmul]
      abel
    rw [hgoal, h1term, h2sq, smul_zero]

/-- Corollary: the plus Hom-algebra of any Hom-associative algebra is Hom-Jordan. -/
theorem IsHomAssociative.isHomJordan_plus {H : HomAlgebra R A} [H.IsHomAssociative] :
    H.plus.IsHomJordan :=
  inferInstance

/-! ### 6. Yau Twisting of Hom-Algebras -/

/-- **Yau twisting** of a multiplicative Hom-algebra `H` by a Hom-algebra endomorphism `α` (or an
ordinary algebra endomorphism when `H = ofNonUnitalAlg`): replaces `μ` by `α ∘ μ` and `H.twist`
by `α ∘ H.twist`. -/
def yauTwist (H : HomAlgebra R A) (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (H.mul x y) = H.mul (α x) (α y))
    (hcomm : ∀ x : A, α (H.twist x) = H.twist (α x)) : HomAlgebra R A where
  twist := α.comp H.twist
  mul :=
    { toFun := fun x ↦ α.comp (H.mul x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  map_mul' x y := by
    change α (H.twist (α (H.mul x y))) = α (H.mul (α (H.twist x)) (α (H.twist y)))
    rw [← hcomm, H.map_mul, ← hα]

/-- Evaluation of the twist map of `H.yauTwist α hα hcomm`. -/
@[simp, grind =]
theorem yauTwist_twist_apply (H : HomAlgebra R A) (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (H.mul x y) = H.mul (α x) (α y))
    (hcomm : ∀ x : A, α (H.twist x) = H.twist (α x)) (x : A) :
    (H.yauTwist α hα hcomm).twist x = α (H.twist x) := rfl

/-- Evaluation of the multiplication of `H.yauTwist α hα hcomm`. -/
@[simp, grind =]
theorem yauTwist_mul_apply (H : HomAlgebra R A) (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (H.mul x y) = H.mul (α x) (α y))
    (hcomm : ∀ x : A, α (H.twist x) = H.twist (α x)) (x y : A) :
    (H.yauTwist α hα hcomm).mul x y = α (H.mul x y) := rfl

/-- The Hom-associator of `H.yauTwist α hα hcomm` equals `α² ∘ as_H`. -/
theorem yauTwist_homAssociator (H : HomAlgebra R A) (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (H.mul x y) = H.mul (α x) (α y))
    (hcomm : ∀ x : A, α (H.twist x) = H.twist (α x)) (x y z : A) :
    (H.yauTwist α hα hcomm).homAssociator x y z = α (α (H.homAssociator x y z)) := by
  simp only [homAssociator_def, yauTwist_mul_apply, yauTwist_twist_apply, map_sub]
  rw [← hα, ← hα]

/-- Yau twisting preserves Hom-associativity. -/
instance isHomAssociative_yauTwist (H : HomAlgebra R A) [H.IsHomAssociative] (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (H.mul x y) = H.mul (α x) (α y))
    (hcomm : ∀ x : A, α (H.twist x) = H.twist (α x)) :
    (H.yauTwist α hα hcomm).IsHomAssociative where
  homAssociator_eq_zero x y z := by
    rw [yauTwist_homAssociator, IsHomAssociative.homAssociator_eq_zero, map_zero, map_zero]

/-- Yau twisting preserves Hom-alternativity. -/
instance isHomAlternative_yauTwist (H : HomAlgebra R A) [H.IsHomAlternative] (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (H.mul x y) = H.mul (α x) (α y))
    (hcomm : ∀ x : A, α (H.twist x) = H.twist (α x)) :
    (H.yauTwist α hα hcomm).IsHomAlternative where
  left_hom_alt x y := by
    rw [yauTwist_homAssociator, IsLeftHomAlternative.left_hom_alt, map_zero, map_zero]
  right_hom_alt x y := by
    rw [yauTwist_homAssociator, IsRightHomAlternative.right_hom_alt, map_zero, map_zero]

/-- Yau twisting preserves commutativity. -/
instance isCommutative_yauTwist (H : HomAlgebra R A) [H.IsCommutative] (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (H.mul x y) = H.mul (α x) (α y))
    (hcomm : ∀ x : A, α (H.twist x) = H.twist (α x)) :
    (H.yauTwist α hα hcomm).IsCommutative where
  mul_comm x y := by
    simp only [yauTwist_mul_apply, IsCommutative.mul_comm]

/-- Yau twisting preserves the Hom-Jordan property. -/
instance isHomJordan_yauTwist (H : HomAlgebra R A) [H.IsHomJordan] (α : A →ₗ[R] A)
    (hα : ∀ x y : A, α (H.mul x y) = H.mul (α x) (α y))
    (hcomm : ∀ x : A, α (H.twist x) = H.twist (α x)) :
    (H.yauTwist α hα hcomm).IsHomJordan where
  mul_comm := (isCommutative_yauTwist H α hα hcomm).mul_comm
  hom_jordan x y := by
    rw [yauTwist_homAssociator, yauTwist_mul_apply, yauTwist_twist_apply, yauTwist_twist_apply]
    have hmap : ∀ u v w : A,
        H.homAssociator (α u) (α v) (α w) = α (H.homAssociator u v w) := by
      intro u v w
      simp only [homAssociator_def, map_sub, hα, hcomm]
    rw [hmap, IsHomJordan.hom_jordan, map_zero, map_zero, map_zero]

end HomAlgebra

end HomAlgebra

/-! ### 7. Ordinary Non-Unital Algebras and Their Yau Twists -/

namespace HomAlgebra

section OrdinaryNonUnital

variable (R : Type u) (A : Type v) [CommRing R] [NonUnitalNonAssocRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- Viewing an ordinary non-unital non-associative `R`-algebra as a multiplicative Hom-algebra
with identity twisting map `id_A`. -/
def ofNonUnitalAlg : HomAlgebra R A where
  twist := LinearMap.id
  mul := LinearMap.mul R A
  map_mul' _ _ := rfl

/-- The twisting map of `ofNonUnitalAlg` is `LinearMap.id`. -/
@[simp, grind =]
theorem ofNonUnitalAlg_twist (x : A) : (ofNonUnitalAlg R A).twist x = x := rfl

/-- The multiplication of `ofNonUnitalAlg` is the algebra multiplication. -/
@[simp, grind =]
theorem ofNonUnitalAlg_mul (x y : A) : (ofNonUnitalAlg R A).mul x y = x * y := rfl

/-- The Hom-associator of `ofNonUnitalAlg` is the ordinary associator
`(x * y) * z - x * (y * z)`. -/
@[simp, grind =]
theorem ofNonUnitalAlg_homAssociator (x y z : A) :
    (ofNonUnitalAlg R A).homAssociator x y z = x * y * z - x * (y * z) := rfl

variable {R A}

/-- Yau twist of an ordinary non-unital non-associative `R`-algebra `A` along an algebra
endomorphism `α : A →ₙₐ[R] A`: `A_α = (A, α ∘ μ, α)`. -/
def ofNonUnitalAlgTwist (α : A →ₙₐ[R] A) : HomAlgebra R A :=
  (ofNonUnitalAlg R A).yauTwist (α : A →ₗ[R] A)
    (fun x y ↦ _root_.map_mul α x y)
    (fun _ ↦ rfl)

/-- The twisting map of `ofNonUnitalAlgTwist α` is `α`. -/
@[simp, grind =]
theorem ofNonUnitalAlgTwist_twist (α : A →ₙₐ[R] A) (x : A) :
    (ofNonUnitalAlgTwist α).twist x = α x := rfl

/-- The multiplication of `ofNonUnitalAlgTwist α` is `x, y ↦ α (x * y)`. -/
@[simp, grind =]
theorem ofNonUnitalAlgTwist_mul (α : A →ₙₐ[R] A) (x y : A) :
    (ofNonUnitalAlgTwist α).mul x y = α (x * y) := rfl

/-- The Hom-associator of `ofNonUnitalAlgTwist α` is `α (α ((x * y) * z - x * (y * z)))`. -/
theorem ofNonUnitalAlgTwist_homAssociator (α : A →ₙₐ[R] A) (x y z : A) :
    (ofNonUnitalAlgTwist α).homAssociator x y z = α (α (x * y * z - x * (y * z))) :=
  yauTwist_homAssociator (ofNonUnitalAlg R A) (α : A →ₗ[R] A)
    (fun a b ↦ _root_.map_mul α a b) (fun _ ↦ rfl) x y z

end OrdinaryNonUnital

section OrdinaryAssociative

variable (R : Type u) (A : Type v) [CommRing R] [NonUnitalRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- An ordinary non-unital associative `R`-algebra gives an untwisted Hom-associative algebra. -/
instance isHomAssociative_ofNonUnitalAlg : (ofNonUnitalAlg R A).IsHomAssociative where
  homAssociator_eq_zero x y z := by
    simp only [ofNonUnitalAlg_homAssociator, mul_assoc, sub_self]

variable {R A}

/-- Yau twist of an ordinary non-unital associative `R`-algebra is Hom-associative. -/
instance isHomAssociative_ofNonUnitalAlgTwist (α : A →ₙₐ[R] A) :
    (ofNonUnitalAlgTwist α).IsHomAssociative :=
  isHomAssociative_yauTwist (ofNonUnitalAlg R A) (α : A →ₗ[R] A)
    (fun x y ↦ _root_.map_mul α x y) (fun _ ↦ rfl)

end OrdinaryAssociative

end HomAlgebra
