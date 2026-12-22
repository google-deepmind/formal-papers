module

public import PaperLib.Algebra.HomAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.Algebra.Jordan.Basic

/-!
# Structure Maps, Module Hom-Associators, and Hom-Associative Bimodules

Foundational representation theory of multiplicative Hom-algebras over a commutative ring `R`:
left and right structure maps (presented via `R`-bilinear maps commuting with the twisting
endomorphisms, together with their induced tensor-product `R`-linear maps `toTensor`), the
three-component module Hom-associator $\mathrm{as}_{A,V}$, naturality of $\mathrm{as}_{A,V}$
under iterates of the twisting maps, split null extensions, left/right modules and bimodules
over Hom-associative algebras, and bridges from ordinary alternative and commutative Jordan
rings to untwisted and Yau-twisted Hom-algebras.

## Main declarations

- `HomAlgebra.LeftAction`, `HomAlgebra.RightAction`: left and right structure maps
  $\rho_l : A \otimes_R V \to V$ and $\rho_r : V \otimes_R A \to V$ as `R`-bilinear maps
  satisfying $\alpha_V(a \cdot v) = \alpha_A(a) \cdot \alpha_V(v)$ and
  $\alpha_V(v \cdot a) = \alpha_V(v) \cdot \alpha_A(a)$, together with their induced
  tensor-product `R`-linear maps `toTensor` and commutation lemmas `twist_comp_toTensor`.
- `HomAlgebra.BimoduleAction`: paired left and right structure maps on a Hom-module `(V, α_V)`,
  together with `HomAlgebra.BimoduleAction.ofSymmetric` for commutative algebras.
- `HomAlgebra.BimoduleAction.modAssocL`, `HomAlgebra.BimoduleAction.modAssocM`,
  `HomAlgebra.BimoduleAction.modAssocR`: the three components of the module Hom-associator
  $\mathrm{as}_{A,V}$ on $A \times A \times V$, $A \times V \times A$, and $V \times A \times A$,
  with their naturality under $\alpha_V^n$.
- `HomAlgebra.BimoduleAction.splitNullExt`: the split null extension Hom-algebra on `A × V`.
- `HomAlgebra.IsHomAssocLeftModule`, `HomAlgebra.IsHomAssocRightModule`,
  `HomAlgebra.IsHomAssocBimodule`, `HomAlgebra.isHomAssocBimodule_ofSymmetric_iff`: left/right
  modules and bimodules over a Hom-associative algebra, the symmetric bimodule bridge from
  `IsHomAssocLeftModule`, the regular bimodule, and Hom-associativity of the split null extension.
- `HomAlgebra.isHomAlternative_ofNonUnitalAlg`, `HomAlgebra.isHomAlternative_ofNonUnitalAlgTwist`,
  `HomAlgebra.isHomJordan_ofNonUnitalAlg`, `HomAlgebra.isHomJordan_ofNonUnitalAlgTwist`: bridges
  from `IsAlternative` and `IsCommJordan` to untwisted and Yau-twisted Hom-algebras.

## References

* Sylvain Attan, *Bimodules over Hom-Jordan and Hom-alternative algebras*, arXiv:1804.00835
  (2018) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace HomAlgebra

/-! ### 1. Bridges from Ordinary Alternative and Commutative Jordan Rings -/

section OrdinaryBridges

/-- An ordinary alternative `R`-algebra (`IsAlternative`) yields an untwisted Hom-alternative
algebra via `ofNonUnitalAlg`. -/
instance isHomAlternative_ofNonUnitalAlg (R : Type u) (A : Type v) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsAlternative A] : (ofNonUnitalAlg R A).IsHomAlternative where
  left_hom_alt x y := by
    simp only [ofNonUnitalAlg_homAssociator, IsLeftAlternative.left_alt, sub_self]
  right_hom_alt x y := by
    simp only [ofNonUnitalAlg_homAssociator, IsRightAlternative.right_alt, sub_self]

/-- Yau twist of an ordinary alternative `R`-algebra along an algebra endomorphism is
Hom-alternative. -/
instance isHomAlternative_ofNonUnitalAlgTwist {R : Type u} {A : Type v} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsAlternative A] (α : A →ₙₐ[R] A) :
    (ofNonUnitalAlgTwist α).IsHomAlternative :=
  isHomAlternative_yauTwist (ofNonUnitalAlg R A) (α : A →ₗ[R] A)
    (fun x y ↦ _root_.map_mul α x y) (fun _ ↦ rfl)

/-- An ordinary commutative `R`-algebra yields a commutative untwisted Hom-algebra. -/
instance isCommutative_ofNonUnitalAlg (R : Type u) (A : Type v) [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    (ofNonUnitalAlg R A).IsCommutative where
  mul_comm x y := mul_comm x y

/-- Yau twist of an ordinary commutative `R`-algebra along an algebra endomorphism is
commutative. -/
instance isCommutative_ofNonUnitalAlgTwist {R : Type u} {A : Type v} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (α : A →ₙₐ[R] A) :
    (ofNonUnitalAlgTwist α).IsCommutative :=
  isCommutative_yauTwist (ofNonUnitalAlg R A) (α : A →ₗ[R] A)
    (fun x y ↦ _root_.map_mul α x y) (fun _ ↦ rfl)

/-- An ordinary commutative Jordan `R`-algebra (`IsCommJordan`) yields an untwisted Hom-Jordan
algebra via `ofNonUnitalAlg`. -/
instance isHomJordan_ofNonUnitalAlg (R : Type u) (A : Type v) [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsCommJordan A] : (ofNonUnitalAlg R A).IsHomJordan where
  mul_comm x y := mul_comm x y
  hom_jordan x y := by
    simp only [ofNonUnitalAlg_homAssociator, ofNonUnitalAlg_mul, ofNonUnitalAlg_twist]
    have h1 : x * x * y * x = x * (y * (x * x)) := by
      rw [mul_comm (x * x) y, mul_comm (y * (x * x)) x]
    have h2 : x * x * (y * x) = x * y * (x * x) := by
      rw [mul_comm (x * x) (y * x), mul_comm y x]
    rw [h1, h2, IsCommJordan.lmul_comm_rmul_rmul, sub_self]

/-- Yau twist of an ordinary commutative Jordan `R`-algebra along an algebra endomorphism is
Hom-Jordan. -/
instance isHomJordan_ofNonUnitalAlgTwist {R : Type u} {A : Type v} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsCommJordan A] (α : A →ₙₐ[R] A) :
    (ofNonUnitalAlgTwist α).IsHomJordan :=
  isHomJordan_yauTwist (ofNonUnitalAlg R A) (α : A →ₗ[R] A)
    (fun x y ↦ _root_.map_mul α x y) (fun _ ↦ rfl)

end OrdinaryBridges

/-! ### 2. Left and Right Structure Maps -/

section StructureMaps

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- A *left structure map* on a Hom-module `(V, α_V)` over a Hom-algebra `H = (A, μ, α_A)` is an
`R`-bilinear map `act : A →ₗ[R] V →ₗ[R] V` commuting with the twisting endomorphisms:
`α_V (a · v) = α_A(a) · α_V(v)` (equivalently, a Hom-module morphism `A ⊗_R V → V`). -/
@[ext]
structure LeftAction (H : HomAlgebra R A) (M : HomModule R V) where
  /-- The underlying `R`-bilinear left action `A →ₗ[R] V →ₗ[R] V`. -/
  act : A →ₗ[R] V →ₗ[R] V
  /-- Compatibility with twisting maps: `α_V (a · v) = α_A(a) · α_V(v)`. -/
  map_twist' : ∀ (a : A) (v : V), M.twist (act a v) = act (H.twist a) (M.twist v)

/-- A *right structure map* on a Hom-module `(V, α_V)` over a Hom-algebra `H = (A, μ, α_A)` is an
`R`-bilinear map `act : V →ₗ[R] A →ₗ[R] V` commuting with the twisting endomorphisms:
`α_V (v · a) = α_V(v) · α_A(a)` (equivalently, a Hom-module morphism `V ⊗_R A → V`). -/
@[ext]
structure RightAction (H : HomAlgebra R A) (M : HomModule R V) where
  /-- The underlying `R`-bilinear right action `V →ₗ[R] A →ₗ[R] V`. -/
  act : V →ₗ[R] A →ₗ[R] V
  /-- Compatibility with twisting maps: `α_V (v · a) = α_V(v) · α_A(a)`. -/
  map_twist' : ∀ (v : V) (a : A), M.twist (act v a) = act (M.twist v) (H.twist a)

namespace LeftAction

variable {H : HomAlgebra R A} {M : HomModule R V}

/-- Compatibility of a left structure map with the twisting endomorphisms. -/
@[simp, grind =]
theorem map_twist (ρ : LeftAction H M) (a : A) (v : V) :
    M.twist (ρ.act a v) = ρ.act (H.twist a) (M.twist v) :=
  ρ.map_twist' a v

/-- Compatibility of a left structure map with all iterates of the twisting endomorphisms. -/
@[simp, grind =]
theorem map_twistPow (ρ : LeftAction H M) (n : ℕ) (a : A) (v : V) :
    M.twistPow n (ρ.act a v) = ρ.act (H.twistPow n a) (M.twistPow n v) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- Tensor-product linear map `A ⊗[R] V →ₗ[R] V` associated to a left structure map. -/
@[expose]
noncomputable def toTensor (ρ : LeftAction H M) : TensorProduct R A V →ₗ[R] V :=
  TensorProduct.lift ρ.act

/-- Evaluation of `LeftAction.toTensor` on pure tensors. -/
@[simp, grind =]
theorem toTensor_tmul (ρ : LeftAction H M) (a : A) (v : V) :
    ρ.toTensor (TensorProduct.tmul R a v) = ρ.act a v := rfl

/-- Tensor-product commutation `α_V ∘ ρ = ρ ∘ (α_A ⊗ α_V)`. -/
theorem twist_comp_toTensor (ρ : LeftAction H M) :
    M.twist.comp ρ.toTensor = ρ.toTensor.comp (TensorProduct.map H.twist M.twist) := by
  ext a v
  simp

/-- The zero left structure map. -/
@[expose]
def zero (H : HomAlgebra R A) (M : HomModule R V) : LeftAction H M where
  act := 0
  map_twist' _ _ := by simp

/-- Inhabited instance on `LeftAction H M`. -/
instance instInhabited : Inhabited (LeftAction H M) := ⟨LeftAction.zero H M⟩

/-- Regular left structure map of a Hom-algebra `H` on its underlying Hom-module. -/
@[expose]
def regular (H : HomAlgebra R A) : LeftAction H H.toHomModule where
  act := H.mul
  map_twist' x y := H.map_mul x y

/-- Evaluation of `LeftAction.regular`. -/
@[simp, grind =]
theorem regular_act (H : HomAlgebra R A) (x y : A) : (regular H).act x y = H.mul x y := rfl

/-- Twisting a left structure map by `α_A^n` on the algebra factor:
`ρ_l^(n)(a, v) = ρ_l(α_A^n(a), v)`. -/
@[expose]
def twistPowLeft (ρ : LeftAction H M) (n : ℕ) : LeftAction H M where
  act := ρ.act.comp (H.twistPow n)
  map_twist' a v := by
    simp only [LinearMap.comp_apply, ρ.map_twist]
    congr 1
    rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-- Evaluation of `LeftAction.twistPowLeft`. -/
@[simp, grind =]
theorem twistPowLeft_act (ρ : LeftAction H M) (n : ℕ) (a : A) (v : V) :
    (ρ.twistPowLeft n).act a v = ρ.act (H.twistPow n a) v := rfl

/-- Converting a left structure map to a right structure map via the swap `v ↦ a ↦ ρ(a, v)`. -/
@[expose]
def flip (ρ : LeftAction H M) : RightAction H M where
  act := ρ.act.flip
  map_twist' v a := ρ.map_twist a v

/-- Evaluation of `LeftAction.flip`. -/
@[simp, grind =]
theorem flip_act (ρ : LeftAction H M) (v : V) (a : A) : ρ.flip.act v a = ρ.act a v := rfl

/-- Sum of two left structure maps. -/
@[expose]
def add (ρ₁ ρ₂ : LeftAction H M) : LeftAction H M where
  act := ρ₁.act + ρ₂.act
  map_twist' a v := by simp

/-- Evaluation of `LeftAction.add`. -/
@[simp, grind =]
theorem add_act (ρ₁ ρ₂ : LeftAction H M) (a : A) (v : V) :
    (ρ₁.add ρ₂).act a v = ρ₁.act a v + ρ₂.act a v := rfl

end LeftAction

namespace RightAction

variable {H : HomAlgebra R A} {M : HomModule R V}

/-- Compatibility of a right structure map with the twisting endomorphisms. -/
@[simp, grind =]
theorem map_twist (ρ : RightAction H M) (v : V) (a : A) :
    M.twist (ρ.act v a) = ρ.act (M.twist v) (H.twist a) :=
  ρ.map_twist' v a

/-- Compatibility of a right structure map with all iterates of the twisting endomorphisms. -/
@[simp, grind =]
theorem map_twistPow (ρ : RightAction H M) (n : ℕ) (v : V) (a : A) :
    M.twistPow n (ρ.act v a) = ρ.act (M.twistPow n v) (H.twistPow n a) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- Tensor-product linear map `V ⊗[R] A →ₗ[R] V` associated to a right structure map. -/
@[expose]
noncomputable def toTensor (ρ : RightAction H M) : TensorProduct R V A →ₗ[R] V :=
  TensorProduct.lift ρ.act

/-- Evaluation of `RightAction.toTensor` on pure tensors. -/
@[simp, grind =]
theorem toTensor_tmul (ρ : RightAction H M) (v : V) (a : A) :
    ρ.toTensor (TensorProduct.tmul R v a) = ρ.act v a := rfl

/-- Tensor-product commutation `α_V ∘ ρ = ρ ∘ (α_V ⊗ α_A)`. -/
theorem twist_comp_toTensor (ρ : RightAction H M) :
    M.twist.comp ρ.toTensor = ρ.toTensor.comp (TensorProduct.map M.twist H.twist) := by
  refine TensorProduct.ext' fun v a ↦ ?_
  simp

/-- The zero right structure map. -/
@[expose]
def zero (H : HomAlgebra R A) (M : HomModule R V) : RightAction H M where
  act := 0
  map_twist' _ _ := by simp

/-- Inhabited instance on `RightAction H M`. -/
instance instInhabited : Inhabited (RightAction H M) := ⟨RightAction.zero H M⟩

/-- Regular right structure map of a Hom-algebra `H` on its underlying Hom-module. -/
@[expose]
def regular (H : HomAlgebra R A) : RightAction H H.toHomModule where
  act := H.mul
  map_twist' x y := H.map_mul x y

/-- Evaluation of `RightAction.regular`. -/
@[simp, grind =]
theorem regular_act (H : HomAlgebra R A) (x y : A) : (regular H).act x y = H.mul x y := rfl

/-- Twisting a right structure map by `α_A^n` on the algebra factor:
`ρ_r^(n)(v, a) = ρ_r(v, α_A^n(a))`. -/
@[expose]
def twistPowRight (ρ : RightAction H M) (n : ℕ) : RightAction H M where
  act :=
    { toFun := fun v ↦ (ρ.act v).comp (H.twistPow n)
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun a ↦ by simp
      map_smul' := fun r v ↦ LinearMap.ext fun a ↦ by simp }
  map_twist' v a := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, ρ.map_twist]
    congr 1
    rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-- Evaluation of `RightAction.twistPowRight`. -/
@[simp, grind =]
theorem twistPowRight_act (ρ : RightAction H M) (n : ℕ) (v : V) (a : A) :
    (ρ.twistPowRight n).act v a = ρ.act v (H.twistPow n a) := rfl

/-- Converting a right structure map to a left structure map via the swap `a ↦ v ↦ ρ(v, a)`. -/
@[expose]
def flip (ρ : RightAction H M) : LeftAction H M where
  act := ρ.act.flip
  map_twist' a v := ρ.map_twist v a

/-- Evaluation of `RightAction.flip`. -/
@[simp, grind =]
theorem flip_act (ρ : RightAction H M) (a : A) (v : V) : ρ.flip.act a v = ρ.act v a := rfl

/-- Sum of two right structure maps. -/
@[expose]
def add (ρ₁ ρ₂ : RightAction H M) : RightAction H M where
  act := ρ₁.act + ρ₂.act
  map_twist' v a := by simp

/-- Evaluation of `RightAction.add`. -/
@[simp, grind =]
theorem add_act (ρ₁ ρ₂ : RightAction H M) (v : V) (a : A) :
    (ρ₁.add ρ₂).act v a = ρ₁.act v a + ρ₂.act v a := rfl

end RightAction

/-- A pair of compatible left and right structure maps on a Hom-module `M` over a Hom-algebra
`H`. -/
@[ext]
structure BimoduleAction (H : HomAlgebra R A) (M : HomModule R V) where
  /-- Left structure map `A ⊗_R V → V`. -/
  left : LeftAction H M
  /-- Right structure map `V ⊗_R A → V`. -/
  right : RightAction H M

namespace BimoduleAction

variable {H : HomAlgebra R A} {M : HomModule R V}

/-- The zero bimodule action. -/
@[expose]
def zero (H : HomAlgebra R A) (M : HomModule R V) : BimoduleAction H M where
  left := LeftAction.zero H M
  right := RightAction.zero H M

/-- Inhabited instance on `BimoduleAction H M`. -/
instance instInhabited : Inhabited (BimoduleAction H M) := ⟨BimoduleAction.zero H M⟩

/-- Regular bimodule action of `H` on itself via `H.mul` on both sides. -/
@[expose]
def regular (H : HomAlgebra R A) : BimoduleAction H H.toHomModule where
  left := LeftAction.regular H
  right := RightAction.regular H

/-- Left action of `BimoduleAction.regular`. -/
@[simp, grind =]
theorem regular_left_act (H : HomAlgebra R A) (x y : A) :
    (regular H).left.act x y = H.mul x y := rfl

/-- Right action of `BimoduleAction.regular`. -/
@[simp, grind =]
theorem regular_right_act (H : HomAlgebra R A) (x y : A) :
    (regular H).right.act x y = H.mul x y := rfl

/-- Construct a symmetric bimodule action from a single left structure map `ρ` by taking
`left := ρ` and `right := ρ.flip` (i.e. `v · a = a · v`). -/
@[expose]
def ofSymmetric (ρ : LeftAction H M) : BimoduleAction H M where
  left := ρ
  right := ρ.flip

/-- Left action of `BimoduleAction.ofSymmetric ρ`. -/
@[simp, grind =]
theorem ofSymmetric_left (ρ : LeftAction H M) : (ofSymmetric ρ).left = ρ := rfl

/-- Right action of `BimoduleAction.ofSymmetric ρ`. -/
@[simp, grind =]
theorem ofSymmetric_right (ρ : LeftAction H M) : (ofSymmetric ρ).right = ρ.flip := rfl

/-- Twisting both actions of a bimodule action by `α_A^n` on the algebra factor:
`ρ_l^(n)(a, v) = ρ_l(α_A^n(a), v)` and `ρ_r^(n)(v, a) = ρ_r(v, α_A^n(a))`. -/
@[expose]
def twistPow (B : BimoduleAction H M) (n : ℕ) : BimoduleAction H M where
  left := B.left.twistPowLeft n
  right := B.right.twistPowRight n

/-- Evaluation of the left action of `B.twistPow n`. -/
@[simp, grind =]
theorem twistPow_left_act (B : BimoduleAction H M) (n : ℕ) (a : A) (v : V) :
    (B.twistPow n).left.act a v = B.left.act (H.twistPow n a) v := rfl

/-- Evaluation of the right action of `B.twistPow n`. -/
@[simp, grind =]
theorem twistPow_right_act (B : BimoduleAction H M) (n : ℕ) (v : V) (a : A) :
    (B.twistPow n).right.act v a = B.right.act v (H.twistPow n a) := rfl

/-- Symmetrized (plus) bimodule action built from a pair of left and right structure maps:
`(a, v) ↦ B.left.act a v + B.right.act v a` on the left and
`(v, a) ↦ B.left.act a v + B.right.act v a` on the right (i.e., `ρ_l + ρ_r ∘ τ` and
`ρ_l ∘ τ + ρ_r`, where `τ` swaps the `A` and `V` factors). -/
@[expose]
def symmetrize (B : BimoduleAction H M) : BimoduleAction H M where
  left := B.left.add B.right.flip
  right := B.left.flip.add B.right

/-- Evaluation of the left action of `B.symmetrize`. -/
@[simp, grind =]
theorem symmetrize_left_act (B : BimoduleAction H M) (a : A) (v : V) :
    B.symmetrize.left.act a v = B.left.act a v + B.right.act v a := rfl

/-- Evaluation of the right action of `B.symmetrize`. -/
@[simp, grind =]
theorem symmetrize_right_act (B : BimoduleAction H M) (v : V) (a : A) :
    B.symmetrize.right.act v a = B.left.act a v + B.right.act v a := rfl

/-- A morphism of bimodule actions `f : (M, B₁) → (N, B₂)` is a Hom-module morphism intertwining
both left and right structure maps. -/
@[ext]
structure Hom {W : Type*} [AddCommGroup W] [Module R W] {N : HomModule R W}
    (B₁ : BimoduleAction H M) (B₂ : BimoduleAction H N) extends HomModuleHom M N where
  /-- Left equivariance: `f (a · v) = a · f(v)`. -/
  map_left' : ∀ (a : A) (v : V), toLinearMap (B₁.left.act a v) = B₂.left.act a (toLinearMap v)
  /-- Right equivariance: `f (v · a) = f(v) · a`. -/
  map_right' : ∀ (v : V) (a : A), toLinearMap (B₁.right.act v a) = B₂.right.act (toLinearMap v) a

namespace Hom

variable {W : Type*} [AddCommGroup W] [Module R W] {N : HomModule R W}
variable {U : Type*} [AddCommGroup U] [Module R U] {P : HomModule R U}
variable {B₁ : BimoduleAction H M} {B₂ : BimoduleAction H N} {B₃ : BimoduleAction H P}

/-- Coercion of a Hom-bimodule morphism to a function `V → W`. -/
instance : FunLike (Hom B₁ B₂) V W where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact HomModuleHom.ext (LinearMap.ext fun v ↦ congrFun h v)

/-- Coercion of `BimoduleAction.Hom` to `HomModuleHom`. -/
@[simp, grind =]
theorem coe_toHomModuleHom (f : Hom B₁ B₂) (v : V) : f.toHomModuleHom v = f v := rfl

/-- Left equivariance of a bimodule morphism: `f (a · v) = a · f(v)`. -/
@[simp, grind =]
theorem map_left (f : Hom B₁ B₂) (a : A) (v : V) : f (B₁.left.act a v) = B₂.left.act a (f v) :=
  f.map_left' a v

/-- Right equivariance of a bimodule morphism: `f (v · a) = f(v) · a`. -/
@[simp, grind =]
theorem map_right (f : Hom B₁ B₂) (v : V) (a : A) : f (B₁.right.act v a) = B₂.right.act (f v) a :=
  f.map_right' v a

/-- Commutation of a bimodule morphism with twisting maps. -/
@[simp, grind =]
theorem map_twist (f : Hom B₁ B₂) (v : V) : f (M.twist v) = N.twist (f v) :=
  f.map_twist' v

/-- Identity morphism on a bimodule action. -/
@[expose]
def id (B : BimoduleAction H M) : Hom B B where
  toHomModuleHom := HomModuleHom.id M
  map_left' _ _ := rfl
  map_right' _ _ := rfl

/-- Evaluation of `BimoduleAction.Hom.id`. -/
@[simp, grind =]
theorem id_apply (B : BimoduleAction H M) (v : V) : Hom.id B v = v := rfl

/-- Composition of bimodule morphisms. -/
@[expose]
def comp (g : Hom B₂ B₃) (f : Hom B₁ B₂) : Hom B₁ B₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_left' a v := by change g (f (B₁.left.act a v)) = _; simp
  map_right' v a := by change g (f (B₁.right.act v a)) = _; simp

/-- Evaluation of `BimoduleAction.Hom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : Hom B₂ B₃) (f : Hom B₁ B₂) (v : V) : (g.comp f) v = g (f v) := rfl

end Hom

/-! ### 3. The Three Components of the Module Hom-Associator -/

/-- Left-slot module Hom-associator `as_{A,V}(a, b, v) = (a * b) · α_V(v) - α_A(a) · (b · v)`
on `A × A × V` (determined by a left structure map `ρ_l`). -/
@[expose]
def modAssocL (ρ : LeftAction H M) (a b : A) (v : V) : V :=
  ρ.act (H.mul a b) (M.twist v) - ρ.act (H.twist a) (ρ.act b v)

/-- Definitional unfolding of `modAssocL`. -/
theorem modAssocL_def (ρ : LeftAction H M) (a b : A) (v : V) :
    modAssocL ρ a b v = ρ.act (H.mul a b) (M.twist v) - ρ.act (H.twist a) (ρ.act b v) := rfl

/-- Right-slot module Hom-associator `as_{A,V}(v, a, b) = (v · a) · α_A(b) - α_V(v) · (a * b)`
on `V × A × A` (determined by a right structure map `ρ_r`). -/
@[expose]
def modAssocR (ρ : RightAction H M) (v : V) (a b : A) : V :=
  ρ.act (ρ.act v a) (H.twist b) - ρ.act (M.twist v) (H.mul a b)

/-- Definitional unfolding of `modAssocR`. -/
theorem modAssocR_def (ρ : RightAction H M) (v : V) (a b : A) :
    modAssocR ρ v a b = ρ.act (ρ.act v a) (H.twist b) - ρ.act (M.twist v) (H.mul a b) := rfl

/-- Middle-slot module Hom-associator `as_{A,V}(a, v, b) = (a · v) · α_A(b) - α_A(a) · (v · b)`
on `A × V × A` (determined by a bimodule action `B`). -/
@[expose]
def modAssocM (B : BimoduleAction H M) (a : A) (v : V) (b : A) : V :=
  B.right.act (B.left.act a v) (H.twist b) - B.left.act (H.twist a) (B.right.act v b)

/-- Definitional unfolding of `modAssocM`. -/
theorem modAssocM_def (B : BimoduleAction H M) (a : A) (v : V) (b : A) :
    modAssocM B a v b =
      B.right.act (B.left.act a v) (H.twist b) - B.left.act (H.twist a) (B.right.act v b) := rfl

/-- Additivity of `modAssocL` in its first argument. -/
theorem modAssocL_add_left (ρ : LeftAction H M) (a₁ a₂ b : A) (v : V) :
    modAssocL ρ (a₁ + a₂) b v = modAssocL ρ a₁ b v + modAssocL ρ a₂ b v := by
  simp only [modAssocL_def, map_add, LinearMap.add_apply]
  abel

/-- Additivity of `modAssocL` in its second argument. -/
theorem modAssocL_add_mid (ρ : LeftAction H M) (a b₁ b₂ : A) (v : V) :
    modAssocL ρ a (b₁ + b₂) v = modAssocL ρ a b₁ v + modAssocL ρ a b₂ v := by
  simp only [modAssocL_def, map_add, LinearMap.add_apply]
  abel

/-- Additivity of `modAssocR` in its first algebra argument. -/
theorem modAssocR_add_mid (ρ : RightAction H M) (v : V) (a₁ a₂ b : A) :
    modAssocR ρ v (a₁ + a₂) b = modAssocR ρ v a₁ b + modAssocR ρ v a₂ b := by
  simp only [modAssocR_def, map_add, LinearMap.add_apply]
  abel

/-- Additivity of `modAssocR` in its second algebra argument. -/
theorem modAssocR_add_right (ρ : RightAction H M) (v : V) (a b₁ b₂ : A) :
    modAssocR ρ v a (b₁ + b₂) = modAssocR ρ v a b₁ + modAssocR ρ v a b₂ := by
  simp only [modAssocR_def, map_add]
  abel

/-- Naturality of `modAssocL` under `α_V^n`. -/
theorem map_twistPow_modAssocL (ρ : LeftAction H M) (n : ℕ) (a b : A) (v : V) :
    M.twistPow n (modAssocL ρ a b v) =
      modAssocL ρ (H.twistPow n a) (H.twistPow n b) (M.twistPow n v) := by
  simp only [modAssocL_def, map_sub, ρ.map_twistPow, H.map_twistPow_mul]
  congr 2 <;> rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-- Naturality of `modAssocR` under `α_V^n`. -/
theorem map_twistPow_modAssocR (ρ : RightAction H M) (n : ℕ) (v : V) (a b : A) :
    M.twistPow n (modAssocR ρ v a b) =
      modAssocR ρ (M.twistPow n v) (H.twistPow n a) (H.twistPow n b) := by
  simp only [modAssocR_def, map_sub, ρ.map_twistPow, H.map_twistPow_mul]
  congr 2 <;> rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-- Naturality of `modAssocM` under `α_V^n`:
`α_V^n (as_{A,V}(a, v, b)) = as_{A,V}(α_A^n(a), α_V^n(v), α_A^n(b))`. -/
theorem map_twistPow_modAssocM (B : BimoduleAction H M) (n : ℕ) (a : A) (v : V) (b : A) :
    M.twistPow n (modAssocM B a v b) =
      modAssocM B (H.twistPow n a) (M.twistPow n v) (H.twistPow n b) := by
  simp only [modAssocM_def, map_sub, B.left.map_twistPow, B.right.map_twistPow]
  congr 2 <;> rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-- Module Hom-associator of the regular bimodule action equals the Hom-associator of `H`. -/
@[simp, grind =]
theorem regular_modAssocL (H : HomAlgebra R A) (a b c : A) :
    modAssocL (LeftAction.regular H) a b c = H.homAssociator a b c := rfl

/-- Middle module Hom-associator of the regular bimodule action equals `H.homAssociator`. -/
@[simp, grind =]
theorem regular_modAssocM (H : HomAlgebra R A) (a b c : A) :
    modAssocM (BimoduleAction.regular H) a b c = H.homAssociator a b c := rfl

/-- Right module Hom-associator of the regular bimodule action equals `H.homAssociator`. -/
@[simp, grind =]
theorem regular_modAssocR (H : HomAlgebra R A) (a b c : A) :
    modAssocR (RightAction.regular H) a b c = H.homAssociator a b c := rfl

/-- Action of `twistPowLeft` on `modAssocL`. -/
theorem modAssocL_twistPowLeft (ρ : LeftAction H M) (n : ℕ) (a b : A) (v : V) :
    modAssocL (ρ.twistPowLeft n) a b v = modAssocL ρ (H.twistPow n a) (H.twistPow n b) v := by
  simp only [modAssocL_def, LeftAction.twistPowLeft_act, H.map_twistPow_mul]
  congr 2
  rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-- Action of `twistPowRight` on `modAssocR`. -/
theorem modAssocR_twistPowRight (ρ : RightAction H M) (n : ℕ) (v : V) (a b : A) :
    modAssocR (ρ.twistPowRight n) v a b = modAssocR ρ v (H.twistPow n a) (H.twistPow n b) := by
  simp only [modAssocR_def, RightAction.twistPowRight_act, H.map_twistPow_mul]
  congr 2
  rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-- Action of `B.twistPow n` on `modAssocM`. -/
theorem modAssocM_twistPow (B : BimoduleAction H M) (n : ℕ) (a : A) (v : V) (b : A) :
    modAssocM (B.twistPow n) a v b = modAssocM B (H.twistPow n a) v (H.twistPow n b) := by
  simp only [modAssocM_def, twistPow_left_act, twistPow_right_act]
  congr 2 <;> rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-! ### 4. Split Null Extension `A ⊕ V` -/

/-- The split null extension Hom-algebra `E = (A × V, μ̃, α̃)` determined by a Hom-algebra `H`
and a bimodule action `B` on `(V, α_V)`, with
`μ̃((a, m), (b, n)) = (a * b, a · n + m · b)` and `α̃(a, m) = (α_A(a), α_V(m))`. -/
@[expose]
def splitNullExt (B : BimoduleAction H M) : HomAlgebra R (A × V) where
  twist := (H.toHomModule.prod M).twist
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (H.mul x.1 y.1, B.left.act x.1 y.2 + B.right.act x.2 y.1)
          map_add' := fun y₁ y₂ ↦ by ext <;> simp [map_add]; abel
          map_smul' := fun r y ↦ by ext <;> simp [map_smul, smul_add] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext <;> simp [map_add]; abel
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext <;> simp [map_smul, smul_add] }
  map_mul' x y := by
    ext
    · exact H.map_mul x.1 y.1
    · simp only [HomModule.prod_twist_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        B.left.map_twist, B.right.map_twist]

/-- First coordinate of the twist map on `splitNullExt B`. -/
@[simp, grind =]
theorem splitNullExt_twist_fst (B : BimoduleAction H M) (x : A × V) :
    (B.splitNullExt.twist x).1 = H.twist x.1 := rfl

/-- Second coordinate of the twist map on `splitNullExt B`. -/
@[simp, grind =]
theorem splitNullExt_twist_snd (B : BimoduleAction H M) (x : A × V) :
    (B.splitNullExt.twist x).2 = M.twist x.2 := rfl

/-- First coordinate of multiplication on `splitNullExt B`. -/
@[simp, grind =]
theorem splitNullExt_mul_fst (B : BimoduleAction H M) (x y : A × V) :
    (B.splitNullExt.mul x y).1 = H.mul x.1 y.1 := rfl

/-- Second coordinate of multiplication on `splitNullExt B`. -/
@[simp, grind =]
theorem splitNullExt_mul_snd (B : BimoduleAction H M) (x y : A × V) :
    (B.splitNullExt.mul x y).2 = B.left.act x.1 y.2 + B.right.act x.2 y.1 := rfl

/-- First coordinate of the Hom-associator on `splitNullExt B`. -/
@[simp, grind =]
theorem splitNullExt_homAssociator_fst (B : BimoduleAction H M) (x y z : A × V) :
    (B.splitNullExt.homAssociator x y z).1 = H.homAssociator x.1 y.1 z.1 := rfl

/-- Second coordinate of the Hom-associator on `splitNullExt B` decomposes as the sum of the
three module Hom-associators:
`as_{A,V}(x₁, y₁, z₂) + as_{A,V}(x₁, y₂, z₁) + as_{A,V}(x₂, y₁, z₁)`. -/
@[simp, grind =]
theorem splitNullExt_homAssociator_snd (B : BimoduleAction H M) (x y z : A × V) :
    (B.splitNullExt.homAssociator x y z).2 =
      modAssocL B.left x.1 y.1 z.2 + modAssocM B x.1 y.2 z.1 + modAssocR B.right x.2 y.1 z.1 := by
  simp only [HomAlgebra.homAssociator_def, Prod.snd_sub, splitNullExt_mul_snd,
    splitNullExt_mul_fst, splitNullExt_twist_fst, splitNullExt_twist_snd, map_add,
    LinearMap.add_apply, modAssocL_def, modAssocM_def, modAssocR_def]
  abel

/-- The split null extension of a commutative Hom-algebra by a symmetric bimodule action
`ofSymmetric ρ` is commutative. -/
instance isCommutative_splitNullExt_ofSymmetric [H.IsCommutative] (ρ : LeftAction H M) :
    (ofSymmetric ρ).splitNullExt.IsCommutative where
  mul_comm x y := by
    ext
    · exact IsCommutative.mul_comm x.1 y.1
    · simp only [splitNullExt_mul_snd, ofSymmetric_left, ofSymmetric_right, LeftAction.flip_act,
        add_comm]

end BimoduleAction

/-! ### 5. Modules and Bimodules over Hom-Associative Algebras -/

/-- A left structure map `ρ` on `M` makes `M` a *left Hom-associative `H`-module* if
`as_{A,V}(a, b, v) = 0`, i.e. `(a * b) · α_V(v) = α_A(a) · (b · v)` for all `a, b, v`. -/
class IsHomAssocLeftModule {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M) :
    Prop where
  /-- Left Hom-associativity of the module action: `(a * b) · α_V(v) = α_A(a) · (b · v)`. -/
  modAssocL_eq_zero : ∀ (a b : A) (v : V), BimoduleAction.modAssocL ρ a b v = 0

/-- Characterization of `IsHomAssocLeftModule`. -/
theorem isHomAssocLeftModule_iff {H : HomAlgebra R A} {M : HomModule R V} (ρ : LeftAction H M) :
    IsHomAssocLeftModule ρ ↔ ∀ (a b : A) (v : V), BimoduleAction.modAssocL ρ a b v = 0 :=
  ⟨fun h ↦ h.modAssocL_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Equality form of left Hom-associative module action. -/
theorem IsHomAssocLeftModule.act_mul_twist {H : HomAlgebra R A} {M : HomModule R V}
    {ρ : LeftAction H M} [IsHomAssocLeftModule ρ] (a b : A) (v : V) :
    ρ.act (H.mul a b) (M.twist v) = ρ.act (H.twist a) (ρ.act b v) :=
  sub_eq_zero.mp (IsHomAssocLeftModule.modAssocL_eq_zero a b v)

/-- Swapping `α_A(a)` and `b` in a left Hom-associative module action over a commutative
Hom-algebra: `α_A(a) · (b · v) = α_A(b) · (a · v)`. -/
theorem IsHomAssocLeftModule.act_comm_twist {H : HomAlgebra R A} [H.IsCommutative]
    {M : HomModule R V} {ρ : LeftAction H M} [IsHomAssocLeftModule ρ] (a b : A) (v : V) :
    ρ.act (H.twist a) (ρ.act b v) = ρ.act (H.twist b) (ρ.act a v) := by
  rw [← IsHomAssocLeftModule.act_mul_twist a b v, IsCommutative.mul_comm a b,
    IsHomAssocLeftModule.act_mul_twist b a v]

/-- A right structure map `ρ` on `M` makes `M` a *right Hom-associative `H`-module* if
`as_{A,V}(v, a, b) = 0`, i.e. `(v · a) · α_A(b) = α_V(v) · (a * b)` for all `v, a, b`. -/
class IsHomAssocRightModule {H : HomAlgebra R A} {M : HomModule R V} (ρ : RightAction H M) :
    Prop where
  /-- Right Hom-associativity of the module action: `(v · a) · α_A(b) = α_V(v) · (a * b)`. -/
  modAssocR_eq_zero : ∀ (v : V) (a b : A), BimoduleAction.modAssocR ρ v a b = 0

/-- Characterization of `IsHomAssocRightModule`. -/
theorem isHomAssocRightModule_iff {H : HomAlgebra R A} {M : HomModule R V} (ρ : RightAction H M) :
    IsHomAssocRightModule ρ ↔ ∀ (v : V) (a b : A), BimoduleAction.modAssocR ρ v a b = 0 :=
  ⟨fun h ↦ h.modAssocR_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Equality form of right Hom-associative module action. -/
theorem IsHomAssocRightModule.act_twist_mul {H : HomAlgebra R A} {M : HomModule R V}
    {ρ : RightAction H M} [IsHomAssocRightModule ρ] (v : V) (a b : A) :
    ρ.act (ρ.act v a) (H.twist b) = ρ.act (M.twist v) (H.mul a b) :=
  sub_eq_zero.mp (IsHomAssocRightModule.modAssocR_eq_zero v a b)

/-- A bimodule action `B` on `M` makes `M` a *Hom-associative `H`-bimodule* if `B.left` is a
left Hom-associative module, `B.right` is a right Hom-associative module, and the middle
Hom-associativity (operator commutativity) condition `as_{A,V}(a, v, b) = 0` holds. -/
class IsHomAssocBimodule {H : HomAlgebra R A} {M : HomModule R V} (B : BimoduleAction H M) :
    Prop where
  /-- Left module condition. -/
  toIsHomAssocLeftModule : IsHomAssocLeftModule B.left
  /-- Right module condition. -/
  toIsHomAssocRightModule : IsHomAssocRightModule B.right
  /-- Middle Hom-associativity: `(a · v) · α_A(b) = α_A(a) · (v · b)`. -/
  modAssocM_eq_zero : ∀ (a : A) (v : V) (b : A), BimoduleAction.modAssocM B a v b = 0

attribute [instance] IsHomAssocBimodule.toIsHomAssocLeftModule
  IsHomAssocBimodule.toIsHomAssocRightModule

/-- Characterization of `IsHomAssocBimodule`. -/
theorem isHomAssocBimodule_iff {H : HomAlgebra R A} {M : HomModule R V} (B : BimoduleAction H M) :
    IsHomAssocBimodule B ↔
      IsHomAssocLeftModule B.left ∧ IsHomAssocRightModule B.right ∧
        ∀ (a : A) (v : V) (b : A), BimoduleAction.modAssocM B a v b = 0 :=
  ⟨fun h ↦ ⟨h.toIsHomAssocLeftModule, h.toIsHomAssocRightModule, h.modAssocM_eq_zero⟩,
   fun ⟨hl, hr, hm⟩ ↦ ⟨hl, hr, hm⟩⟩

/-- Equality form of middle Hom-associativity in a Hom-associative bimodule. -/
theorem IsHomAssocBimodule.act_left_right_eq {H : HomAlgebra R A} {M : HomModule R V}
    {B : BimoduleAction H M} [IsHomAssocBimodule B] (a : A) (v : V) (b : A) :
    B.right.act (B.left.act a v) (H.twist b) = B.left.act (H.twist a) (B.right.act v b) :=
  sub_eq_zero.mp (IsHomAssocBimodule.modAssocM_eq_zero a v b)

/-- Over a commutative Hom-algebra `H`, a symmetric bimodule action `BimoduleAction.ofSymmetric ρ`
is a Hom-associative bimodule if and only if `ρ` is a left Hom-associative `H`-module. -/
theorem isHomAssocBimodule_ofSymmetric_iff {H : HomAlgebra R A} [H.IsCommutative]
    {M : HomModule R V} (ρ : LeftAction H M) :
    IsHomAssocBimodule (BimoduleAction.ofSymmetric ρ) ↔ IsHomAssocLeftModule ρ := by
  refine ⟨fun h ↦ h.toIsHomAssocLeftModule, fun hl ↦ ?_⟩
  refine ⟨hl, ⟨fun v a b ↦ ?_⟩, fun a v b ↦ ?_⟩
  · simp only [BimoduleAction.modAssocR_def, BimoduleAction.ofSymmetric_right, LeftAction.flip_act]
    rw [← IsHomAssocLeftModule.act_mul_twist b a v, IsCommutative.mul_comm b a, sub_self]
  · simp only [BimoduleAction.modAssocM_def, BimoduleAction.ofSymmetric_left,
      BimoduleAction.ofSymmetric_right, LeftAction.flip_act]
    rw [IsHomAssocLeftModule.act_comm_twist b a v, sub_self]

/-- Over a commutative Hom-algebra `H`, every left Hom-associative `H`-module `ρ` induces a
Hom-associative bimodule `BimoduleAction.ofSymmetric ρ`. -/
instance isHomAssocBimodule_ofSymmetric {H : HomAlgebra R A} [H.IsCommutative]
    {M : HomModule R V} (ρ : LeftAction H M) [IsHomAssocLeftModule ρ] :
    IsHomAssocBimodule (BimoduleAction.ofSymmetric ρ) :=
  (isHomAssocBimodule_ofSymmetric_iff ρ).mpr inferInstance

/-- A Hom-associative algebra is a Hom-associative bimodule over itself. -/
instance isHomAssocBimodule_regular (H : HomAlgebra R A) [H.IsHomAssociative] :
    IsHomAssocBimodule (BimoduleAction.regular H) where
  toIsHomAssocLeftModule := ⟨fun a b c ↦ IsHomAssociative.homAssociator_eq_zero a b c⟩
  toIsHomAssocRightModule := ⟨fun a b c ↦ IsHomAssociative.homAssociator_eq_zero a b c⟩
  modAssocM_eq_zero a b c := IsHomAssociative.homAssociator_eq_zero a b c

/-- The split null extension of a Hom-associative algebra by a Hom-associative bimodule is
Hom-associative. -/
instance isHomAssociative_splitNullExt {H : HomAlgebra R A} [H.IsHomAssociative]
    {M : HomModule R V} {B : BimoduleAction H M} [IsHomAssocBimodule B] :
    B.splitNullExt.IsHomAssociative where
  homAssociator_eq_zero x y z := by
    ext
    · exact IsHomAssociative.homAssociator_eq_zero x.1 y.1 z.1
    · simp only [BimoduleAction.splitNullExt_homAssociator_snd,
        IsHomAssocLeftModule.modAssocL_eq_zero, IsHomAssocBimodule.modAssocM_eq_zero,
        IsHomAssocRightModule.modAssocR_eq_zero, add_zero, Prod.snd_zero]

end StructureMaps

end HomAlgebra
