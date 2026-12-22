module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.LinearAlgebra.Grassmannian.Lagrangian
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Prod

import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Metabolic Bilinear Spaces, Split Recognition, and Tensor Absorption

Following Knebusch and Milnor–Husemoller, the trivial objects of symmetric bilinear Witt theory in
arbitrary characteristic are *metabolic* spaces: nondegenerate symmetric bilinear spaces admitting
a Lagrangian submodule `L = B.orthogonal L`. This module develops structural `IsometryEquiv`
combinators, core definitions (`HasLagrangian`, `IsMetabolic`, `IsAnisotropic`, `splitMetabolic`,
`symmHyperbolic`, `symmHyperbolicPlane`), split-metabolic duality, shear trivialization when `2` is
invertible vs. `ZMod 2` counterexample, closure rules, opposite-form diagonal Lagrangians,
tensor-product absorption, and split recognition over arbitrary fields.

## Main declarations

- `IsometryEquiv.prod`, `IsometryEquiv.prodComm`, `IsometryEquiv.prodAssoc`,
  `IsometryEquiv.prodLeftComm`, `IsometryEquiv.prodZeroRight`, `IsometryEquiv.prodZeroLeft`,
  `IsometryEquiv.smul`, `IsometryEquiv.neg`, `neg_prod`, `IsometryEquiv.prodRestrictOrthogonal`,
  `IsometryEquiv.tmul`, `IsometryEquiv.prodTmul`, `IsometryEquiv.tmulProd`,
  `IsometryEquiv.tmulComm`, `IsometryEquiv.tmulAssoc`, `neg_tmul`, `tmul_neg`: structural
  isometric equivalences and sign laws.
- `HasLagrangian`, `IsMetabolic`, `IsAnisotropic`, `splitMetabolic`, `symmHyperbolic`,
  `symmHyperbolicPlane`, `isLagrangian_neg_iff`: predicates, negation invariance, and canonical
  split-metabolic / symmetric-hyperbolic forms.
- `isSymm_splitMetabolic`, `instIsPerfPairSplitMetabolic`, `symmHyperbolicShearEquiv`,
  `not_equivalent_splitMetabolic_mul_symmHyperbolic_zmod_two`, `diagonalSubmodule`,
  `isMetabolic_prod_neg`, `IsLagrangian.tmul_right`, `IsMetabolic.tmul_right`,
  `isMetabolic_iff_exists_isometryEquiv_splitMetabolic`,
  `exists_isometryEquiv_symmHyperbolic_iff_exists_isCompl_isLagrangian`,
  `exists_isCompl_isLagrangian_iff_isAlt_of_two_eq_zero`: split-metabolic structure, diagonal
  Lagrangians, tensor absorption, and split recognition. -/

@[expose] public section

open scoped TensorProduct
namespace LinearMap.BilinForm
open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm (IsIsotropic IsCoisotropic IsLagrangian
  isIsotropic_iff_forall isIsotropic_span_iff isCoisotropic_iff_le
  isLagrangian_iff_orthogonal_eq isLagrangian_iff_isIsotropic_and_isCoisotropic
  cotangentFiber cotangentZeroSection mem_cotangentFiber_iff mem_cotangentZeroSection_iff)

/-! ### Part 1: Structural `IsometryEquiv` Combinators -/

section ProdIsometryEquiv
variable {R M₁ M₂ M₃ M₁' M₂' P : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [AddCommMonoid M₁'] [AddCommMonoid M₂'] [AddCommMonoid P]
  [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₁'] [Module R M₂'] [Module R P]
  {B₁ : BilinForm R M₁} {B₁' : BilinForm R M₁'} {B₂ : BilinForm R M₂} {B₂' : BilinForm R M₂'}
/-- Extensionality for `IsometryEquiv` by pointwise equality of underlying maps. -/
@[ext] theorem IsometryEquiv.ext {f g : B₁.IsometryEquiv B₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Componentwise product of isometric equivalences between bilinear spaces. -/
def IsometryEquiv.prod (e₁ : B₁.IsometryEquiv B₁') (e₂ : B₂.IsometryEquiv B₂') :
    (B₁.prod B₂).IsometryEquiv (B₁'.prod B₂') :=
  ⟨e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv, fun _ _ ↦ by simp⟩

/-- Explicit linear equivalence defining `IsometryEquiv.prod`. -/
lemma IsometryEquiv.prod_def (e₁ : B₁.IsometryEquiv B₁') (e₂ : B₂.IsometryEquiv B₂') :
    (e₁.prod e₂).toLinearEquiv = e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv := rfl

/-- Evaluating `e₁.prod e₂` on `(x.1, x.2)` gives `(e₁ x.1, e₂ x.2)`. -/
@[simp, grind =] lemma IsometryEquiv.prod_apply (e₁ : B₁.IsometryEquiv B₁')
    (e₂ : B₂.IsometryEquiv B₂') (x : M₁ × M₂) : e₁.prod e₂ x = (e₁ x.1, e₂ x.2) := rfl

/-- The inverse of `e₁.prod e₂` is `e₁.symm.prod e₂.symm`. -/
@[simp, grind =] lemma IsometryEquiv.prod_symm (e₁ : B₁.IsometryEquiv B₁')
    (e₂ : B₂.IsometryEquiv B₂') : (e₁.prod e₂).symm = e₁.symm.prod e₂.symm := rfl

/-- Orthogonal direct sum of bilinear forms preserves equivalence. -/
theorem Equivalent.prod (h₁ : B₁.Equivalent B₁') (h₂ : B₂.Equivalent B₂') :
    (B₁.prod B₂).Equivalent (B₁'.prod B₂') := Nonempty.map2 IsometryEquiv.prod h₁ h₂

/-- Commutativity of orthogonal direct sums `B₁.prod B₂ ≅ B₂.prod B₁`. -/
def IsometryEquiv.prodComm (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂) :
    (B₁.prod B₂).IsometryEquiv (B₂.prod B₁) :=
  ⟨LinearEquiv.prodComm R M₁ M₂, fun _ _ ↦ by simp [add_comm]⟩

/-- Explicit linear equivalence defining `IsometryEquiv.prodComm`. -/
lemma IsometryEquiv.prodComm_def (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂) :
    (IsometryEquiv.prodComm B₁ B₂).toLinearEquiv = LinearEquiv.prodComm R M₁ M₂ := rfl

/-- Evaluating `IsometryEquiv.prodComm` swaps the coordinates. -/
@[simp, grind =] lemma IsometryEquiv.prodComm_apply (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂)
    (x : M₁ × M₂) : IsometryEquiv.prodComm B₁ B₂ x = (x.2, x.1) := rfl

/-- The inverse of `IsometryEquiv.prodComm B₁ B₂` is `IsometryEquiv.prodComm B₂ B₁`. -/
@[simp, grind =] lemma IsometryEquiv.prodComm_symm (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂) :
    (IsometryEquiv.prodComm B₁ B₂).symm = IsometryEquiv.prodComm B₂ B₁ := rfl

/-- Associativity of orthogonal direct sums `(B₁.prod B₂).prod B₃ ≅ B₁.prod (B₂.prod B₃)`. -/
def IsometryEquiv.prodAssoc (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂) (B₃ : BilinForm R M₃) :
    ((B₁.prod B₂).prod B₃).IsometryEquiv (B₁.prod (B₂.prod B₃)) :=
  ⟨LinearEquiv.prodAssoc R M₁ M₂ M₃, fun _ _ ↦ by simp [add_assoc]⟩

/-- Explicit linear equivalence defining `IsometryEquiv.prodAssoc`. -/
lemma IsometryEquiv.prodAssoc_def (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂)
    (B₃ : BilinForm R M₃) :
    (IsometryEquiv.prodAssoc B₁ B₂ B₃).toLinearEquiv = LinearEquiv.prodAssoc R M₁ M₂ M₃ := rfl

/-- Applying `IsometryEquiv.prodAssoc` reassociates nested pairs to the right. -/
@[simp, grind =] lemma IsometryEquiv.prodAssoc_apply (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂)
    (B₃ : BilinForm R M₃) (x : (M₁ × M₂) × M₃) :
    IsometryEquiv.prodAssoc B₁ B₂ B₃ x = (x.1.1, x.1.2, x.2) := rfl

/-- Applying `(IsometryEquiv.prodAssoc).symm` reassociates nested pairs to the left. -/
@[simp, grind =] lemma IsometryEquiv.prodAssoc_symm_apply (B₁ : BilinForm R M₁)
    (B₂ : BilinForm R M₂) (B₃ : BilinForm R M₃) (x : M₁ × M₂ × M₃) :
    (IsometryEquiv.prodAssoc B₁ B₂ B₃).symm x = ((x.1, x.2.1), x.2.2) := rfl

/-- Left commutativity of orthogonal direct sums `B₁.prod (B₂.prod B₃) ≅ B₂.prod (B₁.prod B₃)`. -/
def IsometryEquiv.prodLeftComm (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂) (B₃ : BilinForm R M₃) :
    (B₁.prod (B₂.prod B₃)).IsometryEquiv (B₂.prod (B₁.prod B₃)) :=
  (IsometryEquiv.prodAssoc B₁ B₂ B₃).symm.trans
    (((IsometryEquiv.prodComm B₁ B₂).prod (IsometryEquiv.refl B₃)).trans
      (IsometryEquiv.prodAssoc B₂ B₁ B₃))

/-- Structural factorization of `IsometryEquiv.prodLeftComm`. -/
lemma IsometryEquiv.prodLeftComm_def (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂)
    (B₃ : BilinForm R M₃) : IsometryEquiv.prodLeftComm B₁ B₂ B₃ =
      (IsometryEquiv.prodAssoc B₁ B₂ B₃).symm.trans
        (((IsometryEquiv.prodComm B₁ B₂).prod (IsometryEquiv.refl B₃)).trans
          (IsometryEquiv.prodAssoc B₂ B₁ B₃)) := rfl

/-- Applying `IsometryEquiv.prodLeftComm` swaps the first two components. -/
@[simp, grind =] lemma IsometryEquiv.prodLeftComm_apply (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂)
    (B₃ : BilinForm R M₃) (x : M₁ × M₂ × M₃) :
    IsometryEquiv.prodLeftComm B₁ B₂ B₃ x = (x.2.1, x.1, x.2.2) := rfl

/-- The inverse of `IsometryEquiv.prodLeftComm B₁ B₂ B₃` is `IsometryEquiv.prodLeftComm B₂ B₁ B₃`.
-/
@[simp, grind =] lemma IsometryEquiv.prodLeftComm_symm (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂)
    (B₃ : BilinForm R M₃) :
    (IsometryEquiv.prodLeftComm B₁ B₂ B₃).symm = IsometryEquiv.prodLeftComm B₂ B₁ B₃ :=
  IsometryEquiv.ext fun _ ↦ rfl

/-- Deleting a right orthogonal summand on a `Subsingleton` module is an isometric equivalence. -/
def IsometryEquiv.prodZeroRight [Subsingleton P] (B : BilinForm R M₁) (B₀ : BilinForm R P) :
    (B.prod B₀).IsometryEquiv B :=
  ⟨⟨⟨⟨Prod.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun m ↦ (m, 0),
    fun x ↦ Prod.ext rfl (Subsingleton.elim 0 x.2), fun _ ↦ rfl⟩,
    fun x _ ↦ by simp [Subsingleton.elim x.2 0]⟩

/-- Applying `IsometryEquiv.prodZeroRight` projects onto the first component. -/
@[simp, grind =] lemma IsometryEquiv.prodZeroRight_apply [Subsingleton P] (B : BilinForm R M₁)
    (B₀ : BilinForm R P) (x : M₁ × P) : IsometryEquiv.prodZeroRight B B₀ x = x.1 := rfl

/-- Applying `(IsometryEquiv.prodZeroRight).symm` pairs `m` with `0`. -/
@[simp, grind =] lemma IsometryEquiv.prodZeroRight_symm_apply [Subsingleton P] (B : BilinForm R M₁)
    (B₀ : BilinForm R P) (m : M₁) : (IsometryEquiv.prodZeroRight B B₀).symm m = (m, 0) := rfl

/-- Deleting a left orthogonal summand on a `Subsingleton` module is an isometric equivalence. -/
def IsometryEquiv.prodZeroLeft [Subsingleton P] (B₀ : BilinForm R P) (B : BilinForm R M₁) :
    (B₀.prod B).IsometryEquiv B :=
  ⟨⟨⟨⟨Prod.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun m ↦ (0, m),
    fun x ↦ Prod.ext (Subsingleton.elim 0 x.1) rfl, fun _ ↦ rfl⟩,
    fun x _ ↦ by simp [Subsingleton.elim x.1 0]⟩

/-- Applying `IsometryEquiv.prodZeroLeft` projects onto the second component. -/
@[simp, grind =] lemma IsometryEquiv.prodZeroLeft_apply [Subsingleton P] (B₀ : BilinForm R P)
    (B : BilinForm R M₁) (x : P × M₁) : IsometryEquiv.prodZeroLeft B₀ B x = x.2 := rfl

/-- Applying `(IsometryEquiv.prodZeroLeft).symm` pairs `0` with `m`. -/
@[simp, grind =] lemma IsometryEquiv.prodZeroLeft_symm_apply [Subsingleton P] (B₀ : BilinForm R P)
    (B : BilinForm R M₁) (m : M₁) : (IsometryEquiv.prodZeroLeft B₀ B).symm m = (0, m) := rfl

/-- Scaling two bilinear forms by the same scalar transports any isometric equivalence. -/
def IsometryEquiv.smul (r : R) (e : B₁.IsometryEquiv B₂) : (r • B₁).IsometryEquiv (r • B₂) :=
  ⟨e.toLinearEquiv, fun _ _ ↦ by simp⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.smul`. -/
lemma IsometryEquiv.smul_def (r : R) (e : B₁.IsometryEquiv B₂) :
    (e.smul r).toLinearEquiv = e.toLinearEquiv := rfl

/-- `e.smul r` acts pointwise as `e`. -/
@[simp, grind =] lemma IsometryEquiv.smul_apply (r : R) (e : B₁.IsometryEquiv B₂) (x : M₁) :
    e.smul r x = e x := rfl

/-- The inverse of `e.smul r` is `e.symm.smul r`. -/
@[simp, grind =] lemma IsometryEquiv.smul_symm (r : R) (e : B₁.IsometryEquiv B₂) :
    (e.smul r).symm = e.symm.smul r := rfl
end ProdIsometryEquiv

section NegAndOrthogonalSplitting
variable {R M M₁ M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁] [Module R M₂]
  {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂}
/-- Negating two bilinear forms transports any isometric equivalence between them. -/
def IsometryEquiv.neg (e : B₁.IsometryEquiv B₂) : (-B₁).IsometryEquiv (-B₂) :=
  ⟨e.toLinearEquiv, fun _ _ ↦ by simp⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.neg`. -/
lemma IsometryEquiv.neg_def (e : B₁.IsometryEquiv B₂) : e.neg.toLinearEquiv = e.toLinearEquiv := rfl

/-- `e.neg` acts pointwise as `e`. -/
@[simp, grind =] lemma IsometryEquiv.neg_apply (e : B₁.IsometryEquiv B₂) (x : M₁) :
    e.neg x = e x := rfl

/-- The inverse of `e.neg` is `e.symm.neg`. -/
@[simp, grind =] lemma IsometryEquiv.neg_symm (e : B₁.IsometryEquiv B₂) :
    e.neg.symm = e.symm.neg := rfl

/-- Negating two bilinear forms preserves and reflects equivalence. -/
@[simp] theorem equivalent_neg_iff : (-B₁).Equivalent (-B₂) ↔ B₁.Equivalent B₂ :=
  ⟨fun ⟨e⟩ ↦ ⟨⟨e.toLinearEquiv, fun x y ↦ neg_inj.mp (by simpa using e.map_app y x)⟩⟩,
    fun ⟨e⟩ ↦ ⟨e.neg⟩⟩

/-- Negating an orthogonal direct sum negates each summand. -/
@[simp, grind =] theorem neg_prod (B₁ : BilinForm R M₁) (B₂ : BilinForm R M₂) :
    -(B₁.prod B₂) = (-B₁).prod (-B₂) :=
  LinearMap.BilinForm.ext fun _ _ ↦ by simp only [LinearMap.neg_apply, prod_apply, neg_add_rev,
    add_comm]

/-- An orthogonal direct-sum splitting `IsCompl P (B.orthogonal P)` of a reflexive bilinear space
yields an isometric equivalence `(B.restrict P).prod (B.restrict (B.orthogonal P)) ≅ B`. -/
noncomputable def IsometryEquiv.prodRestrictOrthogonal {B : BilinForm R M} (hB : B.IsRefl)
    (P : Submodule R M) (hP : IsCompl P (B.orthogonal P)) :
    ((B.restrict P).prod (B.restrict (B.orthogonal P))).IsometryEquiv B :=
  ⟨P.prodEquivOfIsCompl (B.orthogonal P) hP,
    fun x y ↦ by simp [y.2.property x.1 x.1.property, hB y.1 x.2 (x.2.property y.1 y.1.property)]⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.prodRestrictOrthogonal`. -/
lemma IsometryEquiv.prodRestrictOrthogonal_def {B : BilinForm R M} (hB : B.IsRefl)
    (P : Submodule R M) (hP : IsCompl P (B.orthogonal P)) :
    (IsometryEquiv.prodRestrictOrthogonal hB P hP).toLinearEquiv =
      P.prodEquivOfIsCompl (B.orthogonal P) hP := rfl

/-- Applying `IsometryEquiv.prodRestrictOrthogonal` sums the two subspace components in `M`. -/
@[simp, grind =] lemma IsometryEquiv.prodRestrictOrthogonal_apply {B : BilinForm R M}
    (hB : B.IsRefl) (P : Submodule R M) (hP : IsCompl P (B.orthogonal P))
    (x : P × B.orthogonal P) :
    IsometryEquiv.prodRestrictOrthogonal hB P hP x = (x.1 : M) + x.2 :=
  Submodule.coe_prodEquivOfIsCompl' P (B.orthogonal P) hP x
end NegAndOrthogonalSplitting

section TensorIsometryEquiv
variable {R A M₁ M₂ N₁ N₂ P : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
  [AddCommMonoid M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
  [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid P] [Module R P]
  {B₁ : BilinForm A M₁} {B₂ : BilinForm A M₂} {C₁ : BilinForm R N₁} {C₂ : BilinForm R N₂}
attribute [local ext] TensorProduct.ext in
/-- Tensor product of isometric equivalences of bilinear forms. -/
def IsometryEquiv.tmul (e : B₁.IsometryEquiv B₂) (f : C₁.IsometryEquiv C₂) :
    IsometryEquiv (B₁.tmul C₁) (B₂.tmul C₂) :=
  ⟨TensorProduct.AlgebraTensorModule.congr e.toLinearEquiv f.toLinearEquiv, fun x y ↦ by
    let φ := (TensorProduct.AlgebraTensorModule.congr e.toLinearEquiv f.toLinearEquiv).toLinearMap
    exact LinearMap.BilinForm.congr_fun
      (by ext; simp [φ] : BilinForm.comp (B₂.tmul C₂) φ φ = B₁.tmul C₁) x y⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.tmul`. -/
lemma IsometryEquiv.tmul_def (e : B₁.IsometryEquiv B₂) (f : C₁.IsometryEquiv C₂) :
    (e.tmul f).toLinearEquiv =
      TensorProduct.AlgebraTensorModule.congr e.toLinearEquiv f.toLinearEquiv := rfl

/-- On pure tensors, `e.tmul f` sends `x ⊗ₜ y` to `e x ⊗ₜ f y`. -/
@[simp, grind =] lemma IsometryEquiv.tmul_tmul (e : B₁.IsometryEquiv B₂) (f : C₁.IsometryEquiv C₂)
    (x : M₁) (y : N₁) : e.tmul f (x ⊗ₜ[R] y) = e x ⊗ₜ[R] f y := rfl

/-- The inverse of `e.tmul f` is `e.symm.tmul f.symm`. -/
@[simp, grind =] lemma IsometryEquiv.tmul_symm (e : B₁.IsometryEquiv B₂)
    (f : C₁.IsometryEquiv C₂) : (e.tmul f).symm = e.symm.tmul f.symm :=
  IsometryEquiv.ext fun z ↦ DFunLike.congr_fun
    (TensorProduct.AlgebraTensorModule.congr_symm e.toLinearEquiv f.toLinearEquiv).symm z

/-- Tensor product of bilinear forms preserves equivalence. -/
theorem Equivalent.tmul (hB : B₁.Equivalent B₂) (hC : C₁.Equivalent C₂) :
    Equivalent (B₁.tmul C₁) (B₂.tmul C₂) := Nonempty.map2 IsometryEquiv.tmul hB hC

/-- Right distributivity `(B₁.prod B₂).tmul C ≅ (B₁.tmul C).prod (B₂.tmul C)`. -/
def IsometryEquiv.prodTmul (B₁ : BilinForm A M₁) (B₂ : BilinForm A M₂) (C : BilinForm R N₁) :
    IsometryEquiv ((B₁.prod B₂).tmul C) (BilinForm.prod (B₁.tmul C) (B₂.tmul C)) :=
  ⟨TensorProduct.prodLeft R A M₁ M₂ N₁, fun x y ↦ by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap]
    induction x using TensorProduct.inductionOn with
    | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    | tmul m n =>
      induction y using TensorProduct.inductionOn with
      | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
      | tmul m' _ => rcases m with ⟨_, _⟩; rcases m' with ⟨_, _⟩; simp [smul_add]⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.prodTmul`. -/
lemma IsometryEquiv.prodTmul_def (B₁ : BilinForm A M₁) (B₂ : BilinForm A M₂) (C : BilinForm R N₁) :
    (IsometryEquiv.prodTmul B₁ B₂ C).toLinearEquiv = TensorProduct.prodLeft R A M₁ M₂ N₁ := rfl

/-- On pure tensors, `IsometryEquiv.prodTmul` distributes `(m₁, m₂) ⊗ₜ n`. -/
@[simp, grind =] lemma IsometryEquiv.prodTmul_tmul (B₁ : BilinForm A M₁) (B₂ : BilinForm A M₂)
    (C : BilinForm R N₁) (m₁ : M₁) (m₂ : M₂) (n : N₁) :
    IsometryEquiv.prodTmul B₁ B₂ C ((m₁, m₂) ⊗ₜ[R] n) = (m₁ ⊗ₜ[R] n, m₂ ⊗ₜ[R] n) := rfl

/-- Applying `(IsometryEquiv.prodTmul).symm` to `(m₁ ⊗ₜ n, m₂ ⊗ₜ n)` yields `(m₁, m₂) ⊗ₜ n`. -/
@[simp, grind =] lemma IsometryEquiv.prodTmul_symm_tmul (B₁ : BilinForm A M₁) (B₂ : BilinForm A M₂)
    (C : BilinForm R N₁) (m₁ : M₁) (m₂ : M₂) (n : N₁) :
    (IsometryEquiv.prodTmul B₁ B₂ C).symm (m₁ ⊗ₜ[R] n, m₂ ⊗ₜ[R] n) = (m₁, m₂) ⊗ₜ[R] n :=
  TensorProduct.prodLeft_symm_tmul R A M₁ M₂ N₁ m₁ m₂ n

/-- Left distributivity `B.tmul (C₁.prod C₂) ≅ (B.tmul C₁).prod (B.tmul C₂)`. -/
def IsometryEquiv.tmulProd (B : BilinForm A M₁) (C₁ : BilinForm R N₁) (C₂ : BilinForm R N₂) :
    IsometryEquiv (B.tmul (C₁.prod C₂)) (BilinForm.prod (B.tmul C₁) (B.tmul C₂)) :=
  ⟨TensorProduct.prodRight R A M₁ N₁ N₂, fun x y ↦ by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap]
    induction x using TensorProduct.inductionOn with
    | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    | tmul m n =>
      induction y using TensorProduct.inductionOn with
      | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
      | tmul _ n' => rcases n with ⟨_, _⟩; rcases n' with ⟨_, _⟩; simp [add_smul]⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.tmulProd`. -/
lemma IsometryEquiv.tmulProd_def (B : BilinForm A M₁) (C₁ : BilinForm R N₁) (C₂ : BilinForm R N₂) :
    (IsometryEquiv.tmulProd B C₁ C₂).toLinearEquiv = TensorProduct.prodRight R A M₁ N₁ N₂ := rfl

/-- On pure tensors, `IsometryEquiv.tmulProd` distributes `m ⊗ₜ (n.1, n.2)`. -/
@[simp, grind =] lemma IsometryEquiv.tmulProd_tmul (B : BilinForm A M₁) (C₁ : BilinForm R N₁)
    (C₂ : BilinForm R N₂) (m : M₁) (n : N₁ × N₂) :
    IsometryEquiv.tmulProd B C₁ C₂ (m ⊗ₜ[R] n) = (m ⊗ₜ[R] n.1, m ⊗ₜ[R] n.2) := rfl

/-- Applying `(IsometryEquiv.tmulProd).symm` to `(m ⊗ₜ n₁, m ⊗ₜ n₂)` yields `m ⊗ₜ (n₁, n₂)`. -/
@[simp, grind =] lemma IsometryEquiv.tmulProd_symm_tmul (B : BilinForm A M₁) (C₁ : BilinForm R N₁)
    (C₂ : BilinForm R N₂) (m : M₁) (n₁ : N₁) (n₂ : N₂) :
    (IsometryEquiv.tmulProd B C₁ C₂).symm (m ⊗ₜ[R] n₁, m ⊗ₜ[R] n₂) = m ⊗ₜ[R] (n₁, n₂) :=
  TensorProduct.prodRight_symm_tmul R A M₁ N₁ N₂ m n₁ n₂

attribute [local ext] TensorProduct.ext in
/-- Commutativity `B₁.tmul B₂ ≅ B₂.tmul B₁` of tensor products of bilinear forms. -/
def IsometryEquiv.tmulComm (B₁ : BilinForm R N₁) (B₂ : BilinForm R N₂) :
    IsometryEquiv (B₁.tmul B₂) (B₂.tmul B₁) :=
  ⟨TensorProduct.comm R N₁ N₂, fun x y ↦ by
    let φ := (TensorProduct.comm R N₁ N₂).toLinearMap
    exact LinearMap.BilinForm.congr_fun
      (by ext; simp [φ, mul_comm] : BilinForm.comp (B₂.tmul B₁) φ φ = B₁.tmul B₂) x y⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.tmulComm`. -/
lemma IsometryEquiv.tmulComm_def (B₁ : BilinForm R N₁) (B₂ : BilinForm R N₂) :
    (IsometryEquiv.tmulComm B₁ B₂).toLinearEquiv = TensorProduct.comm R N₁ N₂ := rfl

/-- On pure tensors, `IsometryEquiv.tmulComm` swaps the tensor factors. -/
@[simp, grind =] lemma IsometryEquiv.tmulComm_tmul (B₁ : BilinForm R N₁) (B₂ : BilinForm R N₂)
    (x : N₁) (y : N₂) : IsometryEquiv.tmulComm B₁ B₂ (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := rfl

/-- The inverse of `IsometryEquiv.tmulComm B₁ B₂` is `IsometryEquiv.tmulComm B₂ B₁`. -/
@[simp, grind =] lemma IsometryEquiv.tmulComm_symm (B₁ : BilinForm R N₁) (B₂ : BilinForm R N₂) :
    (IsometryEquiv.tmulComm B₁ B₂).symm = IsometryEquiv.tmulComm B₂ B₁ := rfl

attribute [local ext] TensorProduct.ext in
/-- Associativity `(B₁.tmul B₂).tmul B₃ ≅ B₁.tmul (B₂.tmul B₃)` of tensor products of bilinear
forms. -/
def IsometryEquiv.tmulAssoc (B₁ : BilinForm R N₁) (B₂ : BilinForm R N₂) (B₃ : BilinForm R P) :
    IsometryEquiv (BilinForm.tmul (BilinForm.tmul B₁ B₂) B₃)
      (BilinForm.tmul B₁ (BilinForm.tmul B₂ B₃)) :=
  ⟨TensorProduct.assoc R N₁ N₂ P, fun x y ↦ by
    let φ := (TensorProduct.assoc R N₁ N₂ P).toLinearMap
    exact LinearMap.BilinForm.congr_fun (by ext; simp [φ, mul_assoc, mul_left_comm] :
      BilinForm.comp (BilinForm.tmul B₁ (BilinForm.tmul B₂ B₃)) φ φ =
        BilinForm.tmul (BilinForm.tmul B₁ B₂) B₃) x y⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.tmulAssoc`. -/
lemma IsometryEquiv.tmulAssoc_def (B₁ : BilinForm R N₁) (B₂ : BilinForm R N₂) (B₃ : BilinForm R P) :
    (IsometryEquiv.tmulAssoc B₁ B₂ B₃).toLinearEquiv = TensorProduct.assoc R N₁ N₂ P := rfl

/-- On pure tensors, `IsometryEquiv.tmulAssoc` reassociates `(x ⊗ₜ y) ⊗ₜ z` to `x ⊗ₜ (y ⊗ₜ z)`. -/
@[simp, grind =] lemma IsometryEquiv.tmulAssoc_tmul (B₁ : BilinForm R N₁) (B₂ : BilinForm R N₂)
    (B₃ : BilinForm R P) (x : N₁) (y : N₂) (z : P) :
    IsometryEquiv.tmulAssoc B₁ B₂ B₃ ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = x ⊗ₜ[R] (y ⊗ₜ[R] z) := rfl

/-- On pure tensors, `(IsometryEquiv.tmulAssoc).symm` reassociates `x ⊗ₜ (y ⊗ₜ z)` to
`(x ⊗ₜ y) ⊗ₜ z`. -/
@[simp, grind =] lemma IsometryEquiv.tmulAssoc_symm_tmul (B₁ : BilinForm R N₁)
    (B₂ : BilinForm R N₂) (B₃ : BilinForm R P) (x : N₁) (y : N₂) (z : P) :
    (IsometryEquiv.tmulAssoc B₁ B₂ B₃).symm (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = (x ⊗ₜ[R] y) ⊗ₜ[R] z := rfl
end TensorIsometryEquiv

section TensorNeg
variable {R A M₁ N₁ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
  [AddCommMonoid N₁] [Module R N₁]
attribute [local ext] TensorProduct.ext in
/-- Negating the left factor negates the tensor product of bilinear forms. -/
@[simp, grind =] theorem neg_tmul (B : BilinForm A M₁) (C : BilinForm R N₁) :
    (-B).tmul C = -(B.tmul C) := by ext; simp

attribute [local ext] TensorProduct.ext in
/-- Negating the right factor negates the tensor product of bilinear forms. -/
@[simp, grind =] theorem tmul_neg {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂]
    (B : BilinForm R M₂) (C : BilinForm R N₁) :
    BilinForm.tmul B (-C) = -BilinForm.tmul B C := by ext; simp
end TensorNeg

/-! ### Part 2: Metabolic, Split-Metabolic, Symmetric-Hyperbolic, and Anisotropic Forms -/

section DefsSemiring
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
/-- A bilinear form `B` on `M` *has a Lagrangian* if `M` admits a `B`-Lagrangian submodule
`L = B.orthogonal L`. -/
def HasLagrangian (B : BilinForm R M) : Prop := ∃ L : Submodule R M, IsLagrangian B L

/-- Definitional unfolding of `B.HasLagrangian`. -/
lemma hasLagrangian_def (B : BilinForm R M) :
    B.HasLagrangian = ∃ L : Submodule R M, IsLagrangian B L := rfl

/-- `B.HasLagrangian` holds iff there exists a `B`-Lagrangian submodule `L`. -/
@[grind =] lemma hasLagrangian_iff {B : BilinForm R M} :
    B.HasLagrangian ↔ ∃ L : Submodule R M, IsLagrangian B L := Iff.rfl

/-- A bilinear form `B` on `M` is *metabolic* if `B` is symmetric, nondegenerate, and admits a
Lagrangian submodule `L = B.orthogonal L`. -/
def IsMetabolic (B : BilinForm R M) : Prop := B.IsSymm ∧ B.Nondegenerate ∧ B.HasLagrangian

/-- Definitional unfolding of `B.IsMetabolic`. -/
lemma isMetabolic_def (B : BilinForm R M) :
    B.IsMetabolic = (B.IsSymm ∧ B.Nondegenerate ∧ B.HasLagrangian) := rfl

/-- Equivalence characterizing `B.IsMetabolic` in terms of symmetry, nondegeneracy, and a
Lagrangian. -/
@[grind =] lemma isMetabolic_iff {B : BilinForm R M} :
    B.IsMetabolic ↔ B.IsSymm ∧ B.Nondegenerate ∧ B.HasLagrangian := Iff.rfl

/-- A metabolic bilinear form is symmetric. -/
lemma IsMetabolic.isSymm {B : BilinForm R M} (h : B.IsMetabolic) : B.IsSymm := h.1

/-- A metabolic bilinear form is nondegenerate. -/
lemma IsMetabolic.nondegenerate {B : BilinForm R M} (h : B.IsMetabolic) : B.Nondegenerate := h.2.1

/-- A metabolic bilinear form admits a Lagrangian submodule. -/
lemma IsMetabolic.hasLagrangian {B : BilinForm R M} (h : B.IsMetabolic) : B.HasLagrangian := h.2.2

/-- A bilinear form `B` on `M` is *anisotropic* if `B x x = 0` forces `x = 0`. -/
def IsAnisotropic (B : BilinForm R M) : Prop := ∀ x : M, B x x = 0 → x = 0

/-- Definitional unfolding of `B.IsAnisotropic`. -/
lemma isAnisotropic_def (B : BilinForm R M) :
    B.IsAnisotropic = ∀ x : M, B x x = 0 → x = 0 := rfl

/-- Equivalence characterizing `B.IsAnisotropic` as having no nonzero isotropic vectors. -/
@[grind =] lemma isAnisotropic_iff {B : BilinForm R M} :
    B.IsAnisotropic ↔ ∀ x : M, B x x = 0 → x = 0 := Iff.rfl

/-- `B` is anisotropic if and only if `B.toQuadraticMap` is anisotropic. -/
theorem isAnisotropic_iff_toQuadraticMap {B : BilinForm R M} :
    B.IsAnisotropic ↔ B.toQuadraticMap.Anisotropic := B.anisotropic_toQuadraticMap_iff.symm

/-- Every anisotropic bilinear form is nondegenerate, without any symmetry assumption. -/
theorem IsAnisotropic.nondegenerate {B : BilinForm R M} (h : B.IsAnisotropic) : B.Nondegenerate :=
  B.nondegenerate_of_anisotropic (isAnisotropic_iff_toQuadraticMap.mp h)

/-- Anisotropy transfers across isometric equivalences. -/
theorem IsometryEquiv.isAnisotropic_iff {B₁ : BilinForm R M} {B₂ : BilinForm R N}
    (e : B₁.IsometryEquiv B₂) : B₁.IsAnisotropic ↔ B₂.IsAnisotropic := by
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (e : M ≃ₗ[R] N).surjective y
    simp only [IsometryEquiv.coe_toLinearEquiv, e.map_app] at hy ⊢; rw [h x hy, map_zero]
  · exact (e : M ≃ₗ[R] N).injective (by simpa using h (e x) (by simpa using hx))

/-- On a `Subsingleton` module, every bilinear form is anisotropic. -/
theorem isAnisotropic_of_subsingleton [Subsingleton M] (B : BilinForm R M) : B.IsAnisotropic :=
  fun x _ ↦ Subsingleton.elim x 0

/-- On a `Subsingleton` module, `⊥` is Lagrangian and every bilinear form is metabolic. -/
theorem isMetabolic_of_subsingleton [Subsingleton M] (B : BilinForm R M) : B.IsMetabolic :=
  ⟨⟨fun x _ ↦ by simp [Subsingleton.elim x 0]⟩,
    ⟨fun x _ ↦ Subsingleton.elim x 0, fun x _ ↦ Subsingleton.elim x 0⟩, ⟨⊥, Subsingleton.elim _ _⟩⟩

/-- The *split metabolic* bilinear form `Met(N, S)` on `N × Module.Dual R N` associated to `S`,
sending `((x, α), (y, β))` to `α y + β x + S x y`. -/
def splitMetabolic (S : BilinForm R N) : BilinForm R (N × Module.Dual R N) :=
  (LinearMap.id : Module.Dual R N →ₗ[R] Module.Dual R N).compl₁₂
      (LinearMap.snd R N (Module.Dual R N)) (LinearMap.fst R N (Module.Dual R N)) +
    (Module.Dual.eval R N).compl₁₂ (LinearMap.fst R N (Module.Dual R N))
      (LinearMap.snd R N (Module.Dual R N)) +
    S.compl₁₂ (LinearMap.fst R N (Module.Dual R N)) (LinearMap.fst R N (Module.Dual R N))

/-- Definitional expansion of `splitMetabolic S`. -/
lemma splitMetabolic_def (S : BilinForm R N) : splitMetabolic S =
    (LinearMap.id : Module.Dual R N →ₗ[R] Module.Dual R N).compl₁₂
        (LinearMap.snd R N (Module.Dual R N)) (LinearMap.fst R N (Module.Dual R N)) +
      (Module.Dual.eval R N).compl₁₂ (LinearMap.fst R N (Module.Dual R N))
        (LinearMap.snd R N (Module.Dual R N)) +
      S.compl₁₂ (LinearMap.fst R N (Module.Dual R N)) (LinearMap.fst R N (Module.Dual R N)) := rfl

/-- Evaluating `splitMetabolic S` on `(x, y)` gives `x.2 y.1 + y.2 x.1 + S x.1 y.1`. -/
@[simp, grind =] lemma splitMetabolic_apply (S : BilinForm R N) (x y : N × Module.Dual R N) :
    splitMetabolic S x y = x.2 y.1 + y.2 x.1 + S x.1 y.1 := rfl

variable (R N) in
/-- The *symmetric hyperbolic* bilinear form `ℍ_sym(N) = splitMetabolic 0` on
`N × Module.Dual R N`, sending `((x, α), (y, β))` to `α y + β x`. -/
def symmHyperbolic : BilinForm R (N × Module.Dual R N) := splitMetabolic (0 : BilinForm R N)

variable (R N) in
/-- Definitional unfolding of `symmHyperbolic R N`. -/
lemma symmHyperbolic_def : symmHyperbolic R N = splitMetabolic (0 : BilinForm R N) := rfl

/-- Evaluating `symmHyperbolic R N` on `(x, y)` gives `x.2 y.1 + y.2 x.1`. -/
@[simp, grind =] lemma symmHyperbolic_apply (x y : N × Module.Dual R N) :
    symmHyperbolic R N x y = x.2 y.1 + y.2 x.1 := by simp [symmHyperbolic_def]

variable (R) in
/-- The *symmetric hyperbolic plane* `ℍ_sym(R)` on `R × Module.Dual R R`. -/
def symmHyperbolicPlane : BilinForm R (R × Module.Dual R R) := symmHyperbolic R R

variable (R) in
/-- Definitional unfolding of `symmHyperbolicPlane R`. -/
lemma symmHyperbolicPlane_def : symmHyperbolicPlane R = symmHyperbolic R R := rfl

/-- Evaluating `symmHyperbolicPlane R` on `(x, y)` gives `x.2 y.1 + y.2 x.1`. -/
@[simp, grind =] lemma symmHyperbolicPlane_apply (x y : R × Module.Dual R R) :
    symmHyperbolicPlane R x y = x.2 y.1 + y.2 x.1 := symmHyperbolic_apply x y
end DefsSemiring

/-! ### Part 3: Closure, Diagonal Lagrangians, Tensor Absorption, and Split Recognition -/

section SplitMetabolicProperties
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
/-- `splitMetabolic S` is symmetric whenever `S` is symmetric. -/
theorem isSymm_splitMetabolic {S : BilinForm R N} (hS : S.IsSymm) : (splitMetabolic S).IsSymm :=
  ⟨fun x y ↦ by simp only [splitMetabolic_apply, hS.eq x.1 y.1]; ring⟩

/-- `symmHyperbolic R N` is unconditionally symmetric. -/
theorem isSymm_symmHyperbolic : (symmHyperbolic R N).IsSymm :=
  isSymm_splitMetabolic ⟨fun _ _ ↦ rfl⟩

/-- The cotangent fiber `{0} × N*` is unconditionally isotropic for `splitMetabolic S`. -/
theorem isIsotropic_splitMetabolic_cotangentFiber (S : BilinForm R N) :
    IsIsotropic (splitMetabolic S) (cotangentFiber R N) :=
  isIsotropic_iff_forall.mpr fun _ hx _ hy ↦ by
    simp [mem_cotangentFiber_iff.mp hx, mem_cotangentFiber_iff.mp hy]

/-- The zero section `N × {0}` is isotropic for `symmHyperbolic R N`. -/
theorem isIsotropic_symmHyperbolic_cotangentZeroSection :
    IsIsotropic (symmHyperbolic R N) (cotangentZeroSection R N) :=
  isIsotropic_iff_forall.mpr fun _ hx _ hy ↦ by
    simp [mem_cotangentZeroSection_iff.mp hx, mem_cotangentZeroSection_iff.mp hy]

/-- The zero section `N × {0}` is Lagrangian for `symmHyperbolic R N`. -/
theorem isLagrangian_symmHyperbolic_cotangentZeroSection :
    IsLagrangian (symmHyperbolic R N) (cotangentZeroSection R N) := by
  rw [isLagrangian_iff_isIsotropic_and_isCoisotropic]
  refine ⟨isIsotropic_symmHyperbolic_cotangentZeroSection, fun x hx ↦ ?_⟩
  rw [mem_cotangentZeroSection_iff]; ext y; simpa using mem_orthogonal_iff.mp hx (y, 0) (by simp)

/-- `cotangentFiber R N` is Lagrangian for `splitMetabolic S` iff `Dual R N` separates points. -/
theorem isLagrangian_splitMetabolic_cotangentFiber_iff (S : BilinForm R N) :
    IsLagrangian (splitMetabolic S) (cotangentFiber R N) ↔
      ∀ x : N, (∀ α : Module.Dual R N, α x = 0) → x = 0 := by
  rw [isLagrangian_iff_isIsotropic_and_isCoisotropic]
  simp only [isIsotropic_splitMetabolic_cotangentFiber, true_and, isCoisotropic_iff_le]
  exact ⟨fun h x hx ↦ mem_cotangentFiber_iff.mp <| @h (x, 0) <| mem_orthogonal_iff.mpr fun y hy ↦ by
      simp [mem_cotangentFiber_iff.mp hy, hx y.2],
    fun h x hx ↦ mem_cotangentFiber_iff.mpr <|
      h x.1 fun α ↦ by simpa using mem_orthogonal_iff.mp hx (0, α) (by simp)⟩

/-- When `N` is reflexive, `{0} × N*` is Lagrangian for `splitMetabolic S`. -/
theorem isLagrangian_splitMetabolic_cotangentFiber [Module.IsReflexive R N] (S : BilinForm R N) :
    IsLagrangian (splitMetabolic S) (cotangentFiber R N) :=
  (isLagrangian_splitMetabolic_cotangentFiber_iff S).mpr fun _ hx ↦
    (Module.bijective_dual_eval R N).injective <| LinearMap.ext fun α ↦ by simpa using hx α

/-- When `N` is reflexive, `{0} × N*` is Lagrangian for `symmHyperbolic R N`. -/
theorem isLagrangian_symmHyperbolic_cotangentFiber [Module.IsReflexive R N] :
    IsLagrangian (symmHyperbolic R N) (cotangentFiber R N) :=
  isLagrangian_splitMetabolic_cotangentFiber 0

/-- When `N` is reflexive, `splitMetabolic S` is a perfect pairing on `N × Module.Dual R N`. -/
instance instIsPerfPairSplitMetabolic [Module.IsReflexive R N] (S : BilinForm R N) :
    (splitMetabolic S).IsPerfPair := by
  let fwd : N × Module.Dual R N →ₗ[R] Module.Dual R (N × Module.Dual R N) := splitMetabolic S
  let inv : Module.Dual R (N × Module.Dual R N) → N × Module.Dual R N := fun Φ ↦
    let x := (Module.evalEquiv R N).symm (Φ.comp (LinearMap.inr R N (Module.Dual R N)))
    (x, Φ.comp (LinearMap.inl R N (Module.Dual R N)) - S x)
  have hleft : Function.LeftInverse inv fwd := fun ⟨x, α⟩ ↦ by
    have hx : (Module.evalEquiv R N).symm
        ((fwd (x, α)).comp (LinearMap.inr R N (Module.Dual R N))) = x :=
      (Module.evalEquiv R N).injective (LinearMap.ext fun β ↦ by simp [fwd])
    exact Prod.ext hx (LinearMap.ext fun y ↦ by simp [inv, hx, fwd])
  have hright : Function.RightInverse inv fwd := fun Φ ↦ LinearMap.ext fun ⟨y, β⟩ ↦ by
    have hdecomp : (y, β) = LinearMap.inl R N (Module.Dual R N) y +
        LinearMap.inr R N (Module.Dual R N) β := by ext <;> simp
    conv_rhs => rw [hdecomp, map_add]
    simp only [fwd, inv, splitMetabolic_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, Module.apply_evalEquiv_symm_apply]; ring
  exact LinearMap.IsPerfPair.of_bijective (splitMetabolic S) ⟨hleft.injective, hright.surjective⟩

/-- When `N` is reflexive, `symmHyperbolic R N` is a perfect pairing. -/
instance instIsPerfPairSymmHyperbolic [Module.IsReflexive R N] :
    (symmHyperbolic R N).IsPerfPair := instIsPerfPairSplitMetabolic 0

/-- When `N` is reflexive, `splitMetabolic S` is nondegenerate. -/
theorem nondegenerate_splitMetabolic [Module.IsReflexive R N] (S : BilinForm R N) :
    (splitMetabolic S).Nondegenerate := LinearMap.IsPerfPair.nondegenerate inferInstance

/-- When `N` is reflexive and `S` is symmetric, `splitMetabolic S` is metabolic. -/
theorem isMetabolic_splitMetabolic [Module.IsReflexive R N] {S : BilinForm R N} (hS : S.IsSymm) :
    (splitMetabolic S).IsMetabolic :=
  ⟨isSymm_splitMetabolic hS, nondegenerate_splitMetabolic S,
    ⟨cotangentFiber R N, isLagrangian_splitMetabolic_cotangentFiber S⟩⟩

/-- When `N` is reflexive, `symmHyperbolic R N` is metabolic. -/
theorem isMetabolic_symmHyperbolic [Module.IsReflexive R N] :
    (symmHyperbolic R N).IsMetabolic := isMetabolic_splitMetabolic ⟨fun _ _ ↦ rfl⟩

/-- When `2` is invertible in `R` and `S` is symmetric, the shear
`(x, α) ↦ (x, α - ⅟2 • S x)` is an isometric equivalence `symmHyperbolic R N ≅ splitMetabolic S`. -/
def symmHyperbolicShearEquiv [Invertible (2 : R)] {S : BilinForm R N} (hS : S.IsSymm) :
    (symmHyperbolic R N).IsometryEquiv (splitMetabolic S) where
  toFun p := (p.1, p.2 - (⅟(2 : R)) • S p.1)
  invFun p := (p.1, p.2 + (⅟(2 : R)) • S p.1)
  map_add' p q := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel)
  map_smul' r p := Prod.ext rfl (by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub,
      smul_comm r (⅟(2 : R))])
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_app' p q := by
    simp only [splitMetabolic_apply, symmHyperbolic_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hS.eq q.1 p.1]
    linear_combination -S p.1 q.1 * mul_invOf_self (2 : R)

/-- Evaluating `symmHyperbolicShearEquiv hS` on `p` subtracts `⅟2 • S p.1` from `p.2`. -/
@[simp, grind =] lemma symmHyperbolicShearEquiv_apply [Invertible (2 : R)] {S : BilinForm R N}
    (hS : S.IsSymm) (p : N × Module.Dual R N) :
    symmHyperbolicShearEquiv hS p = (p.1, p.2 - (⅟(2 : R)) • S p.1) := rfl

/-- Evaluating `(symmHyperbolicShearEquiv hS).symm` on `p` adds `⅟2 • S p.1` to `p.2`. -/
@[simp, grind =] lemma symmHyperbolicShearEquiv_symm_apply [Invertible (2 : R)] {S : BilinForm R N}
    (hS : S.IsSymm) (p : N × Module.Dual R N) :
    (symmHyperbolicShearEquiv hS).symm p = (p.1, p.2 + (⅟(2 : R)) • S p.1) := rfl

/-- Variant of `symmHyperbolicShearEquiv` accepting `IsUnit (2 : R)`. -/
noncomputable def symmHyperbolicShearEquivOfIsUnit (h2 : IsUnit (2 : R)) {S : BilinForm R N}
    (hS : S.IsSymm) : (symmHyperbolic R N).IsometryEquiv (splitMetabolic S) := by
  let _ : Invertible (2 : R) := h2.invertible; exact symmHyperbolicShearEquiv hS

/-- In characteristic `2`, `symmHyperbolic R N` is alternating because `α x + α x = 2 * α x = 0`. -/
theorem isAlt_symmHyperbolic_of_two_eq_zero (h2 : (2 : R) = 0) : (symmHyperbolic R N).IsAlt :=
  fun x ↦ by rw [symmHyperbolic_apply, ← two_mul, h2, zero_mul]
end SplitMetabolicProperties

section CharTwoCounterexample
/-- Over `ZMod 2`, `splitMetabolic (LinearMap.mul (ZMod 2) (ZMod 2))` is metabolic. -/
theorem isMetabolic_splitMetabolic_mul_zmod_two :
    (splitMetabolic (LinearMap.mul (ZMod 2) (ZMod 2))).IsMetabolic :=
  isMetabolic_splitMetabolic ⟨mul_comm⟩

/-- Over `ZMod 2`, `splitMetabolic (LinearMap.mul (ZMod 2) (ZMod 2))` is not alternating. -/
theorem not_isAlt_splitMetabolic_mul_zmod_two :
    ¬ (splitMetabolic (LinearMap.mul (ZMod 2) (ZMod 2))).IsAlt := fun hAlt ↦ by
  have h1 := hAlt ((1 : ZMod 2), (0 : Module.Dual (ZMod 2) (ZMod 2))); simp at h1

/-- Over `ZMod 2`, `splitMetabolic (LinearMap.mul (ZMod 2) (ZMod 2))` is not isometric to
`symmHyperbolic (ZMod 2) (ZMod 2)`. -/
theorem not_equivalent_splitMetabolic_mul_symmHyperbolic_zmod_two :
    ¬ (splitMetabolic (LinearMap.mul (ZMod 2) (ZMod 2))).Equivalent
        (symmHyperbolic (ZMod 2) (ZMod 2)) := fun ⟨e⟩ ↦
  not_isAlt_splitMetabolic_mul_zmod_two fun x ↦ by
    rw [← e.map_app]
    exact isAlt_symmHyperbolic_of_two_eq_zero (by decide : (2 : ZMod 2) = 0) (e x)
end CharTwoCounterexample

section ClosureProperties
variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂] {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂}
/-- Orthogonal direct sum preserves the existence of a Lagrangian submodule. -/
theorem HasLagrangian.prod (h₁ : B₁.HasLagrangian) (h₂ : B₂.HasLagrangian) :
    (B₁.prod B₂).HasLagrangian :=
  let ⟨L₁, hL₁⟩ := h₁; let ⟨L₂, hL₂⟩ := h₂; ⟨L₁.prod L₂, hL₁.prod hL₂⟩

/-- Orthogonal direct sum preserves metabolicity. -/
theorem IsMetabolic.prod (h₁ : B₁.IsMetabolic) (h₂ : B₂.IsMetabolic) : (B₁.prod B₂).IsMetabolic :=
  ⟨isSymm_prod_iff.mpr ⟨h₁.isSymm, h₂.isSymm⟩,
    nondegenerate_prod_iff.mpr ⟨h₁.nondegenerate, h₂.nondegenerate⟩,
    h₁.hasLagrangian.prod h₂.hasLagrangian⟩

/-- Isometric equivalences preserve and reflect `HasLagrangian`. -/
theorem IsometryEquiv.hasLagrangian_iff (e : B₁.IsometryEquiv B₂) :
    B₁.HasLagrangian ↔ B₂.HasLagrangian :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨L.map (e : M₁ ≃ₗ[R] M₂).toLinearMap,
      (PaperLib.LinearMap.BilinForm.IsometryEquiv.isLagrangian_map_iff e).mpr hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨L.map (e.symm : M₂ ≃ₗ[R] M₁).toLinearMap,
      (PaperLib.LinearMap.BilinForm.IsometryEquiv.isLagrangian_map_iff e.symm).mpr hL⟩⟩

/-- Isometric equivalences preserve and reflect symmetry. -/
theorem IsometryEquiv.isSymm_iff (e : B₁.IsometryEquiv B₂) : B₁.IsSymm ↔ B₂.IsSymm := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨x', rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨y', rfl⟩ := e.toLinearEquiv.surjective y; simp [h.eq x' y']
  · rw [← e.map_app, h.eq (e x) (e y), e.map_app]

/-- Isometric equivalences preserve and reflect nondegeneracy. -/
theorem IsometryEquiv.nondegenerate_iff (e : B₁.IsometryEquiv B₂) :
    B₁.Nondegenerate ↔ B₂.Nondegenerate :=
  (LinearMap.BilinForm.ext fun x y ↦ (e.map_app y x).symm :
    B₁ = B₂.comp (e : M₁ ≃ₗ[R] M₂).toLinearMap (e : M₁ ≃ₗ[R] M₂).toLinearMap) ▸
      LinearMap.BilinForm.nondegenerate_congr_iff (e : M₁ ≃ₗ[R] M₂).symm

/-- Isometric equivalences preserve and reflect metabolicity. -/
theorem IsometryEquiv.isMetabolic_iff (e : B₁.IsometryEquiv B₂) :
    B₁.IsMetabolic ↔ B₂.IsMetabolic := by
  rw [LinearMap.BilinForm.isMetabolic_iff, LinearMap.BilinForm.isMetabolic_iff,
    e.isSymm_iff, e.nondegenerate_iff, e.hasLagrangian_iff]

/-- Equivalence of bilinear forms preserves and reflects `HasLagrangian`. -/
theorem Equivalent.hasLagrangian_iff (h : B₁.Equivalent B₂) :
    B₁.HasLagrangian ↔ B₂.HasLagrangian := let ⟨e⟩ := h; e.hasLagrangian_iff

/-- Equivalence of bilinear forms preserves and reflects metabolicity. -/
theorem Equivalent.isMetabolic_iff (h : B₁.Equivalent B₂) :
    B₁.IsMetabolic ↔ B₂.IsMetabolic := let ⟨e⟩ := h; e.isMetabolic_iff

/-- Scaling by a unit preserves and reflects `HasLagrangian`. -/
theorem hasLagrangian_units_smul_iff (u : Rˣ) :
    ((u : R) • B₁).HasLagrangian ↔ B₁.HasLagrangian :=
  exists_congr fun _ ↦ by rw [← Units.smul_def, isLagrangian_units_smul_iff]

/-- Scaling a bilinear form by a unit preserves and reflects symmetry. -/
@[simp] theorem isSymm_units_smul_iff (u : Rˣ) : ((u : R) • B₁).IsSymm ↔ B₁.IsSymm :=
  ⟨fun h ↦ ⟨fun x y ↦ u.isRegular.left (by simpa using h.eq x y)⟩,
    fun h ↦ ⟨fun x y ↦ by simp [h.eq x y]⟩⟩

/-- Scaling by a unit preserves and reflects metabolicity. -/
theorem isMetabolic_units_smul_iff (u : Rˣ) :
    ((u : R) • B₁).IsMetabolic ↔ B₁.IsMetabolic := by
  rw [isMetabolic_iff, isMetabolic_iff, isSymm_units_smul_iff,
    TauCeti.BilinForm.nondegenerate_smul_iff u.isRegular, hasLagrangian_units_smul_iff]
end ClosureProperties

section NegAndDiagonalLagrangian
variable {R M N : Type*} [CommRing R] [AddCommMonoid N] [Module R N] [AddCommGroup M] [Module R M]

/-- Negating a bilinear form leaves orthogonal complements unchanged. -/
@[simp] theorem orthogonal_neg (B : BilinForm R N) (L : Submodule R N) :
    (-B).orthogonal L = B.orthogonal L := by
  have h : -B = (-1 : Rˣ) • B := by simp [Units.smul_def]
  rw [h]; exact orthogonal_units_smul B (-1 : Rˣ) L

/-- Negating a bilinear form preserves and reflects Lagrangian submodules. -/
theorem isLagrangian_neg_iff {B : BilinForm R N} {L : Submodule R N} :
    IsLagrangian (-B) L ↔ IsLagrangian B L := by
  rw [isLagrangian_iff_orthogonal_eq, isLagrangian_iff_orthogonal_eq, orthogonal_neg]

/-- Negating a bilinear form preserves and reflects `HasLagrangian`. -/
theorem hasLagrangian_neg_iff {B : BilinForm R N} :
    (-B).HasLagrangian ↔ B.HasLagrangian := exists_congr fun _ ↦ isLagrangian_neg_iff

/-- Negating a bilinear form preserves and reflects metabolicity. -/
theorem isMetabolic_neg_iff {B : BilinForm R N} : (-B).IsMetabolic ↔ B.IsMetabolic := by
  rw [← neg_one_smul R B]; exact isMetabolic_units_smul_iff (-1 : Rˣ)

/-- Negating a metabolic form yields a metabolic form. -/
theorem IsMetabolic.neg {B : BilinForm R N} (h : B.IsMetabolic) : (-B).IsMetabolic :=
  isMetabolic_neg_iff.mpr h

/-- Negating a bilinear form preserves and reflects anisotropy. -/
theorem isAnisotropic_neg_iff {B : BilinForm R N} :
    (-B).IsAnisotropic ↔ B.IsAnisotropic := by simp [isAnisotropic_iff]

variable (R M) in
/-- The diagonal submodule `Δ_M = {(x, x) | x ∈ M} = range (inl + inr)` inside `M × M`. -/
def diagonalSubmodule : Submodule R (M × M) :=
  LinearMap.range (LinearMap.inl R M M + LinearMap.inr R M M)

variable (R M) in
/-- Definitional unfolding of `diagonalSubmodule R M`. -/
lemma diagonalSubmodule_def :
    diagonalSubmodule R M = LinearMap.range (LinearMap.inl R M M + LinearMap.inr R M M) := rfl

/-- A pair `p : M × M` lies in `diagonalSubmodule R M` iff `p.1 = p.2`. -/
@[simp, grind =] lemma mem_diagonalSubmodule_iff {p : M × M} :
    p ∈ diagonalSubmodule R M ↔ p.1 = p.2 := by
  rw [diagonalSubmodule_def, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ((by simpa using congrArg Prod.fst hx : x = p.1).symm).trans
      (by simpa using congrArg Prod.snd hx), fun h ↦ ⟨p.1, by ext <;> simp [h]⟩⟩

/-- The diagonal `Δ_M` is unconditionally isotropic for `B.prod (-B)` over any commutative ring. -/
theorem isIsotropic_diagonalSubmodule_prod_neg (B : BilinForm R M) :
    IsIsotropic (B.prod (-B)) (diagonalSubmodule R M) :=
  isIsotropic_iff_forall.mpr fun _ hx _ hy ↦ by
    simp [mem_diagonalSubmodule_iff.mp hx, mem_diagonalSubmodule_iff.mp hy]

/-- **Opposite-form diagonal Lagrangian**: if `B` is right-separating, `diagonalSubmodule R M` is
Lagrangian for `B.prod (-B)` in every characteristic. -/
theorem isLagrangian_diagonalSubmodule_prod_neg_of_separatingRight {B : BilinForm R M}
    (hsep : B.SeparatingRight) : IsLagrangian (B.prod (-B)) (diagonalSubmodule R M) :=
  isLagrangian_iff_isIsotropic_and_isCoisotropic.mpr
    ⟨isIsotropic_diagonalSubmodule_prod_neg B, fun p hp ↦ mem_diagonalSubmodule_iff.mpr <|
      sub_eq_zero.mp <| hsep (p.1 - p.2) fun x ↦ by
        simpa [map_sub, sub_eq_add_neg] using mem_orthogonal_iff.mp hp (x, x) (by simp)⟩

/-- **Opposite-form diagonal Lagrangian for perfect pairings**: for any `[B.IsPerfPair]` over `R`,
`diagonalSubmodule R M` is Lagrangian for `B.prod (-B)`. -/
theorem isLagrangian_diagonalSubmodule_prod_neg (B : BilinForm R M) [hP : B.IsPerfPair] :
    IsLagrangian (B.prod (-B)) (diagonalSubmodule R M) :=
  isLagrangian_diagonalSubmodule_prod_neg_of_separatingRight hP.separatingRight

/-- For any nondegenerate symmetric bilinear form `B` over `R`, `B.prod (-B)` is metabolic in every
characteristic. -/
theorem isMetabolic_prod_neg {B : BilinForm R M} (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    (B.prod (-B)).IsMetabolic :=
  ⟨isSymm_prod_iff.mpr ⟨hB, isSymm_neg.mpr hB⟩,
    nondegenerate_prod_iff.mpr ⟨hnd, TauCeti.BilinForm.nondegenerate_neg_iff.mpr hnd⟩,
    ⟨diagonalSubmodule R M, isLagrangian_diagonalSubmodule_prod_neg_of_separatingRight hnd.2⟩⟩

/-- For any symmetric perfect pairing `B` over `R`, `B.prod (-B)` is metabolic in every
characteristic. -/
theorem isMetabolic_prod_neg_of_isPerfPair {B : BilinForm R M} [B.IsPerfPair] (hB : B.IsSymm) :
    (B.prod (-B)).IsMetabolic :=
  isMetabolic_prod_neg hB (LinearMap.IsPerfPair.nondegenerate inferInstance)
end NegAndDiagonalLagrangian

section TensorAbsorption
variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]
/-- If `L₁` is isotropic for `B₁`, the image of `L₁ ⊗[K] V₂` in `V₁ ⊗[K] V₂` is isotropic for
`B₁.tmul B₂`. -/
theorem IsIsotropic.tmul_right {B₁ : BilinForm K V₁} (B₂ : BilinForm K V₂)
    {L₁ : Submodule K V₁} (hL₁ : IsIsotropic B₁ L₁) :
    IsIsotropic (B₁.tmul B₂) (LinearMap.range (L₁.subtype.rTensor V₂)) := by
  have hspan : LinearMap.range (L₁.subtype.rTensor V₂) =
      Submodule.span K {z : V₁ ⊗[K] V₂ | ∃ x ∈ L₁, ∃ v : V₂, z = x ⊗ₜ[K] v} := by
    refine le_antisymm ?_
      (Submodule.span_le.mpr fun _ ⟨x, hx, v, h⟩ ↦ h ▸ ⟨(⟨x, hx⟩ : L₁) ⊗ₜ[K] v, rfl⟩)
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul x v => exact Submodule.subset_span ⟨x, x.property, v, rfl⟩
    | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  rw [hspan, isIsotropic_span_iff]; rintro _ ⟨x, hx, v, rfl⟩ _ ⟨y, hy, w, rfl⟩
  change (B₁.tmul B₂) (x ⊗ₜ[K] v) (y ⊗ₜ[K] w) = 0; simp [isIsotropic_iff_forall.mp hL₁ x hx y hy]

/-- If `L₂` is isotropic for `B₂`, the image of `V₁ ⊗[K] L₂` in `V₁ ⊗[K] V₂` is isotropic for
`B₁.tmul B₂`. -/
theorem IsIsotropic.tmul_left (B₁ : BilinForm K V₁) {B₂ : BilinForm K V₂}
    {L₂ : Submodule K V₂} (hL₂ : IsIsotropic B₂ L₂) :
    IsIsotropic (B₁.tmul B₂) (LinearMap.range (L₂.subtype.lTensor V₁)) := by
  have hcomm_L (t : V₁ ⊗[K] L₂) :
      TensorProduct.comm K V₂ V₁ (L₂.subtype.rTensor V₁ (TensorProduct.comm K V₁ L₂ t)) =
        L₂.subtype.lTensor V₁ t := by
    induction t using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hcomm_R (t : L₂ ⊗[K] V₁) : L₂.subtype.lTensor V₁ (TensorProduct.comm K L₂ V₁ t) =
      TensorProduct.comm K V₂ V₁ (L₂.subtype.rTensor V₁ t) := by
    induction t using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hmap : LinearMap.range (L₂.subtype.lTensor V₁) =
      (LinearMap.range (L₂.subtype.rTensor V₁)).map (TensorProduct.comm K V₂ V₁).toLinearMap := by
    ext z; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨t, ht⟩ ↦
        ⟨L₂.subtype.rTensor V₁ (TensorProduct.comm K V₁ L₂ t), ⟨_, rfl⟩, (hcomm_L t).trans ht⟩,
      fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨TensorProduct.comm K L₂ V₁ t, (hcomm_R t).trans ht⟩⟩
  exact hmap ▸ (PaperLib.LinearMap.BilinForm.IsometryEquiv.isIsotropic_map_iff
    (IsometryEquiv.tmulComm B₂ B₁)).mpr (LinearMap.BilinForm.IsIsotropic.tmul_right B₁ hL₂)

variable [FiniteDimensional K V₁] [FiniteDimensional K V₂]

private lemma nondegenerate_tmul_field {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    (hnd₁ : B₁.Nondegenerate) (hnd₂ : B₂.Nondegenerate) : Nondegenerate (B₁.tmul B₂) := by
  have _ : B₁.IsPerfPair := LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp hnd₁.ker_eq_bot) (LinearMap.ker_eq_bot.mp hnd₁.flip.ker_eq_bot)
  have _ : B₂.IsPerfPair := LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp hnd₂.ker_eq_bot) (LinearMap.ker_eq_bot.mp hnd₂.flip.ker_eq_bot)
  let e := (TensorProduct.congr B₁.toPerfPair B₂.toPerfPair).trans
    (TensorProduct.dualDistribEquiv K V₁ V₂)
  exact (by apply TensorProduct.ext'; intro _ _; apply TensorProduct.ext'; intro _ _; simp [e] :
    (B₁.tmul B₂ : V₁ ⊗[K] V₂ →ₗ[K] Module.Dual K (V₁ ⊗[K] V₂)) = e.toLinearMap) ▸
      (LinearMap.IsPerfPair.of_bijective e.toLinearMap e.bijective).nondegenerate

/-- **Tensor absorption of Lagrangians (left factor)**: over any field `K`, if `L₁` is Lagrangian
for `B₁` and `B₁, B₂` are finite-dimensional nondegenerate, the image of `L₁ ⊗[K] V₂` is
Lagrangian for `B₁.tmul B₂`. -/
theorem IsLagrangian.tmul_right {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    {L₁ : Submodule K V₁} (hL₁ : IsLagrangian B₁ L₁)
    (hnd₁ : B₁.Nondegenerate) (hnd₂ : B₂.Nondegenerate) :
    IsLagrangian (B₁.tmul B₂) (LinearMap.range (L₁.subtype.rTensor V₂)) := by
  refine (LinearMap.BilinForm.IsIsotropic.tmul_right B₂
      hL₁.isIsotropic).isLagrangian_of_two_mul_finrank_eq
    (nondegenerate_tmul_field hnd₁ hnd₂) ?_
  rw [LinearMap.finrank_range_of_inj
      (Module.Flat.rTensor_preserves_injective_linearMap L₁.subtype L₁.injective_subtype),
    Module.finrank_tensorProduct, Module.finrank_tensorProduct, ← mul_assoc,
    hL₁.two_mul_finrank hnd₁]

/-- **Tensor absorption of Lagrangians (right factor)**: over any field `K`, if `L₂` is Lagrangian
for `B₂` and `B₁, B₂` are finite-dimensional nondegenerate, the image of `V₁ ⊗[K] L₂` is
Lagrangian for `B₁.tmul B₂`. -/
theorem IsLagrangian.tmul_left {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    {L₂ : Submodule K V₂} (hL₂ : IsLagrangian B₂ L₂)
    (hnd₁ : B₁.Nondegenerate) (hnd₂ : B₂.Nondegenerate) :
    IsLagrangian (B₁.tmul B₂) (LinearMap.range (L₂.subtype.lTensor V₁)) := by
  refine (LinearMap.BilinForm.IsIsotropic.tmul_left B₁
      hL₂.isIsotropic).isLagrangian_of_two_mul_finrank_eq
    (nondegenerate_tmul_field hnd₁ hnd₂) ?_
  rw [LinearMap.finrank_range_of_inj ((L₂.subtype.lTensor_inj_iff_rTensor_inj V₁).mpr
      (Module.Flat.rTensor_preserves_injective_linearMap L₂.subtype L₂.injective_subtype)),
    Module.finrank_tensorProduct, Module.finrank_tensorProduct, mul_left_comm,
    hL₂.two_mul_finrank hnd₂]

/-- **Tensor absorption of metabolic spaces (left factor)**: tensoring a metabolic space with any
finite-dimensional nondegenerate symmetric space yields a metabolic space. -/
theorem IsMetabolic.tmul_right {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    (h₁ : B₁.IsMetabolic) (h₂ : B₂.IsSymm) (hnd₂ : B₂.Nondegenerate) :
    IsMetabolic (B₁.tmul B₂) :=
  let ⟨L₁, hL₁⟩ := h₁.hasLagrangian
  ⟨BilinForm.isSymm_iff.mpr
      (LinearMap.IsSymm.tmul (B₁.isSymm_iff.mp h₁.isSymm) (B₂.isSymm_iff.mp h₂)),
    nondegenerate_tmul_field h₁.nondegenerate hnd₂,
    ⟨LinearMap.range (L₁.subtype.rTensor V₂),
      LinearMap.BilinForm.IsLagrangian.tmul_right hL₁ h₁.nondegenerate hnd₂⟩⟩

/-- **Tensor absorption of metabolic spaces (right factor)**: tensoring any finite-dimensional
nondegenerate symmetric space with a metabolic space yields a metabolic space. -/
theorem IsMetabolic.tmul_left {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂}
    (h₁ : B₁.IsSymm) (hnd₁ : B₁.Nondegenerate) (h₂ : B₂.IsMetabolic) :
    IsMetabolic (B₁.tmul B₂) :=
  (IsometryEquiv.tmulComm B₂ B₁).isMetabolic_iff.mp (h₂.tmul_right h₁ hnd₁)
end TensorAbsorption

section SplitRecognition
universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private noncomputable def isometryEquivSplitMetabolicOfIsCompl {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {N L : Submodule K V}
    (hL : IsLagrangian B L) (hNL : IsCompl N L) :
    B.IsometryEquiv (splitMetabolic (B.restrict N)) := by
  let lam : L →ₗ[K] Module.Dual K N := N.dualRestrict.comp (B.domRestrict L)
  have hlam_inj : Function.Injective lam := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨l, hl⟩ hker; ext
    have hN : (l : V) ∈ B.orthogonal N := mem_orthogonal_iff.mpr fun n hn ↦
      hSymm.isRefl l n (by change lam ⟨l, hl⟩ ⟨n, hn⟩ = 0; rw [LinearMap.mem_ker.mp hker]; rfl)
    have hl_orth : (l : V) ∈ B.orthogonal L := by rwa [hL.orthogonal_eq]
    have hsup : (l : V) ∈ B.orthogonal (N ⊔ L) := by
      change (l : V) ∈ (N ⊔ L).orthogonalBilin B
      rw [Submodule.orthogonalBilin_sup]; exact ⟨hN, hl_orth⟩
    rwa [hNL.sup_eq_top, B.orthogonal_top_eq_bot hnd] at hsup
  have hdimNL := Submodule.finrank_add_eq_of_isCompl hNL
  have hdimL := hL.two_mul_finrank hnd
  let lamEquiv : L ≃ₗ[K] Module.Dual K N :=
    lam.linearEquivOfInjective hlam_inj (by rw [Subspace.dual_finrank_eq]; omega)
  let pEquiv := N.prodEquivOfIsCompl L hNL
  let e := pEquiv.symm.trans ((LinearEquiv.refl K N).prodCongr lamEquiv)
  refine ⟨e, fun x y ↦ ?_⟩
  obtain ⟨⟨n₁, l₁⟩, rfl⟩ := pEquiv.surjective x; obtain ⟨⟨n₂, l₂⟩, rfl⟩ := pEquiv.surjective y
  change splitMetabolic (B.restrict N) (e (pEquiv (n₁, l₁))) (e (pEquiv (n₂, l₂))) =
    B (pEquiv (n₁, l₁)) (pEquiv (n₂, l₂))
  have he (p : N × L) : e (pEquiv p) = (p.1, lamEquiv p.2) := by simp [e, LinearEquiv.trans_apply]
  rw [he (n₁, l₁), he (n₂, l₂), Submodule.coe_prodEquivOfIsCompl' N L hNL (n₁, l₁),
    Submodule.coe_prodEquivOfIsCompl' N L hNL (n₂, l₂)]
  simp only [splitMetabolic_apply, lamEquiv, LinearMap.linearEquivOfInjective_apply, lam,
    LinearMap.comp_apply, LinearMap.domRestrict_apply, Submodule.dualRestrict_apply,
    restrict_apply, map_add, LinearMap.add_apply, hL.apply_eq_zero l₁.property l₂.property,
        hSymm.eq l₂ n₁]
  ring

private noncomputable def isometryEquivSymmHyperbolicOfIsCompl {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {L₁ L₂ : Submodule K V}
    (hL₁ : IsLagrangian B L₁) (hL₂ : IsLagrangian B L₂) (hCompl : IsCompl L₁ L₂) :
    B.IsometryEquiv (symmHyperbolic K L₁) :=
  have hzero : B.restrict L₁ = 0 :=
      LinearMap.BilinForm.ext fun x y ↦ hL₁.apply_eq_zero x.property y.property
  { (isometryEquivSplitMetabolicOfIsCompl hSymm hnd hL₂ hCompl).toLinearEquiv with
    map_app' := fun x y ↦ by
      rw [symmHyperbolic_def, ← hzero]
      exact (isometryEquivSplitMetabolicOfIsCompl hSymm hnd hL₂ hCompl).map_app y x }

/-- **Split recognition of Lagrangians over fields**: a finite-dimensional nondegenerate symmetric
bilinear space `(V, B)` (`V : Type v`) admits a Lagrangian subspace iff `(V, B)` is isometric to
`splitMetabolic S` for some finite-dimensional `N : Type v` and symmetric form `S` on `N`. -/
theorem hasLagrangian_iff_exists_isometryEquiv_splitMetabolic {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    B.HasLagrangian ↔
      ∃ (N : Type v) (_ : AddCommGroup N) (_ : Module K N) (_ : FiniteDimensional K N)
        (S : BilinForm K N), S.IsSymm ∧ Nonempty (B.IsometryEquiv (splitMetabolic S)) := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨N, _, _, _, S, _, ⟨e⟩⟩ ↦
    e.hasLagrangian_iff.mpr ⟨cotangentFiber K N, isLagrangian_splitMetabolic_cotangentFiber S⟩⟩
  obtain ⟨N, hNL⟩ := L.exists_isCompl
  exact ⟨N, inferInstance, inferInstance, inferInstance, B.restrict N, hSymm.restrict N,
    ⟨isometryEquivSplitMetabolicOfIsCompl hSymm hnd hL hNL.symm⟩⟩

/-- **Split recognition of metabolic spaces over fields**: `B` on finite-dimensional `V : Type v`
is metabolic iff `(V, B)` is isometric to `splitMetabolic S` for some finite-dimensional
`N : Type v` and symmetric form `S` on `N`. -/
theorem isMetabolic_iff_exists_isometryEquiv_splitMetabolic {B : BilinForm K V} :
    B.IsMetabolic ↔
      ∃ (N : Type v) (_ : AddCommGroup N) (_ : Module K N) (_ : FiniteDimensional K N)
        (S : BilinForm K N), S.IsSymm ∧ Nonempty (B.IsometryEquiv (splitMetabolic S)) :=
  ⟨fun hM ↦ (hasLagrangian_iff_exists_isometryEquiv_splitMetabolic
      hM.isSymm hM.nondegenerate).mp hM.hasLagrangian,
    fun ⟨_, _, _, _, _, hS, ⟨e⟩⟩ ↦ e.isMetabolic_iff.mpr (isMetabolic_splitMetabolic hS)⟩

/-- **Symmetric-hyperbolic recognition via complementary Lagrangians**: `(V, B)` (`V : Type v`) is
isometric to `symmHyperbolic K N` for some finite-dimensional `N : Type v` iff `V` admits two
complementary `B`-Lagrangian subspaces `V = L₁ ⊕ L₂`. -/
theorem exists_isometryEquiv_symmHyperbolic_iff_exists_isCompl_isLagrangian {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (∃ (N : Type v) (_ : AddCommGroup N) (_ : Module K N) (_ : FiniteDimensional K N),
        Nonempty (B.IsometryEquiv (symmHyperbolic K N))) ↔
      ∃ L₁ L₂ : Submodule K V, IsLagrangian B L₁ ∧ IsLagrangian B L₂ ∧ IsCompl L₁ L₂ := by
  refine ⟨fun ⟨N, _, _, _, ⟨e⟩⟩ ↦ ?_, fun ⟨L₁, L₂, hL₁, hL₂, hCompl⟩ ↦
    ⟨L₁, inferInstance, inferInstance, inferInstance,
      ⟨isometryEquivSymmHyperbolicOfIsCompl hSymm hnd hL₁ hL₂ hCompl⟩⟩⟩
  let f := e.symm.toLinearEquiv
  let L₁ : Submodule K V := (cotangentZeroSection K N).map f.toLinearMap
  let L₂ : Submodule K V := (cotangentFiber K N).map f.toLinearMap
  have hCompl₀ := isCompl_cotangentZeroSection_cotangentFiber K N
  have hdisj : Disjoint L₁ L₂ := by
    rw [Submodule.disjoint_def]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl := f.injective hxy; simp [Submodule.disjoint_def.mp hCompl₀.disjoint y hx hy]
  have hsup : L₁ ⊔ L₂ = ⊤ := by
    rw [← Submodule.map_sup, hCompl₀.sup_eq_top, Submodule.map_top, LinearEquiv.range]
  exact ⟨L₁, L₂,
    (PaperLib.LinearMap.BilinForm.IsometryEquiv.isLagrangian_map_iff e.symm).mpr
      isLagrangian_symmHyperbolic_cotangentZeroSection,
    (PaperLib.LinearMap.BilinForm.IsometryEquiv.isLagrangian_map_iff e.symm).mpr
      isLagrangian_symmHyperbolic_cotangentFiber,
    ⟨hdisj, codisjoint_iff.mpr hsup⟩⟩

/-- Every nondegenerate alternating form on a finite-dimensional vector space splits the space into
two complementary Lagrangian subspaces. -/
theorem exists_isCompl_isLagrangian_of_isAlt {B : BilinForm K V}
    (hAlt : B.IsAlt) (hnd : B.Nondegenerate) :
    ∃ L₁ L₂ : Submodule K V, IsLagrangian B L₁ ∧ IsLagrangian B L₂ ∧ IsCompl L₁ L₂ := by
  obtain ⟨m, b, hb⟩ := hAlt.exists_basis_toMatrix_eq_J hnd
  let L₁ : Submodule K V := Submodule.span K (Set.range (b ∘ Sum.inl))
  let L₂ : Submodule K V := Submodule.span K (Set.range (b ∘ Sum.inr))
  have hcard : Module.finrank K V = 2 * m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hdim₁ : Module.finrank K L₁ = m := by
    dsimp [L₁]
    rw [finrank_span_eq_card (b.linearIndependent.comp Sum.inl Sum.inl_injective), Fintype.card_fin]
  have hdim₂ : Module.finrank K L₂ = m := by
    dsimp [L₂]
    rw [finrank_span_eq_card (b.linearIndependent.comp Sum.inr Sum.inr_injective), Fintype.card_fin]
  have hiso₁ : IsIsotropic B L₁ := isIsotropic_span_iff.mpr (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; simpa [toMatrix_apply, Matrix.J, Matrix.fromBlocks] using
      congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hb)
  have hiso₂ : IsIsotropic B L₂ := isIsotropic_span_iff.mpr (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; simpa [toMatrix_apply, Matrix.J, Matrix.fromBlocks] using
      congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) hb)
  have hsup : L₁ ⊔ L₂ = ⊤ := by
    dsimp [L₁, L₂]; rw [← Submodule.span_union]
    have hunion : Set.range (b ∘ Sum.inl) ∪ Set.range (b ∘ Sum.inr) = Set.range b := by
      ext; simp only [Set.mem_union, Set.mem_range, Function.comp_apply, Sum.exists]
    rw [hunion, b.span_eq]
  have hdisj : Disjoint L₁ L₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    rw [hsup, finrank_top, hdim₁, hdim₂, hcard] at h
    exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))
  exact ⟨L₁, L₂, hiso₁.isLagrangian_of_two_mul_finrank_eq hnd (by omega),
    hiso₂.isLagrangian_of_two_mul_finrank_eq hnd (by omega), ⟨hdisj, codisjoint_iff.mpr hsup⟩⟩

/-- **Characteristic-`2` hyperbolic criterion**: when `(2 : K) = 0`, a finite-dimensional
nondegenerate symmetric space `(V, B)` admits two complementary Lagrangian subspaces iff `B` is
alternating. -/
theorem exists_isCompl_isLagrangian_iff_isAlt_of_two_eq_zero {B : BilinForm K V}
    (h2 : (2 : K) = 0) (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (∃ L₁ L₂ : Submodule K V, IsLagrangian B L₁ ∧ IsLagrangian B L₂ ∧ IsCompl L₁ L₂) ↔ B.IsAlt := by
  refine ⟨fun h x ↦ ?_, fun hAlt ↦ exists_isCompl_isLagrangian_of_isAlt hAlt hnd⟩
  obtain ⟨_, _, _, _, ⟨e⟩⟩ :=
    (exists_isometryEquiv_symmHyperbolic_iff_exists_isCompl_isLagrangian hSymm hnd).mpr h
  rw [← e.map_app]; exact isAlt_symmHyperbolic_of_two_eq_zero h2 (e x)
end SplitRecognition

/-! ### Part 4: Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses
/-- Positive `[Nontrivial]` witness for `IsAnisotropic` and negative `[Nontrivial]` witness for
`IsMetabolic` and `HasLagrangian`: `LinearMap.mul K K` over any field `K`. -/
theorem isAnisotropic_and_not_hasLagrangian_mul (K : Type*) [Field K] :
    IsAnisotropic (LinearMap.mul K K) ∧
      ¬ HasLagrangian (LinearMap.mul K K) ∧ ¬ IsMetabolic (LinearMap.mul K K) := by
  have hAniso : IsAnisotropic (LinearMap.mul K K) := fun _ hx ↦ mul_self_eq_zero.mp hx
  have hNotLag : ¬ HasLagrangian (LinearMap.mul K K) := fun ⟨_, hL⟩ ↦ by
    have hdim := hL.two_mul_finrank hAniso.nondegenerate; rw [Module.finrank_self] at hdim; omega
  exact ⟨hAniso, hNotLag, fun hM ↦ hNotLag hM.hasLagrangian⟩

/-- Positive `[Nontrivial]` witness for `HasLagrangian` and `IsMetabolic` and negative
`[Nontrivial]` witness for `IsAnisotropic`: `symmHyperbolicPlane R` over any nontrivial commutative
ring `R`. -/
theorem isMetabolic_and_not_isAnisotropic_symmHyperbolicPlane (R : Type*) [CommRing R]
    [Nontrivial R] :
    Nontrivial (R × Module.Dual R R) ∧ (symmHyperbolicPlane R).HasLagrangian ∧
      (symmHyperbolicPlane R).IsMetabolic ∧ ¬ (symmHyperbolicPlane R).IsAnisotropic := by
  have hMet : (symmHyperbolicPlane R).IsMetabolic := isMetabolic_symmHyperbolic
  refine ⟨inferInstance, hMet.hasLagrangian, hMet, fun hAniso ↦ ?_⟩
  exact one_ne_zero (congrArg Prod.fst (hAniso (1, 0) (by simp)))
end NontrivialWitnesses

end LinearMap.BilinForm
