module

public import PaperLib.LinearAlgebra.NearVectorSpace.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.LinearAlgebra.Prod

/-!
# Morphisms and Isomorphisms of Left Near-Vector Spaces

Homomorphisms $(\theta, \eta)$, $F$-linear maps, isomorphisms, and $F$-isomorphisms of left
near-vector spaces over scalar groups, together with preservation of quasi-kernels and induced
additions, kernel and range near-subspaces, canonical subspace embeddings, bridges with standard
linear maps over division rings, and concrete realizations on $\mathbb{Q} \times \mathbb{Q}$ under
standard Lean axioms:

1. **Homomorphisms and $F$-linear maps (`NearVectorSpaceHom`, `NearVectorSpaceLinearMap`)**:
   bundled additive homomorphisms $\theta \colon V_1 \to^+ V_2$ intertwined with a multiplicative
   isomorphism of scalar groups $\eta \colon F_1 \simeq^* F_2$ via
   $\theta(\alpha \cdot v) = \eta(\alpha) \cdot \theta(v)$, specializing at
   $\eta = \mathrm{id}_F$ to $F$-linear maps (`NearVectorSpaceLinearMap F V₁ V₂`). Includes
   `FunLike` and `AddMonoidHomClass` instances, identity `NearVectorSpaceHom.id`, composition
   `NearVectorSpaceHom.comp`, and unit-group extension `NearVectorSpaceHom.ofUnitsMulEquiv`.
2. **Isomorphisms and $F$-isomorphisms (`NearVectorSpaceEquiv`, `NearVectorSpaceLinearEquiv`)**:
   bundled additive equivalences $\theta \colon V_1 \simeq^+ V_2$ satisfying
   $\theta(\alpha \cdot v) = \eta(\alpha) \cdot \theta(v)$, specializing at $\eta = \mathrm{id}_F$
   to $F$-isomorphisms (`NearVectorSpaceLinearEquiv F V₁ V₂`). Includes `EquivLike` and
   `AddEquivClass` instances, `toNearVectorSpaceHom`, reflexivity, symmetry, transitivity,
   bijective promotion `NearVectorSpaceEquiv.ofBijective`, and unit-group extension
   `NearVectorSpaceEquiv.ofUnitsMulEquiv`.
3. **Quasi-kernel and induced-addition transport**: invariance of `NearVectorSpace.quasiKernel`
   under homomorphisms (`NearVectorSpaceHom.map_mem_quasiKernel`) and equivalences
   (`NearVectorSpaceEquiv.mem_quasiKernel_iff`), and transport of André's induced addition
   `NearVectorSpace.addAt` (`NearVectorSpaceHom.addAt_map`, `NearVectorSpaceEquiv.addAt_map`,
   `NearVectorSpaceLinearEquiv.addAt_map`).
4. **Kernels, ranges, subspace maps, and division-ring module bridges**: kernel near-subspaces
   `NearVectorSpaceHom.ker` (`ker_eq_bot_iff_injective`), range near-subspaces
   `NearVectorSpaceHom.range` (`range_eq_top_iff_surjective`), canonical inclusion
   `NearSubspace.subtypeHom`, top isomorphism `NearSubspace.topEquiv`, and canonical
   correspondences with `LinearMap` and `LinearEquiv` over division rings.
5. **Nontrivial witnesses**: the coordinate-swap $F$-automorphism on
   $\mathbb{Q} \times \mathbb{Q}$ transporting the quasi-kernel and induced addition, together
   with the first coordinate projection showing a strictly intermediate kernel and sharpness of
   the non-vanishing hypothesis $\theta(u) \ne 0$ in `NearVectorSpaceHom.addAt_map`.

## Main declarations

* `NearVectorSpaceHom`, `NearVectorSpaceLinearMap`, `NearVectorSpaceHom.ext`,
  `NearVectorSpaceHom.coe_mk`, `NearVectorSpaceHom.toAddMonoidHom_eq_coe`,
  `NearVectorSpaceHom.map_add`, `NearVectorSpaceHom.map_zero`, `NearVectorSpaceHom.map_neg`,
  `NearVectorSpaceHom.map_sub`, `NearVectorSpaceHom.map_smul`, `NearVectorSpaceHom.map_sum`,
  `NearVectorSpaceHom.ofUnitsMulEquiv`, `NearVectorSpaceHom.id`, `NearVectorSpaceHom.comp`
* `NearVectorSpaceEquiv`, `NearVectorSpaceLinearEquiv`, `NearVectorSpaceEquiv.ext`,
  `NearVectorSpaceEquiv.toNearVectorSpaceHom`,
  `NearVectorSpaceEquiv.toNearVectorSpaceHom_injective`,
  `NearVectorSpaceEquiv.coe_toNearVectorSpaceHom`, `NearVectorSpaceEquiv.coe_mk`,
  `NearVectorSpaceEquiv.map_smul`, `NearVectorSpaceEquiv.refl`, `NearVectorSpaceEquiv.symm`,
  `NearVectorSpaceEquiv.trans`, `NearVectorSpaceEquiv.ofBijective`,
  `NearVectorSpaceEquiv.ofUnitsMulEquiv`
* `NearVectorSpaceHom.map_mem_quasiKernel`, `NearVectorSpaceEquiv.mem_quasiKernel_iff`,
  `NearVectorSpaceHom.addAt_map`, `NearVectorSpaceLinearMap.addAt_map`,
  `NearVectorSpaceEquiv.addAt_map`, `NearVectorSpaceLinearEquiv.addAt_map`
* `NearVectorSpaceHom.ker`, `NearVectorSpaceHom.mem_ker`,
  `NearVectorSpaceHom.ker_eq_bot_iff_injective`, `NearVectorSpaceHom.range`,
  `NearVectorSpaceHom.mem_range`, `NearVectorSpaceHom.range_eq_top_iff_surjective`
* `NearSubspace.subtypeHom`, `NearSubspace.ker_subtypeHom`, `NearSubspace.range_subtypeHom`,
  `NearSubspace.topEquiv`
* `LinearMap.toNearVectorSpaceLinearMap`, `NearVectorSpaceLinearMap.toLinearMap`,
  `LinearEquiv.toNearVectorSpaceLinearEquiv`, `NearVectorSpaceLinearEquiv.toLinearEquiv`
* `NearVectorSpace.ratProdSwap`, `NearVectorSpace.ratProdSwap_addAt`,
  `NearVectorSpace.ratProdFst`, `NearVectorSpace.ratProdFst_addAt_at_zero_one`

## References

* Leandro Boonzaaier, Sophie Marques, Daniella Moore, *Distributive decomposition of near-vector
  spaces*, arXiv:2407.17134 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Homomorphisms and linear maps of left near-vector spaces -/

/-- A homomorphism `(θ, η)` from `(V₁, F₁)` to `(V₂, F₂)` consists of an additive group
homomorphism `θ : V₁ →+ V₂` together with a multiplicative isomorphism `η : F₁ ≃* F₂` of scalar
groups satisfying `θ (α • v) = η α • θ v` for all `α : F₁` and `v : V₁`. -/
structure NearVectorSpaceHom {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] (η : F₁ ≃* F₂)
    (V₁ V₂ : Type*) [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    extends V₁ →+ V₂ where
  /-- Scalar semilinearity with respect to `η : F₁ ≃* F₂`. -/
  map_smul' : ∀ (α : F₁) (v : V₁), toFun (α • v) = η α • toFun v

/-- Reinterpret a `NearVectorSpaceHom` as an `AddMonoidHom`. -/
add_decl_doc NearVectorSpaceHom.toAddMonoidHom

/-- An `F`-linear map (`F`-homomorphism) between additive groups with `F`-action is a
homomorphism `NearVectorSpaceHom (MulEquiv.refl F) V₁ V₂` over the identity scalar-group
automorphism. -/
abbrev NearVectorSpaceLinearMap (F V₁ V₂ : Type*) [ScalarGroup F] [AddCommGroup V₁]
    [AddCommGroup V₂] [SMul F V₁] [SMul F V₂] :=
  NearVectorSpaceHom (MulEquiv.refl F) V₁ V₂

namespace NearVectorSpaceHom

section BasicAPI

variable {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂} {V₁ V₂ : Type*}
  [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]

instance instFunLike : FunLike (NearVectorSpaceHom η V₁ V₂) V₁ V₂ where
  coe θ := θ.toFun
  coe_injective θ₁ θ₂ h := by
    cases θ₁
    cases θ₂
    congr
    exact DFunLike.coe_injective h

instance instAddMonoidHomClass : AddMonoidHomClass (NearVectorSpaceHom η V₁ V₂) V₁ V₂ where
  map_add θ := θ.map_add'
  map_zero θ := θ.map_zero'

/-- Two homomorphisms of near-vector spaces are equal if they agree pointwise. -/
@[ext]
theorem ext {θ₁ θ₂ : NearVectorSpaceHom η V₁ V₂} (h : ∀ v : V₁, θ₁ v = θ₂ v) : θ₁ = θ₂ :=
  DFunLike.ext θ₁ θ₂ h

/-- Coercing a `NearVectorSpaceHom` constructed from `f : V₁ →+ V₂` to a function recovers `f`. -/
@[simp]
theorem coe_mk (f : V₁ →+ V₂) (hsmul : ∀ (α : F₁) (v : V₁), f (α • v) = η α • f v) :
    (({ toAddMonoidHom := f, map_smul' := hsmul } : NearVectorSpaceHom η V₁ V₂) : V₁ → V₂) =
      f := by rfl

/-- The underlying `AddMonoidHom` projection equals the canonical `AddMonoidHomClass` coercion. -/
@[simp]
theorem toAddMonoidHom_eq_coe (θ : NearVectorSpaceHom η V₁ V₂) :
    θ.toAddMonoidHom = (θ : V₁ →+ V₂) :=
  AddMonoidHom.ext fun _ ↦ rfl

/-- Every near-vector space homomorphism preserves addition. -/
protected theorem map_add (θ : NearVectorSpaceHom η V₁ V₂) (u v : V₁) :
    θ (u + v) = θ u + θ v :=
  _root_.map_add θ u v

/-- Every near-vector space homomorphism preserves zero. -/
protected theorem map_zero (θ : NearVectorSpaceHom η V₁ V₂) : θ 0 = 0 :=
  _root_.map_zero θ

/-- Every near-vector space homomorphism preserves negation. -/
protected theorem map_neg (θ : NearVectorSpaceHom η V₁ V₂) (v : V₁) : θ (-v) = -θ v :=
  _root_.map_neg θ v

/-- Every near-vector space homomorphism preserves subtraction. -/
protected theorem map_sub (θ : NearVectorSpaceHom η V₁ V₂) (u v : V₁) :
    θ (u - v) = θ u - θ v :=
  _root_.map_sub θ u v

/-- Every near-vector space homomorphism `θ` over `η` satisfies `θ (α • v) = η α • θ v`. -/
@[simp]
protected theorem map_smul (θ : NearVectorSpaceHom η V₁ V₂) (α : F₁) (v : V₁) :
    θ (α • v) = η α • θ v :=
  θ.map_smul' α v

/-- Every near-vector space homomorphism commutes with finite sums. -/
protected theorem map_sum {ι : Type*} (θ : NearVectorSpaceHom η V₁ V₂) (s : Finset ι)
    (f : ι → V₁) : θ (∑ i ∈ s, f i) = ∑ i ∈ s, θ (f i) :=
  _root_.map_sum θ f s

/-- Construct a `NearVectorSpaceHom` over `ScalarGroup.unitsMulEquivEquiv η₀` from an additive
homomorphism `θ : V₁ →+ V₂` and semilinearity on nonzero scalars between near-vector spaces. -/
noncomputable def ofUnitsMulEquiv [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂]
    (η₀ : F₁ˣ ≃* F₂ˣ) (θ : V₁ →+ V₂)
    (hsmul : ∀ (α : F₁) (hα : α ≠ 0) (v : V₁),
      θ (α • v) = (η₀ (Units.mk0 α hα) : F₂) • θ v) :
    NearVectorSpaceHom (ScalarGroup.unitsMulEquivEquiv η₀) V₁ V₂ where
  toAddMonoidHom := θ
  map_smul' α v := by
    change θ (α • v) = (ScalarGroup.unitsMulEquivEquiv η₀) α • θ v
    by_cases hα : α = 0
    · subst hα
      rw [NearVectorSpace.zero_smul, _root_.map_zero, ScalarGroup.unitsMulEquivEquiv_apply,
        Units.extendZeroMulEquiv_zero, NearVectorSpace.zero_smul]
    · rw [hsmul α hα v, ScalarGroup.unitsMulEquivEquiv_apply,
        Units.extendZeroMulEquiv_apply_of_ne_zero η₀ hα]

/-- Evaluation of `NearVectorSpaceHom.ofUnitsMulEquiv`. -/
@[simp]
theorem ofUnitsMulEquiv_apply [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂]
    (η₀ : F₁ˣ ≃* F₂ˣ) (θ : V₁ →+ V₂)
    (hsmul : ∀ (α : F₁) (hα : α ≠ 0) (v : V₁),
      θ (α • v) = (η₀ (Units.mk0 α hα) : F₂) • θ v) (v : V₁) :
    ofUnitsMulEquiv η₀ θ hsmul v = θ v := by rfl

end BasicAPI

section IdComp

/-- The identity `F`-linear map on a space `V`. -/
def id (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V] :
    NearVectorSpaceLinearMap F V V where
  toAddMonoidHom := AddMonoidHom.id V
  map_smul' _ _ := rfl

/-- Evaluation of the identity near-vector space homomorphism `NearVectorSpaceHom.id`. -/
@[simp]
theorem id_apply {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] (v : V) :
    NearVectorSpaceHom.id F V v = v := by rfl

variable {F₁ F₂ F₃ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] [ScalarGroup F₃]
  {η₁ : F₁ ≃* F₂} {η₂ : F₂ ≃* F₃} {V₁ V₂ V₃ : Type*}
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [SMul F₁ V₁] [SMul F₂ V₂] [SMul F₃ V₃]

/-- Composition of near-vector space homomorphisms `(θ₂, η₂)` and `(θ₁, η₁)`. -/
def comp (θ₂ : NearVectorSpaceHom η₂ V₂ V₃) (θ₁ : NearVectorSpaceHom η₁ V₁ V₂) :
    NearVectorSpaceHom (η₁.trans η₂) V₁ V₃ where
  toAddMonoidHom := θ₂.toAddMonoidHom.comp θ₁.toAddMonoidHom
  map_smul' α v := by
    change θ₂ (θ₁ (α • v)) = η₂ (η₁ α) • θ₂ (θ₁ v)
    rw [θ₁.map_smul, θ₂.map_smul]

/-- Evaluation of a composite near-vector space homomorphism. -/
@[simp]
theorem comp_apply (θ₂ : NearVectorSpaceHom η₂ V₂ V₃) (θ₁ : NearVectorSpaceHom η₁ V₁ V₂)
    (v : V₁) : (θ₂.comp θ₁) v = θ₂ (θ₁ v) := by rfl

/-- The underlying `AddMonoidHom` of a composite homomorphism is the composite of the underlying
`AddMonoidHom`s. -/
theorem toAddMonoidHom_comp (θ₂ : NearVectorSpaceHom η₂ V₂ V₃)
    (θ₁ : NearVectorSpaceHom η₁ V₁ V₂) :
    (θ₂.comp θ₁ : V₁ →+ V₃) = (θ₂ : V₂ →+ V₃).comp (θ₁ : V₁ →+ V₂) :=
  AddMonoidHom.ext fun _ ↦ rfl

end IdComp

end NearVectorSpaceHom

namespace NearVectorSpaceLinearMap

variable {F V₁ V₂ : Type*} [ScalarGroup F] [AddCommGroup V₁] [AddCommGroup V₂]
  [SMul F V₁] [SMul F V₂]

/-- Scalar linearity for an `F`-linear map `NearVectorSpaceLinearMap F V₁ V₂`. -/
protected theorem map_smul (θ : NearVectorSpaceLinearMap F V₁ V₂) (α : F) (v : V₁) :
    θ (α • v) = α • θ v :=
  θ.map_smul' α v

end NearVectorSpaceLinearMap

/-! ### 2. Isomorphisms and linear isomorphisms of left near-vector spaces -/

/-- An isomorphism `(θ, η)` from `(V₁, F₁)` to `(V₂, F₂)` consists of an additive group
isomorphism `θ : V₁ ≃+ V₂` together with a multiplicative isomorphism `η : F₁ ≃* F₂` of scalar
groups satisfying `θ (α • v) = η α • θ v` for all `α : F₁` and `v : V₁`. -/
structure NearVectorSpaceEquiv {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] (η : F₁ ≃* F₂)
    (V₁ V₂ : Type*) [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]
    extends V₁ ≃+ V₂ where
  /-- Scalar semilinearity with respect to `η : F₁ ≃* F₂`. -/
  map_smul' : ∀ (α : F₁) (v : V₁), toFun (α • v) = η α • toFun v

/-- Reinterpret a `NearVectorSpaceEquiv` as an `AddEquiv`. -/
add_decl_doc NearVectorSpaceEquiv.toAddEquiv

/-- An `F`-isomorphism between additive groups with `F`-action is an isomorphism
`NearVectorSpaceEquiv (MulEquiv.refl F) V₁ V₂` over the identity scalar-group automorphism. -/
abbrev NearVectorSpaceLinearEquiv (F V₁ V₂ : Type*) [ScalarGroup F] [AddCommGroup V₁]
    [AddCommGroup V₂] [SMul F V₁] [SMul F V₂] :=
  NearVectorSpaceEquiv (MulEquiv.refl F) V₁ V₂

namespace NearVectorSpaceEquiv

section BasicAPI

variable {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂} {V₁ V₂ : Type*}
  [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]

instance instEquivLike : EquivLike (NearVectorSpaceEquiv η V₁ V₂) V₁ V₂ where
  coe θ := θ.toFun
  inv θ := θ.invFun
  left_inv θ := θ.left_inv
  right_inv θ := θ.right_inv
  coe_injective' θ₁ θ₂ h₁ _ := by
    cases θ₁
    cases θ₂
    congr
    exact AddEquiv.ext (congrFun h₁)

instance instAddEquivClass : AddEquivClass (NearVectorSpaceEquiv η V₁ V₂) V₁ V₂ where
  map_add θ := θ.map_add'

/-- Two isomorphisms of near-vector spaces are equal if they agree pointwise. -/
@[ext]
theorem ext {θ₁ θ₂ : NearVectorSpaceEquiv η V₁ V₂} (h : ∀ v : V₁, θ₁ v = θ₂ v) : θ₁ = θ₂ :=
  DFunLike.ext θ₁ θ₂ h

/-- Coercing a `NearVectorSpaceEquiv` built from `f : V₁ ≃+ V₂` to a function recovers `f`. -/
@[simp]
theorem coe_mk (f : V₁ ≃+ V₂) (hsmul : ∀ (α : F₁) (v : V₁), f (α • v) = η α • f v) :
    (({ toAddEquiv := f, map_smul' := hsmul } : NearVectorSpaceEquiv η V₁ V₂) : V₁ → V₂) =
      f := by rfl

/-- Forget invertibility to obtain the underlying `NearVectorSpaceHom`. -/
def toNearVectorSpaceHom (θ : NearVectorSpaceEquiv η V₁ V₂) : NearVectorSpaceHom η V₁ V₂ where
  toAddMonoidHom := θ.toAddEquiv.toAddMonoidHom
  map_smul' := θ.map_smul'

instance instCoeOutHom :
    CoeOut (NearVectorSpaceEquiv η V₁ V₂) (NearVectorSpaceHom η V₁ V₂) :=
  ⟨toNearVectorSpaceHom⟩

/-- Coercing `θ.toNearVectorSpaceHom` to a function agrees with `θ`. -/
@[simp]
theorem coe_toNearVectorSpaceHom (θ : NearVectorSpaceEquiv η V₁ V₂) :
    (θ.toNearVectorSpaceHom : V₁ → V₂) = θ := by rfl

/-- Coercing `(θ : NearVectorSpaceHom η V₁ V₂)` to a function agrees with `θ`. -/
theorem coe_coe (θ : NearVectorSpaceEquiv η V₁ V₂) :
    ((θ : NearVectorSpaceHom η V₁ V₂) : V₁ → V₂) = θ := by rfl

/-- Converting a `NearVectorSpaceEquiv` to a `NearVectorSpaceHom` is injective. -/
theorem toNearVectorSpaceHom_injective :
    Function.Injective
      (toNearVectorSpaceHom : NearVectorSpaceEquiv η V₁ V₂ → NearVectorSpaceHom η V₁ V₂) :=
  fun _ _ h ↦ ext fun v ↦ DFunLike.congr_fun h v

/-- Every near-vector space isomorphism is injective. -/
protected theorem injective (θ : NearVectorSpaceEquiv η V₁ V₂) : Function.Injective θ :=
  EquivLike.injective θ

/-- Every near-vector space isomorphism is surjective. -/
protected theorem surjective (θ : NearVectorSpaceEquiv η V₁ V₂) : Function.Surjective θ :=
  EquivLike.surjective θ

/-- Every near-vector space isomorphism is bijective. -/
protected theorem bijective (θ : NearVectorSpaceEquiv η V₁ V₂) : Function.Bijective θ :=
  EquivLike.bijective θ

/-- Every near-vector space isomorphism `θ` over `η` satisfies `θ (α • v) = η α • θ v`. -/
@[simp]
protected theorem map_smul (θ : NearVectorSpaceEquiv η V₁ V₂) (α : F₁) (v : V₁) :
    θ (α • v) = η α • θ v :=
  θ.map_smul' α v

/-- Inverse of a near-vector space isomorphism `(θ, η)`. -/
def symm (θ : NearVectorSpaceEquiv η V₁ V₂) : NearVectorSpaceEquiv η.symm V₂ V₁ where
  toAddEquiv := θ.toAddEquiv.symm
  map_smul' β w := by
    apply θ.injective
    have h1 : θ (θ.toAddEquiv.symm (β • w)) = β • w := θ.toAddEquiv.apply_symm_apply (β • w)
    have h2 : θ (η.symm β • θ.toAddEquiv.symm w) = β • w := by
      rw [θ.map_smul, η.apply_symm_apply]
      exact congrArg (β • ·) (θ.toAddEquiv.apply_symm_apply w)
    exact h1.trans h2.symm

/-- Applying `θ.symm` after `θ` returns the input vector. -/
@[simp]
theorem symm_apply_apply (θ : NearVectorSpaceEquiv η V₁ V₂) (v : V₁) : θ.symm (θ v) = v :=
  θ.toAddEquiv.symm_apply_apply v

/-- Applying `θ` after `θ.symm` returns the input vector. -/
@[simp]
theorem apply_symm_apply (θ : NearVectorSpaceEquiv η V₁ V₂) (w : V₂) : θ (θ.symm w) = w :=
  θ.toAddEquiv.apply_symm_apply w

/-- Characterization of `θ.symm w = v` in terms of `θ`. -/
theorem symm_apply_eq (θ : NearVectorSpaceEquiv η V₁ V₂) {w : V₂} {v : V₁} :
    θ.symm w = v ↔ w = θ v :=
  θ.toAddEquiv.symm_apply_eq

/-- Characterization of `v = θ.symm w` in terms of `θ`. -/
theorem eq_symm_apply (θ : NearVectorSpaceEquiv η V₁ V₂) {v : V₁} {w : V₂} :
    v = θ.symm w ↔ θ v = w :=
  θ.toAddEquiv.eq_symm_apply

/-- Promote a bijective near-vector space homomorphism to an isomorphism. -/
noncomputable def ofBijective (θ : NearVectorSpaceHom η V₁ V₂) (hθ : Function.Bijective θ) :
    NearVectorSpaceEquiv η V₁ V₂ where
  toAddEquiv := AddEquiv.ofBijective θ.toAddMonoidHom hθ
  map_smul' := θ.map_smul

/-- Evaluation of `NearVectorSpaceEquiv.ofBijective`. -/
@[simp]
theorem ofBijective_apply (θ : NearVectorSpaceHom η V₁ V₂) (hθ : Function.Bijective θ)
    (v : V₁) : ofBijective θ hθ v = θ v := by rfl

/-- Construct a `NearVectorSpaceEquiv` over `ScalarGroup.unitsMulEquivEquiv η₀` from an additive
isomorphism `θ : V₁ ≃+ V₂` and semilinearity on nonzero scalars between near-vector spaces. -/
noncomputable def ofUnitsMulEquiv [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂]
    (η₀ : F₁ˣ ≃* F₂ˣ) (θ : V₁ ≃+ V₂)
    (hsmul : ∀ (α : F₁) (hα : α ≠ 0) (v : V₁),
      θ (α • v) = (η₀ (Units.mk0 α hα) : F₂) • θ v) :
    NearVectorSpaceEquiv (ScalarGroup.unitsMulEquivEquiv η₀) V₁ V₂ where
  toAddEquiv := θ
  map_smul' α v := by
    change θ (α • v) = (ScalarGroup.unitsMulEquivEquiv η₀) α • θ v
    by_cases hα : α = 0
    · subst hα
      rw [NearVectorSpace.zero_smul, _root_.map_zero, ScalarGroup.unitsMulEquivEquiv_apply,
        Units.extendZeroMulEquiv_zero, NearVectorSpace.zero_smul]
    · rw [hsmul α hα v, ScalarGroup.unitsMulEquivEquiv_apply,
        Units.extendZeroMulEquiv_apply_of_ne_zero η₀ hα]

/-- Evaluation of `NearVectorSpaceEquiv.ofUnitsMulEquiv`. -/
@[simp]
theorem ofUnitsMulEquiv_apply [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂]
    (η₀ : F₁ˣ ≃* F₂ˣ) (θ : V₁ ≃+ V₂)
    (hsmul : ∀ (α : F₁) (hα : α ≠ 0) (v : V₁),
      θ (α • v) = (η₀ (Units.mk0 α hα) : F₂) • θ v) (v : V₁) :
    ofUnitsMulEquiv η₀ θ hsmul v = θ v := by rfl

end BasicAPI

section ReflTrans

/-- The identity `F`-isomorphism on a space `V`. -/
def refl (F V : Type*) [ScalarGroup F] [AddCommGroup V] [SMul F V] :
    NearVectorSpaceLinearEquiv F V V where
  toAddEquiv := AddEquiv.refl V
  map_smul' _ _ := rfl

/-- Evaluation of `NearVectorSpaceEquiv.refl`. -/
@[simp]
theorem refl_apply {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] (v : V) :
    refl F V v = v := by rfl

variable {F₁ F₂ F₃ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] [ScalarGroup F₃]
  {η₁ : F₁ ≃* F₂} {η₂ : F₂ ≃* F₃} {V₁ V₂ V₃ : Type*}
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [SMul F₁ V₁] [SMul F₂ V₂] [SMul F₃ V₃]

/-- Composition of near-vector space isomorphisms `(θ₁, η₁)` followed by `(θ₂, η₂)`. -/
def trans (θ₁ : NearVectorSpaceEquiv η₁ V₁ V₂) (θ₂ : NearVectorSpaceEquiv η₂ V₂ V₃) :
    NearVectorSpaceEquiv (η₁.trans η₂) V₁ V₃ where
  toAddEquiv := θ₁.toAddEquiv.trans θ₂.toAddEquiv
  map_smul' α v := by
    change θ₂ (θ₁ (α • v)) = η₂ (η₁ α) • θ₂ (θ₁ v)
    rw [θ₁.map_smul, θ₂.map_smul]

/-- Evaluation of a composite near-vector space isomorphism. -/
@[simp]
theorem trans_apply (θ₁ : NearVectorSpaceEquiv η₁ V₁ V₂) (θ₂ : NearVectorSpaceEquiv η₂ V₂ V₃)
    (v : V₁) : (θ₁.trans θ₂) v = θ₂ (θ₁ v) := by rfl

end ReflTrans

end NearVectorSpaceEquiv

namespace NearVectorSpaceLinearEquiv

variable {F V₁ V₂ : Type*} [ScalarGroup F] [AddCommGroup V₁] [AddCommGroup V₂]
  [SMul F V₁] [SMul F V₂]

/-- Scalar linearity for an `F`-isomorphism `NearVectorSpaceLinearEquiv F V₁ V₂`. -/
protected theorem map_smul (θ : NearVectorSpaceLinearEquiv F V₁ V₂) (α : F) (v : V₁) :
    θ (α • v) = α • θ v :=
  θ.map_smul' α v

end NearVectorSpaceLinearEquiv

/-! ### 3. Quasi-kernel transport, induced additions, kernels, and ranges -/

section SemilinearTransport

variable {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂} {V₁ V₂ : Type*}
  [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]

/-- Every near-vector space homomorphism maps the quasi-kernel of the domain into the
quasi-kernel of the codomain. -/
theorem NearVectorSpaceHom.map_mem_quasiKernel (θ : NearVectorSpaceHom η V₁ V₂) {v : V₁}
    (hv : v ∈ NearVectorSpace.quasiKernel F₁ V₁) :
    θ v ∈ NearVectorSpace.quasiKernel F₂ V₂ := by
  rw [NearVectorSpace.mem_quasiKernel_iff] at hv ⊢
  intro α₂ β₂
  obtain ⟨γ₁, hγ₁⟩ := hv (η.symm α₂) (η.symm β₂)
  refine ⟨η γ₁, ?_⟩
  have hmap := congrArg θ hγ₁
  rw [θ.map_add, θ.map_smul, θ.map_smul, θ.map_smul, η.apply_symm_apply,
    η.apply_symm_apply] at hmap
  exact hmap

/-- A near-vector space isomorphism preserves membership in the quasi-kernel in both
directions. -/
theorem NearVectorSpaceEquiv.mem_quasiKernel_iff (θ : NearVectorSpaceEquiv η V₁ V₂) {v : V₁} :
    v ∈ NearVectorSpace.quasiKernel F₁ V₁ ↔ θ v ∈ NearVectorSpace.quasiKernel F₂ V₂ := by
  refine ⟨fun hv ↦ θ.toNearVectorSpaceHom.map_mem_quasiKernel hv, fun hθv ↦ ?_⟩
  have hback := θ.symm.toNearVectorSpaceHom.map_mem_quasiKernel hθv
  rwa [θ.symm.coe_toNearVectorSpaceHom, θ.symm_apply_apply] at hback

/-- If `θ` is a homomorphism over `η` into a left near-vector space `V₂` and
`u ∈ quasiKernel F₁ V₁` satisfies `u ≠ 0` and `θ u ≠ 0`, then `η` intertwines `+ᵤ` on `F₁` with
`+_{θ u}` on `F₂`. -/
theorem NearVectorSpaceHom.addAt_map [NearVectorSpace F₂ V₂] (θ : NearVectorSpaceHom η V₁ V₂)
    {u : V₁} (hu : u ∈ NearVectorSpace.quasiKernel F₁ V₁) (hu0 : u ≠ 0) (hθu : θ u ≠ 0)
    (α β : F₁) :
    NearVectorSpace.addAt F₂ (θ u) (η α) (η β) = η (NearVectorSpace.addAt F₁ u α β) := by
  have hθuQ : θ u ∈ NearVectorSpace.quasiKernel F₂ V₂ := θ.map_mem_quasiKernel hu
  rw [NearVectorSpace.addAt_eq_iff hθuQ hθu, ← θ.map_smul, ← θ.map_smul, ← θ.map_add,
    ← NearVectorSpace.addAt_spec hu hu0, θ.map_smul]

/-- An isomorphism `(θ, η)` into a left near-vector space `V₂` automatically intertwines `+ᵤ`
with `+_{θ u}` at every nonzero quasi-kernel vector `u`. -/
theorem NearVectorSpaceEquiv.addAt_map [NearVectorSpace F₂ V₂]
    (θ : NearVectorSpaceEquiv η V₁ V₂) {u : V₁} (hu : u ∈ NearVectorSpace.quasiKernel F₁ V₁)
    (hu0 : u ≠ 0) (α β : F₁) :
    NearVectorSpace.addAt F₂ (θ u) (η α) (η β) = η (NearVectorSpace.addAt F₁ u α β) := by
  have hθu : θ u ≠ 0 := fun h ↦ hu0 (θ.injective (h.trans (_root_.map_zero θ).symm))
  exact θ.toNearVectorSpaceHom.addAt_map hu hu0 hθu α β

end SemilinearTransport

section LinearTransport

variable {F V₁ V₂ : Type*} [ScalarGroup F] [AddCommGroup V₁] [AddCommGroup V₂]
  [SMul F V₁] [SMul F V₂] [NearVectorSpace F V₂]

/-- An `F`-linear map into a left near-vector space `V₂` preserves the induced addition at every
nonzero quasi-kernel vector whose image does not vanish. -/
theorem NearVectorSpaceLinearMap.addAt_map (θ : NearVectorSpaceLinearMap F V₁ V₂) {u : V₁}
    (hu : u ∈ NearVectorSpace.quasiKernel F V₁) (hu0 : u ≠ 0) (hθu : θ u ≠ 0) (α β : F) :
    NearVectorSpace.addAt F (θ u) α β = NearVectorSpace.addAt F u α β :=
  NearVectorSpaceHom.addAt_map θ hu hu0 hθu α β

/-- An `F`-isomorphism into a left near-vector space `V₂` preserves the induced addition `+ᵤ` at
every nonzero quasi-kernel vector `u`. -/
theorem NearVectorSpaceLinearEquiv.addAt_map (θ : NearVectorSpaceLinearEquiv F V₁ V₂) {u : V₁}
    (hu : u ∈ NearVectorSpace.quasiKernel F V₁) (hu0 : u ≠ 0) (α β : F) :
    NearVectorSpace.addAt F (θ u) α β = NearVectorSpace.addAt F u α β :=
  NearVectorSpaceEquiv.addAt_map θ hu hu0 α β

end LinearTransport

namespace NearVectorSpaceHom

section KerAndRange

variable {F₁ F₂ : Type*} [ScalarGroup F₁] [ScalarGroup F₂] {η : F₁ ≃* F₂} {V₁ V₂ : Type*}
  [AddCommGroup V₁] [AddCommGroup V₂] [SMul F₁ V₁] [SMul F₂ V₂]

/-- The kernel `{v : V₁ | θ v = 0}` as a near-subspace of `V₁` when `V₂` is a left near-vector
space. -/
def ker [NearVectorSpace F₂ V₂] (θ : NearVectorSpaceHom η V₁ V₂) : NearSubspace F₁ V₁ where
  toAddSubgroup := θ.toAddMonoidHom.ker
  smul_mem' α v hv := by
    change θ v = 0 at hv
    change θ (α • v) = 0
    rw [θ.map_smul, hv, NearVectorSpace.smul_zero]

/-- Characterization of membership in `NearVectorSpaceHom.ker`. -/
@[simp]
theorem mem_ker [NearVectorSpace F₂ V₂] (θ : NearVectorSpaceHom η V₁ V₂) {v : V₁} :
    v ∈ θ.ker ↔ θ v = 0 := by rfl

/-- The underlying additive subgroup of `θ.ker` agrees with `(θ : V₁ →+ V₂).ker`. -/
theorem toAddSubgroup_ker [NearVectorSpace F₂ V₂] (θ : NearVectorSpaceHom η V₁ V₂) :
    θ.ker.toAddSubgroup = (θ : V₁ →+ V₂).ker :=
  AddSubgroup.ext fun _ ↦ Iff.rfl

/-- A homomorphism between left near-vector spaces has trivial kernel if and only if it is
injective. -/
theorem ker_eq_bot_iff_injective [NearVectorSpace F₁ V₁] [NearVectorSpace F₂ V₂]
    (θ : NearVectorSpaceHom η V₁ V₂) : θ.ker = ⊥ ↔ Function.Injective θ := by
  constructor
  · intro hker x y hxy
    have hsub : x - y ∈ θ.ker := by
      rw [mem_ker, θ.map_sub, hxy, sub_self]
    rw [hker, NearSubspace.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  · intro hinj
    ext x
    rw [mem_ker, NearSubspace.mem_bot]
    exact ⟨fun hx ↦ hinj (hx.trans θ.map_zero.symm), fun hx ↦ hx ▸ θ.map_zero⟩

/-- The range `{w : V₂ | ∃ v : V₁, θ v = w}` as a near-subspace of `V₂`. -/
def range (θ : NearVectorSpaceHom η V₁ V₂) : NearSubspace F₂ V₂ where
  toAddSubgroup := θ.toAddMonoidHom.range
  smul_mem' β w hw := by
    change ∃ v : V₁, θ v = w at hw
    change ∃ v : V₁, θ v = β • w
    obtain ⟨v, hv⟩ := hw
    refine ⟨η.symm β • v, ?_⟩
    rw [θ.map_smul, η.apply_symm_apply, hv]

/-- Characterization of membership in `NearVectorSpaceHom.range`. -/
@[simp]
theorem mem_range (θ : NearVectorSpaceHom η V₁ V₂) {w : V₂} :
    w ∈ θ.range ↔ ∃ v : V₁, θ v = w := by rfl

/-- The underlying additive subgroup of `θ.range` agrees with `(θ : V₁ →+ V₂).range`. -/
theorem toAddSubgroup_range (θ : NearVectorSpaceHom η V₁ V₂) :
    θ.range.toAddSubgroup = (θ : V₁ →+ V₂).range :=
  AddSubgroup.ext fun _ ↦ Iff.rfl

/-- A near-vector space homomorphism has full range if and only if it is surjective. -/
theorem range_eq_top_iff_surjective (θ : NearVectorSpaceHom η V₁ V₂) :
    θ.range = ⊤ ↔ Function.Surjective θ := by
  constructor
  · intro hrange w
    have hw : w ∈ θ.range := by
      rw [hrange]
      exact NearSubspace.mem_top w
    exact (mem_range θ).mp hw
  · intro hsurj
    ext w
    simp only [mem_range, NearSubspace.mem_top, iff_true]
    exact hsurj w

end KerAndRange

end NearVectorSpaceHom

/-! ### 4. Subspace embeddings and division-ring linear map bridges -/

namespace NearSubspace

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]

/-- The canonical inclusion of a near-subspace `W` into `V` as an `F`-linear map. -/
def subtypeHom (W : NearSubspace F V) : NearVectorSpaceLinearMap F W V where
  toAddMonoidHom := AddSubgroupClass.subtype W
  map_smul' _ _ := rfl

/-- Evaluating `NearSubspace.subtypeHom` returns the underlying vector `(w : V)`. -/
@[simp]
theorem subtypeHom_apply (W : NearSubspace F V) (w : W) : W.subtypeHom w = w := by rfl

/-- The canonical inclusion `W.subtypeHom` is injective. -/
theorem subtypeHom_injective (W : NearSubspace F V) : Function.Injective W.subtypeHom :=
  Subtype.coe_injective

/-- The kernel of `W.subtypeHom` is `⊥`. -/
@[simp]
theorem ker_subtypeHom [NearVectorSpace F V] (W : NearSubspace F V) : W.subtypeHom.ker = ⊥ :=
  (W.subtypeHom.ker_eq_bot_iff_injective).mpr W.subtypeHom_injective

/-- The range of `W.subtypeHom` is `W`. -/
@[simp]
theorem range_subtypeHom (W : NearSubspace F V) : W.subtypeHom.range = W := by
  ext v
  simp only [NearVectorSpaceHom.mem_range, subtypeHom_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.property, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

variable (F V) in
/-- Canonical `F`-isomorphism between the top near-subspace `(⊤ : NearSubspace F V)` and `V`. -/
def topEquiv : NearVectorSpaceLinearEquiv F (⊤ : NearSubspace F V) V where
  toFun w := w
  invFun v := ⟨v, mem_top v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `NearSubspace.topEquiv`. -/
@[simp]
theorem topEquiv_apply (w : (⊤ : NearSubspace F V)) : topEquiv F V w = w := by rfl

/-- Evaluation of the inverse of `NearSubspace.topEquiv`. -/
@[simp]
theorem topEquiv_symm_apply (v : V) : (topEquiv F V).symm v = ⟨v, mem_top v⟩ := by rfl

/-- Converting `NearSubspace.topEquiv F V` to a homomorphism yields
`(⊤ : NearSubspace F V).subtypeHom`. -/
theorem toNearVectorSpaceHom_topEquiv :
    (topEquiv F V).toNearVectorSpaceHom = (⊤ : NearSubspace F V).subtypeHom := by rfl

end NearSubspace

section DivisionRingBridge

variable {D V₁ V₂ : Type*} [DivisionRing D] [AddCommGroup V₁] [AddCommGroup V₂]
  [Module D V₁] [Module D V₂]

/-- View a `D`-linear map between modules over a division ring `D` as a `D`-linear map of left
near-vector spaces. -/
def LinearMap.toNearVectorSpaceLinearMap (f : V₁ →ₗ[D] V₂) :
    NearVectorSpaceLinearMap D V₁ V₂ where
  toAddMonoidHom := f.toAddMonoidHom
  map_smul' α v := by
    change f (α • v) = MulEquiv.refl D α • f v
    simp

/-- Evaluation of `LinearMap.toNearVectorSpaceLinearMap`. -/
@[simp]
theorem LinearMap.toNearVectorSpaceLinearMap_apply (f : V₁ →ₗ[D] V₂) (v : V₁) :
    f.toNearVectorSpaceLinearMap v = f v := by rfl

/-- Converting a `D`-linear map to a `NearVectorSpaceLinearMap` is injective. -/
theorem LinearMap.toNearVectorSpaceLinearMap_injective :
    Function.Injective
      (LinearMap.toNearVectorSpaceLinearMap (D := D) (V₁ := V₁) (V₂ := V₂)) :=
  fun _ _ h ↦ LinearMap.ext fun v ↦ DFunLike.congr_fun h v

/-- View a `D`-linear map of near-vector spaces between modules over a division ring `D` as an
ordinary `LinearMap`. -/
def NearVectorSpaceLinearMap.toLinearMap (θ : NearVectorSpaceLinearMap D V₁ V₂) :
    V₁ →ₗ[D] V₂ where
  toFun := θ
  map_add' := θ.map_add
  map_smul' α v := θ.map_smul α v

/-- Evaluation of `NearVectorSpaceLinearMap.toLinearMap`. -/
@[simp]
theorem NearVectorSpaceLinearMap.toLinearMap_apply (θ : NearVectorSpaceLinearMap D V₁ V₂)
    (v : V₁) : θ.toLinearMap v = θ v := by rfl

/-- Roundtrip from `LinearMap` through `NearVectorSpaceLinearMap`. -/
@[simp]
theorem LinearMap.toNearVectorSpaceLinearMap_toLinearMap (f : V₁ →ₗ[D] V₂) :
    f.toNearVectorSpaceLinearMap.toLinearMap = f :=
  LinearMap.ext fun _ ↦ rfl

/-- Roundtrip from `NearVectorSpaceLinearMap` through `LinearMap`. -/
@[simp]
theorem NearVectorSpaceLinearMap.toLinearMap_toNearVectorSpaceLinearMap
    (θ : NearVectorSpaceLinearMap D V₁ V₂) :
    θ.toLinearMap.toNearVectorSpaceLinearMap = θ :=
  NearVectorSpaceHom.ext fun _ ↦ rfl

/-- View a `D`-linear equivalence between modules over a division ring `D` as a `D`-isomorphism
of left near-vector spaces. -/
def LinearEquiv.toNearVectorSpaceLinearEquiv (e : V₁ ≃ₗ[D] V₂) :
    NearVectorSpaceLinearEquiv D V₁ V₂ where
  toAddEquiv := e.toAddEquiv
  map_smul' α v := by
    change e (α • v) = MulEquiv.refl D α • e v
    simp

/-- Evaluation of `LinearEquiv.toNearVectorSpaceLinearEquiv`. -/
@[simp]
theorem LinearEquiv.toNearVectorSpaceLinearEquiv_apply (e : V₁ ≃ₗ[D] V₂) (v : V₁) :
    e.toNearVectorSpaceLinearEquiv v = e v := by rfl

/-- Evaluation of the inverse of `LinearEquiv.toNearVectorSpaceLinearEquiv`. -/
@[simp]
theorem LinearEquiv.toNearVectorSpaceLinearEquiv_symm_apply (e : V₁ ≃ₗ[D] V₂) (w : V₂) :
    e.toNearVectorSpaceLinearEquiv.symm w = e.symm w := by rfl

/-- Converting a `D`-linear equivalence to a `NearVectorSpaceLinearEquiv` is injective. -/
theorem LinearEquiv.toNearVectorSpaceLinearEquiv_injective :
    Function.Injective
      (LinearEquiv.toNearVectorSpaceLinearEquiv (D := D) (V₁ := V₁) (V₂ := V₂)) :=
  fun _ _ h ↦ LinearEquiv.ext fun v ↦ DFunLike.congr_fun h v

/-- View a `D`-isomorphism of near-vector spaces between modules over a division ring `D` as an
ordinary `LinearEquiv`. -/
def NearVectorSpaceLinearEquiv.toLinearEquiv (θ : NearVectorSpaceLinearEquiv D V₁ V₂) :
    V₁ ≃ₗ[D] V₂ where
  toAddEquiv := θ.toAddEquiv
  map_smul' α v := θ.map_smul α v

/-- Evaluation of `NearVectorSpaceLinearEquiv.toLinearEquiv`. -/
@[simp]
theorem NearVectorSpaceLinearEquiv.toLinearEquiv_apply
    (θ : NearVectorSpaceLinearEquiv D V₁ V₂) (v : V₁) :
    θ.toLinearEquiv v = θ v := by rfl

/-- Evaluation of the inverse of `NearVectorSpaceLinearEquiv.toLinearEquiv`. -/
@[simp]
theorem NearVectorSpaceLinearEquiv.toLinearEquiv_symm_apply
    (θ : NearVectorSpaceLinearEquiv D V₁ V₂) (w : V₂) :
    θ.toLinearEquiv.symm w = θ.symm w := by rfl

/-- Roundtrip from `LinearEquiv` through `NearVectorSpaceLinearEquiv`. -/
@[simp]
theorem LinearEquiv.toNearVectorSpaceLinearEquiv_toLinearEquiv (e : V₁ ≃ₗ[D] V₂) :
    e.toNearVectorSpaceLinearEquiv.toLinearEquiv = e :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Roundtrip from `NearVectorSpaceLinearEquiv` through `LinearEquiv`. -/
@[simp]
theorem NearVectorSpaceLinearEquiv.toLinearEquiv_toNearVectorSpaceLinearEquiv
    (θ : NearVectorSpaceLinearEquiv D V₁ V₂) :
    θ.toLinearEquiv.toNearVectorSpaceLinearEquiv = θ :=
  NearVectorSpaceEquiv.ext fun _ ↦ rfl

end DivisionRingBridge

/-! ### 5. Nontrivial concrete witnesses on `ℚ × ℚ` -/

namespace NearVectorSpace

section RatProdHomWitness

local instance instRatProdHom : NearVectorSpace ℚ (ℚ × ℚ) := ratProd

local instance instRatSelfHom : NearVectorSpace ℚ ℚ := ofModule (D := ℚ) (V := ℚ)

/-- Coordinate swap `(x, y) ↦ (y, x)` on `ℚ × ℚ` as a nontrivial `ℚ`-isomorphism of left
near-vector spaces. -/
def ratProdSwap : NearVectorSpaceLinearEquiv ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  (LinearEquiv.prodComm ℚ ℚ ℚ).toNearVectorSpaceLinearEquiv

/-- Evaluating `ratProdSwap` exchanges the two coordinates. -/
@[simp]
theorem ratProdSwap_apply (p : ℚ × ℚ) : ratProdSwap p = (p.2, p.1) := by rfl

/-- `ratProdSwap` is a nontrivial automorphism distinct from the identity. -/
theorem ratProdSwap_ne_id :
    ratProdSwap.toNearVectorSpaceHom ≠ NearVectorSpaceHom.id ℚ (ℚ × ℚ) := by
  intro h
  have h10 := DFunLike.congr_fun h (1, 0)
  simp at h10

/-- `ratProdSwap` preserves membership in the quasi-kernel of `ℚ × ℚ`. -/
theorem ratProdSwap_mem_quasiKernel_iff (p : ℚ × ℚ) :
    p ∈ quasiKernel ℚ (ℚ × ℚ) ↔ ratProdSwap p ∈ quasiKernel ℚ (ℚ × ℚ) :=
  ratProdSwap.mem_quasiKernel_iff

/-- `ratProdSwap` preserves the induced addition `addAt` at every nonzero vector of `ℚ × ℚ`,
recovering rational addition. -/
theorem ratProdSwap_addAt {u : ℚ × ℚ} (hu0 : u ≠ 0) (α β : ℚ) :
    addAt ℚ (ratProdSwap u) α β = addAt ℚ u α β ∧ addAt ℚ (ratProdSwap u) α β = α + β := by
  have hu : u ∈ quasiKernel ℚ (ℚ × ℚ) := by
    rw [quasiKernel_eq_univ_of_module (D := ℚ) (V := ℚ × ℚ)]
    trivial
  have hswap : addAt ℚ (ratProdSwap u) α β = addAt ℚ u α β :=
    ratProdSwap.addAt_map hu hu0 α β
  exact ⟨hswap, hswap.trans (ratProd_addAt hu0 α β)⟩

/-- First coordinate projection `(x, y) ↦ x` as a `ℚ`-linear map from `ℚ × ℚ` to `ℚ`. -/
def ratProdFst : NearVectorSpaceLinearMap ℚ (ℚ × ℚ) ℚ :=
  (LinearMap.fst ℚ ℚ ℚ).toNearVectorSpaceLinearMap

/-- Evaluating `ratProdFst` returns the first coordinate. -/
@[simp]
theorem ratProdFst_apply (p : ℚ × ℚ) : ratProdFst p = p.1 := by rfl

/-- The kernel of `ratProdFst` is nontrivial (contains `(0, 1)`). -/
theorem ratProdFst_ker_ne_bot : ratProdFst.ker ≠ ⊥ := by
  intro hbot
  have hmem : ((0, 1) : ℚ × ℚ) ∈ ratProdFst.ker := by
    rw [NearVectorSpaceHom.mem_ker, ratProdFst_apply]
  rw [hbot, NearSubspace.mem_bot] at hmem
  simp at hmem

/-- The kernel of `ratProdFst` is proper (excludes `(1, 0)`). -/
theorem ratProdFst_ker_ne_top : ratProdFst.ker ≠ ⊤ := by
  intro htop
  have hmem : ((1, 0) : ℚ × ℚ) ∈ ratProdFst.ker := by
    rw [htop]
    exact NearSubspace.mem_top _
  rw [NearVectorSpaceHom.mem_ker, ratProdFst_apply] at hmem
  exact one_ne_zero hmem

/-- At `u = (1, 0)` where `ratProdFst u = 1 ≠ 0`, `ratProdFst` transports induced addition. -/
theorem ratProdFst_addAt_at_one_zero (α β : ℚ) :
    addAt ℚ (ratProdFst (1, 0)) α β = addAt ℚ ((1, 0) : ℚ × ℚ) α β := by
  have hu : ((1, 0) : ℚ × ℚ) ∈ quasiKernel ℚ (ℚ × ℚ) := by
    rw [quasiKernel_eq_univ_of_module (D := ℚ) (V := ℚ × ℚ)]
    trivial
  have hu0 : ((1, 0) : ℚ × ℚ) ≠ 0 := by simp
  have hθu : ratProdFst (1, 0) ≠ 0 := by simp
  exact ratProdFst.addAt_map hu hu0 hθu α β

/-- Sharpness witness for the non-vanishing condition `θ u ≠ 0` in `NearVectorSpaceHom.addAt_map`:
at `u = (0, 1) ∈ ker ratProdFst`, `addAt ℚ (ratProdFst (0, 1)) 1 1 = 0` while
`addAt ℚ (0, 1) 1 1 = 2`. -/
theorem ratProdFst_addAt_at_zero_one :
    addAt ℚ (ratProdFst (0, 1)) 1 1 ≠ addAt ℚ ((0, 1) : ℚ × ℚ) 1 1 := by
  have hu0 : ((0, 1) : ℚ × ℚ) ≠ 0 := by simp
  rw [ratProdFst_apply, addAt_zero_vec, ratProd_addAt hu0, one_add_one_eq_two]
  exact two_ne_zero.symm

end RatProdHomWitness

end NearVectorSpace
