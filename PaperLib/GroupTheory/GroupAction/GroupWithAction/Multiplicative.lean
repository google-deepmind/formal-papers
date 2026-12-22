module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Category.Grp.Basic

import Mathlib.Tactic.Group

/-!
# Multiplicative Groups with Left Self-Action

This module develops Datuashvili's theory of multiplicative **groups with action** (also called
self-acting groups), i.e., multiplicative groups $G$ equipped with a left group action of $G$ on
itself by group automorphisms (`PaperLib.MulGroupWithAction`), together with action-preserving
homomorphisms (`PaperLib.MulGroupWithActionHom`), isomorphisms (`PaperLib.MulGroupWithActionEquiv`),
subobjects (`PaperLib.MulGroupWithAction.IsSubobject`), self-action-invariant subgroups
(`PaperLib.MulGroupWithAction.IsSelfActInvariant`), ideals (`PaperLib.MulGroupWithAction.IsIdeal`),
quotients by ideals, and the category `PaperLib.CategoryTheory.MulGroupWithActionCat`, all under
standard Lean axioms.

A multiplicative group with left self-action is represented by a dedicated typeclass
`PaperLib.MulGroupWithAction` carrying `selfAct : G → G → G` so that it does not conflict with
Mathlib's global `MulAction G G` left-multiplication instance. Every group supports two canonical
`PaperLib.MulGroupWithAction` structures: left conjugation (`PaperLib.MulGroupWithAction.conj`,
${}^g h = g h g^{-1}$) and the trivial self-action (`PaperLib.MulGroupWithAction.trivial`,
${}^g h = h$).

## Main definitions

* `PaperLib.MulGroupWithAction`, `PaperLib.MulGroupWithAction.toMulAut`,
  `PaperLib.MulGroupWithAction.toMulAutHom`, `PaperLib.MulGroupWithAction.toMulDistribMulAction`,
  `PaperLib.MulGroupWithAction.conj`, `PaperLib.MulGroupWithAction.trivial`,
  `PaperLib.MulGroupWithAction.ofMulAutHom`.
* `PaperLib.MulGroupWithActionHom`, `PaperLib.MulGroupWithActionHom.id`,
  `PaperLib.MulGroupWithActionHom.comp`, `PaperLib.MulGroupWithActionHom.ofConj`,
  `PaperLib.MulGroupWithActionHom.ofTrivial`.
* `PaperLib.MulGroupWithActionEquiv`,
  `PaperLib.MulGroupWithActionEquiv.toMulGroupWithActionHom`,
  `PaperLib.MulGroupWithActionEquiv.refl`, `PaperLib.MulGroupWithActionEquiv.symm`,
  `PaperLib.MulGroupWithActionEquiv.trans`, `PaperLib.MulGroupWithActionEquiv.ofBijective`,
  `PaperLib.MulGroupWithActionEquiv.transferMulGroupWithAction`.
* `PaperLib.MulGroupWithAction.IsSubobject`, `PaperLib.MulGroupWithAction.IsSelfActInvariant`,
  `PaperLib.MulGroupWithAction.IsSubobject.subtypeHom`, `PaperLib.MulGroupWithAction.IsIdeal`,
  `PaperLib.MulGroupWithAction.IsIdeal.mkHom`, `PaperLib.MulGroupWithAction.IsIdeal.liftHom`.
* `PaperLib.CategoryTheory.MulGroupWithActionCat`,
  `PaperLib.CategoryTheory.MulGroupWithActionCat.of`,
  `PaperLib.CategoryTheory.MulGroupWithActionCat.Hom`,
  `PaperLib.CategoryTheory.MulGroupWithActionCat.ofHom`,
  `PaperLib.CategoryTheory.MulGroupWithActionCat.isoOfEquiv`,
  `PaperLib.CategoryTheory.MulGroupWithActionCat.forgetGrp`.

## Main results

* `PaperLib.MulGroupWithAction.selfAct_inv`, `PaperLib.MulGroupWithAction.selfAct_inv_selfAct`,
  `PaperLib.MulGroupWithAction.inv_selfAct_selfAct`, `PaperLib.MulGroupWithAction.selfAct_zpow`,
  `PaperLib.MulGroupWithAction.selfAct_pow`: elementary automorphism and cancellation identities
  for multiplicative left self-actions.
* `PaperLib.MulGroupWithAction.isSelfActInvariant_of_characteristic`,
  `PaperLib.MulGroupWithAction.isSubobject_range`, `PaperLib.MulGroupWithAction.isIdeal_iff`,
  `PaperLib.MulGroupWithAction.isIdeal_conj_of_normal`, `PaperLib.MulGroupWithAction.IsIdeal.ker`,
  `PaperLib.MulGroupWithAction.IsIdeal.instMulGroupWithActionQuotient`,
  `PaperLib.MulGroupWithAction.IsIdeal.ker_mkHom`,
  `PaperLib.MulGroupWithAction.IsIdeal.liftHom_mk`: characteristic invariance, ranges, kernels,
  ideal quotients, and the universal property of quotients.
* `PaperLib.CategoryTheory.MulGroupWithActionCat.instCategory`,
  `PaperLib.CategoryTheory.MulGroupWithActionCat.isoOfEquiv`,
  `PaperLib.CategoryTheory.MulGroupWithActionCat.forgetGrp`: categorical structure on
  `MulGroupWithActionCat` and its forgetful functor to `GrpCat`.

## References

* T. Datuashvili (1995), *Cohomologically trivial internal categories in categories of groups with
  operations*, Appl. Categ. Structures **3** (3), 221–237, doi:10.1007/bf00878442.
* T. Datuashvili (2002), *Central series for groups with action and Leibniz algebras*,
  Georgian Math. J. **9** (4), 671–682, doi:10.1515/gmj.2002.671.
* T. Datuashvili (2004), *Witt's theorem for groups with action and free Leibniz algebras*,
  Georgian Math. J. **11** (4), 691–712, doi:10.1515/gmj.2004.691.
* T. Porter (1987), *Extensions, crossed modules and internal categories in categories of groups
  with operations*, Proc. Edinb. Math. Soc. **30** (3), 373–381, doi:10.1017/s0013091500026766.
* S. Lang (2002), *Algebra*, 3rd ed., Grad. Texts in Math. **211**, Springer-Verlag, New York,
  doi:10.1007/978-1-4613-0041-0, ISBN 9781461265511.
* S. Mac Lane (1998), *Categories for the Working Mathematician*, 2nd ed., Grad. Texts in Math.
  **5**, Springer-Verlag, New York, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2.
* Gamze Aytekin Arici, Tunçar Şahan, *Coverings and liftings of generalized crossed modules*,
  arXiv:2204.05661 (2022) (source licensed under CC BY 4.0).

## Tags

group with action, self-acting group, crossed module, ideal, quotient group, category theory
-/

public section

namespace PaperLib

/-! ### 1. Multiplicative Groups with Left Self-Action -/

/-- A *multiplicative group with left self-action* is a group `G` equipped with a left group action
of `G` on itself by group automorphisms, denoted `selfAct g h` (${}^g h$). Using an explicit
operation `selfAct` avoids diamond conflicts with Mathlib's left-multiplication `MulAction G G`. -/
class MulGroupWithAction (G : Type*) [Group G] where
  /-- The left self-action `(g, h) ↦ {}^g h` of `G` on itself. -/
  selfAct : G → G → G
  /-- The identity acts trivially: `${}^1 h = h`. -/
  one_selfAct (h : G) : selfAct 1 h = h
  /-- Associativity of the left action: `${}^{g_1 g_2} h = {}^{g_1}({}^{g_2} h)`. -/
  mul_selfAct (g₁ g₂ h : G) : selfAct (g₁ * g₂) h = selfAct g₁ (selfAct g₂ h)
  /-- Each `g` acts by a group homomorphism: `${}^g(h_1 h_2) = ({}^g h_1)({}^g h_2)`. -/
  selfAct_mul (g h₁ h₂ : G) : selfAct g (h₁ * h₂) = selfAct g h₁ * selfAct g h₂
  /-- Each `g` fixes the identity: `${}^g 1 = 1`. -/
  selfAct_one (g : G) : selfAct g 1 = 1

namespace MulGroupWithAction

section Basic

variable {G : Type*} [Group G] [MulGroupWithAction G]

attribute [simp, grind =] one_selfAct mul_selfAct selfAct_mul selfAct_one

/-- Acting by `g` preserves inverses: `${}^g (h⁻¹) = ({}^g h)⁻¹`. -/
@[simp, grind =]
theorem selfAct_inv (g h : G) : selfAct g h⁻¹ = (selfAct g h)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← selfAct_mul, inv_mul_cancel, selfAct_one]

/-- Acting by `g⁻¹` followed by `g` is the identity. -/
@[simp, grind =]
theorem selfAct_inv_selfAct (g h : G) : selfAct g (selfAct g⁻¹ h) = h := by
  rw [← mul_selfAct, mul_inv_cancel, one_selfAct]

/-- Acting by `g` followed by `g⁻¹` is the identity. -/
@[simp, grind =]
theorem inv_selfAct_selfAct (g h : G) : selfAct g⁻¹ (selfAct g h) = h := by
  rw [← mul_selfAct, inv_mul_cancel, one_selfAct]

/-- Acting by `g` preserves integer powers. -/
@[simp, grind =]
theorem selfAct_zpow (g h : G) (n : ℤ) : selfAct g (h ^ n) = (selfAct g h) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, selfAct_mul, ih]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, selfAct_mul, selfAct_inv, ih]

/-- Acting by `g` preserves natural-number powers. -/
@[simp, grind =]
theorem selfAct_pow (g h : G) (n : ℕ) : selfAct g (h ^ n) = (selfAct g h) ^ n := by
  simpa using selfAct_zpow g h (n : ℤ)

/-- For fixed `g : G`, the self-action `selfAct g` is a group automorphism of `G`. -/
@[expose]
def toMulAut (g : G) : MulAut G where
  toFun := selfAct g
  invFun := selfAct g⁻¹
  left_inv := inv_selfAct_selfAct g
  right_inv := selfAct_inv_selfAct g
  map_mul' := selfAct_mul g

/-- Application formula for `PaperLib.MulGroupWithAction.toMulAut`. -/
@[simp, grind =]
theorem toMulAut_apply (g h : G) : toMulAut g h = selfAct g h := rfl

/-- Application formula for the inverse of `PaperLib.MulGroupWithAction.toMulAut`. -/
@[simp, grind =]
theorem toMulAut_symm_apply (g h : G) : (toMulAut g).symm h = selfAct g⁻¹ h := rfl

/-- The group homomorphism `G →* MulAut G` induced by the self-action of `G`. -/
@[expose]
def toMulAutHom : G →* MulAut G where
  toFun := toMulAut
  map_one' := by ext h; simp
  map_mul' g₁ g₂ := by ext h; simp

/-- Application formula for `PaperLib.MulGroupWithAction.toMulAutHom`. -/
@[simp, grind =]
theorem toMulAutHom_apply (g h : G) : toMulAutHom g h = selfAct g h := rfl

/-- The `MulDistribMulAction G G` associated to a `MulGroupWithAction G` (kept as a definition
rather than a global instance to avoid diamonds with `Monoid.toMulAction`). -/
@[expose, instance_reducible]
def toMulDistribMulAction : MulDistribMulAction G G where
  smul := selfAct
  one_smul := one_selfAct
  mul_smul := mul_selfAct
  smul_one := selfAct_one
  smul_mul := selfAct_mul

omit [MulGroupWithAction G] in
/-- Extensionality for `MulGroupWithAction` structures on the same group `G`. -/
@[ext]
theorem ext {inst₁ inst₂ : MulGroupWithAction G}
    (h : ∀ g x : G, @selfAct G _ inst₁ g x = @selfAct G _ inst₂ g x) : inst₁ = inst₂ := by
  cases inst₁
  cases inst₂
  congr
  funext g x
  exact h g x

end Basic

/-! ### 2. Canonical Examples: Conjugation, Trivial, and Automorphism Self-Actions -/

section Canonical

variable (G : Type*) [Group G]

/-- Every group is a multiplicative group with left self-action via conjugation
`${}^g h = g h g⁻¹`. -/
@[expose, instance_reducible]
def conj : MulGroupWithAction G where
  selfAct g h := g * h * g⁻¹
  one_selfAct h := by simp
  mul_selfAct g₁ g₂ h := by group
  selfAct_mul g h₁ h₂ := by group
  selfAct_one g := by simp

/-- Evaluation formula for the conjugation self-action. -/
@[simp]
theorem conj_selfAct (g h : G) : @selfAct G _ (conj G) g h = g * h * g⁻¹ := rfl

/-- Every group is a multiplicative group with left self-action via the trivial self-action
`${}^g h = h`. -/
@[expose, instance_reducible]
def trivial : MulGroupWithAction G where
  selfAct _ h := h
  one_selfAct _ := rfl
  mul_selfAct _ _ _ := rfl
  selfAct_mul _ _ _ := rfl
  selfAct_one _ := rfl

/-- Evaluation formula for the trivial self-action. -/
@[simp]
theorem trivial_selfAct (g h : G) : @selfAct G _ (trivial G) g h = h := rfl

/-- Construct a `MulGroupWithAction G` from any group homomorphism `φ : G →* MulAut G`. -/
@[expose, instance_reducible]
def ofMulAutHom (φ : G →* MulAut G) : MulGroupWithAction G where
  selfAct g h := φ g h
  one_selfAct h := by simp
  mul_selfAct g₁ g₂ h := by simp
  selfAct_mul g h₁ h₂ := by simp
  selfAct_one g := by simp

/-- Evaluation formula for `PaperLib.MulGroupWithAction.ofMulAutHom`. -/
@[simp]
theorem ofMulAutHom_selfAct (φ : G →* MulAut G) (g h : G) :
    @selfAct G _ (ofMulAutHom G φ) g h = φ g h := rfl

end Canonical

end MulGroupWithAction

/-! ### 3. Morphisms and Isomorphisms of Multiplicative Groups with Left Self-Action -/

/-- A morphism of multiplicative groups with left self-action `f : G →* H` is a group
homomorphism preserving the self-action: `f ({}^g x) = {}^{f g} (f x)`. -/
@[ext]
structure MulGroupWithActionHom (G H : Type*) [Group G] [MulGroupWithAction G]
    [Group H] [MulGroupWithAction H] extends G →* H where
  /-- Preservation of the self-action. -/
  map_selfAct' (g x : G) : toFun (MulGroupWithAction.selfAct g x) =
    MulGroupWithAction.selfAct (toFun g) (toFun x)

namespace MulGroupWithActionHom

section Basic

variable {G H K : Type*} [Group G] [MulGroupWithAction G] [Group H] [MulGroupWithAction H]
  [Group K] [MulGroupWithAction K]

/-- `FunLike` instance for `MulGroupWithActionHom`. -/
instance instFunLike : FunLike (MulGroupWithActionHom G H) G H where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance for `MulGroupWithActionHom`. -/
instance instMonoidHomClass : MonoidHomClass (MulGroupWithActionHom G H) G H where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

/-- Coercion to `MonoidHom` agrees with function application. -/
@[simp, grind =]
theorem toMonoidHom_apply (f : MulGroupWithActionHom G H) (g : G) : f.toMonoidHom g = f g := rfl

/-- Morphisms in `MulGroupWithActionCat` preserve `selfAct`. -/
@[simp, grind =]
theorem map_selfAct (f : MulGroupWithActionHom G H) (g x : G) :
    f (MulGroupWithAction.selfAct g x) = MulGroupWithAction.selfAct (f g) (f x) :=
  f.map_selfAct' g x

/-- Extensionality for morphisms of multiplicative groups with action via underlying functions. -/
@[ext]
theorem ext_fun {f g : MulGroupWithActionHom G H} (h : ∀ x : G, f x = g x) : f = g :=
  DFunLike.ext f g h

variable (G) in
/-- Identity morphism in the category of multiplicative groups with left self-action. -/
@[expose]
def id : MulGroupWithActionHom G G where
  toMonoidHom := MonoidHom.id G
  map_selfAct' _ _ := rfl

/-- Evaluation of the identity morphism. -/
@[simp, grind =]
theorem id_apply (g : G) : id G g = g := rfl

/-- Underlying `MonoidHom` of the identity morphism. -/
@[simp]
theorem id_toMonoidHom : (id G).toMonoidHom = MonoidHom.id G := rfl

/-- Composition of morphisms of multiplicative groups with left self-action. -/
@[expose]
def comp (f : MulGroupWithActionHom H K) (g : MulGroupWithActionHom G H) :
    MulGroupWithActionHom G K where
  toMonoidHom := f.toMonoidHom.comp g.toMonoidHom
  map_selfAct' x y := by
    change f (g (MulGroupWithAction.selfAct x y)) =
      MulGroupWithAction.selfAct (f (g x)) (f (g y))
    rw [g.map_selfAct, f.map_selfAct]

/-- Evaluation of a composite morphism. -/
@[simp, grind =]
theorem comp_apply (f : MulGroupWithActionHom H K) (g : MulGroupWithActionHom G H) (x : G) :
    f.comp g x = f (g x) := rfl

/-- Underlying `MonoidHom` of a composite morphism. -/
@[simp]
theorem comp_toMonoidHom (f : MulGroupWithActionHom H K) (g : MulGroupWithActionHom G H) :
    (f.comp g).toMonoidHom = f.toMonoidHom.comp g.toMonoidHom := rfl

/-- Left identity law for morphism composition. -/
@[simp]
theorem id_comp (f : MulGroupWithActionHom G H) : (id H).comp f = f := by ext x; rfl

/-- Right identity law for morphism composition. -/
@[simp]
theorem comp_id (f : MulGroupWithActionHom G H) : f.comp (id G) = f := by ext x; rfl

/-- Associativity of composition for morphisms of multiplicative groups with left self-action. -/
theorem comp_assoc {L : Type*} [Group L] [MulGroupWithAction L]
    (h : MulGroupWithActionHom K L) (g : MulGroupWithActionHom H K)
    (f : MulGroupWithActionHom G H) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

end Basic

/-- Any group homomorphism between conjugation-acting groups preserves the conjugation
self-action. -/
@[expose]
def ofConj {G H : Type*} [Group G] [Group H] (f : G →* H) :
    @MulGroupWithActionHom G H _ (MulGroupWithAction.conj G) _ (MulGroupWithAction.conj H) :=
  @MulGroupWithActionHom.mk G H _ (MulGroupWithAction.conj G) _ (MulGroupWithAction.conj H) f
    fun g x ↦ by
      change f (g * x * g⁻¹) = f g * f x * (f g)⁻¹
      simp

/-- Any group homomorphism between trivially self-acting groups preserves the trivial
self-action. -/
@[expose]
def ofTrivial {G H : Type*} [Group G] [Group H] (f : G →* H) :
    @MulGroupWithActionHom G H _ (MulGroupWithAction.trivial G) _
      (MulGroupWithAction.trivial H) :=
  @MulGroupWithActionHom.mk G H _ (MulGroupWithAction.trivial G) _
    (MulGroupWithAction.trivial H) f fun _ _ ↦ rfl

end MulGroupWithActionHom

/-- An isomorphism of multiplicative groups with left self-action `e : G ≃* H` preserving the
self-action. -/
@[ext]
structure MulGroupWithActionEquiv (G H : Type*) [Group G] [MulGroupWithAction G]
    [Group H] [MulGroupWithAction H] extends G ≃* H where
  /-- Preservation of the self-action. -/
  map_selfAct' (g x : G) : toFun (MulGroupWithAction.selfAct g x) =
    MulGroupWithAction.selfAct (toFun g) (toFun x)

namespace MulGroupWithActionEquiv

section Basic

variable {G H K : Type*} [Group G] [MulGroupWithAction G] [Group H] [MulGroupWithAction H]
  [Group K] [MulGroupWithAction K]

/-- `EquivLike` instance for `MulGroupWithActionEquiv`. -/
instance instEquivLike : EquivLike (MulGroupWithActionEquiv G H) G H where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h₁

/-- `MulEquivClass` instance for `MulGroupWithActionEquiv`. -/
instance instMulEquivClass : MulEquivClass (MulGroupWithActionEquiv G H) G H where
  map_mul e := e.map_mul'

/-- Coercion to `MulEquiv` agrees with function application. -/
@[simp, grind =]
theorem toMulEquiv_apply (e : MulGroupWithActionEquiv G H) (g : G) : e.toMulEquiv g = e g := rfl

/-- Equivalences preserve `selfAct`. -/
@[simp, grind =]
theorem map_selfAct (e : MulGroupWithActionEquiv G H) (g x : G) :
    e (MulGroupWithAction.selfAct g x) = MulGroupWithAction.selfAct (e g) (e x) :=
  e.map_selfAct' g x

/-- Underlying `MulGroupWithActionHom` of a `MulGroupWithActionEquiv`. -/
@[expose]
def toMulGroupWithActionHom (e : MulGroupWithActionEquiv G H) : MulGroupWithActionHom G H where
  toMonoidHom := e.toMulEquiv.toMonoidHom
  map_selfAct' := e.map_selfAct'

/-- Coercion of `toMulGroupWithActionHom` agrees with function application. -/
@[simp, grind =]
theorem toMulGroupWithActionHom_apply (e : MulGroupWithActionEquiv G H) (g : G) :
    e.toMulGroupWithActionHom g = e g := rfl

variable (G) in
/-- Reflexivity of isomorphism of multiplicative groups with left self-action. -/
@[expose]
def refl : MulGroupWithActionEquiv G G where
  toMulEquiv := MulEquiv.refl G
  map_selfAct' _ _ := rfl

/-- Evaluation of the identity equivalence. -/
@[simp, grind =]
theorem refl_apply (g : G) : refl G g = g := rfl

/-- Inverse of an isomorphism of multiplicative groups with action automatically preserves the
self-action. -/
@[expose]
def symm (e : MulGroupWithActionEquiv G H) : MulGroupWithActionEquiv H G where
  toMulEquiv := e.toMulEquiv.symm
  map_selfAct' h y := by
    apply e.toMulEquiv.injective
    change e.toMulEquiv (e.toMulEquiv.symm (MulGroupWithAction.selfAct h y)) =
      e.toMulEquiv
        (MulGroupWithAction.selfAct (e.toMulEquiv.symm h) (e.toMulEquiv.symm y))
    have h2 :
        e.toMulEquiv
          (MulGroupWithAction.selfAct (e.toMulEquiv.symm h) (e.toMulEquiv.symm y)) =
          MulGroupWithAction.selfAct (e.toMulEquiv (e.toMulEquiv.symm h))
            (e.toMulEquiv (e.toMulEquiv.symm y)) := e.map_selfAct _ _
    rw [e.toMulEquiv.apply_symm_apply, h2, e.toMulEquiv.apply_symm_apply,
      e.toMulEquiv.apply_symm_apply]

/-- Left inverse cancellation for `MulGroupWithActionEquiv`. -/
@[simp, grind =]
theorem symm_apply_apply (e : MulGroupWithActionEquiv G H) (g : G) : e.symm (e g) = g :=
  e.left_inv g

/-- Right inverse cancellation for `MulGroupWithActionEquiv`. -/
@[simp, grind =]
theorem apply_symm_apply (e : MulGroupWithActionEquiv G H) (h : H) : e (e.symm h) = h :=
  e.right_inv h

/-- Double inversion of `MulGroupWithActionEquiv` is the identity. -/
@[simp]
theorem symm_symm (e : MulGroupWithActionEquiv G H) : e.symm.symm = e :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Underlying `MulEquiv` of the inverse equivalence. -/
@[simp]
theorem toMulEquiv_symm (e : MulGroupWithActionEquiv G H) :
    (MulGroupWithActionEquiv.symm e).toMulEquiv = e.toMulEquiv.symm := rfl

/-- Composition (transitivity) of isomorphisms of multiplicative groups with left self-action. -/
@[expose]
def trans (e₁ : MulGroupWithActionEquiv G H) (e₂ : MulGroupWithActionEquiv H K) :
    MulGroupWithActionEquiv G K where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  map_selfAct' g x := by
    change e₂ (e₁ (MulGroupWithAction.selfAct g x)) =
      MulGroupWithAction.selfAct (e₂ (e₁ g)) (e₂ (e₁ x))
    rw [e₁.map_selfAct, e₂.map_selfAct]

/-- Evaluation of a composite equivalence. -/
@[simp, grind =]
theorem trans_apply (e₁ : MulGroupWithActionEquiv G H) (e₂ : MulGroupWithActionEquiv H K)
    (g : G) : e₁.trans e₂ g = e₂ (e₁ g) := rfl

/-- Upgrade a bijective morphism of multiplicative groups with action to an isomorphism. -/
noncomputable def ofBijective (f : MulGroupWithActionHom G H) (hf : Function.Bijective f) :
    MulGroupWithActionEquiv G H where
  toMulEquiv := MulEquiv.ofBijective f.toMonoidHom hf
  map_selfAct' g x := f.map_selfAct g x

/-- Evaluation of `MulGroupWithActionEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : MulGroupWithActionHom G H) (hf : Function.Bijective f) (g : G) :
    ofBijective f hf g = f g := by rfl

/-- Transfer a `MulGroupWithAction` structure along a group isomorphism `e : A ≃* B`. -/
@[expose, instance_reducible]
def transferMulGroupWithAction {A B : Type*} [Group A] [Group B] [MulGroupWithAction A]
    (e : A ≃* B) : MulGroupWithAction B where
  selfAct b₁ b₂ := e (MulGroupWithAction.selfAct (e.symm b₁) (e.symm b₂))
  one_selfAct b := by simp
  mul_selfAct b₁ b₂ b₃ := by simp
  selfAct_mul b b₁ b₂ := by simp
  selfAct_one b := by simp

end Basic

end MulGroupWithActionEquiv

/-! ### 4. Subobjects, Invariant Subgroups, Ideals, and Quotients -/

namespace MulGroupWithAction

section SubobjectAndIdeal

variable {G : Type*} [Group G] [MulGroupWithAction G]

/-- A subgroup `H ≤ G` is a *subobject* of a multiplicative group with action `G` if `H` is
closed under the restricted self-action `H × H → H`. -/
class IsSubobject (H : Subgroup G) : Prop where
  /-- Closure of `H` under the restricted self-action `H × H → H`. -/
  selfAct_mem ⦃h₁ h₂ : G⦄ : h₁ ∈ H → h₂ ∈ H → selfAct h₁ h₂ ∈ H

/-- A subgroup `H ≤ G` is *invariant under the self-action of `G`* if `${}^g h ∈ H` for all
`g ∈ G` and `h ∈ H`. Every such subgroup is automatically a subobject. -/
class IsSelfActInvariant (H : Subgroup G) : Prop where
  /-- Closure of `H` under `${}^g h` for all `g ∈ G` and `h ∈ H`. -/
  selfAct_mem ⦃g h : G⦄ : h ∈ H → selfAct g h ∈ H

/-- Every self-action-invariant subgroup is a subobject. -/
instance IsSelfActInvariant.toIsSubobject (H : Subgroup G) [IsSelfActInvariant H] :
    IsSubobject H where
  selfAct_mem _ _ _ hh₂ := IsSelfActInvariant.selfAct_mem hh₂

/-- Any subobject `H` of a multiplicative group with action `G` inherits a `MulGroupWithAction`
structure. -/
instance IsSubobject.instMulGroupWithAction (H : Subgroup G) [IsSubobject H] :
    MulGroupWithAction H where
  selfAct h₁ h₂ := ⟨selfAct h₁.val h₂.val, IsSubobject.selfAct_mem h₁.property h₂.property⟩
  one_selfAct h := Subtype.ext (one_selfAct h.val)
  mul_selfAct h₁ h₂ h₃ := Subtype.ext (mul_selfAct h₁.val h₂.val h₃.val)
  selfAct_mul h h₁ h₂ := Subtype.ext (selfAct_mul h.val h₁.val h₂.val)
  selfAct_one h := Subtype.ext (selfAct_one h.val)

/-- Coercion of `selfAct` on a subobject agrees with `selfAct` in the ambient group. -/
@[simp, grind =]
theorem IsSubobject.coe_selfAct (H : Subgroup G) [IsSubobject H] (h₁ h₂ : H) :
    ((selfAct h₁ h₂ : H) : G) = selfAct (h₁ : G) (h₂ : G) := rfl

/-- The inclusion of a subobject `H` into `G` as a morphism of multiplicative groups with action. -/
@[expose]
def IsSubobject.subtypeHom (H : Subgroup G) [IsSubobject H] : MulGroupWithActionHom H G where
  toMonoidHom := H.subtype
  map_selfAct' _ _ := rfl

/-- Evaluation of the subobject inclusion morphism. -/
@[simp, grind =]
theorem IsSubobject.subtypeHom_apply (H : Subgroup G) [IsSubobject H] (h : H) :
    subtypeHom H h = h.val := rfl

/-- Every characteristic subgroup of `G` is invariant under every self-action of `G`. -/
instance isSelfActInvariant_of_characteristic (K : Subgroup G) [hK : K.Characteristic] :
    IsSelfActInvariant K where
  selfAct_mem g x hk := by
    have hfixed : Subgroup.comap (toMulAut g).toMonoidHom K = K := hK.fixed (toMulAut g)
    have hmem : x ∈ Subgroup.comap (toMulAut g).toMonoidHom K := hfixed.symm ▸ hk
    exact hmem

/-- The range of any morphism of multiplicative groups with action is a subobject of the
codomain. -/
instance isSubobject_range {H : Type*} [Group H] [MulGroupWithAction H]
    (f : MulGroupWithActionHom G H) : IsSubobject f.toMonoidHom.range where
  selfAct_mem := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨selfAct x y, f.map_selfAct x y⟩

/-- Datuashvili's *ideal* of a multiplicative group with action `G`: a normal subgroup `N ⊴ G`
such that for all `g ∈ G` and `n ∈ N`, `${}^g n ∈ N` and `({}^n g) * g⁻¹ ∈ N`. -/
class IsIdeal (N : Subgroup G) : Prop extends IsSelfActInvariant N where
  /-- Normality of the underlying subgroup `N`. -/
  normal' : N.Normal
  /-- Action-congruence condition: `({}^n g) * g⁻¹ ∈ N` for all `g ∈ G` and `n ∈ N`. -/
  selfAct_mul_inv_mem ⦃g n : G⦄ : n ∈ N → selfAct n g * g⁻¹ ∈ N

/-- Extract the underlying `Subgroup.Normal` proof from `PaperLib.MulGroupWithAction.IsIdeal`. -/
theorem IsIdeal.toNormal {N : Subgroup G} (hN : IsIdeal N) : N.Normal := hN.normal'

/-- Scoped `Subgroup.Normal` instance for an ideal `N` of a multiplicative group with action. -/
scoped instance IsIdeal.instNormal (N : Subgroup G) [hN : IsIdeal N] : N.Normal := hN.normal'

/-- Characterization of `PaperLib.MulGroupWithAction.IsIdeal N`. -/
theorem isIdeal_iff {N : Subgroup G} :
    IsIdeal N ↔ N.Normal ∧ (∀ g n : G, n ∈ N → selfAct g n ∈ N) ∧
      (∀ g n : G, n ∈ N → selfAct n g * g⁻¹ ∈ N) :=
  ⟨fun h ↦ ⟨h.toNormal, fun _ _ hn ↦ h.selfAct_mem hn, fun _ _ hn ↦ h.selfAct_mul_inv_mem hn⟩,
   fun ⟨hn, h1, h2⟩ ↦
     { normal' := hn
       selfAct_mem := fun _ _ h ↦ h1 _ _ h
       selfAct_mul_inv_mem := fun _ _ h ↦ h2 _ _ h }⟩

omit [MulGroupWithAction G] in
/-- Under conjugation self-action, every normal subgroup is an ideal. -/
theorem isIdeal_conj_of_normal (N : Subgroup G) [hN : N.Normal] :
    @IsIdeal G _ (conj G) N :=
  let _ : MulGroupWithAction G := conj G
  { normal' := hN
    selfAct_mem := fun g n hn ↦ hN.conj_mem n hn g
    selfAct_mul_inv_mem := fun g n hn ↦ by
      change n * g * n⁻¹ * g⁻¹ ∈ N
      have h1 : g * n⁻¹ * g⁻¹ ∈ N := hN.conj_mem n⁻¹ (N.inv_mem hn) g
      have h2 := N.mul_mem hn h1
      simpa [mul_assoc] using h2 }

/-- The kernel of any morphism of multiplicative groups with action is an ideal of the domain. -/
instance IsIdeal.ker {H : Type*} [Group H] [MulGroupWithAction H]
    (f : MulGroupWithActionHom G H) : IsIdeal f.toMonoidHom.ker where
  normal' := f.toMonoidHom.normal_ker
  selfAct_mem g n hn := by
    rw [MonoidHom.mem_ker] at hn ⊢
    change f (selfAct g n) = 1
    have hn' : f n = 1 := hn
    rw [f.map_selfAct, hn', selfAct_one]
  selfAct_mul_inv_mem g n hn := by
    rw [MonoidHom.mem_ker] at hn ⊢
    change f (selfAct n g * g⁻¹) = 1
    have hn' : f n = 1 := hn
    rw [map_mul, map_inv, f.map_selfAct, hn', one_selfAct, mul_inv_cancel]

/-- For an ideal `N` of a multiplicative group with action `G`, the quotient group `G ⧸ N`
inherits a canonical `MulGroupWithAction` structure given by `${}^{g N}(h N) = ({}^g h) N`. -/
instance IsIdeal.instMulGroupWithActionQuotient (N : Subgroup G) [IsIdeal N] :
    MulGroupWithAction (G ⧸ N) where
  selfAct := Quotient.lift₂ (fun g h : G ↦ (QuotientGroup.mk (selfAct g h) : G ⧸ N)) <| by
    intro g₁ h₁ g₂ h₂ hg hh
    change QuotientGroup.leftRel N g₁ g₂ at hg
    change QuotientGroup.leftRel N h₁ h₂ at hh
    rw [QuotientGroup.leftRel_apply] at hg hh
    apply Quotient.sound
    change QuotientGroup.leftRel N (selfAct g₁ h₁) (selfAct g₂ h₂)
    rw [QuotientGroup.leftRel_apply]
    set n₁ : G := g₁⁻¹ * g₂
    set n₂ : G := h₁⁻¹ * h₂
    have hg₂ : g₂ = g₁ * n₁ := by simp [n₁]
    have hh₂ : h₂ = h₁ * n₂ := by simp [n₂]
    rw [hg₂, hh₂, mul_selfAct]
    have hstep1 : (selfAct g₁ h₁)⁻¹ * selfAct g₁ (selfAct n₁ (h₁ * n₂)) =
        selfAct g₁ (h₁⁻¹ * selfAct n₁ h₁ * selfAct n₁ n₂) := by
      rw [← selfAct_inv, ← selfAct_mul, selfAct_mul n₁ h₁ n₂, mul_assoc]
    rw [hstep1]
    apply IsSelfActInvariant.selfAct_mem
    apply N.mul_mem _ (IsSelfActInvariant.selfAct_mem hh)
    have h3 : selfAct n₁ h₁ * h₁⁻¹ ∈ N := IsIdeal.selfAct_mul_inv_mem hg
    have h4 := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) _ h3 h₁
    simpa [mul_assoc] using h4
  one_selfAct := Quotient.ind fun h ↦ by
    change QuotientGroup.mk (selfAct 1 h) = QuotientGroup.mk h
    rw [one_selfAct]
  mul_selfAct := Quotient.ind fun g₁ ↦ Quotient.ind fun g₂ ↦ Quotient.ind fun h ↦ by
    change QuotientGroup.mk (selfAct (g₁ * g₂) h) = QuotientGroup.mk (selfAct g₁ (selfAct g₂ h))
    rw [mul_selfAct]
  selfAct_mul := Quotient.ind fun g ↦ Quotient.ind fun h₁ ↦ Quotient.ind fun h₂ ↦ by
    change QuotientGroup.mk (selfAct g (h₁ * h₂)) =
      QuotientGroup.mk (selfAct g h₁) * QuotientGroup.mk (selfAct g h₂)
    rw [selfAct_mul, QuotientGroup.mk_mul]
  selfAct_one := Quotient.ind fun g ↦ by
    change QuotientGroup.mk (selfAct g 1) = (1 : G ⧸ N)
    rw [selfAct_one, QuotientGroup.mk_one]

/-- Quotient self-action on coset representatives. -/
@[simp]
theorem IsIdeal.quotient_selfAct_mk (N : Subgroup G) [IsIdeal N] (g h : G) :
    selfAct (QuotientGroup.mk g : G ⧸ N) (QuotientGroup.mk h : G ⧸ N) =
      QuotientGroup.mk (selfAct g h) := rfl

/-- The canonical quotient homomorphism `G → G ⧸ N` as a morphism of multiplicative groups with
left self-action. -/
@[expose]
def IsIdeal.mkHom (N : Subgroup G) [IsIdeal N] : MulGroupWithActionHom G (G ⧸ N) where
  toMonoidHom := QuotientGroup.mk' N
  map_selfAct' _ _ := rfl

/-- Evaluation of the quotient morphism `mkHom`. -/
@[simp, grind =]
theorem IsIdeal.mkHom_apply (N : Subgroup G) [IsIdeal N] (g : G) :
    mkHom N g = QuotientGroup.mk g := rfl

/-- The kernel of the quotient morphism `mkHom N` is `N`. -/
@[simp]
theorem IsIdeal.ker_mkHom (N : Subgroup G) [IsIdeal N] :
    (mkHom N).toMonoidHom.ker = N :=
  QuotientGroup.ker_mk' N

/-- Universal property of the quotient: a morphism `f : G → H` vanishing on an ideal `N` descends
uniquely to a morphism `G ⧸ N → H` of multiplicative groups with left self-action. -/
@[expose]
def IsIdeal.liftHom (N : Subgroup G) [IsIdeal N] {H : Type*} [Group H] [MulGroupWithAction H]
    (f : MulGroupWithActionHom G H) (hN : ∀ n ∈ N, f n = 1) :
    MulGroupWithActionHom (G ⧸ N) H where
  toMonoidHom := QuotientGroup.lift N f.toMonoidHom hN
  map_selfAct' := Quotient.ind fun g ↦ Quotient.ind fun x ↦ by
    change f (selfAct g x) = selfAct (f g) (f x)
    exact f.map_selfAct g x

/-- Evaluation of `IsIdeal.liftHom` on a coset representative. -/
@[simp, grind =]
theorem IsIdeal.liftHom_mk (N : Subgroup G) [IsIdeal N] {H : Type*} [Group H]
    [MulGroupWithAction H] (f : MulGroupWithActionHom G H) (hN : ∀ n ∈ N, f n = 1) (g : G) :
    liftHom N f hN (QuotientGroup.mk g) = f g := rfl

end SubobjectAndIdeal

end MulGroupWithAction

/-! ### 5. The Category `MulGroupWithActionCat` ($\mathsf{Gr}^\bullet$) -/

namespace CategoryTheory

open _root_.CategoryTheory

universe u

/-- An object of the category `MulGroupWithActionCat` ($\mathsf{Gr}^\bullet$): a multiplicative
group equipped with a left self-action by group automorphisms. -/
structure MulGroupWithActionCat : Type (u + 1) where
  /-- The underlying group. -/
  carrier : Type u
  /-- Group instance on `carrier`. -/
  [str : Group carrier]
  /-- Self-action instance on `carrier`. -/
  [act : MulGroupWithAction carrier]

attribute [instance] MulGroupWithActionCat.str MulGroupWithActionCat.act

namespace MulGroupWithActionCat

/-- Coercion of `MulGroupWithActionCat` objects to their underlying carrier type. -/
instance instCoeSort : CoeSort MulGroupWithActionCat.{u} (Type u) :=
  ⟨MulGroupWithActionCat.carrier⟩

/-- Construct an object of `MulGroupWithActionCat` from a group with action. -/
abbrev of (G : Type u) [Group G] [MulGroupWithAction G] : MulGroupWithActionCat.{u} :=
  ⟨G⟩

/-- Carrier coercion of `MulGroupWithActionCat.of G`. -/
@[simp]
theorem coe_of (G : Type u) [Group G] [MulGroupWithAction G] : (of G : Type u) = G := rfl

/-- Morphisms in `MulGroupWithActionCat` wrap `MulGroupWithActionHom`. -/
@[ext]
structure Hom (X Y : MulGroupWithActionCat.{u}) where
  /-- The underlying `MulGroupWithActionHom`. -/
  hom : MulGroupWithActionHom X Y

/-- Category structure on `MulGroupWithActionCat`. -/
instance instCategory : Category MulGroupWithActionCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨MulGroupWithActionHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := Hom.ext (MulGroupWithActionHom.comp_id _)
  comp_id _ := Hom.ext (MulGroupWithActionHom.id_comp _)
  assoc _ _ _ := Hom.ext (MulGroupWithActionHom.comp_assoc _ _ _)

/-- Package a `MulGroupWithActionHom` as a morphism in `MulGroupWithActionCat`. -/
@[expose]
def ofHom {X Y : MulGroupWithActionCat.{u}} (f : MulGroupWithActionHom X Y) : X ⟶ Y :=
  ⟨f⟩

/-- Unwrapping `ofHom` recovers the underlying `MulGroupWithActionHom`. -/
@[simp]
theorem hom_ofHom {X Y : MulGroupWithActionCat.{u}} (f : MulGroupWithActionHom X Y) :
    (ofHom f).hom = f := rfl

/-- Underlying `MulGroupWithActionHom` of an identity morphism. -/
@[simp]
theorem hom_id (X : MulGroupWithActionCat.{u}) :
    (𝟙 X : X ⟶ X).hom = MulGroupWithActionHom.id X := rfl

/-- Underlying `MulGroupWithActionHom` of a composite morphism. -/
@[simp]
theorem hom_comp {X Y Z : MulGroupWithActionCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extensionality for morphisms in `MulGroupWithActionCat`. -/
@[ext]
theorem hom_ext {X Y : MulGroupWithActionCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, f.hom x = g.hom x) : f = g :=
  Hom.ext (MulGroupWithActionHom.ext_fun h)

/-- Convert a `MulGroupWithActionEquiv` into a categorical isomorphism in
`MulGroupWithActionCat`. -/
@[expose]
def isoOfEquiv {X Y : MulGroupWithActionCat.{u}} (e : MulGroupWithActionEquiv X Y) : X ≅ Y where
  hom := ofHom e.toMulGroupWithActionHom
  inv := ofHom (MulGroupWithActionEquiv.symm e).toMulGroupWithActionHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Forgetful functor from `MulGroupWithActionCat` to `GrpCat`. -/
@[expose]
def forgetGrp : MulGroupWithActionCat.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of X
  map f := GrpCat.ofHom f.hom.toMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

end MulGroupWithActionCat

end CategoryTheory

end PaperLib
