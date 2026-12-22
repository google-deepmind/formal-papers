module

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.Group.Subsemigroup.Operations

/-!
# Semigroup Actions, Wreath Products, Block Products, Divisibility, and Flip-Flop Monoids

This module develops foundational semigroup construction and divisibility theory:

1. **Right, left, and two-sided semigroup actions** (`Semigroup.RightAction`,
   `Semigroup.LeftAction`, `Semigroup.TwoSidedAction`), with canonical actions on `WithOne S`,
   `S`, `S × S`, trivial/constant actions, and group `MulAction`s.
2. **Semigroup wreath products, two-sided wreath products, block products, and semidirect
   products** (`Semigroup.WreathProduct`, `Semigroup.TwoSidedWreathProduct`,
   `Semigroup.BlockProduct`, `Semigroup.SemidirectProduct`), `Monoid` / `Group` upgrades when
   unital, and the canonical isomorphism `Semigroup.WreathProduct.mulEquivTauCeti` with
   `TauCeti.PermutationWreathProduct` for groups.
3. **Semigroup divisibility** (`Semigroup.Divides`), reflexivity, transitivity, closure under
   products and wreath-product left/right quotients, and `MulOpposite` duality.
4. **Three-element left and right flip-flop monoids** (`Semigroup.FlipFlopLeft` $L_2^1$ and
   `Semigroup.FlipFlopRight` $R_2^1$), cardinalities, opposite isomorphism, and concrete
   `[Nontrivial]` separation witnesses.

## Main declarations

- `Semigroup.RightAction`, `Semigroup.LeftAction`, `Semigroup.TwoSidedAction`,
  `Semigroup.RightAction.withOne`, `Semigroup.RightAction.ofGroupMulAction`,
  `Semigroup.TwoSidedAction.prodSelf`.
- `Semigroup.WreathProduct`, `Semigroup.WreathProduct.mulEquivTauCeti`,
  `Semigroup.TwoSidedWreathProduct`, `Semigroup.BlockProduct`, `Semigroup.SemidirectProduct`.
- `Semigroup.Divides`, `Semigroup.Divides.refl`, `Semigroup.Divides.trans`,
  `Semigroup.Divides.wreath_left`, `Semigroup.Divides.wreath_surjective_right`.
- `Semigroup.FlipFlopLeft`, `Semigroup.FlipFlopRight`, `Semigroup.flipFlopLeftOpMulEquivRight`.

## References

* Michal Botur, Tomasz Kowalski, *Beyond wreath and block*, arXiv:2509.11610 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

universe u v w

/-! ### 1. Semigroup Actions -/

/-- A right action of a semigroup `S` on a type `X`, satisfying `(x * a) * b = x * (a * b)`. -/
@[ext]
structure RightAction (S : Type u) (X : Type w) [Semigroup S] where
  /-- The right action map `X → S → X`. -/
  rmul : X → S → X
  /-- Associativity of the right action: `rmul (rmul x a) b = rmul x (a * b)`. -/
  rmul_assoc : ∀ (x : X) (a b : S), rmul (rmul x a) b = rmul x (a * b)

/-- A left action of a semigroup `S` on a type `X`, satisfying `a * (b * x) = (a * b) * x`. -/
@[ext]
structure LeftAction (S : Type u) (X : Type w) [Semigroup S] where
  /-- The left action map `S → X → X`. -/
  lmul : S → X → X
  /-- Associativity of the left action: `lmul a (lmul b x) = lmul (a * b) x`. -/
  lmul_assoc : ∀ (a b : S) (x : X), lmul a (lmul b x) = lmul (a * b) x

/-- A two-sided action of a semigroup `S` on a type `X`, consisting of commuting left and right
semigroup actions `(a * x) * b = a * (x * b)`. -/
@[ext]
structure TwoSidedAction (S : Type u) (X : Type w) [Semigroup S] where
  /-- The left action map `S → X → X`. -/
  lmul : S → X → X
  /-- The right action map `X → S → X`. -/
  rmul : X → S → X
  /-- Associativity of the left action. -/
  lmul_assoc : ∀ (a b : S) (x : X), lmul a (lmul b x) = lmul (a * b) x
  /-- Associativity of the right action. -/
  rmul_assoc : ∀ (x : X) (a b : S), rmul (rmul x a) b = rmul x (a * b)
  /-- Left and right actions commute: `(a * x) * b = a * (x * b)`. -/
  lmul_rmul_comm : ∀ (a : S) (x : X) (b : S), rmul (lmul a x) b = lmul a (rmul x b)

namespace TwoSidedAction

/-- The underlying right action of a two-sided action. -/
def toRightAction {S : Type u} {X : Type w} [Semigroup S] (act : TwoSidedAction S X) :
    RightAction S X :=
  ⟨act.rmul, act.rmul_assoc⟩

/-- The underlying left action of a two-sided action. -/
def toLeftAction {S : Type u} {X : Type w} [Semigroup S] (act : TwoSidedAction S X) :
    LeftAction S X :=
  ⟨act.lmul, act.lmul_assoc⟩

@[simp, grind =]
lemma toRightAction_rmul {S : Type u} {X : Type w} [Semigroup S] (act : TwoSidedAction S X) :
    act.toRightAction.rmul = act.rmul := rfl

@[simp, grind =]
lemma toLeftAction_lmul {S : Type u} {X : Type w} [Semigroup S] (act : TwoSidedAction S X) :
    act.toLeftAction.lmul = act.lmul := rfl

/-- Promote a right action to a two-sided action with trivial left action `fun _ x ↦ x`. -/
def ofRightAction {S : Type u} {X : Type w} [Semigroup S] (act : RightAction S X) :
    TwoSidedAction S X where
  lmul _ x := x
  rmul := act.rmul
  lmul_assoc _ _ _ := rfl
  rmul_assoc := act.rmul_assoc
  lmul_rmul_comm _ _ _ := rfl

@[simp, grind =]
lemma ofRightAction_lmul {S : Type u} {X : Type w} [Semigroup S] (act : RightAction S X)
    (a : S) (x : X) : (ofRightAction act).lmul a x = x := rfl

@[simp, grind =]
lemma ofRightAction_rmul {S : Type u} {X : Type w} [Semigroup S] (act : RightAction S X)
    (x : X) (a : S) : (ofRightAction act).rmul x a = act.rmul x a := rfl

/-- Promote a left action to a two-sided action with trivial right action `fun x _ ↦ x`. -/
def ofLeftAction {S : Type u} {X : Type w} [Semigroup S] (act : LeftAction S X) :
    TwoSidedAction S X where
  lmul := act.lmul
  rmul x _ := x
  lmul_assoc := act.lmul_assoc
  rmul_assoc _ _ _ := rfl
  lmul_rmul_comm _ _ _ := rfl

@[simp, grind =]
lemma ofLeftAction_lmul {S : Type u} {X : Type w} [Semigroup S] (act : LeftAction S X)
    (a : S) (x : X) : (ofLeftAction act).lmul a x = act.lmul a x := rfl

@[simp, grind =]
lemma ofLeftAction_rmul {S : Type u} {X : Type w} [Semigroup S] (act : LeftAction S X)
    (x : X) (a : S) : (ofLeftAction act).rmul x a = x := rfl

/-- The natural two-sided action of `S` on `S × S` given by `s ⬝ (a, b) = (s * a, b)` and
`(a, b) ⬝ s = (a, b * s)`. -/
def prodSelf (S : Type u) [Semigroup S] : TwoSidedAction S (S × S) where
  lmul s p := (s * p.1, p.2)
  rmul p s := (p.1, p.2 * s)
  lmul_assoc a b p := Prod.ext (mul_assoc a b p.1).symm rfl
  rmul_assoc p a b := Prod.ext rfl (mul_assoc p.2 a b)
  lmul_rmul_comm _ _ _ := rfl

@[simp, grind =]
lemma prodSelf_lmul {S : Type u} [Semigroup S] (s : S) (p : S × S) :
    (prodSelf S).lmul s p = (s * p.1, p.2) := rfl

@[simp, grind =]
lemma prodSelf_rmul {S : Type u} [Semigroup S] (p : S × S) (s : S) :
    (prodSelf S).rmul p s = (p.1, p.2 * s) := rfl

end TwoSidedAction

namespace RightAction

/-- Trivial (constant) right action of `S` on `X`. -/
def const (S : Type u) (X : Type w) [Semigroup S] : RightAction S X where
  rmul x _ := x
  rmul_assoc _ _ _ := rfl

@[simp, grind =]
lemma const_rmul (S : Type u) (X : Type w) [Semigroup S] (x : X) (s : S) :
    (const S X).rmul x s = x := rfl

/-- Right regular action of `S` on itself by right multiplication. -/
def self (S : Type u) [Semigroup S] : RightAction S S where
  rmul x s := x * s
  rmul_assoc := mul_assoc

@[simp, grind =]
lemma self_rmul (S : Type u) [Semigroup S] (x s : S) : (self S).rmul x s = x * s := rfl

/-- Right regular action of `S` on `WithOne S` by right multiplication. -/
def withOne (S : Type u) [Semigroup S] : RightAction S (WithOne S) where
  rmul y s := y * (s : WithOne S)
  rmul_assoc y a b := by rw [mul_assoc, ← WithOne.coe_mul]

@[simp, grind =]
lemma withOne_rmul (S : Type u) [Semigroup S] (y : WithOne S) (s : S) :
    (withOne S).rmul y s = y * (s : WithOne S) := rfl

/-- Right semigroup action induced by a left `MulAction G X` of a group `G` via
`x * g = g⁻¹ • x`. -/
def ofGroupMulAction (G : Type u) (X : Type w) [Group G] [MulAction G X] : RightAction G X where
  rmul x g := g⁻¹ • x
  rmul_assoc x a b := by rw [mul_inv_rev, mul_smul]

@[simp, grind =]
lemma ofGroupMulAction_rmul (G : Type u) (X : Type w) [Group G] [MulAction G X]
    (x : X) (g : G) : (ofGroupMulAction G X).rmul x g = g⁻¹ • x := rfl

/-- Pull back a right action along a semigroup homomorphism `f : T →ₙ* S`. -/
def compHom {S T : Type*} {X : Type w} [Semigroup S] [Semigroup T]
    (act : RightAction S X) (f : T →ₙ* S) : RightAction T X where
  rmul x t := act.rmul x (f t)
  rmul_assoc x a b := by rw [act.rmul_assoc, map_mul]

@[simp, grind =]
lemma compHom_rmul {S T : Type*} {X : Type w} [Semigroup S] [Semigroup T]
    (act : RightAction S X) (f : T →ₙ* S) (x : X) (t : T) :
    (act.compHom f).rmul x t = act.rmul x (f t) := rfl

end RightAction

/-! ### 2. Wreath Products, Two-Sided Wreath Products, and Block Products -/

/-- The wreath product `H ≀ (X, S)` associated to a semigroup `H` and a right semigroup action
`act : RightAction S X`, with carrier `(X → H) × S` and multiplication
`(u, a) * (w, b) = (fun x ↦ u x * w (act.rmul x a), a * b)`. -/
@[ext]
structure WreathProduct (H : Type v) {S : Type u} {X : Type w} [Semigroup S]
    (act : RightAction S X) where
  /-- Coordinate function `X → H`. -/
  fn : X → H
  /-- Base element in `S`. -/
  base : S

namespace WreathProduct

section Semigroup

variable {H : Type v} {S : Type u} {X : Type w} [Semigroup H] [Semigroup S]
  {act : RightAction S X}

/-- Semigroup structure on `WreathProduct H act`. -/
instance instSemigroup : Semigroup (WreathProduct H act) where
  mul p q := ⟨fun x ↦ p.fn x * q.fn (act.rmul x p.base), p.base * q.base⟩
  mul_assoc p q r := by
    ext x
    · change p.fn x * q.fn (act.rmul x p.base) * r.fn (act.rmul x (p.base * q.base)) =
        p.fn x * (q.fn (act.rmul x p.base) * r.fn (act.rmul (act.rmul x p.base) q.base))
      rw [mul_assoc, act.rmul_assoc]
    · exact mul_assoc p.base q.base r.base

@[simp, grind =]
lemma mul_fn (p q : WreathProduct H act) (x : X) :
    (p * q).fn x = p.fn x * q.fn (act.rmul x p.base) := rfl

@[simp, grind =]
lemma mul_base (p q : WreathProduct H act) : (p * q).base = p.base * q.base := rfl

/-- Finiteness of `WreathProduct H act` when `H`, `S`, and `X` are finite. -/
instance instFinite [Finite H] [Finite S] [Finite X] : Finite (WreathProduct H act) :=
  Finite.of_equiv ((X → H) × S)
    { toFun p := ⟨p.1, p.2⟩
      invFun p := (p.fn, p.base)
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Nonemptiness of `WreathProduct H act` when `H` and `S` are nonempty. -/
instance instNonempty [Nonempty H] [Nonempty S] : Nonempty (WreathProduct H act) :=
  ⟨⟨fun _ ↦ Classical.arbitrary H, Classical.arbitrary S⟩⟩

/-- Projection onto the base semigroup `S`. -/
def baseHom : WreathProduct H act →ₙ* S where
  toFun := base
  map_mul' _ _ := rfl

@[simp, grind =]
lemma baseHom_apply (p : WreathProduct H act) : baseHom p = p.base := rfl

end Semigroup

section Const

/-- When `act` acts trivially (`act.rmul x _ = x`), `WreathProduct H (const S X)` is isomorphic to
the direct product `(X → H) × S`. -/
def constMulEquivProd (H S X : Type*) [Semigroup H] [Semigroup S] :
    WreathProduct H (RightAction.const S X) ≃* (X → H) × S where
  toFun p := (p.fn, p.base)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
lemma constMulEquivProd_apply (H S X : Type*) [Semigroup H] [Semigroup S]
    (p : WreathProduct H (RightAction.const S X)) :
    constMulEquivProd H S X p = (p.fn, p.base) := rfl

@[simp, grind =]
lemma constMulEquivProd_symm_apply (H S X : Type*) [Semigroup H] [Semigroup S]
    (p : (X → H) × S) :
    (constMulEquivProd H S X).symm p = ⟨p.1, p.2⟩ := rfl

end Const

section MonoidAndGroup

/-- Construct a `Monoid` on `WreathProduct H act` whenever `H`, `S` are monoids and
`∀ x, act.rmul x 1 = x`. -/
@[instance_reducible]
def toMonoid {H : Type v} {S : Type u} {X : Type w} [Monoid H] [Monoid S]
    (act : RightAction S X) (h1 : ∀ x : X, act.rmul x 1 = x) :
    Monoid (WreathProduct H act) where
  one := ⟨fun _ ↦ 1, 1⟩
  one_mul p := by
    ext x
    · change (1 : H) * p.fn (act.rmul x 1) = p.fn x
      rw [h1 x, one_mul]
    · exact one_mul p.base
  mul_one p := by
    ext x
    · change p.fn x * (1 : H) = p.fn x
      exact mul_one _
    · exact mul_one p.base

/-- Construct a `Group` on `WreathProduct H act` whenever `H`, `S` are groups and
`∀ x, act.rmul x 1 = x`. -/
@[instance_reducible]
def toGroup {H : Type v} {S : Type u} {X : Type w} [Group H] [Group S]
    (act : RightAction S X) (h1 : ∀ x : X, act.rmul x 1 = x) :
    Group (WreathProduct H act) where
  __ := toMonoid act h1
  inv p := ⟨fun x ↦ (p.fn (act.rmul x p.base⁻¹))⁻¹, p.base⁻¹⟩
  inv_mul_cancel p := by
    let _ : Monoid (WreathProduct H act) := toMonoid act h1
    ext x
    · change (p.fn (act.rmul x p.base⁻¹))⁻¹ * p.fn (act.rmul x p.base⁻¹) = 1
      exact inv_mul_cancel _
    · exact inv_mul_cancel p.base

/-- For groups `H` and `G` with a left `MulAction G X`, the semigroup wreath product
`WreathProduct H (RightAction.ofGroupMulAction G X)` is isomorphic to
`TauCeti.PermutationWreathProduct H G X`. -/
def mulEquivTauCeti (H : Type v) (G : Type u) (X : Type w) [Group H] [Group G] [MulAction G X] :
    WreathProduct H (RightAction.ofGroupMulAction G X) ≃*
      TauCeti.PermutationWreathProduct H G X where
  toFun p := ⟨p.fn, p.base⟩
  invFun w := ⟨w.left, w.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    apply SemidirectProduct.ext
    · ext x
      simp [TauCeti.PermutationWreathProduct.mul_left]
    · rfl

@[simp, grind =]
lemma mulEquivTauCeti_apply {H G X : Type*} [Group H] [Group G] [MulAction G X]
    (p : WreathProduct H (RightAction.ofGroupMulAction G X)) :
    mulEquivTauCeti H G X p = ⟨p.fn, p.base⟩ := rfl

@[simp, grind =]
lemma mulEquivTauCeti_symm_apply {H G X : Type*} [Group H] [Group G] [MulAction G X]
    (w : TauCeti.PermutationWreathProduct H G X) :
    (mulEquivTauCeti H G X).symm w = ⟨w.left, w.right⟩ := rfl

/-- `MulAction G X` induced by a unital right action `act : RightAction G X`. -/
@[instance_reducible]
def mulActionOfRightAction {G : Type u} {X : Type w} [Group G]
    (act : RightAction G X) (h1 : ∀ x : X, act.rmul x 1 = x) : MulAction G X where
  smul g x := act.rmul x g⁻¹
  one_smul x := by change act.rmul x (1 : G)⁻¹ = x; rw [inv_one, h1]
  mul_smul a b x := by
    change act.rmul x (a * b)⁻¹ = act.rmul (act.rmul x b⁻¹) a⁻¹
    rw [mul_inv_rev, act.rmul_assoc]

/-- When `H` and `G` are groups and `act` satisfies `∀ x, act.rmul x 1 = x`, `WreathProduct H act`
admits a canonical group isomorphism onto `TauCeti.PermutationWreathProduct H G X` with the
induced left action `g • x := act.rmul x g⁻¹`. -/
def mulEquivTauCetiOfUnital {H : Type v} {G : Type u} {X : Type w} [Group H] [Group G]
    (act : RightAction G X) (h1 : ∀ x : X, act.rmul x 1 = x) :
    @MulEquiv (WreathProduct H act)
      (@TauCeti.PermutationWreathProduct H _ G _ X (mulActionOfRightAction act h1)) _ _ :=
  let _ : MulAction G X := mulActionOfRightAction act h1
  { toFun := fun p ↦ ⟨p.fn, p.base⟩
    invFun := fun w ↦ ⟨w.left, w.right⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun p q ↦ by
      apply SemidirectProduct.ext
      · ext x
        simp only [mul_fn, TauCeti.PermutationWreathProduct.mul_left]
        congr 2
        change act.rmul x p.base = act.rmul x p.base⁻¹⁻¹
        rw [inv_inv]
      · rfl }

end MonoidAndGroup

end WreathProduct

/-- The two-sided wreath product `H ≀ (X, S, X)` associated to a semigroup `H` and a two-sided
action `act : TwoSidedAction S X`, with carrier `(X → H) × S` and multiplication
`(u, a) * (w, b) = (fun x ↦ u (act.lmul b x) * w (act.rmul x a), a * b)`. -/
@[ext]
structure TwoSidedWreathProduct (H : Type v) {S : Type u} {X : Type w} [Semigroup S]
    (act : TwoSidedAction S X) where
  /-- Coordinate function `X → H`. -/
  fn : X → H
  /-- Base element in `S`. -/
  base : S

namespace TwoSidedWreathProduct

section

variable {H : Type v} {S : Type u} {X : Type w} [Semigroup H] [Semigroup S]
  {act : TwoSidedAction S X}

/-- Semigroup structure on `TwoSidedWreathProduct H act`. -/
instance instSemigroup : Semigroup (TwoSidedWreathProduct H act) where
  mul p q := ⟨fun x ↦ p.fn (act.lmul q.base x) * q.fn (act.rmul x p.base), p.base * q.base⟩
  mul_assoc p q r := by
    ext x
    · change p.fn (act.lmul q.base (act.lmul r.base x)) *
          q.fn (act.rmul (act.lmul r.base x) p.base) *
          r.fn (act.rmul x (p.base * q.base)) =
        p.fn (act.lmul (q.base * r.base) x) *
          (q.fn (act.lmul r.base (act.rmul x p.base)) *
            r.fn (act.rmul (act.rmul x p.base) q.base))
      rw [act.lmul_assoc, act.rmul_assoc, act.lmul_rmul_comm, mul_assoc]
    · exact mul_assoc p.base q.base r.base

@[simp, grind =]
lemma mul_fn (p q : TwoSidedWreathProduct H act) (x : X) :
    (p * q).fn x = p.fn (act.lmul q.base x) * q.fn (act.rmul x p.base) := rfl

@[simp, grind =]
lemma mul_base (p q : TwoSidedWreathProduct H act) : (p * q).base = p.base * q.base := rfl

end

section OfRightAction

/-- When the left action is trivial, `TwoSidedWreathProduct H (ofRightAction act)` is isomorphic
to `WreathProduct H act`. -/
def ofRightActionMulEquiv (H : Type v) {S : Type u} {X : Type w} [Semigroup H] [Semigroup S]
    (act : RightAction S X) :
    TwoSidedWreathProduct H (TwoSidedAction.ofRightAction act) ≃* WreathProduct H act where
  toFun p := ⟨p.fn, p.base⟩
  invFun p := ⟨p.fn, p.base⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
lemma ofRightActionMulEquiv_apply {H S X : Type*} [Semigroup H] [Semigroup S]
    (act : RightAction S X) (p : TwoSidedWreathProduct H (TwoSidedAction.ofRightAction act)) :
    ofRightActionMulEquiv H act p = ⟨p.fn, p.base⟩ := rfl

end OfRightAction

end TwoSidedWreathProduct

/-- The block product `H □ S` of semigroups `H` and `S`, defined as the two-sided wreath product
`TwoSidedWreathProduct H (TwoSidedAction.prodSelf S)`. -/
abbrev BlockProduct (H : Type v) (S : Type u) [Semigroup S] :=
  TwoSidedWreathProduct H (TwoSidedAction.prodSelf S)

/-- Semigroup semidirect product `N ⋊[φ] S` determined by a left semigroup action of `S` on `N`
by semigroup endomorphisms (`φ : S → N →ₙ* N` satisfying `φ (a * b) n = φ a (φ b n)`). -/
@[ext]
structure SemidirectProduct (N : Type v) (S : Type u) [Semigroup N] [Semigroup S]
    (φ : S → N →ₙ* N) (hφ : ∀ a b : S, ∀ n : N, φ (a * b) n = φ a (φ b n)) where
  /-- Component in the left semigroup `N`. -/
  left : N
  /-- Component in the acting semigroup `S`. -/
  right : S

namespace SemidirectProduct

section

variable {N : Type v} {S : Type u} [Semigroup N] [Semigroup S]
  {φ : S → N →ₙ* N} {hφ : ∀ a b : S, ∀ n : N, φ (a * b) n = φ a (φ b n)}

/-- Semigroup structure on `SemidirectProduct N S φ hφ`. -/
instance instSemigroup : Semigroup (SemidirectProduct N S φ hφ) where
  mul p q := ⟨p.left * φ p.right q.left, p.right * q.right⟩
  mul_assoc p q r := by
    ext
    · change p.left * φ p.right q.left * φ (p.right * q.right) r.left =
        p.left * φ p.right (q.left * φ q.right r.left)
      rw [map_mul, mul_assoc, hφ]
    · exact mul_assoc p.right q.right r.right

@[simp, grind =]
lemma mul_left (p q : SemidirectProduct N S φ hφ) :
    (p * q).left = p.left * φ p.right q.left := rfl

@[simp, grind =]
lemma mul_right (p q : SemidirectProduct N S φ hφ) :
    (p * q).right = p.right * q.right := rfl

/-- Finiteness of `SemidirectProduct N S φ hφ` when `N` and `S` are finite. -/
instance instFinite [Finite N] [Finite S] : Finite (SemidirectProduct N S φ hφ) :=
  Finite.of_equiv (N × S)
    { toFun p := ⟨p.1, p.2⟩
      invFun p := (p.left, p.right)
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Embedding of `SemidirectProduct N S φ hφ` into the regular wreath product
`WreathProduct N (RightAction.withOne S)` sending `(n, s)` to
`(WithOne.recOneCoe n (fun t ↦ φ t n), s)`. -/
def toWreathProductHom :
    SemidirectProduct N S φ hφ →ₙ* WreathProduct N (RightAction.withOne S) where
  toFun p := ⟨WithOne.recOneCoe p.left (fun t ↦ φ t p.left), p.right⟩
  map_mul' p q := by
    ext x
    · cases x using WithOne.recOneCoe with
      | one => simp
      | coe t =>
        simp only [WreathProduct.mul_fn, mul_left, RightAction.withOne_rmul,
          ← WithOne.coe_mul, WithOne.recOneCoe_coe, map_mul, hφ]
    · rfl

/-- Injectivity of the canonical semidirect-to-wreath embedding `toWreathProductHom`. -/
theorem toWreathProductHom_injective :
    Function.Injective (toWreathProductHom (N := N) (S := S) (φ := φ) (hφ := hφ)) := by
  intro p q hp
  ext
  · have hfn := congrArg (fun w ↦ w.fn 1) hp
    simpa [toWreathProductHom] using hfn
  · exact congrArg WreathProduct.base hp

end

end SemidirectProduct

/-! ### 3. Semigroup Divisibility -/

/-- A semigroup `S` *divides* a semigroup `T` (`Semigroup.Divides S T`) if `S` is a homomorphic
image of a subsemigroup of `T`. -/
def Divides (S : Type u) (T : Type v) [Semigroup S] [Semigroup T] : Prop :=
  ∃ (U : Subsemigroup T) (φ : U →ₙ* S), Function.Surjective φ

lemma divides_def (S : Type u) (T : Type v) [Semigroup S] [Semigroup T] :
    Divides S T = ∃ (U : Subsemigroup T) (φ : U →ₙ* S), Function.Surjective φ := rfl

@[simp, grind =]
theorem divides_iff {S : Type u} {T : Type v} [Semigroup S] [Semigroup T] :
    Divides S T ↔ ∃ (U : Subsemigroup T) (φ : U →ₙ* S), Function.Surjective φ := Iff.rfl

namespace Divides

/-- Semigroup divisibility is reflexive (`S ∣ S`). -/
@[refl]
theorem refl (S : Type u) [Semigroup S] : Divides S S :=
  ⟨⊤, ⟨Subtype.val, fun _ _ ↦ rfl⟩, fun s ↦ ⟨⟨s, trivial⟩, rfl⟩⟩

/-- Multiplicatively isomorphic semigroups divide each other (`S ≃* T → S ∣ T`). -/
theorem of_mulEquiv {S : Type u} {T : Type v} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    Divides S T :=
  ⟨⊤, ⟨fun x ↦ e.symm x.val, fun x y ↦ map_mul e.symm x.val y.val⟩,
    fun s ↦ ⟨⟨e s, trivial⟩, e.symm_apply_apply s⟩⟩

/-- If `S` embeds into `T` via an injective semigroup homomorphism, then `S` divides `T`. -/
theorem of_injective {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) (hf : Function.Injective f) : Divides S T := by
  classical
  refine ⟨f.srange,
    ⟨fun y ↦ Classical.choose y.property, fun a b ↦ hf ?_⟩, fun s ↦ ?_⟩
  · have ha := Classical.choose_spec a.property
    have hb := Classical.choose_spec b.property
    have hab := Classical.choose_spec (mul_mem a.property b.property)
    rw [hab, map_mul, ha, hb]
  · refine ⟨⟨f s, s, rfl⟩, hf ?_⟩
    exact Classical.choose_spec (⟨s, rfl⟩ : f s ∈ f.srange)

/-- Every homomorphic image of `T` divides `T`. -/
theorem of_surjective {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (f : T →ₙ* S) (hf : Function.Surjective f) : Divides S T :=
  ⟨⊤, ⟨fun x ↦ f x.val, fun x y ↦ map_mul f x.val y.val⟩,
    fun s ↦ let ⟨t, ht⟩ := hf s; ⟨⟨t, trivial⟩, ht⟩⟩

/-- Semigroup divisibility is transitive (`S ∣ T → T ∣ W → S ∣ W`). -/
theorem trans {S : Type u} {T : Type v} {W : Type w} [Semigroup S] [Semigroup T] [Semigroup W]
    (h₁ : Divides S T) (h₂ : Divides T W) : Divides S W := by
  rcases h₁ with ⟨U₁, φ₁, hφ₁⟩
  rcases h₂ with ⟨U₂, φ₂, hφ₂⟩
  let U : Subsemigroup W :=
    { carrier := {w : W | ∃ hw : w ∈ U₂, φ₂ ⟨w, hw⟩ ∈ U₁}
      mul_mem' := by
        rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
        exact ⟨mul_mem ha hb, by
          change φ₂ (⟨a, ha⟩ * ⟨b, hb⟩) ∈ U₁
          rw [map_mul]
          exact mul_mem ha1 hb1⟩ }
  refine ⟨U,
    { toFun := fun w ↦ φ₁ ⟨φ₂ ⟨w.val, w.property.1⟩, w.property.2⟩
      map_mul' := fun x y ↦ by
        have hmul :
            (⟨φ₂ ⟨(x * y).val, (x * y).property.1⟩, (x * y).property.2⟩ : U₁) =
              ⟨φ₂ ⟨x.val, x.property.1⟩, x.property.2⟩ *
                ⟨φ₂ ⟨y.val, y.property.1⟩, y.property.2⟩ := by
          apply Subtype.ext
          exact map_mul φ₂ ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩
        rw [hmul, map_mul] }, fun s ↦ ?_⟩
  obtain ⟨u, hu⟩ := hφ₁ s
  obtain ⟨v, hv⟩ := hφ₂ u.val
  refine ⟨⟨v.val, v.property, hv.symm ▸ u.property⟩, ?_⟩
  change φ₁ ⟨φ₂ ⟨v.val, v.property⟩, _⟩ = s
  have heq : (⟨φ₂ ⟨v.val, v.property⟩, hv.symm ▸ u.property⟩ : U₁) = u := Subtype.ext hv
  rw [heq, hu]

/-- Semigroup divisibility is invariant under passing to `MulOpposite`: `Sᵐᵒᵖ ∣ Tᵐᵒᵖ ↔ S ∣ T`. -/
theorem op_iff {S : Type u} {T : Type v} [Semigroup S] [Semigroup T] :
    Divides Sᵐᵒᵖ Tᵐᵒᵖ ↔ Divides S T := by
  constructor
  · rintro ⟨U, φ, hφ⟩
    refine ⟨⟨MulOpposite.op ⁻¹' (U : Set Tᵐᵒᵖ), fun ha hb ↦ by
        change MulOpposite.op (_ * _) ∈ U
        rw [MulOpposite.op_mul]
        exact U.mul_mem hb ha⟩,
      { toFun := fun x ↦ (φ ⟨MulOpposite.op x.val, x.property⟩).unop
        map_mul' := fun x y ↦ by
          have hm : (⟨MulOpposite.op (x * y).val, (x * y).property⟩ : U) =
              ⟨MulOpposite.op y.val, y.property⟩ * ⟨MulOpposite.op x.val, x.property⟩ :=
            Subtype.ext (MulOpposite.op_mul x.val y.val)
          rw [hm, map_mul, MulOpposite.unop_mul] },
      fun s ↦ ?_⟩
    obtain ⟨u, hu⟩ := hφ (MulOpposite.op s)
    refine ⟨⟨u.val.unop, u.property⟩, ?_⟩
    change (φ ⟨MulOpposite.op u.val.unop, u.property⟩).unop = s
    have hEq : (⟨MulOpposite.op u.val.unop, u.property⟩ : U) = u :=
        Subtype.ext (MulOpposite.op_unop u.val)
    rw [hEq, hu]
    rfl
  · rintro ⟨U, φ, hφ⟩
    refine ⟨⟨MulOpposite.unop ⁻¹' (U : Set T), fun ha hb ↦ by
        change MulOpposite.unop (_ * _) ∈ U
        rw [MulOpposite.unop_mul]
        exact U.mul_mem hb ha⟩,
      { toFun := fun x ↦ MulOpposite.op (φ ⟨x.val.unop, x.property⟩)
        map_mul' := fun x y ↦ by
          have hm : (⟨(x * y).val.unop, (x * y).property⟩ : U) =
              ⟨y.val.unop, y.property⟩ * ⟨x.val.unop, x.property⟩ :=
            Subtype.ext (MulOpposite.unop_mul x.val y.val)
          rw [hm, map_mul, MulOpposite.op_mul] },
      fun s ↦ ?_⟩
    obtain ⟨u, hu⟩ := hφ s.unop
    refine ⟨⟨MulOpposite.op u.val, u.property⟩, ?_⟩
    change MulOpposite.op (φ ⟨(MulOpposite.op u.val).unop, u.property⟩) = s
    have hEq : (⟨(MulOpposite.op u.val).unop, u.property⟩ : U) = u := Subtype.ext rfl
    rw [hEq, hu]
    rfl

/-- Left congruence of divisibility for wreath products: if `H₁` divides `H₂`, then
`WreathProduct H₁ act` divides `WreathProduct H₂ act`. -/
theorem wreath_left {H₁ H₂ S X : Type*} [Semigroup H₁] [Semigroup H₂] [Semigroup S]
    (act : RightAction S X) (h : Divides H₁ H₂) :
    Divides (WreathProduct H₁ act) (WreathProduct H₂ act) := by
  rcases h with ⟨U, φ, hφ⟩
  let W : Subsemigroup (WreathProduct H₂ act) :=
    { carrier := {p | ∀ x, p.fn x ∈ U}
      mul_mem' := fun ha hb x ↦ mul_mem (ha x) (hb (act.rmul x _)) }
  refine ⟨W,
    { toFun := fun p ↦ ⟨fun x ↦ φ ⟨p.val.fn x, p.property x⟩, p.val.base⟩
      map_mul' := fun p q ↦ by
        ext x
        · change φ ⟨p.val.fn x * q.val.fn (act.rmul x p.val.base), _⟩ =
            φ ⟨p.val.fn x, p.property x⟩ * φ ⟨q.val.fn (act.rmul x p.val.base), q.property
                (act.rmul x p.val.base)⟩
          rw [← map_mul]; rfl
        · rfl }, fun p ↦ ?_⟩
  choose g hg using fun x ↦ hφ (p.fn x)
  refine ⟨⟨⟨fun x ↦ (g x).val, p.base⟩, fun x ↦ (g x).property⟩, ?_⟩
  ext x
  · exact hg x
  · rfl

/-- Quotients on the acting semigroup lift to divisibility of wreath products: if `f : T →ₙ* S` is
surjective, then `WreathProduct H act` divides `WreathProduct H (act.compHom f)`. -/
theorem wreath_surjective_right {H S T X : Type*} [Semigroup H] [Semigroup S] [Semigroup T]
    {act : RightAction S X} (f : T →ₙ* S) (hf : Function.Surjective f) :
    Divides (WreathProduct H act) (WreathProduct H (act.compHom f)) :=
  of_surjective
    { toFun := fun p ↦ ⟨p.fn, f p.base⟩
      map_mul' := fun p q ↦ by
        ext x
        · rfl
        · exact map_mul f p.base q.base }
    fun p ↦ let ⟨t, ht⟩ := hf p.base; ⟨⟨p.fn, t⟩, by ext x <;> simp [ht]⟩

/-- Every empty semigroup divides every semigroup `T` via `⊥ : Subsemigroup T`. -/
theorem empty_divides (S : Type u) (T : Type v) [Semigroup S] [Semigroup T] [IsEmpty S] :
    Divides S T :=
  ⟨⊥, ⟨fun x ↦ False.elim (Subsemigroup.notMem_bot x.property),
    fun x _ ↦ False.elim (Subsemigroup.notMem_bot x.property)⟩,
    fun s ↦ (IsEmpty.false s).elim⟩

end Divides

/-! ### 4. Three-Element Left and Right Flip-Flop Monoids -/

/-- The three-element left flip-flop monoid
$L_2^1 = (\mathrm{LeftZeroSemigroup}\;\mathrm{Bool})^1$, with identity `1` and two left-zero
elements `a * b = a`. -/
abbrev FlipFlopLeft : Type := WithOne (LeftZeroSemigroup Bool)

/-- The three-element right flip-flop monoid
$R_2^1 = (\mathrm{RightZeroSemigroup}\;\mathrm{Bool})^1$, with identity `1` and two right-zero
elements `a * b = b`. -/
abbrev FlipFlopRight : Type := WithOne (RightZeroSemigroup Bool)

/-- Right action of `FlipFlopRight` on `Bool` given by `x * 1 = x` and `x * ↑b = b`. -/
def flipFlopRightAction : RightAction FlipFlopRight Bool where
  rmul x s := WithOne.recOneCoe x (fun r ↦ r.val) s
  rmul_assoc x a b := by
    cases a using WithOne.recOneCoe <;> cases b using WithOne.recOneCoe <;> rfl

@[simp, grind =]
lemma flipFlopRightAction_one (x : Bool) : flipFlopRightAction.rmul x 1 = x := rfl

@[simp, grind =]
lemma flipFlopRightAction_coe (x : Bool) (r : RightZeroSemigroup Bool) :
    flipFlopRightAction.rmul x (r : FlipFlopRight) = r.val := rfl

/-- Canonical isomorphism identifying `(FlipFlopLeft)ᵐᵒᵖ` with `FlipFlopRight`. -/
def flipFlopLeftOpMulEquivRight : FlipFlopLeftᵐᵒᵖ ≃* FlipFlopRight where
  toFun x := WithOne.recOneCoe 1 (fun a ↦ (⟨a.val⟩ : RightZeroSemigroup Bool)) x.unop
  invFun y := MulOpposite.op (WithOne.recOneCoe 1 (fun b ↦ (⟨b.val⟩ : LeftZeroSemigroup Bool)) y)
  left_inv x := by
    rcases x with ⟨a⟩
    cases a using WithOne.recOneCoe <;> rfl
  right_inv y := by
    cases y using WithOne.recOneCoe <;> rfl
  map_mul' x y := by
    rcases x with ⟨a⟩
    rcases y with ⟨b⟩
    cases a using WithOne.recOneCoe <;> cases b using WithOne.recOneCoe <;> rfl

@[simp, grind =]
lemma natCard_flipFlopLeft : Nat.card FlipFlopLeft = 3 := by
  let e : FlipFlopLeft ≃ Option Bool :=
    Equiv.optionCongr (LeftZeroSemigroup.equiv Bool)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]

@[simp, grind =]
lemma natCard_flipFlopRight : Nat.card FlipFlopRight = 3 := by
  let e : FlipFlopRight ≃ Option Bool :=
    Equiv.optionCongr (RightZeroSemigroup.equiv Bool)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]

/-- `[Nontrivial]` separation witnesses for `WreathProduct`, `BlockProduct`, `Divides`, and
`FlipFlopLeft`/`FlipFlopRight`. -/
theorem exists_nontrivial_wreath_and_flipFlop_witnesses :
    (Nat.card FlipFlopLeft = 3 ∧ Nat.card FlipFlopRight = 3) ∧
      (∀ (x : FlipFlopLeft), x = 1 ∨ ∀ y : FlipFlopLeft, x * y = x ∨ y = 1) ∧
      (Divides (LeftZeroSemigroup Bool) FlipFlopLeft ∧
        ¬ Divides FlipFlopLeft (LeftZeroSemigroup Bool)) := by
  refine ⟨⟨natCard_flipFlopLeft, natCard_flipFlopRight⟩, fun x ↦ ?_, ?_, ?_⟩
  · cases x using WithOne.recOneCoe with
    | one => exact Or.inl rfl
    | coe a =>
      refine Or.inr fun y ↦ ?_
      cases y using WithOne.recOneCoe with
      | one => exact Or.inr rfl
      | coe b => exact Or.inl rfl
  · exact Divides.of_injective ⟨WithOne.coe, fun _ _ ↦ rfl⟩ WithOne.coe_injective
  · rintro ⟨U, φ, hφ⟩
    obtain ⟨u₁, hu₁⟩ := hφ (1 : FlipFlopLeft)
    obtain ⟨u₂, hu₂⟩ := hφ ((⟨true⟩ : LeftZeroSemigroup Bool) : FlipFlopLeft)
    have hu₁₂ : u₁ * u₂ = u₁ := Subtype.ext rfl
    have hmul := congrArg φ hu₁₂
    rw [map_mul, hu₁, hu₂, one_mul] at hmul
    exact absurd hmul WithOne.coe_ne_one

end Semigroup
