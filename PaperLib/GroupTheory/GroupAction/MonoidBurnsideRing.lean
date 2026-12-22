module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.RingTheory.GrothendieckRing

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# The Monoid Burnside Ring, Restriction, and Fixed-Point Mark Homomorphisms

This module develops bundled $G$-equivariant bijections (`PaperLib.MulActionEquiv`), the small
commutative semiring `PaperLib.MonoidBurnsideRing.FiniteGSetIso G` of $G$-equivariant isomorphism
classes of finite $G$-sets for an arbitrary monoid $G$, its Grothendieck ring completion
`PaperLib.MonoidBurnsideRing G`, contravariant restriction ring homomorphisms along monoid
homomorphisms $f : G \to* K$, and submonoid/subgroup fixed-point mark homomorphisms together with
the total ghost ring homomorphism $\Phi_G : B(G) \to+* \prod_{H \le G} \mathbb{Z}$.

## Main definitions

- `PaperLib.MulActionEquiv` (`X ≃[G] Y`): bundled $G$-equivariant bijections between types with
  $G$-actions, equipped with `EquivLike` and `MulActionHomClass` instances and constructors `refl`,
  `symm`, `trans`, `sumCongr`, `prodCongr`, and `fixedPointsEquiv`.
- `PaperLib.MonoidBurnsideRing.FiniteGSetIso`: small commutative semiring of $G$-equivariant
  isomorphism classes of finite $G$-sets for any `[Monoid G]` under disjoint union and Cartesian
  product, with universal map `PaperLib.MonoidBurnsideRing.FiniteGSetIso.liftHom`.
- `PaperLib.MonoidBurnsideRing`: the Burnside ring $B(G)$ of any `[Monoid G]`, defined as the
  Grothendieck ring completion of `PaperLib.MonoidBurnsideRing.FiniteGSetIso G`, with universal
  property `PaperLib.MonoidBurnsideRing.liftRingHom`.
- `PaperLib.MonoidBurnsideRing.of` and `PaperLib.MonoidBurnsideRing.ofAction`: universe-polymorphic
  Burnside class maps sending a finite $G$-set $X$ (or an object of `Action FintypeCat G`) to
  $[X] \in B(G)$.
- `PaperLib.MonoidBurnsideRing.res`: contravariant restriction ring homomorphism
  $B(K) \to+* B(G)$ along $f : G \to* K$.
- `PaperLib.MonoidBurnsideRing.markSubmonoidHom`, `PaperLib.MonoidBurnsideRing.markHom`, and
  `PaperLib.MonoidBurnsideRing.ghostMap`: submonoid and subgroup fixed-point mark ring
  homomorphisms $\Phi_S, \Phi_H : B(G) \to+* \mathbb{Z}$ and the total ghost ring homomorphism
  $\Phi_G : B(G) \to+* \prod_{H \le G} \mathbb{Z}$.

## Main results

- `PaperLib.MonoidBurnsideRing.sub_mul_sub_of`: explicit difference product rule in $B(G)$.
- `PaperLib.MonoidBurnsideRing.res_of`, `PaperLib.MonoidBurnsideRing.res_id`, and
  `PaperLib.MonoidBurnsideRing.res_comp`: evaluation and contravariant functoriality of
  restriction.
- `PaperLib.MonoidBurnsideRing.markSubmonoidHom_of`, `PaperLib.MonoidBurnsideRing.markHom_of`,
  `PaperLib.MonoidBurnsideRing.markSubmonoidHom_res`, and
  `PaperLib.MonoidBurnsideRing.markHom_res`: evaluation of fixed-point marks on generators and
  compatibility with restriction.

## Notation

- `X ≃[G] Y`: bundled $G$-equivariant bijections `PaperLib.MulActionEquiv G X Y`, scoped in
  `PaperLib.MulActionEquiv`.

## References

- Tammo tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, De Gruyter, 1987,
  DOI:10.1515/9783110858372.
- Andreas Dress, *A characterisation of solvable groups*, Mathematische Zeitschrift 110 (1969),
  213–217, DOI:10.1007/bf01110213.
- Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer, 1977, DOI:10.1007/978-1-4684-9458-7.
-/

public section

open CategoryTheory

universe u v w w'

namespace PaperLib

/-! ### Equivariant Bijections of `G`-Sets -/

section MulActionEquiv

/-- A bundled $G$-equivariant bijection $e : X \xrightarrow{\sim} Y$ between types carrying scalar
actions of $G$, satisfying $e(g \cdot x) = g \cdot e(x)$ for all $g \in G$ and $x \in X$. -/
structure MulActionEquiv (G : Type*) (X : Type*) (Y : Type*) [SMul G X] [SMul G Y]
    extends X ≃ Y, X →[G] Y

/-- Reinterpret a bundled equivariant bijection as a plain bijection. -/
add_decl_doc PaperLib.MulActionEquiv.toEquiv

/-- Reinterpret a bundled equivariant bijection as an equivariant map. -/
add_decl_doc PaperLib.MulActionEquiv.toMulActionHom

namespace MulActionEquiv

/-- Scoped notation `X ≃[G] Y` for bundled $G$-equivariant bijections
`PaperLib.MulActionEquiv G X Y`. -/
scoped[PaperLib.MulActionEquiv] notation:25 X " ≃[" G:25 "] " Y:0 =>
  PaperLib.MulActionEquiv G X Y

section SMul

variable {G : Type*} {X : Type*} {Y : Type*} {Z : Type*} [SMul G X] [SMul G Y] [SMul G Z]

/-- Equivariant bijections implement `EquivLike`. -/
instance instEquivLike : EquivLike (X ≃[G] Y) X Y where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by cases f; cases g; congr; exact Equiv.ext (congrFun h₁)

/-- Equivariant bijections satisfy `MulActionHomClass`. -/
instance instMulActionHomClass : MulActionHomClass (X ≃[G] Y) G X Y where
  map_smulₛₗ f := f.map_smul'

/-- Coercing `e.toEquiv` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toEquiv (e : X ≃[G] Y) : ⇑e.toEquiv = ⇑e := (rfl)

/-- Coercing `e.toMulActionHom` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toMulActionHom (e : X ≃[G] Y) : ⇑e.toMulActionHom = ⇑e := (rfl)

/-- Applying `e.toEquiv` to `x` equals `e x`. -/
@[simp, grind =] theorem apply_eq_toEquiv (e : X ≃[G] Y) (x : X) : e.toEquiv x = e x := (rfl)

/-- Two $G$-equivariant bijections are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : X ≃[G] Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Two $G$-equivariant bijections are equal if and only if they agree pointwise. -/
add_decl_doc PaperLib.MulActionEquiv.ext_iff

variable (G X) in
/-- The identity $G$-equivariant bijection on $X$. -/
@[refl]
protected def refl : X ≃[G] X where
  __ := Equiv.refl X
  map_smul' _ _ := rfl

variable (G X) in
/-- Definitional characterization of the identity $G$-equivariant bijection `refl G X`. -/
theorem refl_def :
    MulActionEquiv.refl G X = { __ := Equiv.refl X, map_smul' := fun _ _ ↦ rfl } := (rfl)

/-- Applying `MulActionEquiv.refl G X` to `x` returns `x`. -/
@[simp, grind =] theorem refl_apply (x : X) : MulActionEquiv.refl G X x = x := (rfl)

/-- The inverse of a $G$-equivariant bijection is $G$-equivariant. -/
@[symm]
protected def symm (e : X ≃[G] Y) : Y ≃[G] X where
  __ := e.toEquiv.symm
  map_smul' g y := e.toEquiv.injective <|
    (e.toEquiv.apply_symm_apply (g • y)).trans
      ((e.map_smul' g (e.toEquiv.symm y)).trans
        (congrArg (g • ·) (e.toEquiv.apply_symm_apply y))).symm

/-- `e.symm` is a left inverse to `e`. -/
@[simp, grind =] theorem symm_apply_apply (e : X ≃[G] Y) (x : X) :
    MulActionEquiv.symm e (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- `e.symm` is a right inverse to `e`. -/
@[simp, grind =] theorem apply_symm_apply (e : X ≃[G] Y) (y : Y) :
    e (MulActionEquiv.symm e y) = y :=
  e.toEquiv.apply_symm_apply y

/-- The underlying bijection of `MulActionEquiv.symm e` is `e.toEquiv.symm`. -/
@[simp, grind =] theorem toEquiv_symm (e : X ≃[G] Y) :
    (MulActionEquiv.symm e).toEquiv = e.toEquiv.symm := (rfl)

/-- Inverting a $G$-equivariant bijection twice recovers the original bijection. -/
@[simp, grind =] theorem symm_symm (e : X ≃[G] Y) :
    MulActionEquiv.symm (MulActionEquiv.symm e) = e :=
  ext fun _ ↦ rfl

/-- Composition of $G$-equivariant bijections. -/
@[trans]
protected def trans (e₁ : X ≃[G] Y) (e₂ : Y ≃[G] Z) : X ≃[G] Z where
  __ := e₁.toEquiv.trans e₂.toEquiv
  map_smul' g x := by
    change e₂ (e₁ (g • x)) = g • e₂ (e₁ x)
    rw [map_smul, map_smul]

/-- Applying `MulActionEquiv.trans e₁ e₂` evaluates `e₁` followed by `e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : X ≃[G] Y) (e₂ : Y ≃[G] Z) (x : X) :
    MulActionEquiv.trans e₁ e₂ x = e₂ (e₁ x) := (rfl)

/-- Precomposing with `MulActionEquiv.refl G X` leaves `e` unchanged. -/
@[simp, grind =] theorem refl_trans (e : X ≃[G] Y) :
    MulActionEquiv.trans (MulActionEquiv.refl G X) e = e :=
  ext fun _ ↦ rfl

/-- Postcomposing with `MulActionEquiv.refl G Y` leaves `e` unchanged. -/
@[simp, grind =] theorem trans_refl (e : X ≃[G] Y) :
    MulActionEquiv.trans e (MulActionEquiv.refl G Y) = e :=
  ext fun _ ↦ rfl

/-- Disjoint union of two $G$-equivariant bijections. -/
def sumCongr {X₁ Y₁ X₂ Y₂ : Type*} [SMul G X₁] [SMul G Y₁] [SMul G X₂] [SMul G Y₂]
    (e₁ : X₁ ≃[G] Y₁) (e₂ : X₂ ≃[G] Y₂) : (X₁ ⊕ X₂) ≃[G] (Y₁ ⊕ Y₂) where
  __ := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_smul' g x := by cases x <;> simp [map_smul]

/-- `sumCongr e₁ e₂` acts on the left summand `.inl x` by `e₁`. -/
@[simp, grind =]
theorem sumCongr_inl {X₁ Y₁ X₂ Y₂ : Type*} [SMul G X₁] [SMul G Y₁] [SMul G X₂] [SMul G Y₂]
    (e₁ : X₁ ≃[G] Y₁) (e₂ : X₂ ≃[G] Y₂) (x : X₁) : sumCongr e₁ e₂ (.inl x) = .inl (e₁ x) := (rfl)

/-- `sumCongr e₁ e₂` acts on the right summand `.inr x` by `e₂`. -/
@[simp, grind =]
theorem sumCongr_inr {X₁ Y₁ X₂ Y₂ : Type*} [SMul G X₁] [SMul G Y₁] [SMul G X₂] [SMul G Y₂]
    (e₁ : X₁ ≃[G] Y₁) (e₂ : X₂ ≃[G] Y₂) (x : X₂) : sumCongr e₁ e₂ (.inr x) = .inr (e₂ x) := (rfl)

/-- Cartesian product of two $G$-equivariant bijections. -/
def prodCongr {X₁ Y₁ X₂ Y₂ : Type*} [SMul G X₁] [SMul G Y₁] [SMul G X₂] [SMul G Y₂]
    (e₁ : X₁ ≃[G] Y₁) (e₂ : X₂ ≃[G] Y₂) : (X₁ × X₂) ≃[G] (Y₁ × Y₂) where
  __ := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_smul' g x := Prod.ext (map_smul e₁ g x.1) (map_smul e₂ g x.2)

/-- `prodCongr e₁ e₂` acts componentwise on pairs `(x.1, x.2)`. -/
@[simp, grind =]
theorem prodCongr_apply {X₁ Y₁ X₂ Y₂ : Type*} [SMul G X₁] [SMul G Y₁] [SMul G X₂] [SMul G Y₂]
    (e₁ : X₁ ≃[G] Y₁) (e₂ : X₂ ≃[G] Y₂) (x : X₁ × X₂) :
    prodCongr e₁ e₂ x = (e₁ x.1, e₂ x.2) := (rfl)

end SMul
section Monoid

variable {G : Type*} [Monoid G] {X : Type*} {Y : Type*} [MulAction G X] [MulAction G Y]

/-- A $G$-equivariant bijection restricts to a bijection between $S$-fixed-point subsets for any
submonoid $S \le G$. -/
def fixedPointsEquiv (S : Submonoid G) (e : X ≃[G] Y) :
    MulAction.fixedPoints S X ≃ MulAction.fixedPoints S Y where
  toFun x := ⟨e x.val, e.toMulActionHom.map_mem_fixedPoints x.property⟩
  invFun y := ⟨MulActionEquiv.symm e y.val,
    (MulActionEquiv.symm e).toMulActionHom.map_mem_fixedPoints y.property⟩
  left_inv x := Subtype.ext (symm_apply_apply e x.val)
  right_inv y := Subtype.ext (apply_symm_apply e y.val)

/-- The underlying value of `fixedPointsEquiv S e x` in `Y` is `e x`. -/
@[simp, grind =]
theorem coe_fixedPointsEquiv (S : Submonoid G) (e : X ≃[G] Y) (x : MulAction.fixedPoints S X) :
    (fixedPointsEquiv S e x : Y) = e x := (rfl)

/-- The underlying value of `(fixedPointsEquiv S e).symm y` in `X` is `e.symm y`. -/
@[simp, grind =] theorem coe_fixedPointsEquiv_symm (S : Submonoid G) (e : X ≃[G] Y)
    (y : MulAction.fixedPoints S Y) :
    ((fixedPointsEquiv S e).symm y : X) = MulActionEquiv.symm e y := (rfl)

end Monoid
end MulActionEquiv
end MulActionEquiv

open scoped PaperLib.MulActionEquiv

namespace MonoidBurnsideRing

/-! ### The Small Semiring of Finite `G`-Set Isomorphism Classes -/

section FiniteGSetIso

private def endCongr {α β : Type*} (e : α ≃ β) : Function.End α →* Function.End β where
  toFun f y := e (f (e.symm y))
  map_one' := funext fun y ↦ e.apply_symm_apply y
  map_mul' f g := funext fun y ↦ by
    change e (f (g (e.symm y))) = e (f (e.symm (e (g (e.symm y)))))
    rw [e.symm_apply_apply]

private lemma endCongr_apply {α β : Type*} (e : α ≃ β) (f : Function.End α) (y : β) :
    endCongr e f y = e (f (e.symm y)) := rfl

private lemma toEndHom_apply {G : Type*} [Monoid G] {X : Type*} [MulAction G X] (g : G) (x : X) :
    MulAction.toEndHom (M := G) (α := X) g x = g • x := rfl

private def sumEndMap {α β : Type*} :
    Function.End α × Function.End β →* Function.End (α ⊕ β) where
  toFun fg := fun | .inl a => .inl (fg.1 a) | .inr b => .inr (fg.2 b)
  map_one' := funext fun x ↦ by cases x <;> rfl
  map_mul' _ _ := funext fun x ↦ by cases x <;> rfl

private def prodEndMap {α β : Type*} :
    Function.End α × Function.End β →* Function.End (α × β) where
  toFun fg p := (fg.1 p.1, fg.2 p.2)
  map_one' := funext fun _ ↦ rfl
  map_mul' _ _ := funext fun _ ↦ rfl

private def sumEndHom {G : Type v} [Monoid G] {m n : ℕ}
    (α : G →* Function.End (Fin m)) (β : G →* Function.End (Fin n)) :
    G →* Function.End (Fin (m + n)) :=
  (endCongr finSumFinEquiv).comp (sumEndMap.comp (α.prod β))

@[simp] private lemma sumEndHom_castAdd {G : Type v} [Monoid G] {m n : ℕ}
    (α : G →* Function.End (Fin m)) (β : G →* Function.End (Fin n)) (g : G) (a : Fin m) :
    sumEndHom α β g (Fin.castAdd n a) = Fin.castAdd n (α g a) := by
  change finSumFinEquiv (sumEndMap (α g, β g) (finSumFinEquiv.symm (finSumFinEquiv (.inl a)))) =
    finSumFinEquiv (.inl (α g a))
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] private lemma sumEndHom_natAdd {G : Type v} [Monoid G] {m n : ℕ}
    (α : G →* Function.End (Fin m)) (β : G →* Function.End (Fin n)) (g : G) (b : Fin n) :
    sumEndHom α β g (Fin.natAdd m b) = Fin.natAdd m (β g b) := by
  change finSumFinEquiv (sumEndMap (α g, β g) (finSumFinEquiv.symm (finSumFinEquiv (.inr b)))) =
    finSumFinEquiv (.inr (β g b))
  rw [Equiv.symm_apply_apply]
  rfl

private def prodEndHom {G : Type v} [Monoid G] {m n : ℕ}
    (α : G →* Function.End (Fin m)) (β : G →* Function.End (Fin n)) :
    G →* Function.End (Fin (m * n)) :=
  (endCongr finProdFinEquiv).comp (prodEndMap.comp (α.prod β))

@[simp] private lemma prodEndHom_mk {G : Type v} [Monoid G] {m n : ℕ}
    (α : G →* Function.End (Fin m)) (β : G →* Function.End (Fin n)) (g : G) (a : Fin m)
    (b : Fin n) :
    prodEndHom α β g (finProdFinEquiv (a, b)) = finProdFinEquiv (α g a, β g b) := by
  change finProdFinEquiv (prodEndMap (α g, β g)
    (finProdFinEquiv.symm (finProdFinEquiv (a, b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private abbrev FinActionCode (G : Type v) [Monoid G] : Type v :=
  Σ n : ℕ, G →* Function.End (Fin n)

private def finActionSetoid (G : Type v) [Monoid G] : Setoid (FinActionCode G) where
  r a b := ∃ e : Fin a.1 ≃ Fin b.1, ∀ (g : G) (x : Fin a.1), e (a.2 g x) = b.2 g (e x)
  iseqv :=
    { refl := fun _ ↦ ⟨Equiv.refl _, fun _ _ ↦ rfl⟩
      symm := fun ⟨e, he⟩ ↦ ⟨e.symm, fun g y ↦ e.injective <| by
        rw [e.apply_symm_apply, he, e.apply_symm_apply]⟩
      trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁.trans e₂, fun g x ↦ by simp [h₁, h₂]⟩ }

private local instance instRawZero (G : Type v) [Monoid G] : Zero (Quotient (finActionSetoid G)) :=
  ⟨Quotient.mk (finActionSetoid G) ⟨0, (1 : G →* Function.End (Fin 0))⟩⟩

private local instance instRawOne (G : Type v) [Monoid G] : One (Quotient (finActionSetoid G)) :=
  ⟨Quotient.mk (finActionSetoid G) ⟨1, (1 : G →* Function.End (Fin 1))⟩⟩

private local instance instRawAdd (G : Type v) [Monoid G] : Add (Quotient (finActionSetoid G)) where
  add := Quotient.map₂ (fun a b ↦ ⟨a.1 + b.1, sumEndHom a.2 b.2⟩)
    fun ⟨_, α₁⟩ ⟨_, α₂⟩ ⟨e₁, h₁⟩ ⟨_, β₁⟩ ⟨_, β₂⟩ ⟨e₂, h₂⟩ ↦
      ⟨finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans finSumFinEquiv), fun g x ↦ by
        obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective x <;> [simp [h₁ g a]; simp [h₂ g b]]⟩

private local instance instRawMul (G : Type v) [Monoid G] : Mul (Quotient (finActionSetoid G)) where
  mul := Quotient.map₂ (fun a b ↦ ⟨a.1 * b.1, prodEndHom a.2 b.2⟩)
    fun ⟨_, α₁⟩ ⟨_, α₂⟩ ⟨e₁, h₁⟩ ⟨_, β₁⟩ ⟨_, β₂⟩ ⟨e₂, h₂⟩ ↦
      ⟨finProdFinEquiv.symm.trans ((e₁.prodCongr e₂).trans finProdFinEquiv), fun g x ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
        simp [h₁ g a, h₂ g b]⟩

private lemma raw_add_comm {G : Type v} [Monoid G] (x y : Quotient (finActionSetoid G)) :
    x + y = y + x :=
  Quotient.inductionOn₂ x y fun ⟨m, _⟩ ⟨n, _⟩ ↦ Quotient.sound
    ⟨finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv),
      fun _ z ↦ by obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective z <;> simp⟩

private lemma raw_zero_add {G : Type v} [Monoid G] (x : Quotient (finActionSetoid G)) :
    0 + x = x :=
  Quotient.inductionOn x fun ⟨n, α⟩ ↦ Quotient.sound
    ⟨finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin n)), fun g z ↦ by
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective z
      · exact Fin.elim0 i
      · have hj : finSumFinEquiv (Sum.inr j : Fin 0 ⊕ Fin n) = Fin.natAdd 0 j := rfl
        have hcast : ∀ x : Fin n,
            (finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin n))) (Fin.natAdd 0 x) = x := by
          intro x
          change (Equiv.emptySum (Fin 0) (Fin n))
            (finSumFinEquiv.symm (finSumFinEquiv (.inr x))) = x
          rw [Equiv.symm_apply_apply]
          rfl
        rw [hj, sumEndHom_natAdd, hcast, hcast]⟩

private lemma raw_mul_comm {G : Type v} [Monoid G] (x y : Quotient (finActionSetoid G)) :
    x * y = y * x :=
  Quotient.inductionOn₂ x y fun ⟨m, _⟩ ⟨n, _⟩ ↦ Quotient.sound
    ⟨finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv),
      fun _ z ↦ by obtain ⟨⟨_, _⟩, rfl⟩ := finProdFinEquiv.surjective z; simp⟩

private lemma raw_one_mul {G : Type v} [Monoid G] (x : Quotient (finActionSetoid G)) :
    1 * x = x :=
  Quotient.inductionOn x fun ⟨n, _⟩ ↦ Quotient.sound
    ⟨finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin n) (Fin 1)), fun _ z ↦ by
      obtain ⟨⟨_, _⟩, rfl⟩ := finProdFinEquiv.surjective z
      simp [Function.End.one_def]⟩

private lemma raw_zero_mul {G : Type v} [Monoid G] (x : Quotient (finActionSetoid G)) :
    0 * x = 0 := Quotient.inductionOn x fun ⟨_, _⟩ ↦ Quotient.sound
  ⟨{ toFun := fun z ↦ Fin.elim0 (finProdFinEquiv.symm z).1, invFun := Fin.elim0
     left_inv := fun z ↦ Fin.elim0 (finProdFinEquiv.symm z).1, right_inv := fun i ↦ Fin.elim0 i },
    fun _ z ↦ Fin.elim0 (finProdFinEquiv.symm z).1⟩

private lemma raw_left_distrib {G : Type v} [Monoid G] (x y z : Quotient (finActionSetoid G)) :
    x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun ⟨l, _⟩ ⟨m, _⟩ ⟨n, _⟩ ↦ Quotient.sound <| by
    let eL : Fin (l * (m + n)) ≃ Fin l × (Fin m ⊕ Fin n) :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)
    let eR : Fin (l * m + l * n) ≃ (Fin l × Fin m) ⊕ (Fin l × Fin n) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)
    refine ⟨eL.trans ((Equiv.prodSumDistrib (Fin l) (Fin m) (Fin n)).trans eR.symm), fun _ u ↦ ?_⟩
    obtain ⟨⟨_, _ | _⟩, rfl⟩ := eL.symm.surjective u <;> simp [eL, eR]

private local instance instRawCommSemiring (G : Type v) [Monoid G] :
    CommSemiring (Quotient (finActionSetoid G)) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun ⟨l, _⟩ ⟨m, _⟩ ⟨n, _⟩ ↦ Quotient.sound <| by
    let eL : Fin ((l + m) + n) ≃ (Fin l ⊕ Fin m) ⊕ Fin n :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
    let eR : Fin (l + (m + n)) ≃ Fin l ⊕ (Fin m ⊕ Fin n) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
    refine ⟨eL.trans ((Equiv.sumAssoc (Fin l) (Fin m) (Fin n)).trans eR.symm), fun _ u ↦ ?_⟩
    obtain ⟨(_ | _) | _, rfl⟩ := eL.symm.surjective u <;> simp [eL, eR]
  zero_add := raw_zero_add
  add_zero x := (raw_add_comm x 0).trans (raw_zero_add x)
  add_comm := raw_add_comm
  nsmul := nsmulRec
  left_distrib := raw_left_distrib
  right_distrib x y z := by
    rw [raw_mul_comm (x + y) z, raw_left_distrib, raw_mul_comm z x, raw_mul_comm z y]
  zero_mul := raw_zero_mul
  mul_zero x := (raw_mul_comm x 0).trans (raw_zero_mul x)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun ⟨l, _⟩ ⟨m, _⟩ ⟨n, _⟩ ↦ Quotient.sound <| by
    let eL : Fin ((l * m) * n) ≃ (Fin l × Fin m) × Fin n :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    let eR : Fin (l * (m * n)) ≃ Fin l × (Fin m × Fin n) :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
    refine ⟨eL.trans ((Equiv.prodAssoc (Fin l) (Fin m) (Fin n)).trans eR.symm), fun _ u ↦ ?_⟩
    obtain ⟨⟨⟨_, _⟩, _⟩, rfl⟩ := eL.symm.surjective u
    simp [eL, eR]
  one_mul := raw_one_mul
  mul_one x := (raw_mul_comm x 1).trans (raw_one_mul x)
  mul_comm := raw_mul_comm

private def rawResHom {G : Type v} {K : Type*} [Monoid G] [Monoid K] (f : G →* K) :
    Quotient (finActionSetoid K) →+* Quotient (finActionSetoid G) where
  toFun := Quotient.map (fun a ↦ ⟨a.1, a.2.comp f⟩) fun _ _ ⟨e, he⟩ ↦ ⟨e, fun g x ↦ he (f g) x⟩
  map_zero' := rfl; map_one' := rfl
  map_add' x y := Quotient.inductionOn₂ x y fun _ _ ↦ rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ ↦ rfl

/-- Lift a finite action code `α : G →* Function.End (Fin n)` to a `MulAction` on
`ULift.{w} (Fin n)`. -/
@[instance_reducible]
private def uliftCodeAction {G : Type v} [Monoid G] {n : ℕ} (α : G →* Function.End (Fin n)) :
    MulAction G (ULift.{w} (Fin n)) where
  smul g x := ULift.up (α g x.down)
  one_smul x := congrArg ULift.up (congrFun α.map_one x.down)
  mul_smul g h x := congrArg ULift.up (congrFun (α.map_mul g h) x.down)

/-- The small type $\mathcal{A}_+(G)$ of $G$-equivariant isomorphism classes of finite $G$-sets for
an arbitrary monoid $G$. -/
def FiniteGSetIso (G : Type v) [Monoid G] : Type v :=
  Quotient (finActionSetoid G)

namespace FiniteGSetIso

variable {G : Type v} [Monoid G]

/-- Disjoint union and Cartesian product make `MonoidBurnsideRing.FiniteGSetIso G` a commutative
semiring. -/
@[no_expose] noncomputable instance instCommSemiring : CommSemiring (FiniteGSetIso G) :=
  inferInstanceAs (CommSemiring (Quotient (finActionSetoid G)))

private noncomputable def rawRingEquiv : FiniteGSetIso G ≃+* Quotient (finActionSetoid G) :=
  RingEquiv.refl _

/-- Form the isomorphism class of a finite $G$-action `α : G →* Function.End (Fin n)`. -/
noncomputable def mk {n : ℕ} (α : G →* Function.End (Fin n)) : FiniteGSetIso G :=
  rawRingEquiv.symm (Quotient.mk (finActionSetoid G) ⟨n, α⟩)

/-- Two finite $G$-action codes define the same class in `FiniteGSetIso G` if and only if they are
intertwined by a bijection `Fin m ≃ Fin n`. -/
theorem mk_eq_mk_iff {m n : ℕ} {α : G →* Function.End (Fin m)} {β : G →* Function.End (Fin n)} :
    mk α = mk β ↔ ∃ e : Fin m ≃ Fin n, ∀ (g : G) (x : Fin m), e (α g x) = β g (e x) :=
  Quotient.eq

/-- Definitional characterization of `0 : FiniteGSetIso G` as the class of the empty $G$-set. -/
theorem zero_def : (0 : FiniteGSetIso G) = mk (1 : G →* Function.End (Fin 0)) := (rfl)

/-- Definitional characterization of `1 : FiniteGSetIso G` as the class of the trivial one-point
$G$-set. -/
theorem one_def : (1 : FiniteGSetIso G) = mk (1 : G →* Function.End (Fin 1)) := (rfl)

private lemma mk_add_mk {m n : ℕ} (α : G →* Function.End (Fin m))
    (β : G →* Function.End (Fin n)) : mk α + mk β = mk (sumEndHom α β) := rfl

private lemma mk_mul_mk {m n : ℕ} (α : G →* Function.End (Fin m))
    (β : G →* Function.End (Fin n)) : mk α * mk β = mk (prodEndHom α β) := rfl

variable (G) in
/-- Universe-polymorphic isomorphism class of any finite $G$-set $X$ in `FiniteGSetIso G`. -/
noncomputable def ofType (X : Type w) [MulAction G X] [Finite X] : FiniteGSetIso G :=
  mk ((endCongr (Finite.equivFin X)).comp (MulAction.toEndHom (M := G) (α := X)))

private lemma ofType_eq_mk_of_equiv {X : Type w} [MulAction G X] [Finite X] {n : ℕ}
    (e : X ≃ Fin n) :
    ofType G X = mk ((endCongr e).comp (MulAction.toEndHom (M := G) (α := X))) :=
  mk_eq_mk_iff.mpr ⟨(Finite.equivFin X).symm.trans e, fun g i ↦ by
    simp [endCongr_apply, toEndHom_apply]⟩

/-- Equivariantly isomorphic finite $G$-sets define equal classes in `FiniteGSetIso G`. -/
theorem ofType_congr {X : Type w} {Y : Type w'} [MulAction G X] [Finite X]
    [MulAction G Y] [Finite Y] (e : X ≃[G] Y) :
    ofType G X = ofType G Y :=
  mk_eq_mk_iff.mpr ⟨(Finite.equivFin X).symm.trans (e.toEquiv.trans (Finite.equivFin Y)),
    fun g i ↦ by simp [endCongr_apply, toEndHom_apply, map_smul]⟩

/-- Two finite $G$-sets define equal classes in `FiniteGSetIso G` if and only if they are
$G$-equivariantly isomorphic. -/
@[simp, grind =] theorem ofType_eq_ofType_iff {X : Type w} {Y : Type w'} [MulAction G X] [Finite X]
    [MulAction G Y] [Finite Y] :
    ofType G X = ofType G Y ↔ Nonempty (X ≃[G] Y) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ ofType_congr e⟩
  obtain ⟨e, he⟩ := mk_eq_mk_iff.mp h
  refine ⟨{ toEquiv := (Finite.equivFin X).trans (e.trans (Finite.equivFin Y).symm)
            map_smul' := fun g x ↦ ?_ }⟩
  have hx := he g (Finite.equivFin X x)
  simp only [MonoidHom.comp_apply, endCongr_apply, toEndHom_apply, Equiv.symm_apply_apply] at hx
  simpa using congrArg (Finite.equivFin Y).symm hx

/-- Any empty $G$-set represents `0` in `FiniteGSetIso G`. -/
@[simp, grind =] theorem ofType_isEmpty (X : Type w) [MulAction G X] [IsEmpty X] :
    ofType G X = 0 := by
  rw [ofType_eq_mk_of_equiv (Equiv.equivOfIsEmpty X (Fin 0)), zero_def]
  exact congrArg mk (MonoidHom.ext fun _ ↦ funext fun i ↦ Fin.elim0 i)

/-- Any nonempty subsingleton $G$-set represents `1` in `FiniteGSetIso G`. -/
theorem ofType_subsingleton_eq_one (X : Type w) [MulAction G X] [Subsingleton X] [Nonempty X] :
    ofType G X = 1 := by
  have : Unique X := uniqueOfSubsingleton (Classical.arbitrary X)
  rw [ofType_eq_mk_of_equiv (Equiv.ofUnique X (Fin 1)), one_def]
  exact congrArg mk (MonoidHom.ext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _)

/-- Disjoint union of finite $G$-sets maps to addition in `FiniteGSetIso G`. -/
@[simp, grind =] theorem ofType_sum (X : Type w) (Y : Type w') [MulAction G X] [Finite X]
    [MulAction G Y] [Finite Y] :
    ofType G (X ⊕ Y) = ofType G X + ofType G Y := by
  let eX := Finite.equivFin X
  let eY := Finite.equivFin Y
  rw [ofType_eq_mk_of_equiv eX, ofType_eq_mk_of_equiv eY, mk_add_mk,
    ofType_eq_mk_of_equiv ((Equiv.sumCongr eX eY).trans finSumFinEquiv)]
  refine congrArg mk (MonoidHom.ext fun g ↦ funext fun z ↦ ?_)
  obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective z
  cases w <;> simp [endCongr_apply, toEndHom_apply]

/-- Cartesian product of finite $G$-sets maps to multiplication in `FiniteGSetIso G`. -/
@[simp, grind =] theorem ofType_prod (X : Type w) (Y : Type w') [MulAction G X] [Finite X]
    [MulAction G Y] [Finite Y] :
    ofType G (X × Y) = ofType G X * ofType G Y := by
  let eX := Finite.equivFin X
  let eY := Finite.equivFin Y
  rw [ofType_eq_mk_of_equiv eX, ofType_eq_mk_of_equiv eY, mk_mul_mk,
    ofType_eq_mk_of_equiv ((Equiv.prodCongr eX eY).trans finProdFinEquiv)]
  refine congrArg mk (MonoidHom.ext fun g ↦ funext fun z ↦ ?_)
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp [endCongr_apply, toEndHom_apply]

private lemma mk_eq_ofType_ulift {n : ℕ} (α : G →* Function.End (Fin n)) :
    @ofType G _ (ULift.{w} (Fin n)) (uliftCodeAction α) inferInstance = mk α := by
  let _ : MulAction G (ULift.{w} (Fin n)) := uliftCodeAction α
  rw [ofType_eq_mk_of_equiv Equiv.ulift]
  exact congrArg mk (MonoidHom.ext fun _ ↦ funext fun _ ↦ rfl)

/-- Every element of `FiniteGSetIso G` is realized by a finite $G$-set in any chosen universe
$w$. -/
theorem exists_eq_ofType (c : FiniteGSetIso G) :
    ∃ (X : Type w) (_ : MulAction G X) (_ : Finite X), c = ofType G X := by
  obtain ⟨⟨n, α⟩, hα⟩ := Quotient.exists_rep (rawRingEquiv c)
  have hc : c = mk α := rawRingEquiv.injective (by simpa [mk] using hα.symm)
  exact ⟨ULift.{w} (Fin n), uliftCodeAction α, inferInstance,
    hc.trans (mk_eq_ofType_ulift.{v, w} α).symm⟩

/-- Construct a semiring homomorphism `FiniteGSetIso G →+* R` from an assignment `obj` on finite
$G$-sets in universe $u$ that respects $G$-equivariant bijections, empty sets, singletons,
disjoint unions, and Cartesian products. -/
noncomputable def liftHom {R : Type*} [NonAssocSemiring R]
    (obj : ∀ (X : Type u) [MulAction G X] [Finite X], R)
    (h_congr : ∀ (X Y : Type u) [MulAction G X] [Finite X] [MulAction G Y] [Finite Y],
      (X ≃[G] Y) → obj X = obj Y)
    (h_empty : ∀ (X : Type u) [MulAction G X] [IsEmpty X], obj X = 0)
    (h_one : ∀ (X : Type u) [MulAction G X] [Unique X], obj X = 1)
    (h_sum : ∀ (X Y : Type u) [MulAction G X] [Finite X] [MulAction G Y] [Finite Y],
      obj (X ⊕ Y) = obj X + obj Y)
    (h_prod : ∀ (X Y : Type u) [MulAction G X] [Finite X] [MulAction G Y] [Finite Y],
      obj (X × Y) = obj X * obj Y) :
    FiniteGSetIso G →+* R :=
  ({ toFun := Quotient.lift
        (fun a ↦ @obj (ULift.{u} (Fin a.1)) (uliftCodeAction a.2) inferInstance)
        fun a b ⟨e, he⟩ ↦ by
          let _ : MulAction G (ULift.{u} (Fin a.1)) := uliftCodeAction a.2
          let _ : MulAction G (ULift.{u} (Fin b.1)) := uliftCodeAction b.2
          exact h_congr _ _
            { toEquiv := Equiv.ulift.trans (e.trans Equiv.ulift.symm)
              map_smul' := fun g ⟨x⟩ ↦ congrArg ULift.up (he g x) }
     map_zero' := by
       let _ : MulAction G (ULift.{u} (Fin 0)) := uliftCodeAction (1 : G →* Function.End (Fin 0))
       exact h_empty (ULift.{u} (Fin 0))
     map_one' := by
       let _ : MulAction G (ULift.{u} (Fin 1)) := uliftCodeAction (1 : G →* Function.End (Fin 1))
       exact h_one (ULift.{u} (Fin 1))
     map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun ⟨m, α⟩ ⟨n, β⟩ ↦ by
       let _ : MulAction G (ULift.{u} (Fin m)) := uliftCodeAction α
       let _ : MulAction G (ULift.{u} (Fin n)) := uliftCodeAction β
       let _ : MulAction G (ULift.{u} (Fin (m + n))) := uliftCodeAction (sumEndHom α β)
       have eSum : (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin n)) ≃[G] ULift.{u} (Fin (m + n)) :=
         { toEquiv := (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
             (finSumFinEquiv.trans Equiv.ulift.symm)
           map_smul' := fun g z ↦ by
             rcases z with ⟨⟨a⟩⟩ | ⟨⟨b⟩⟩
             · exact congrArg ULift.up (sumEndHom_castAdd α β g a).symm
             · exact congrArg ULift.up (sumEndHom_natAdd α β g b).symm }
       exact (h_congr _ _ eSum).symm.trans (h_sum _ _)
     map_mul' := fun x y ↦ Quotient.inductionOn₂ x y fun ⟨m, α⟩ ⟨n, β⟩ ↦ by
       let _ : MulAction G (ULift.{u} (Fin m)) := uliftCodeAction α
       let _ : MulAction G (ULift.{u} (Fin n)) := uliftCodeAction β
       let _ : MulAction G (ULift.{u} (Fin (m * n))) := uliftCodeAction (prodEndHom α β)
       have eProd : (ULift.{u} (Fin m) × ULift.{u} (Fin n)) ≃[G] ULift.{u} (Fin (m * n)) :=
         { toEquiv := (Equiv.prodCongr Equiv.ulift Equiv.ulift).trans
             (finProdFinEquiv.trans Equiv.ulift.symm)
           map_smul' := fun g ⟨⟨a⟩, ⟨b⟩⟩ ↦
             congrArg ULift.up (prodEndHom_mk α β g a b).symm }
       exact (h_congr _ _ eProd).symm.trans (h_prod _ _) } :
    Quotient (finActionSetoid G) →+* R).comp rawRingEquiv.toRingHom

/-- Evaluating `liftHom` on `ofType G X` recovers `obj X`. -/
@[simp, grind =] theorem liftHom_ofType {R : Type*} [NonAssocSemiring R]
    (obj : ∀ (X : Type u) [MulAction G X] [Finite X], R)
    (h_congr : ∀ (X Y : Type u) [MulAction G X] [Finite X] [MulAction G Y] [Finite Y],
      (X ≃[G] Y) → obj X = obj Y)
    (h_empty : ∀ (X : Type u) [MulAction G X] [IsEmpty X], obj X = 0)
    (h_one : ∀ (X : Type u) [MulAction G X] [Unique X], obj X = 1)
    (h_sum : ∀ (X Y : Type u) [MulAction G X] [Finite X] [MulAction G Y] [Finite Y],
      obj (X ⊕ Y) = obj X + obj Y)
    (h_prod : ∀ (X Y : Type u) [MulAction G X] [Finite X] [MulAction G Y] [Finite Y],
      obj (X × Y) = obj X * obj Y)
    (X : Type u) [MulAction G X] [Finite X] :
    liftHom obj h_congr h_empty h_one h_sum h_prod (ofType G X) = obj X := by
  rw [ofType_eq_mk_of_equiv (Finite.equivFin X)]
  let α := (endCongr (Finite.equivFin X)).comp (MulAction.toEndHom (M := G) (α := X))
  let _ : MulAction G (ULift.{u} (Fin (Nat.card X))) := uliftCodeAction α
  have eUX : ULift.{u} (Fin (Nat.card X)) ≃[G] X :=
    { toEquiv := Equiv.ulift.trans (Finite.equivFin X).symm
      map_smul' := fun g ⟨i⟩ ↦ by
        change (Finite.equivFin X).symm (α g i) = g • (Finite.equivFin X).symm i
        simp [α, endCongr_apply, toEndHom_apply] }
  exact h_congr _ _ eUX

/-- Restriction semiring homomorphism $\mathcal{A}_+(K) \to+* \mathcal{A}_+(G)$ along
$f : G \to* K$. -/
noncomputable def resHom {K : Type*} [Monoid K] (f : G →* K) :
    FiniteGSetIso K →+* FiniteGSetIso G :=
  rawRingEquiv.symm.toRingHom.comp ((rawResHom f).comp rawRingEquiv.toRingHom)

/-- Restriction `resHom f` precomposes the action code `α` with `f`. -/
@[simp, grind =]
theorem resHom_mk {K : Type*} [Monoid K] (f : G →* K) {n : ℕ} (α : K →* Function.End (Fin n)) :
    resHom f (mk α) = mk (α.comp f) := (rfl)

/-- Restriction `resHom f` sends `ofType K Y` to the class of `Y` with the pulled-back $G$-action
`MulAction.compHom Y f`. -/
theorem resHom_ofType {K : Type*} [Monoid K] (f : G →* K) (Y : Type w) [MulAction K Y]
    [Finite Y] :
    resHom f (ofType K Y) = @ofType G _ Y (MulAction.compHom Y f) inferInstance := by
  let _ : MulAction G Y := MulAction.compHom Y f
  rw [ofType_eq_mk_of_equiv (Finite.equivFin Y), resHom_mk,
    ofType_eq_mk_of_equiv (Finite.equivFin Y)]
  rfl

variable (G) in
/-- Fixed-point counting semiring homomorphism $\mathcal{A}_+(G) \to+* \mathbb{N}$ for a submonoid
$S \le G$. -/
noncomputable def fixedCardHom (S : Submonoid G) : FiniteGSetIso G →+* ℕ :=
  liftHom.{0}
    (fun X _ _ ↦ Nat.card (MulAction.fixedPoints S X))
    (fun _ _ _ _ _ _ e ↦ Nat.card_congr (MulActionEquiv.fixedPointsEquiv S e))
    (fun _ _ _ ↦ Nat.card_of_isEmpty)
    (fun X _ _ ↦ by
      have _ : Unique (MulAction.fixedPoints S X) :=
        { default := ⟨default, fun _ ↦ Subsingleton.elim _ _⟩
          uniq := fun _ ↦ Subsingleton.elim _ _ }
      exact Nat.card_unique)
    (fun X Y _ _ _ _ ↦ by
      have eFix : MulAction.fixedPoints S (X ⊕ Y) ≃
          MulAction.fixedPoints S X ⊕ MulAction.fixedPoints S Y :=
        Equiv.subtypeSum.trans <| Equiv.sumCongr
          (Equiv.subtypeEquivRight fun _ ↦ by simp [MulAction.mem_fixedPoints, Submonoid.smul_def])
          (Equiv.subtypeEquivRight fun _ ↦ by simp [MulAction.mem_fixedPoints, Submonoid.smul_def])
      rw [Nat.card_congr eFix, Nat.card_sum])
    (fun X Y _ _ _ _ ↦ by
      have eFix : MulAction.fixedPoints S (X × Y) ≃
          MulAction.fixedPoints S X × MulAction.fixedPoints S Y :=
        { toFun := fun z ↦ ⟨⟨z.val.1, fun s ↦ congrArg Prod.fst (z.property s)⟩,
            ⟨z.val.2, fun s ↦ congrArg Prod.snd (z.property s)⟩⟩
          invFun := fun z ↦ ⟨(z.1.val, z.2.val), fun s ↦ Prod.ext (z.1.property s) (z.2.property s)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eFix, Nat.card_prod])

/-- Evaluating `fixedCardHom G S` on `ofType G X` counts the $S$-fixed points of `X`. -/
@[simp, grind =]
theorem fixedCardHom_ofType (S : Submonoid G) (X : Type w) [MulAction G X] [Finite X] :
    fixedCardHom G S (ofType G X) = Nat.card (MulAction.fixedPoints S X) := by
  let α := (endCongr (Finite.equivFin X)).comp (MulAction.toEndHom (M := G) (α := X))
  let _ : MulAction G (Fin (Nat.card X)) := MulAction.compHom (Fin (Nat.card X)) α
  have eG : X ≃[G] Fin (Nat.card X) :=
    ⟨Finite.equivFin X, fun g x ↦ by
      simp [MulAction.compHom_smul_def, α, endCongr_apply, toEndHom_apply]⟩
  rw [ofType_congr eG, fixedCardHom]
  rw [liftHom_ofType (R := ℕ)]
  exact (Nat.card_congr (MulActionEquiv.fixedPointsEquiv S eG)).symm

end FiniteGSetIso
end FiniteGSetIso
end MonoidBurnsideRing

/-! ### The Monoid Burnside Ring, Universal Property, Restriction, and Marks -/

/-- The **Burnside ring** $B(G)$ of a monoid $G$: the additive Grothendieck group completion of the
commutative semiring `MonoidBurnsideRing.FiniteGSetIso G` of isomorphism classes of finite $G$-sets,
equipped with its induced commutative ring structure. -/
def MonoidBurnsideRing (G : Type v) [Monoid G] : Type v :=
  Algebra.GrothendieckAddGroup (MonoidBurnsideRing.FiniteGSetIso G)

namespace MonoidBurnsideRing

section Monoid

variable {G : Type v} [Monoid G]

/-- Commutative ring structure on `MonoidBurnsideRing G` extending disjoint union and Cartesian
product of finite $G$-sets. -/
noncomputable instance instCommRing : CommRing (MonoidBurnsideRing G) :=
  inferInstanceAs (CommRing (Algebra.GrothendieckAddGroup (FiniteGSetIso G)))

variable (G) in
/-- Canonical ring isomorphism between `MonoidBurnsideRing G` and the Grothendieck ring of
`FiniteGSetIso G`. -/
noncomputable def equivGrothendieck :
    MonoidBurnsideRing G ≃+* Algebra.GrothendieckAddGroup (FiniteGSetIso G) :=
  RingEquiv.refl _

/-- Canonical semiring homomorphism from `FiniteGSetIso G` into `MonoidBurnsideRing G`. -/
noncomputable def ofIsoClass : FiniteGSetIso G →+* MonoidBurnsideRing G :=
  (equivGrothendieck G).symm.toRingHom.comp Algebra.GrothendieckAddGroup.ofRingHom

/-- Definitional formula for `ofIsoClass` as the composite of `GrothendieckAddGroup.ofRingHom`
and `(equivGrothendieck G).symm`. -/
theorem ofIsoClass_def :
    (ofIsoClass : FiniteGSetIso G →+* MonoidBurnsideRing G) =
      (equivGrothendieck G).symm.toRingHom.comp Algebra.GrothendieckAddGroup.ofRingHom := (rfl)

/-- Transporting `ofIsoClass c` along `equivGrothendieck G` gives `GrothendieckAddGroup.of c`. -/
theorem equivGrothendieck_ofIsoClass (c : FiniteGSetIso G) :
    equivGrothendieck G (ofIsoClass c) = Algebra.GrothendieckAddGroup.of c :=
  Algebra.GrothendieckAddGroup.ofRingHom_apply c

/-- Universal property of `MonoidBurnsideRing`: semiring homomorphisms out of `FiniteGSetIso G`
into any possibly non-associative ring `R` correspond bijectively to ring homomorphisms
`MonoidBurnsideRing G →+* R`. -/
noncomputable def liftRingHom {R : Type*} [NonAssocRing R] :
    (FiniteGSetIso G →+* R) ≃ (MonoidBurnsideRing G →+* R) where
  toFun f := (Algebra.GrothendieckAddGroup.liftRingHom f).comp (equivGrothendieck G).toRingHom
  invFun F := F.comp ofIsoClass
  left_inv f := RingHom.ext fun c ↦ by
    change Algebra.GrothendieckAddGroup.liftRingHom f (equivGrothendieck G (ofIsoClass c)) = f c
    rw [equivGrothendieck_ofIsoClass, Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
  right_inv F := RingHom.ext fun x ↦ by
    obtain ⟨a, b, hab⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of (equivGrothendieck G x)
    have hx : x = ofIsoClass a - ofIsoClass b := (equivGrothendieck G).injective <| by
      rw [map_sub, equivGrothendieck_ofIsoClass, equivGrothendieck_ofIsoClass, hab]
    change Algebra.GrothendieckAddGroup.liftRingHom (F.comp ofIsoClass) (equivGrothendieck G x) =
      F x
    rw [hx, map_sub, map_sub, map_sub, equivGrothendieck_ofIsoClass, equivGrothendieck_ofIsoClass,
      Algebra.GrothendieckAddGroup.liftRingHom_apply_of,
      Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
    rfl

/-- Evaluating `liftRingHom f` on `ofIsoClass c` returns `f c`. -/
@[simp, grind =]
theorem liftRingHom_ofIsoClass {R : Type*} [NonAssocRing R] (f : FiniteGSetIso G →+* R)
    (c : FiniteGSetIso G) : liftRingHom f (ofIsoClass c) = f c := by
  change Algebra.GrothendieckAddGroup.liftRingHom f (equivGrothendieck G (ofIsoClass c)) = f c
  rw [equivGrothendieck_ofIsoClass, Algebra.GrothendieckAddGroup.liftRingHom_apply_of]

/-- The inverse of `liftRingHom` restricts a ring homomorphism along `ofIsoClass`. -/
@[simp, grind =]
theorem liftRingHom_symm_apply {R : Type*} [NonAssocRing R] (F : MonoidBurnsideRing G →+* R) :
    liftRingHom.symm F = F.comp ofIsoClass := (rfl)

variable (G) in
/-- Canonical class $[X] \in B(G)$ of a finite $G$-set $X$ in an arbitrary universe. -/
noncomputable def of (X : Type w) [MulAction G X] [Finite X] : MonoidBurnsideRing G :=
  ofIsoClass (FiniteGSetIso.ofType G X)

variable (G) in
/-- Definitional formula `of G X = ofIsoClass (FiniteGSetIso.ofType G X)`. -/
theorem of_def (X : Type w) [MulAction G X] [Finite X] :
    of G X = ofIsoClass (FiniteGSetIso.ofType G X) := (rfl)

/-- Evaluating `liftRingHom f` on `of G X` returns `f (FiniteGSetIso.ofType G X)`. -/
@[simp, grind =] theorem liftRingHom_of {R : Type*} [NonAssocRing R] (f : FiniteGSetIso G →+* R)
    (X : Type w) [MulAction G X] [Finite X] :
    liftRingHom f (of G X) = f (FiniteGSetIso.ofType G X) :=
  liftRingHom_ofIsoClass f _

/-- Canonical class $[A] \in B(G)$ of a categorical finite $G$-set `A : Action FintypeCat G`. -/
noncomputable def ofAction (A : Action FintypeCat.{w} G) : MonoidBurnsideRing G := of G A.V

/-- Definitional formula `ofAction A = of G A.V`. -/
theorem ofAction_def (A : Action FintypeCat.{w} G) : ofAction A = of G A.V := (rfl)

/-- Isomorphic objects in `Action FintypeCat G` define equal classes in `MonoidBurnsideRing G`. -/
theorem ofAction_congr {A B : Action FintypeCat.{w} G} (e : A ≅ B) :
    ofAction A = ofAction B := by
  rw [ofAction_def, ofAction_def, of_def, of_def]
  exact congrArg ofIsoClass <| FiniteGSetIso.ofType_congr
    { toFun := fun x ↦ e.hom.hom x
      invFun := fun y ↦ e.inv.hom y
      left_inv := ConcreteCategory.congr_hom (Action.hom_inv_hom e)
      right_inv := ConcreteCategory.congr_hom (Action.inv_hom_hom e)
      map_smul' := fun g ↦ ConcreteCategory.congr_hom (e.hom.comm g) }

/-- Equivariantly isomorphic finite $G$-sets define equal classes in `MonoidBurnsideRing G`. -/
theorem of_congr {X : Type w} {Y : Type w'} [MulAction G X] [Finite X]
    [MulAction G Y] [Finite Y] (e : X ≃[G] Y) :
    of G X = of G Y := by rw [of_def, of_def, FiniteGSetIso.ofType_congr e]

/-- Any empty $G$-set represents `0` in `MonoidBurnsideRing G`. -/
@[simp, grind =] theorem of_isEmpty (X : Type w) [MulAction G X] [IsEmpty X] :
    of G X = 0 := by rw [of_def, FiniteGSetIso.ofType_isEmpty, map_zero]

/-- Any nonempty subsingleton $G$-set represents the multiplicative identity $1 \in B(G)$. -/
theorem of_subsingleton_eq_one (X : Type w) [MulAction G X] [Subsingleton X] [Nonempty X] :
    of G X = 1 := by rw [of_def, FiniteGSetIso.ofType_subsingleton_eq_one, map_one]

/-- The one-point $G$-set `PUnit` represents `1` in `MonoidBurnsideRing G`. -/
@[simp, grind =] theorem of_punit : of G PUnit.{w + 1} = 1 :=
  of_subsingleton_eq_one PUnit.{w + 1}

/-- Disjoint union of finite $G$-sets maps to addition in `MonoidBurnsideRing G`. -/
@[simp, grind =] theorem of_sum (X : Type w) (Y : Type w') [MulAction G X] [Finite X]
    [MulAction G Y] [Finite Y] :
    of G (X ⊕ Y) = of G X + of G Y := by
  rw [of_def, of_def, of_def, FiniteGSetIso.ofType_sum, map_add]

/-- Cartesian product of finite $G$-sets maps to multiplication in `MonoidBurnsideRing G`. -/
@[simp, grind =] theorem of_prod (X : Type w) (Y : Type w') [MulAction G X] [Finite X]
    [MulAction G Y] [Finite Y] :
    of G (X × Y) = of G X * of G Y := by
  rw [of_def, of_def, of_def, FiniteGSetIso.ofType_prod, map_mul]

/-- Additivity of `MonoidBurnsideRing.of` over finite indexed disjoint unions with fiberwise
$G$-action. -/
theorem of_sigma {ι : Type*} [Fintype ι] (X : ι → Type w) [∀ i, MulAction G (X i)]
    [∀ i, Finite (X i)] :
    of G (Σ i, X i) = ∑ i, of G (X i) := by
  revert X
  refine Fintype.induction_empty_option
    (P := fun ι _ ↦ ∀ (X : ι → Type w) [∀ i, MulAction G (X i)] [∀ i, Finite (X i)],
      of G (Σ i, X i) = ∑ i, of G (X i)) ?_ ?_ ?_ ι
  · intro α β _ e ih X _ _
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [← of_congr ⟨Equiv.sigmaCongrLeft e, fun _ _ ↦ rfl⟩, ih, ← e.sum_comp]
  · intro X _ _
    simp
  · intro α _ ih X _ _
    have eOpt : (Σ i : Option α, X i) ≃[G] X none ⊕ (Σ i : α, X (some i)) :=
      { toFun := fun | ⟨none, x⟩ => .inl x | ⟨some i, x⟩ => .inr ⟨i, x⟩
        invFun := fun | .inl x => ⟨none, x⟩ | .inr ⟨i, x⟩ => ⟨some i, x⟩
        left_inv := by rintro ⟨_ | i, x⟩ <;> rfl
        right_inv := by rintro (x | ⟨i, x⟩) <;> rfl
        map_smul' := by rintro g ⟨_ | i, x⟩ <;> rfl }
    rw [of_congr eOpt, of_sum, ih, Fintype.sum_option]

/-- Every element of `MonoidBurnsideRing G` is a formal difference $[X] - [Y]$ of two finite
$G$-sets in any chosen universe $w$. -/
theorem exists_eq_of_sub_of (x : MonoidBurnsideRing G) :
    ∃ (X Y : Type w) (_ : MulAction G X) (_ : Finite X) (_ : MulAction G Y) (_ : Finite Y),
      x = of G X - of G Y := by
  obtain ⟨a, b, hab⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of (equivGrothendieck G x)
  obtain ⟨X, hMX, hFX, rfl⟩ := FiniteGSetIso.exists_eq_ofType.{v, w} a
  obtain ⟨Y, hMY, hFY, rfl⟩ := FiniteGSetIso.exists_eq_ofType.{v, w} b
  refine ⟨X, Y, hMX, hFX, hMY, hFY, (equivGrothendieck G).injective ?_⟩
  rw [hab, map_sub, of_def, of_def, equivGrothendieck_ofIsoClass, equivGrothendieck_ofIsoClass]

/-- Two additive homomorphisms out of `MonoidBurnsideRing G` are equal if they agree on `[X]` for
all finite $G$-sets `X : Type w`. -/
theorem addHom_ext {A : Type*} [AddCommGroup A] {f g : MonoidBurnsideRing G →+ A}
    (h : ∀ (X : Type w) [MulAction G X] [Finite X], f (of G X) = g (of G X)) : f = g := by
  ext x
  obtain ⟨X, Y, _, _, _, _, rfl⟩ := exists_eq_of_sub_of.{v, w} x
  rw [map_sub, map_sub, h X, h Y]

/-- Two ring homomorphisms out of `MonoidBurnsideRing G` are equal if they agree on `[X]` for all
finite $G$-sets `X : Type w`. -/
theorem ringHom_ext {R : Type*} [NonAssocRing R] {f g : MonoidBurnsideRing G →+* R}
    (h : ∀ (X : Type w) [MulAction G X] [Finite X], f (of G X) = g (of G X)) : f = g :=
  RingHom.toAddMonoidHom_injective (addHom_ext.{v, w} h)

/-- Explicit difference product rule in $B(G)$:
$([X_1] - [Y_1])([X_2] - [Y_2]) = [X_1 \times X_2 \oplus Y_1 \times Y_2] -
[X_1 \times Y_2 \oplus Y_1 \times X_2]$. -/
theorem sub_mul_sub_of (X₁ Y₁ X₂ Y₂ : Type w) [MulAction G X₁] [Finite X₁]
    [MulAction G Y₁] [Finite Y₁] [MulAction G X₂] [Finite X₂] [MulAction G Y₂] [Finite Y₂] :
    (of G X₁ - of G Y₁) * (of G X₂ - of G Y₂) =
      of G ((X₁ × X₂) ⊕ (Y₁ × Y₂)) - of G ((X₁ × Y₂) ⊕ (Y₁ × X₂)) := by
  simp only [of_sum, of_prod]
  ring

/-- Contravariant restriction ring homomorphism $\mathrm{res}_f : B(K) \to+* B(G)$ induced by
pulling back finite $K$-actions along a monoid homomorphism $f : G \to* K$. -/
noncomputable def res {K : Type*} [Monoid K] (f : G →* K) :
    MonoidBurnsideRing K →+* MonoidBurnsideRing G :=
  liftRingHom (ofIsoClass.comp (FiniteGSetIso.resHom f))

/-- Definitional formula for `res f` via `liftRingHom` and `FiniteGSetIso.resHom f`. -/
theorem res_def {K : Type*} [Monoid K] (f : G →* K) :
    res f = liftRingHom (ofIsoClass.comp (FiniteGSetIso.resHom f)) := (rfl)

/-- Restriction sends `[Y]` to its pulled-back $G$-set class. -/
theorem res_of {K : Type*} [Monoid K] (f : G →* K) (Y : Type w) [MulAction K Y] [Finite Y] :
    res f (of K Y) = @of G _ Y (MulAction.compHom Y f) inferInstance := by
  rw [res_def, liftRingHom_of, RingHom.comp_apply, FiniteGSetIso.resHom_ofType]; rfl

/-- Restriction along the identity monoid homomorphism is the identity ring homomorphism. -/
@[simp, grind =] theorem res_id : res (MonoidHom.id G) = RingHom.id (MonoidBurnsideRing G) := by
  refine ringHom_ext.{v, 0} fun X _ _ ↦ ?_
  rw [RingHom.id_apply]; exact res_of (MonoidHom.id G) X

/-- Restriction is contravariantly functorial: `res (h.comp f) = (res f).comp (res h)`. -/
@[simp, grind =] theorem res_comp {K L : Type*} [Monoid K] [Monoid L] (h : K →* L) (f : G →* K) :
    res (h.comp f) = (res f).comp (res h) := by
  refine ringHom_ext.{_, 0} fun Z _ _ ↦ ?_
  let _ : MulAction K Z := MulAction.compHom Z h
  rw [RingHom.comp_apply, res_of h Z]; exact (res_of (h.comp f) Z).trans (res_of f Z).symm

variable (G) in
/-- Submonoid mark ring homomorphism $\Phi_S : B(G) \to+* \mathbb{Z}$ sending $[X] - [Y]$ to
$|X^S| - |Y^S|$ for a submonoid $S \le G$. -/
noncomputable def markSubmonoidHom (S : Submonoid G) : MonoidBurnsideRing G →+* ℤ :=
  liftRingHom ((Nat.castRingHom ℤ).comp (FiniteGSetIso.fixedCardHom G S))

variable (G) in
/-- Definitional formula for `markSubmonoidHom G S` via `liftRingHom` and `fixedCardHom`. -/
theorem markSubmonoidHom_def (S : Submonoid G) : markSubmonoidHom G S =
    liftRingHom ((Nat.castRingHom ℤ).comp (FiniteGSetIso.fixedCardHom G S)) := (rfl)

/-- Evaluating `markSubmonoidHom G S` on `of G X` yields the cardinality of $X^S$ in $\mathbb{Z}$.
-/
@[simp, grind =]
theorem markSubmonoidHom_of (S : Submonoid G) (X : Type w) [MulAction G X] [Finite X] :
    markSubmonoidHom G S (of G X) = (Nat.card (MulAction.fixedPoints S X) : ℤ) := by
  rw [markSubmonoidHom_def, liftRingHom_of, RingHom.comp_apply,
    FiniteGSetIso.fixedCardHom_ofType, Nat.coe_castRingHom]

/-- Compatibility of submonoid marks with restriction:
$\Phi_S(\mathrm{res}_f(y)) = \Phi_{f(S)}(y)$ for any monoid homomorphism $f : G \to* K$. -/
@[simp, grind =] theorem markSubmonoidHom_res {K : Type*} [Monoid K] (f : G →* K) (S : Submonoid G)
    (y : MonoidBurnsideRing K) :
    markSubmonoidHom G S (res f y) = markSubmonoidHom K (S.map f) y := by
  have hExt : (markSubmonoidHom G S).comp (res f) = markSubmonoidHom K (S.map f) := by
    refine ringHom_ext.{_, 0} fun Y _ _ ↦ ?_
    let _ : MulAction G Y := MulAction.compHom Y f
    rw [RingHom.comp_apply, res_of f Y, markSubmonoidHom_of, markSubmonoidHom_of]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ⟨fun hz ⟨_, hk⟩ ↦ ?_,
      fun hz ⟨s, hs⟩ ↦ hz ⟨f s, Submonoid.mem_map_of_mem f hs⟩⟩)
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hk
    exact hz ⟨s, hs⟩
  exact DFunLike.congr_fun hExt y

end Monoid

section Group

variable {G : Type v} [Group G]

variable (G) in
/-- Subgroup mark ring homomorphism $\Phi_H : B(G) \to+* \mathbb{Z}$ sending $[X]$ to $|X^H|$ for a
subgroup $H \le G$. -/
noncomputable def markHom (H : Subgroup G) : MonoidBurnsideRing G →+* ℤ :=
  markSubmonoidHom G H.toSubmonoid

variable (G) in
/-- Definitional formula `markHom G H = markSubmonoidHom G H.toSubmonoid`. -/
theorem markHom_def (H : Subgroup G) : markHom G H = markSubmonoidHom G H.toSubmonoid := (rfl)

/-- Evaluating `markHom G H` on `of G X` yields the cardinality of $X^H$ in $\mathbb{Z}$. -/
@[simp, grind =] theorem markHom_of (H : Subgroup G) (X : Type w) [MulAction G X] [Finite X] :
    markHom G H (of G X) = (Nat.card (MulAction.fixedPoints H X) : ℤ) :=
  markSubmonoidHom_of H.toSubmonoid X

variable (G) in
/-- Total ghost ring homomorphism $\Phi_G : B(G) \to+* \prod_{H \le G} \mathbb{Z}$ packaging all
subgroup mark homomorphisms. -/
noncomputable def ghostMap : MonoidBurnsideRing G →+* (Subgroup G → ℤ) := RingHom.pi (markHom G)

variable (G) in
/-- Definitional formula `ghostMap G = RingHom.pi (markHom G)`. -/
theorem ghostMap_def : ghostMap G = RingHom.pi (markHom G) := (rfl)

/-- The `H`-coordinate of `ghostMap G x` equals `markHom G H x`. -/
@[simp, grind =] theorem ghostMap_apply (x : MonoidBurnsideRing G) (H : Subgroup G) :
    ghostMap G x H = markHom G H x := (rfl)

/-- Compatibility of subgroup marks with restriction along a monoid homomorphism $f : G \to* K$
into an arbitrary monoid $K$: $\Phi_H(\mathrm{res}_f(y)) = \Phi_{f(H)}(y)$. -/
theorem markHom_res_eq_markSubmonoidHom {K : Type*} [Monoid K] (f : G →* K) (H : Subgroup G)
    (y : MonoidBurnsideRing K) :
    markHom G H (res f y) = markSubmonoidHom K (H.toSubmonoid.map f) y :=
  markSubmonoidHom_res f H.toSubmonoid y

/-- Compatibility of subgroup marks with restriction along a group homomorphism $f : G \to* K$:
$\Phi_H(\mathrm{res}_f(y)) = \Phi_{f(H)}(y)$. -/
@[simp, grind =] theorem markHom_res {K : Type*} [Group K] (f : G →* K) (H : Subgroup G)
    (y : MonoidBurnsideRing K) :
    markHom G H (res f y) = markHom K (H.map f) y :=
  markSubmonoidHom_res f H.toSubmonoid y

end Group
end MonoidBurnsideRing

end PaperLib
