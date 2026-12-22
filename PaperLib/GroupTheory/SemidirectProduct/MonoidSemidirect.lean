module

public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Monoid Actions, Supremum Monoids, and Monoid Semidirect Products

This module develops the unified theory of monoid actions by endomorphisms, idempotent and
supremum monoids, and bundled semidirect products of monoids `Monoid.SemidirectProduct`
(`X ⋊ₘ[φ] Y`), together with universal properties, group specializations, inverse monoid
structures, submonoid semidirect decompositions, and Green's $\mathcal{R}$- and
$\mathcal{J}$-relations on $L^\vee \rtimes_\varphi G$:

1. **Idempotent monoids and supremum monoids**: `Semigroup.IsIdempotentMonoid` and
   `Semigroup.SupMonoid L` equipping a bounded-below join-semilattice $(L, \le, \sqcup, \bot)$
   with its commutative idempotent monoid structure ($1 = \bot$, $a \cdot b = a \sqcup b$),
   inherited partial order ($a \le b \iff a b = b$), trivial unit group, functorial
   order-automorphism endomorphisms `Semigroup.SupMonoid.endOfOrderIso`, and list-product bounds.
2. **Unbundled monoid actions and twist multiplication**: `Monoid.IsMonoidAction`,
   `Monoid.isMonoidActionEquivMonoidEndHom`, `Monoid.twistMul`,
   `Monoid.isMonoid_twistMul_iff_isMonoidAction`,
   `Monoid.twistMul_monoid_shifted_unit_not_isMonoidAction`, `Monoid.natPowEndHom`, and
   `Group.mulAutHomEquivMonoidEndHom`.
3. **Bundled monoid semidirect products**: `Monoid.SemidirectProduct` (`X ⋊ₘ[φ] Y`),
   `one_def`, `mul_def`, `star_def`,
   canonical homomorphisms `inl`, `inr`, and `rightHom`, universal property `lift` and `hom_ext`,
   functoriality `map`, `equivProd`, `card`, unique left-to-right factorization
   `existsUnique_inl_mul_inr`, `leftSubmonoid`, and canonical group specialization
   `mulEquivGroupSemidirect`.
4. **Group right factors, inverse monoid structure, and Green's relations**: conjugation
   `inr_conj_inl`, unique right-to-left factorization `existsUnique_inr_mul_inl`, double-coset
   characterization `exists_inr_mul_inl_mul_inr_iff`, units `isUnit_iff_isUnit_left`, idempotents
   `isIdempotentElem_iff`, submonoid decomposition `submonoidSemidirectEquiv`, `InverseMonoid` on
   $P \rtimes_\varphi G$ and $\mathrm{im}(\iota_2)$-containing submonoids when $P$ is commutative
   idempotent, characterizations of `GreenRLE`, `GreenR`, `GreenJLE`, and `GreenJ` on
   $L^\vee \rtimes_\varphi G$, and non-vacuity/separation witnesses on
   $\mathrm{SupMonoid}(\mathrm{Finset}(\mathrm{Fin}\,2)) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2)$.

## Main declarations

- **Idempotent & supremum monoids**: `Semigroup.IsIdempotentMonoid`, `Semigroup.SupMonoid`,
  `Semigroup.SupMonoid.ofSupEquiv`, `Semigroup.SupMonoid.instCommMonoid`,
  `Semigroup.SupMonoid.instIsIdempotentMonoid`, `Semigroup.SupMonoid.instPartialOrder`,
  `Semigroup.SupMonoid.le_iff_mul_eq_right`, `Semigroup.SupMonoid.mul_eq_one_iff`,
  `Semigroup.SupMonoid.isUnit_iff_eq_one`, `Semigroup.SupMonoid.endOfOrderIso`,
  `Semigroup.SupMonoid.toSup_list_prod`, `Semigroup.SupMonoid.le_toSup_list_prod_of_mem`.
- **Unbundled actions & twist**: `Monoid.IsMonoidAction`, `Monoid.isMonoidActionEquivMonoidEndHom`,
  `Monoid.twistMul`, `Monoid.isMonoid_twistMul_iff_isMonoidAction`,
  `Monoid.twistMul_monoid_shifted_unit_not_isMonoidAction`, `Monoid.natPowEndHom`,
  `Group.mulAutHomEquivMonoidEndHom`.
- **Bundled semidirect products**: `Monoid.SemidirectProduct` (`X ⋊ₘ[φ] Y`),
  `Monoid.SemidirectProduct.instMonoid`, `Monoid.SemidirectProduct.equivProd`,
  `Monoid.SemidirectProduct.card`, `Monoid.SemidirectProduct.inl`, `Monoid.SemidirectProduct.inr`,
  `Monoid.SemidirectProduct.rightHom`, `Monoid.SemidirectProduct.lift`,
  `Monoid.SemidirectProduct.hom_ext`, `Monoid.SemidirectProduct.map`,
  `Monoid.SemidirectProduct.existsUnique_inl_mul_inr`,
  `Monoid.SemidirectProduct.leftSubmonoid`, `Monoid.SemidirectProduct.instGroup`,
  `Monoid.SemidirectProduct.mulEquivGroupSemidirect`.
- **Group right factors, inverse monoids & Green's relations**:
  `Monoid.SemidirectProduct.inr_conj_inl`, `Monoid.SemidirectProduct.inl_mul_inr_eq_inr_mul_inl`,
  `Monoid.SemidirectProduct.existsUnique_inr_mul_inl`,
  `Monoid.SemidirectProduct.exists_inr_mul_inl_mul_inr_iff`,
  `Monoid.SemidirectProduct.isUnit_iff_isUnit_left`,
  `Monoid.SemidirectProduct.isUnit_supMonoid_iff`,
  `Monoid.SemidirectProduct.setOf_isUnit_supMonoid_eq_range_inr`,
  `Monoid.SemidirectProduct.isIdempotentElem_iff`,
  `Monoid.SemidirectProduct.isIdempotentElem_iff_right_eq_one`,
  `Monoid.SemidirectProduct.idempotents_eq_range_inl`,
  `Monoid.SemidirectProduct.mem_iff_left_mem`,
  `Monoid.SemidirectProduct.smul_mem_leftSubmonoid`,
  `Monoid.SemidirectProduct.restrictAction`,
  `Monoid.SemidirectProduct.submonoidSemidirectEquiv`,
  `Monoid.SemidirectProduct.instInverseSemigroup`,
  `Monoid.SemidirectProduct.instInverseMonoid`,
  `Monoid.SemidirectProduct.star_mem_of_mrange_inr_le`,
  `Monoid.SemidirectProduct.submonoidInverseMonoid`,
  `Monoid.SemidirectProduct.greenR_inl_left`,
  `Monoid.SemidirectProduct.greenRLE_supMonoid_iff`,
  `Monoid.SemidirectProduct.greenR_supMonoid_iff`,
  `Monoid.SemidirectProduct.greenJLE_supMonoid_iff`,
  `Monoid.SemidirectProduct.greenJ_supMonoid_iff`.

## References

* Célia Borlido, *On semidirect products of quantale enriched monoids*, arXiv:2405.06844 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Idempotent Monoids and Supremum Monoids -/

namespace Semigroup

/-- An *idempotent monoid* (or *unital band*) is a monoid in which every element satisfies
$a^2 = a$. -/
class IsIdempotentMonoid (M : Type*) [Monoid M] : Prop where
  /-- Every element of $M$ is idempotent under multiplication. -/
  mul_self : ∀ a : M, a * a = a

namespace IsIdempotentMonoid

/-- Every element of an idempotent monoid satisfies `IsIdempotentElem`. -/
theorem isIdempotentElem {M : Type*} [Monoid M] [IsIdempotentMonoid M] (a : M) :
    IsIdempotentElem a :=
  mul_self a

end IsIdempotentMonoid

/-- The trivial monoid `PUnit` is an idempotent monoid. -/
instance instIsIdempotentMonoidPUnit : IsIdempotentMonoid PUnit where
  mul_self _ := rfl

/-- The *supremum monoid* $L^\vee$ of a bounded-below join-semilattice $L$, equipping $L$ with
identity $\bot$ and binary multiplication $a \cdot b = a \sqcup b$. -/
@[ext]
structure SupMonoid (L : Type*) where
  /-- Wraps an element of $L$ into `Semigroup.SupMonoid L`. -/
  ofSup ::
  /-- Extracts the underlying element of $L$ from `Semigroup.SupMonoid L`. -/
  toSup : L

namespace SupMonoid

section Carrier
variable {L : Type*}

/-- Extracting `toSup` after `ofSup` returns the original element of $L$. -/
@[simp] theorem toSup_ofSup (a : L) : (ofSup a).toSup = a := rfl

/-- Wrapping `toSup` in `ofSup` recovers the original element of `SupMonoid L`. -/
@[simp] theorem ofSup_toSup (a : SupMonoid L) : ofSup a.toSup = a := rfl

/-- Injectivity characterization for `Semigroup.SupMonoid.ofSup`. -/
@[grind =] theorem ofSup_inj {a b : L} : ofSup a = ofSup b ↔ a = b :=
  ⟨congrArg toSup, congrArg ofSup⟩

/-- `Semigroup.SupMonoid.toSup` is injective. -/
theorem toSup_injective : Function.Injective (toSup (L := L)) := fun _ _ ↦ SupMonoid.ext

/-- `Semigroup.SupMonoid.ofSup` is injective. -/
theorem ofSup_injective : Function.Injective (ofSup (L := L)) := fun _ _ h ↦ ofSup_inj.mp h

/-- Canonical equivalence $L \simeq \mathrm{SupMonoid}(L)$ between $L$ and its supremum-monoid
wrapper. -/
def ofSupEquiv : L ≃ SupMonoid L where
  toFun := ofSup
  invFun := toSup
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Semigroup.SupMonoid.ofSupEquiv`. -/
lemma ofSupEquiv_def : ofSupEquiv (L := L) = ⟨ofSup, toSup, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward evaluation of `Semigroup.SupMonoid.ofSupEquiv`. -/
@[simp, grind =] theorem ofSupEquiv_apply (a : L) : ofSupEquiv a = ofSup a := rfl

/-- Inverse evaluation of `Semigroup.SupMonoid.ofSupEquiv`. -/
@[simp, grind =] theorem ofSupEquiv_symm_apply (a : SupMonoid L) :
    ofSupEquiv.symm a = a.toSup := rfl

/-- Decidable equality on `Semigroup.SupMonoid L` inherited from $L$. -/
instance instDecidableEq [DecidableEq L] : DecidableEq (SupMonoid L) :=
  ofSupEquiv.symm.decidableEq

/-- Finite type structure on `Semigroup.SupMonoid L` inherited from $L$. -/
instance instFintype [Fintype L] : Fintype (SupMonoid L) := Fintype.ofEquiv L ofSupEquiv

/-- Cardinality of `Semigroup.SupMonoid L` coincides with that of $L$. -/
@[simp, grind =] theorem card [Fintype L] : Fintype.card (SupMonoid L) = Fintype.card L :=
  Fintype.card_congr ofSupEquiv.symm

/-- Nontriviality of `Semigroup.SupMonoid L` inherited from $L$. -/
instance instNontrivial [Nontrivial L] : Nontrivial (SupMonoid L) := ofSupEquiv.symm.nontrivial

end Carrier

section Order
variable {L : Type*} [PartialOrder L]

/-- Partial order on `Semigroup.SupMonoid L` inherited from $L$. -/
instance instPartialOrder : PartialOrder (SupMonoid L) where
  le a b := a.toSup ≤ b.toSup
  lt a b := a.toSup < b.toSup
  le_refl a := le_refl a.toSup
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hab hba := SupMonoid.ext (le_antisymm hab hba)

/-- Definitional unfolding of `≤` on `Semigroup.SupMonoid L`. -/
lemma le_def (a b : SupMonoid L) : (a ≤ b) = (a.toSup ≤ b.toSup) := rfl

/-- Order comparison on `Semigroup.SupMonoid L` via `toSup`. -/
@[simp, grind =] theorem le_iff {a b : SupMonoid L} : a ≤ b ↔ a.toSup ≤ b.toSup := Iff.rfl

/-- Strict order comparison on `Semigroup.SupMonoid L` via `toSup`. -/
@[simp, grind =] theorem lt_iff {a b : SupMonoid L} : a < b ↔ a.toSup < b.toSup := Iff.rfl

end Order

section Semilattice
variable {L : Type*} [SemilatticeSup L] [OrderBot L]

/-- Commutative monoid structure on `Semigroup.SupMonoid L` with identity $\bot$ and binary
multiplication $a \cdot b = a \sqcup b$. -/
instance instCommMonoid : CommMonoid (SupMonoid L) where
  one := ofSup ⊥
  mul a b := ofSup (a.toSup ⊔ b.toSup)
  mul_assoc a b c := SupMonoid.ext (sup_assoc a.toSup b.toSup c.toSup)
  one_mul a := SupMonoid.ext (bot_sup_eq a.toSup)
  mul_one a := SupMonoid.ext (sup_bot_eq a.toSup)
  mul_comm a b := SupMonoid.ext (sup_comm a.toSup b.toSup)

/-- Default inhabitant $1 = \bot$ of `Semigroup.SupMonoid L`. -/
instance instInhabited : Inhabited (SupMonoid L) := ⟨1⟩

/-- Definitional unfolding of $1$ in `Semigroup.SupMonoid L`. -/
lemma one_def : (1 : SupMonoid L) = ofSup ⊥ := rfl

/-- Underlying lattice element of $1 \in \mathrm{SupMonoid}(L)$. -/
@[simp, grind =] theorem toSup_one : (1 : SupMonoid L).toSup = ⊥ := rfl

/-- Wrapping $\bot \in L$ in `ofSup` gives $1 \in \mathrm{SupMonoid}(L)$. -/
@[simp, grind =] theorem ofSup_bot : ofSup (⊥ : L) = 1 := rfl

/-- Definitional unfolding of multiplication in `Semigroup.SupMonoid L`. -/
lemma mul_def (a b : SupMonoid L) : a * b = ofSup (a.toSup ⊔ b.toSup) := rfl

/-- Underlying lattice element of a product in `Semigroup.SupMonoid L`. -/
@[simp, grind =] theorem toSup_mul (a b : SupMonoid L) : (a * b).toSup = a.toSup ⊔ b.toSup := rfl

/-- Product of two `ofSup`-wrapped elements in `Semigroup.SupMonoid L`. -/
@[simp, grind =] theorem ofSup_mul_ofSup (a b : L) : ofSup a * ofSup b = ofSup (a ⊔ b) := rfl

/-- Rewriting a binary join in $L$ wrapped in `ofSup` as a product in `SupMonoid L`. -/
theorem ofSup_sup (a b : L) : (ofSup (a ⊔ b) : SupMonoid L) = ofSup a * ofSup b := rfl

/-- Every supremum monoid `Semigroup.SupMonoid L` is an idempotent monoid. -/
instance instIsIdempotentMonoid : IsIdempotentMonoid (SupMonoid L) where
  mul_self a := SupMonoid.ext (sup_idem a.toSup)

/-- In `Semigroup.SupMonoid L`, $a \le b$ holds if and only if $a \cdot b = b$. -/
theorem le_iff_mul_eq_right {a b : SupMonoid L} : a ≤ b ↔ a * b = b := by
  rw [le_iff, SupMonoid.ext_iff, toSup_mul, sup_eq_right]

/-- A product in `Semigroup.SupMonoid L` equals $1$ if and only if both factors equal $1$. -/
@[simp, grind =] theorem mul_eq_one_iff {a b : SupMonoid L} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rw [SupMonoid.ext_iff, SupMonoid.ext_iff, SupMonoid.ext_iff, toSup_mul, toSup_one,
    sup_eq_bot_iff]

/-- An element of `Semigroup.SupMonoid L` is a unit if and only if it equals $1$. -/
@[simp, grind =] theorem isUnit_iff_eq_one {a : SupMonoid L} : IsUnit a ↔ a = 1 :=
  ⟨fun ⟨u, hu⟩ ↦ (mul_eq_one_iff.mp (hu ▸ u.val_inv)).1, fun h ↦ h ▸ isUnit_one⟩

/-- Monoid endomorphism of `Semigroup.SupMonoid L` induced by an order automorphism
$e : L \simeq_o L$. -/
def endOfOrderIso (e : L ≃o L) : Monoid.End (SupMonoid L) where
  toFun a := ofSup (e a.toSup)
  map_one' := SupMonoid.ext e.map_bot
  map_mul' a b := SupMonoid.ext (e.map_sup a.toSup b.toSup)

/-- Definitional unfolding of `Semigroup.SupMonoid.endOfOrderIso`. -/
lemma endOfOrderIso_def (e : L ≃o L) (a : SupMonoid L) :
    endOfOrderIso e a = ofSup (e a.toSup) := rfl

/-- Evaluation of `Semigroup.SupMonoid.endOfOrderIso` on `a : SupMonoid L`. -/
@[simp, grind =] theorem endOfOrderIso_apply (e : L ≃o L) (a : SupMonoid L) :
    endOfOrderIso e a = ofSup (e a.toSup) := rfl

/-- The identity order isomorphism induces the identity monoid endomorphism on `SupMonoid L`. -/
@[simp, grind =] theorem endOfOrderIso_refl : endOfOrderIso (OrderIso.refl L) = 1 :=
  MonoidHom.ext fun _ ↦ rfl

/-- Evaluation of a composite of order-automorphism endomorphisms on `SupMonoid L`. -/
theorem endOfOrderIso_mul_apply (e₁ e₂ : L ≃o L) (x : SupMonoid L) :
    (endOfOrderIso e₁ * endOfOrderIso e₂) x = ofSup (e₁ (e₂ x.toSup)) := rfl

/-- Underlying lattice element of a list product in `SupMonoid L` as a right fold of joins. -/
theorem toSup_list_prod (l : List (SupMonoid L)) :
    l.prod.toSup = (l.map toSup).foldr (· ⊔ ·) ⊥ := by
  induction l with
  | nil => rfl
  | cons hd tl ih => rw [List.prod_cons, toSup_mul, ih, List.map_cons, List.foldr_cons]

/-- Every member of a list in `SupMonoid L` lies below the list product in $L$. -/
theorem le_toSup_list_prod_of_mem {a : SupMonoid L} {l : List (SupMonoid L)} (ha : a ∈ l) :
    a.toSup ≤ l.prod.toSup := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    rw [List.prod_cons, toSup_mul]
    rcases List.mem_cons.mp ha with rfl | hmem
    exacts [le_sup_left, (ih hmem).trans le_sup_right]

/-- Every member of a list in `SupMonoid L` is at most the list product. -/
theorem le_list_prod_of_mem {a : SupMonoid L} {l : List (SupMonoid L)} (ha : a ∈ l) :
    a ≤ l.prod :=
  le_iff.mpr (le_toSup_list_prod_of_mem ha)

end Semilattice

end SupMonoid

end Semigroup

/-! ### 2. Unbundled Monoid Actions and Twist Multiplication -/

namespace Monoid

section ActionsAndTwist

/-- An unbundled left action `α : Y → X → X` of a monoid `Y` on a monoid `X` by monoid
endomorphisms. -/
def IsMonoidAction {Y X : Type*} [Monoid Y] [Monoid X] (α : Y → X → X) : Prop :=
  (∀ x, α 1 x = x) ∧ (∀ y₁ y₂ x, α (y₁ * y₂) x = α y₁ (α y₂ x)) ∧
    (∀ y, α y 1 = 1) ∧ (∀ y x₁ x₂, α y (x₁ * x₂) = α y x₁ * α y x₂)

/-- Definitional unfolding of `Monoid.IsMonoidAction`. -/
lemma isMonoidAction_def {Y X : Type*} [Monoid Y] [Monoid X] (α : Y → X → X) :
    IsMonoidAction α ↔ (∀ x, α 1 x = x) ∧ (∀ y₁ y₂ x, α (y₁ * y₂) x = α y₁ (α y₂ x)) ∧
      (∀ y, α y 1 = 1) ∧ (∀ y x₁ x₂, α y (x₁ * x₂) = α y x₁ * α y x₂) := Iff.rfl

/-- Characterization of `Monoid.IsMonoidAction` in terms of its four equational axioms. -/
@[simp, grind =] lemma isMonoidAction_iff {Y X : Type*} [Monoid Y] [Monoid X] (α : Y → X → X) :
    IsMonoidAction α ↔ (∀ x, α 1 x = x) ∧ (∀ y₁ y₂ x, α (y₁ * y₂) x = α y₁ (α y₂ x)) ∧
      (∀ y, α y 1 = 1) ∧ (∀ y x₁ x₂, α y (x₁ * x₂) = α y x₁ * α y x₂) := Iff.rfl

namespace IsMonoidAction

/-- Every `MulDistribMulAction Y X` induces an unbundled `IsMonoidAction` via scalar action. -/
lemma of_mulDistribMulAction (Y X : Type*) [Monoid Y] [Monoid X] [MulDistribMulAction Y X] :
    IsMonoidAction (fun (y : Y) (x : X) ↦ y • x) :=
  ⟨one_smul Y, mul_smul, smul_one, smul_mul'⟩

section Projections
variable {Y X : Type*} [Monoid Y] [Monoid X] {α : Y → X → X}

/-- Left identity law `α 1 x = x` for an unbundled monoid action. -/
lemma one_act (h : IsMonoidAction α) (x : X) : α 1 x = x := h.1 x

/-- Action associativity `α (y₁ * y₂) x = α y₁ (α y₂ x)` for an unbundled monoid action. -/
lemma mul_act (h : IsMonoidAction α) (y₁ y₂ : Y) (x : X) : α (y₁ * y₂) x = α y₁ (α y₂ x) :=
  h.2.1 y₁ y₂ x

/-- Preservation of identity `α y 1 = 1` for an unbundled monoid action. -/
lemma act_one (h : IsMonoidAction α) (y : Y) : α y 1 = 1 := h.2.2.1 y

/-- Preservation of multiplication `α y (x₁ * x₂) = α y x₁ * α y x₂`. -/
lemma act_mul (h : IsMonoidAction α) (y : Y) (x₁ x₂ : X) : α y (x₁ * x₂) = α y x₁ * α y x₂ :=
  h.2.2.2 y x₁ x₂

end Projections
end IsMonoidAction

/-- Equivalence between unbundled monoid actions `IsMonoidAction α` and monoid homomorphisms
`Y →* Monoid.End X`. -/
def isMonoidActionEquivMonoidEndHom {Y X : Type*} [Monoid Y] [Monoid X] :
    { α : Y → X → X // IsMonoidAction α } ≃ (Y →* Monoid.End X) where
  toFun α :=
    { toFun := fun y ↦ { toFun := α.val y, map_one' := α.property.act_one y, map_mul' :=
        α.property.act_mul y }
      map_one' := by ext x; exact α.property.one_act x
      map_mul' := fun y₁ y₂ ↦ by ext x; exact α.property.mul_act y₁ y₂ x }
  invFun φ := ⟨fun y x ↦ φ y x, ⟨fun x ↦ by change (φ 1) x = x; rw [map_one]; rfl,
    fun y₁ y₂ x ↦ by change (φ (y₁ * y₂)) x = (φ y₁) ((φ y₂) x); rw [map_mul]; rfl,
    fun y ↦ map_one (φ y), fun y x₁ x₂ ↦ map_mul (φ y) x₁ x₂⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `Monoid.isMonoidActionEquivMonoidEndHom`. -/
@[simp, grind =] lemma isMonoidActionEquivMonoidEndHom_apply {Y X : Type*} [Monoid Y] [Monoid X]
    (α : { α : Y → X → X // IsMonoidAction α }) (y : Y) (x : X) :
    isMonoidActionEquivMonoidEndHom α y x = α.val y x := rfl

/-- Inverse evaluation of `Monoid.isMonoidActionEquivMonoidEndHom`. -/
@[simp, grind =] lemma isMonoidActionEquivMonoidEndHom_symm_apply {Y X : Type*} [Monoid Y]
    [Monoid X] (φ : Y →* Monoid.End X) (y : Y) (x : X) :
    (isMonoidActionEquivMonoidEndHom.symm φ).val y x = φ y x := rfl

/-- Raw twisted multiplication `(x₁, y₁) * (x₂, y₂) = (x₁ * α y₁ x₂, y₁ * y₂)` on `X × Y`. -/
def twistMul {Y X : Type*} [Mul X] [Mul Y] (α : Y → X → X) (p q : X × Y) : X × Y :=
  (p.1 * α p.2 q.1, p.2 * q.2)

/-- Definitional unfolding of `Monoid.twistMul`. -/
lemma twistMul_def {Y X : Type*} [Mul X] [Mul Y] (α : Y → X → X) (p q : X × Y) :
    twistMul α p q = (p.1 * α p.2 q.1, p.2 * q.2) := rfl

/-- Evaluation of `Monoid.twistMul` on a pair of elements in `X × Y`. -/
@[simp, grind =] lemma twistMul_apply {Y X : Type*} [Mul X] [Mul Y] (α : Y → X → X)
    (p q : X × Y) : twistMul α p q = (p.1 * α p.2 q.1, p.2 * q.2) := rfl

/-- Recovering `α y x` from `twistMul α (1, y) (x, 1)`. -/
lemma twistMul_one_left_one_right {Y X : Type*} [Monoid X] [Monoid Y]
    (α : Y → X → X) (y : Y) (x : X) :
    twistMul α (1, y) (x, 1) = (α y x, y) := by simp only [twistMul_apply, one_mul, mul_one]

/-- The raw twisted multiplication `twistMul α` on `X × Y` satisfies associativity and has `(1, 1)`
as two-sided identity if and only if `α` is a monoid action by endomorphisms. -/
theorem isMonoid_twistMul_iff_isMonoidAction {Y X : Type*} [Monoid Y] [Monoid X]
    (α : Y → X → X) :
    (∀ a b c, twistMul α (twistMul α a b) c = twistMul α a (twistMul α b c)) ∧
      (∀ a, twistMul α (1, 1) a = a) ∧ (∀ a, twistMul α a (1, 1) = a) ↔ IsMonoidAction α := by
  constructor
  · rintro ⟨hass, hl, hr⟩
    have h1 : ∀ x, α 1 x = x := fun x ↦ by
      simpa only [twistMul_apply, one_mul] using congrArg Prod.fst (hl (x, 1))
    have h3 : ∀ y, α y 1 = 1 := fun y ↦ by
      simpa only [twistMul_apply, one_mul] using congrArg Prod.fst (hr (1, y))
    refine ⟨h1, fun y₁ y₂ x ↦ ?_, h3, fun y x₁ x₂ ↦ ?_⟩
    · simpa only [twistMul_apply, one_mul, h3 y₁, mul_one] using
        congrArg Prod.fst (hass (1, y₁) (1, y₂) (x, 1))
    · simpa only [twistMul_apply, one_mul, mul_one, h1] using
        (congrArg Prod.fst (hass (1, y) (x₁, 1) (x₂, 1))).symm
  · intro hα; refine ⟨fun a b c ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · ext <;> simp only [twistMul_apply, hα.act_mul, hα.mul_act, mul_assoc]
    · ext <;> simp only [twistMul_apply, hα.one_act, one_mul]
    · ext <;> simp only [twistMul_apply, hα.act_one, mul_one]

/-- Sharpness of fixing the unit `(1, 1)` in `isMonoid_twistMul_iff_isMonoidAction`: on
`Multiplicative ℤ × PUnit` with `α _ x = x * Multiplicative.ofAdd (-1 : ℤ)`, `twistMul α` admits
a `Monoid` structure with shifted unit `(Multiplicative.ofAdd 1, PUnit.unit)`, while
`¬ IsMonoidAction α`. -/
theorem twistMul_monoid_shifted_unit_not_isMonoidAction :
    let α : PUnit.{1} → Multiplicative ℤ → Multiplicative ℤ :=
      fun _ x ↦ x * Multiplicative.ofAdd (-1 : ℤ)
    (∃ m : Monoid (Multiplicative ℤ × PUnit.{1}),
      m.mul = twistMul α ∧ m.one = (Multiplicative.ofAdd (1 : ℤ), PUnit.unit)) ∧
      ¬ IsMonoidAction α := by
  intro α
  let m : Monoid (Multiplicative ℤ × PUnit.{1}) :=
    { mul := twistMul α, one := (Multiplicative.ofAdd (1 : ℤ), PUnit.unit)
      npow := @npowRec _ ⟨(Multiplicative.ofAdd (1 : ℤ), PUnit.unit)⟩ ⟨twistMul α⟩
      npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl
      mul_assoc := fun a b c ↦ by ext; change a.1 * (b.1 * Multiplicative.ofAdd (-1 : ℤ)) *
        (c.1 * Multiplicative.ofAdd (-1 : ℤ)) = a.1 * (b.1 * (c.1 * Multiplicative.ofAdd (-1 : ℤ))
        * Multiplicative.ofAdd (-1 : ℤ)); ac_rfl
      one_mul := fun a ↦ by
        ext; change Multiplicative.ofAdd (1 : ℤ) * (a.1 * Multiplicative.ofAdd (-1 : ℤ)) = a.1
        rw [mul_comm a.1 _, ← mul_assoc, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_mul]
      mul_one := fun a ↦ by
        ext; change a.1 * (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ)) = a.1
        rw [← ofAdd_add, add_neg_cancel, ofAdd_zero, mul_one] }
  refine ⟨⟨m, rfl, rfl⟩, fun hα ↦ ?_⟩
  have h0 : (-1 : ℤ) = 0 :=
    Multiplicative.ofAdd.injective (by simpa [α] using hα.act_one PUnit.unit)
  omega

end ActionsAndTwist

/-! ### 3. Bundled Semidirect Product of Monoids -/

/-- The semidirect product `X ⋊ₘ[φ] Y` of monoids `X` and `Y` along a monoid homomorphism
`φ : Y →* Monoid.End X`, with identity `⟨1, 1⟩` and multiplication
`⟨x₁, y₁⟩ * ⟨x₂, y₂⟩ = ⟨x₁ * φ y₁ x₂, y₁ * y₂⟩`. -/
@[ext]
structure SemidirectProduct (X Y : Type*) [Monoid X] [Monoid Y] (φ : Y →* Monoid.End X) where
  /-- The left component in `X`. -/
  left : X
  /-- The right component in `Y`. -/
  right : Y
  deriving DecidableEq

attribute [pp_using_anonymous_constructor] SemidirectProduct

/-- Scoped notation `X ⋊ₘ[φ] Y` for the monoid semidirect product `Monoid.SemidirectProduct`. -/
scoped notation:35 X " ⋊ₘ[" φ:35 "] " Y:35 => Monoid.SemidirectProduct X Y φ

namespace SemidirectProduct
section MonoidAPI

variable {X Y : Type*} [Monoid X] [Monoid Y] {φ : Y →* Monoid.End X}

/-- Underlying bijection between `X ⋊ₘ[φ] Y` and the Cartesian product `X × Y`. -/
@[simps] def equivProd : (X ⋊ₘ[φ] Y) ≃ X × Y where
  toFun z := ⟨z.left, z.right⟩
  invFun p := ⟨p.1, p.2⟩

/-- Definitional unfolding of `Monoid.SemidirectProduct.equivProd`. -/
lemma equivProd_def :
    equivProd (X := X) (Y := Y) (φ := φ) =
      ⟨fun z ↦ (z.left, z.right), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Finite type structure on `X ⋊ₘ[φ] Y` when both factors are finite. -/
instance instFintype [Fintype X] [Fintype Y] : Fintype (X ⋊ₘ[φ] Y) :=
  Fintype.ofEquiv (X × Y) (equivProd (φ := φ)).symm

/-- Cardinality of a finite monoid semidirect product `X ⋊ₘ[φ] Y`. -/
@[simp, grind =] theorem card [Fintype X] [Fintype Y] :
    Fintype.card (X ⋊ₘ[φ] Y) = Fintype.card X * Fintype.card Y :=
  (Fintype.card_congr (equivProd (φ := φ))).trans (Fintype.card_prod X Y)

/-- Twisted multiplication `⟨x₁, y₁⟩ * ⟨x₂, y₂⟩ = ⟨x₁ * φ y₁ x₂, y₁ * y₂⟩` on `X ⋊ₘ[φ] Y`. -/
instance instMul : Mul (X ⋊ₘ[φ] Y) where mul a b := ⟨a.left * φ a.right b.left, a.right * b.right⟩

/-- Definitional unfolding of multiplication in `X ⋊ₘ[φ] Y`. -/
lemma mul_def (a b : SemidirectProduct X Y φ) :
    a * b = ⟨a.left * φ a.right b.left, a.right * b.right⟩ := rfl

/-- Left component of a product in `X ⋊ₘ[φ] Y`. -/
@[simp, grind =] theorem mul_left (a b : X ⋊ₘ[φ] Y) :
    (a * b).left = a.left * φ a.right b.left := rfl

/-- Right component of a product in `X ⋊ₘ[φ] Y`. -/
@[simp, grind =] theorem mul_right (a b : X ⋊ₘ[φ] Y) : (a * b).right = a.right * b.right := rfl

/-- Product of two explicit pairs in `X ⋊ₘ[φ] Y`. -/
@[simp, grind =] theorem mk_mul_mk (x₁ x₂ : X) (y₁ y₂ : Y) :
    (⟨x₁, y₁⟩ : X ⋊ₘ[φ] Y) * ⟨x₂, y₂⟩ = ⟨x₁ * φ y₁ x₂, y₁ * y₂⟩ := rfl

/-- Identity element `⟨1, 1⟩` of `X ⋊ₘ[φ] Y`. -/
instance instOne : One (X ⋊ₘ[φ] Y) where one := ⟨1, 1⟩

/-- Definitional unfolding of `1` in `X ⋊ₘ[φ] Y`. -/
lemma one_def : (1 : X ⋊ₘ[φ] Y) = ⟨1, 1⟩ := rfl

/-- Left component of `1` in `X ⋊ₘ[φ] Y`. -/
@[simp, grind =] theorem one_left : (1 : X ⋊ₘ[φ] Y).left = 1 := rfl

/-- Right component of `1` in `X ⋊ₘ[φ] Y`. -/
@[simp, grind =] theorem one_right : (1 : X ⋊ₘ[φ] Y).right = 1 := rfl

/-- Monoid structure on `X ⋊ₘ[φ] Y`. -/
instance instMonoid : Monoid (X ⋊ₘ[φ] Y) where
  mul_assoc a b c := by
    ext
    · simp only [mul_left, map_mul, Monoid.End.coe_mul, Function.comp_apply, mul_right, mul_assoc]
    · simp only [mul_right, mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

/-- Default inhabitant `1 = ⟨1, 1⟩` of `X ⋊ₘ[φ] Y`. -/
instance instInhabited : Inhabited (X ⋊ₘ[φ] Y) := ⟨1⟩

/-- The canonical monoid embedding `inl : X →* X ⋊ₘ[φ] Y` sending `x` to `⟨x, 1⟩`. -/
def inl : X →* X ⋊ₘ[φ] Y where
  toFun x := ⟨x, 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

/-- Definitional unfolding of `Monoid.SemidirectProduct.inl`. -/
lemma inl_def (x : X) : (inl x : X ⋊ₘ[φ] Y) = ⟨x, 1⟩ := rfl

/-- Left component of `inl x`. -/
@[simp, grind =] theorem left_inl (x : X) : (inl x : X ⋊ₘ[φ] Y).left = x := rfl

/-- Right component of `inl x`. -/
@[simp, grind =] theorem right_inl (x : X) : (inl x : X ⋊ₘ[φ] Y).right = 1 := rfl

/-- The canonical left inclusion `inl` is injective. -/
theorem inl_injective : Function.Injective (inl : X → X ⋊ₘ[φ] Y) :=
  Function.injective_iff_hasLeftInverse.2 ⟨left, left_inl⟩

/-- Injectivity characterization for `inl`. -/
@[simp, grind =] theorem inl_inj {x₁ x₂ : X} : (inl x₁ : X ⋊ₘ[φ] Y) = inl x₂ ↔ x₁ = x₂ :=
  inl_injective.eq_iff

/-- The canonical monoid section `inr : Y →* X ⋊ₘ[φ] Y` sending `y` to `⟨1, y⟩`. -/
def inr : Y →* X ⋊ₘ[φ] Y where
  toFun y := ⟨1, y⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

/-- Definitional unfolding of `Monoid.SemidirectProduct.inr`. -/
lemma inr_def (y : Y) : (inr y : X ⋊ₘ[φ] Y) = ⟨1, y⟩ := rfl

/-- Left component of `inr y`. -/
@[simp, grind =] theorem left_inr (y : Y) : (inr y : X ⋊ₘ[φ] Y).left = 1 := rfl

/-- Right component of `inr y`. -/
@[simp, grind =] theorem right_inr (y : Y) : (inr y : X ⋊ₘ[φ] Y).right = y := rfl

/-- The canonical right inclusion `inr` is injective. -/
theorem inr_injective : Function.Injective (inr : Y → X ⋊ₘ[φ] Y) :=
  Function.injective_iff_hasLeftInverse.2 ⟨right, right_inr⟩

/-- Injectivity characterization for `inr`. -/
@[simp, grind =] theorem inr_inj {y₁ y₂ : Y} : (inr y₁ : X ⋊ₘ[φ] Y) = inr y₂ ↔ y₁ = y₂ :=
  inr_injective.eq_iff

/-- The canonical projection homomorphism `rightHom : (X ⋊ₘ[φ] Y) →* Y`. -/
def rightHom : (X ⋊ₘ[φ] Y) →* Y where
  toFun := SemidirectProduct.right
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Monoid.SemidirectProduct.rightHom`. -/
lemma rightHom_def (z : X ⋊ₘ[φ] Y) : rightHom z = z.right := rfl

/-- Evaluation of `rightHom` on `z : X ⋊ₘ[φ] Y`. -/
@[simp, grind =] theorem rightHom_apply (z : X ⋊ₘ[φ] Y) : rightHom z = z.right := rfl

/-- Composition `rightHom.comp inl` is the trivial monoid homomorphism `1`. -/
@[simp, grind =] theorem rightHom_comp_inl :
    (rightHom : (X ⋊ₘ[φ] Y) →* Y).comp inl = 1 := by ext; simp

/-- Composition `rightHom.comp inr` is the identity monoid homomorphism on `Y`. -/
@[simp, grind =] theorem rightHom_comp_inr :
    (rightHom : (X ⋊ₘ[φ] Y) →* Y).comp inr = MonoidHom.id Y := by ext; simp

/-- Evaluation of `rightHom` on `inl x` yields `1`. -/
theorem rightHom_inl (x : X) : rightHom (inl x : X ⋊ₘ[φ] Y) = 1 := rfl

/-- Evaluation of `rightHom` on `inr y` yields `y`. -/
theorem rightHom_inr (y : Y) : rightHom (inr y : X ⋊ₘ[φ] Y) = y := rfl

/-- The canonical right projection `rightHom` is surjective. -/
theorem rightHom_surjective : Function.Surjective (rightHom : (X ⋊ₘ[φ] Y) → Y) :=
  Function.RightInverse.surjective (g := (inr : Y → X ⋊ₘ[φ] Y)) fun _ ↦ rfl

/-- Product formula `inl x * inr y = ⟨x, y⟩` in `X ⋊ₘ[φ] Y`. -/
theorem inl_mul_inr (x : X) (y : Y) : (inl x * inr y : X ⋊ₘ[φ] Y) = ⟨x, y⟩ := by ext <;> simp

/-- Reassembling an element `z : X ⋊ₘ[φ] Y` as `inl z.left * inr z.right`. -/
@[simp] theorem inl_left_mul_inr_right (z : X ⋊ₘ[φ] Y) : inl z.left * inr z.right = z := by
  ext <;> simp

/-- Every element `z : X ⋊ₘ[φ] Y` decomposes as `inl z.left * inr z.right`. -/
theorem eq_inl_mul_inr (z : X ⋊ₘ[φ] Y) : z = inl z.left * inr z.right :=
  (inl_left_mul_inr_right z).symm

/-- Unique left-to-right factorization `z = inl x * inr y` in `X ⋊ₘ[φ] Y`. -/
theorem existsUnique_inl_mul_inr (z : X ⋊ₘ[φ] Y) :
    ∃! xy : X × Y, z = inl xy.1 * inr xy.2 :=
  ⟨(z.left, z.right), eq_inl_mul_inr z, fun ⟨_, _⟩ h ↦ by
    dsimp only at h; rw [inl_mul_inr] at h
    exact Prod.ext (congrArg left h).symm (congrArg right h).symm⟩

/-- Action commutation relation `inr y * inl x = inl (φ y x) * inr y` in `X ⋊ₘ[φ] Y`. -/
theorem inr_mul_inl (y : Y) (x : X) : (inr y * inl x : X ⋊ₘ[φ] Y) = inl (φ y x) * inr y := by
  ext <;> simp

/-- Reversed product formula `inr y * inl x = ⟨φ y x, y⟩` in `X ⋊ₘ[φ] Y`. -/
theorem inr_mul_inl_eq_mk (y : Y) (x : X) : (inr y * inl x : X ⋊ₘ[φ] Y) = ⟨φ y x, y⟩ := by
  ext <;> simp

section Lift

variable {M : Type*} [Monoid M] (fX : X →* M) (fY : Y →* M)
  (h : ∀ y x, fY y * fX x = fX (φ y x) * fY y)

/-- Universal property of `X ⋊ₘ[φ] Y`: monoid homomorphisms `(X ⋊ₘ[φ] Y) →* M` correspond to
pairs `(fX, fY)` satisfying `fY y * fX x = fX (φ y x) * fY y`. -/
def lift : (X ⋊ₘ[φ] Y) →* M where
  toFun z := fX z.left * fY z.right
  map_one' := by simp only [one_left, map_one, one_right, mul_one]
  map_mul' a b := by
    simp only [mul_left, mul_right, map_mul, mul_assoc]
    rw [← mul_assoc (fY a.right), h a.right b.left, mul_assoc]

/-- Evaluation of `lift fX fY h` on `inl x` gives `fX x`. -/
@[simp] theorem lift_inl (x : X) : lift fX fY h (inl x) = fX x := by
  simp only [lift, MonoidHom.coe_mk, OneHom.coe_mk, left_inl, right_inl, map_one, mul_one]

/-- Evaluation of `lift fX fY h` on `inr y` gives `fY y`. -/
@[simp] theorem lift_inr (y : Y) : lift fX fY h (inr y) = fY y := by
  simp only [lift, MonoidHom.coe_mk, OneHom.coe_mk, left_inr, map_one, right_inr, one_mul]

/-- Uniqueness of morphisms out of `X ⋊ₘ[φ] Y` given their restrictions to `inl` and `inr`. -/
theorem hom_ext {f g : (X ⋊ₘ[φ] Y) →* M}
    (hl : f.comp inl = g.comp inl) (hr : f.comp inr = g.comp inr) : f = g := by
  ext z; rw [← inl_left_mul_inr_right z, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl z.left) (DFunLike.congr_fun hr z.right)

end Lift

/-- Functoriality of `SemidirectProduct`: equivariant monoid homomorphisms `(u, v)` induce a
monoid homomorphism `(X ⋊ₘ[φ] Y) →* (X' ⋊ₘ[φ'] Y')`. -/
def map {X' Y' : Type*} [Monoid X'] [Monoid Y'] {φ' : Y' →* Monoid.End X'}
    (u : X →* X') (v : Y →* Y') (huv : ∀ y x, u (φ y x) = φ' (v y) (u x)) :
    (X ⋊ₘ[φ] Y) →* (X' ⋊ₘ[φ'] Y') where
  toFun z := ⟨u z.left, v z.right⟩
  map_one' := by ext <;> simp only [one_left, one_right, map_one]
  map_mul' a b := by ext <;> simp only [mul_left, mul_right, map_mul, huv]

/-- Left component of `map u v huv z`. -/
@[simp] theorem map_left {X' Y' : Type*} [Monoid X'] [Monoid Y'] {φ' : Y' →* Monoid.End X'}
    (u : X →* X') (v : Y →* Y') (huv : ∀ y x, u (φ y x) = φ' (v y) (u x)) (z : X ⋊ₘ[φ] Y) :
    (map u v huv z).left = u z.left := rfl

/-- Right component of `map u v huv z`. -/
@[simp] theorem map_right {X' Y' : Type*} [Monoid X'] [Monoid Y'] {φ' : Y' →* Monoid.End X'}
    (u : X →* X') (v : Y →* Y') (huv : ∀ y x, u (φ y x) = φ' (v y) (u x)) (z : X ⋊ₘ[φ] Y) :
    (map u v huv z).right = v z.right := rfl

/-- The *left-factor submonoid* $X^N = \iota_1^{-1}(N) \le X$ of a submonoid
$N \le X \rtimes_\varphi Y$. -/
def leftSubmonoid (N : Submonoid (X ⋊ₘ[φ] Y)) : Submonoid X :=
  N.comap (inl : X →* X ⋊ₘ[φ] Y)

/-- Definitional unfolding of `Monoid.SemidirectProduct.leftSubmonoid`. -/
lemma leftSubmonoid_def (N : Submonoid (X ⋊ₘ[φ] Y)) :
    leftSubmonoid N = N.comap (inl : X →* X ⋊ₘ[φ] Y) := rfl

/-- Membership characterization for `Monoid.SemidirectProduct.leftSubmonoid`. -/
@[simp, grind =] theorem mem_leftSubmonoid_iff {N : Submonoid (X ⋊ₘ[φ] Y)} {x : X} :
    x ∈ leftSubmonoid N ↔ (inl x : X ⋊ₘ[φ] Y) ∈ N := Iff.rfl

end MonoidAPI
end SemidirectProduct

/-- Nontrivial monoid action of `(ℕ, *, 1)` on `Multiplicative ℕ` by scalar multiplication of
exponents: `n ↦ (ofAdd k ↦ ofAdd (n * k))`. -/
def natPowEndHom : ℕ →* Monoid.End (Multiplicative ℕ) where
  toFun n :=
    { toFun := fun x ↦ Multiplicative.ofAdd (n * Multiplicative.toAdd x)
      map_one' := by simp only [toAdd_one, mul_zero, ofAdd_zero]
      map_mul' := fun x₁ x₂ ↦ by simp only [toAdd_mul, mul_add, ofAdd_add] }
  map_one' := by ext x; change Multiplicative.ofAdd (1 * Multiplicative.toAdd x) = x; simp
  map_mul' n₁ n₂ := by ext x; change Multiplicative.ofAdd ((n₁ * n₂) * Multiplicative.toAdd x) =
    Multiplicative.ofAdd (n₁ * Multiplicative.toAdd (Multiplicative.ofAdd
      (n₂ * Multiplicative.toAdd x))); simp only [toAdd_ofAdd, mul_assoc]

/-- Evaluation of `Monoid.natPowEndHom`. -/
@[simp] lemma natPowEndHom_apply (n : ℕ) (x : Multiplicative ℕ) :
    natPowEndHom n x = Multiplicative.ofAdd (n * Multiplicative.toAdd x) := rfl

end Monoid

/-! ### 4. Group Specializations, Units, Idempotents, and Submonoid Decomposition -/

namespace Group

/-- When `Y` is a group and `X` is a monoid, monoid homomorphisms `Y →* MulAut X` correspond
bijectively to monoid homomorphisms `Y →* Monoid.End X`. -/
def mulAutHomEquivMonoidEndHom {X Y : Type*} [Monoid X] [Group Y] :
    (Y →* MulAut X) ≃ (Y →* Monoid.End X) where
  toFun ψ :=
    { toFun := fun y ↦ (ψ y).toMonoidHom
      map_one' := by ext x; rw [map_one]; rfl
      map_mul' := fun y₁ y₂ ↦ by ext x; rw [map_mul]; rfl }
  invFun φ :=
    { toFun := fun y ↦
        { toFun := φ y, invFun := φ y⁻¹
          left_inv := fun x ↦ by
            change (φ y⁻¹ * φ y) x = x; rw [← map_mul, inv_mul_cancel, map_one]; rfl
          right_inv := fun x ↦ by
            change (φ y * φ y⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          map_mul' := (φ y).map_mul }
      map_one' := by ext x; change (φ 1) x = (1 : MulAut X) x; rw [map_one]; rfl
      map_mul' := fun y₁ y₂ ↦ by
        ext x; change (φ (y₁ * y₂)) x = (φ y₁) ((φ y₂) x); rw [map_mul]; rfl }
  left_inv _ := by ext y x; rfl
  right_inv _ := by ext y x; rfl

/-- Forward evaluation of `Group.mulAutHomEquivMonoidEndHom`. -/
@[simp, grind =] lemma mulAutHomEquivMonoidEndHom_apply {X Y : Type*} [Monoid X] [Group Y]
    (ψ : Y →* MulAut X) (y : Y) (x : X) : mulAutHomEquivMonoidEndHom ψ y x = ψ y x := by
  change (ψ y).toMonoidHom x = ψ y x; rfl

/-- Inverse evaluation of `Group.mulAutHomEquivMonoidEndHom`. -/
@[simp, grind =] lemma mulAutHomEquivMonoidEndHom_symm_apply {X Y : Type*} [Monoid X] [Group Y]
    (φ : Y →* Monoid.End X) (y : Y) (x : X) : mulAutHomEquivMonoidEndHom.symm φ y x = φ y x := rfl

end Group

namespace Monoid.SemidirectProduct

open scoped Monoid

section GroupSpecialization
variable {X Y : Type*} [Group X] [Group Y] {φ : Y →* Monoid.End X}

/-- Inverse `⟨x, y⟩⁻¹ = ⟨φ y⁻¹ x⁻¹, y⁻¹⟩` on `X ⋊ₘ[φ] Y` when both factors are groups. -/
instance instInv : Inv (X ⋊ₘ[φ] Y) where inv z := ⟨φ z.right⁻¹ z.left⁻¹, z.right⁻¹⟩

/-- Left component of `z⁻¹` in a group semidirect product `X ⋊ₘ[φ] Y`. -/
@[simp] theorem inv_left (z : X ⋊ₘ[φ] Y) : z⁻¹.left = φ z.right⁻¹ z.left⁻¹ := rfl

/-- Right component of `z⁻¹` in a group semidirect product `X ⋊ₘ[φ] Y`. -/
@[simp] theorem inv_right (z : X ⋊ₘ[φ] Y) : z⁻¹.right = z.right⁻¹ := rfl

/-- Group structure on `X ⋊ₘ[φ] Y` when both `X` and `Y` are groups. -/
instance instGroup : Group (X ⋊ₘ[φ] Y) where
  inv_mul_cancel z := by
    ext
    · simp only [mul_left, inv_left, inv_right, ← map_mul, inv_mul_cancel, map_one, one_left]
    · simp only [mul_right, inv_right, inv_mul_cancel, one_right]

/-- When `X` and `Y` are groups, `X ⋊ₘ[φ] Y` is canonically isomorphic as a group to Mathlib's
group semidirect product `X ⋊[Group.mulAutHomEquivMonoidEndHom.symm φ] Y`. -/
@[simps!] def mulEquivGroupSemidirect :
    (X ⋊ₘ[φ] Y) ≃* (X ⋊[Group.mulAutHomEquivMonoidEndHom.symm φ] Y) where
  toFun z := ⟨z.left, z.right⟩
  invFun z := ⟨z.left, z.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp

end GroupSpecialization

section GroupRightFactor
variable {P G : Type*} [Monoid P] [Group G] {φ : G →* Monoid.End P}

private lemma apply_inv_self (φ : G →* Monoid.End P) (g : G) (p : P) :
    φ g (φ g⁻¹ p) = p := by
  change (φ g * φ g⁻¹) p = (1 : Monoid.End P) p
  rw [← map_mul, mul_inv_cancel, map_one]

private lemma inv_apply_self (φ : G →* Monoid.End P) (g : G) (p : P) :
    φ g⁻¹ (φ g p) = p := by
  change (φ g⁻¹ * φ g) p = (1 : Monoid.End P) p
  rw [← map_mul, inv_mul_cancel, map_one]

/-- Conjugation identity $\iota_2(g)\,\iota_1(p)\,\iota_2(g^{-1}) = \iota_1(\varphi(g)(p))$ in
$P \rtimes_\varphi G$. -/
theorem inr_conj_inl (g : G) (p : P) :
    (inr g * inl p * inr g⁻¹ : P ⋊ₘ[φ] G) = inl (φ g p) := by
  ext <;> simp

/-- Commutation relation $\iota_1(p)\,\iota_2(g) = \iota_2(g)\,\iota_1(\varphi(g^{-1})(p))$ in
$P \rtimes_\varphi G$. -/
theorem inl_mul_inr_eq_inr_mul_inl (p : P) (g : G) :
    (inl p * inr g : P ⋊ₘ[φ] G) = inr g * inl (φ g⁻¹ p) := by
  ext <;> simp [apply_inv_self]

/-- Unique right-to-left factorization $x = \iota_2(g)\,\iota_1(p)$ in $P \rtimes_\varphi G$. -/
theorem existsUnique_inr_mul_inl (x : P ⋊ₘ[φ] G) :
    ∃! gp : G × P, x = inr gp.1 * inl gp.2 := by
  refine ⟨(x.right, φ x.right⁻¹ x.left), ?_, fun ⟨g, p⟩ h ↦ ?_⟩
  · dsimp only; rw [← inl_mul_inr_eq_inr_mul_inl, ← eq_inl_mul_inr]
  · dsimp only at h; rw [inr_mul_inl_eq_mk] at h
    have hg : g = x.right := (congrArg right h).symm
    have hp : φ g p = x.left := (congrArg left h).symm
    exact Prod.ext hg (by rw [← hg, ← hp, inv_apply_self])

/-- An element $x \in P \rtimes_\varphi G$ has the form $\iota_2(g_1)\,\iota_1(p)\,\iota_2(g_2)$
if and only if $x_1$ lies in the $\varphi(G)$-orbit of $p$. -/
theorem exists_inr_mul_inl_mul_inr_iff {x : P ⋊ₘ[φ] G} {p : P} :
    (∃ g₁ g₂ : G, x = inr g₁ * inl p * inr g₂) ↔ ∃ g : G, x.left = φ g p :=
  ⟨fun ⟨g₁, _, hx⟩ ↦ ⟨g₁, by rw [hx]; simp⟩,
    fun ⟨g, hg⟩ ↦ ⟨g, g⁻¹ * x.right, by ext <;> simp [hg]⟩⟩

/-- An element $x \in P \rtimes_\varphi G$ is a unit if and only if its left component $x_1$ is a
unit in $P$. -/
@[grind =] theorem isUnit_iff_isUnit_left {x : P ⋊ₘ[φ] G} : IsUnit x ↔ IsUnit x.left := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · subst hu
    have h1 := u.val_inv; have h2 := u.inv_val
    have hr : u.inv.right = u.val.right⁻¹ := eq_inv_of_mul_eq_one_right (congrArg right h1)
    have hl1 : u.val.left * φ u.val.right u.inv.left = 1 := congrArg left h1
    have hl2 : φ u.val.right u.inv.left * u.val.left = 1 := by
      have h := congrArg (φ u.val.right) (congrArg left h2)
      rwa [mul_left, one_left, map_mul, hr, apply_inv_self, map_one] at h
    exact ⟨⟨u.val.left, φ u.val.right u.inv.left, hl1, hl2⟩, rfl⟩
  · refine ⟨⟨x, ⟨φ x.right⁻¹ ↑u⁻¹, x.right⁻¹⟩, ?_, ?_⟩, rfl⟩
    · ext
      · simp only [mul_left, apply_inv_self, ← hu, Units.mul_inv, one_left]
      · simp
    · ext
      · simp only [mul_left, ← hu, ← map_mul, Units.inv_mul, map_one, one_left]
      · simp

/-- An element $x \in P \rtimes_\varphi G$ is idempotent if and only if $x_1$ is idempotent in $P$
and $x_2 = 1$. -/
theorem isIdempotentElem_iff {x : P ⋊ₘ[φ] G} :
    IsIdempotentElem x ↔ IsIdempotentElem x.left ∧ x.right = 1 := by
  rw [← InverseSemigroup.mem_idempotents_iff_isIdempotentElem,
    ← InverseSemigroup.mem_idempotents_iff_isIdempotentElem,
    InverseSemigroup.mem_idempotents_iff, InverseSemigroup.mem_idempotents_iff,
    SemidirectProduct.ext_iff, mul_left, mul_right]
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · have hr1 : x.right = 1 := mul_left_cancel (hr.trans (mul_one x.right).symm)
    rw [hr1, map_one] at hl; exact ⟨hl, hr1⟩
  · rw [hr, map_one, mul_one]; exact ⟨hl, rfl⟩

/-- When $P$ is an idempotent monoid and $G$ is a group, $x \in P \rtimes_\varphi G$ is idempotent
if and only if $x_2 = 1$. -/
theorem isIdempotentElem_iff_right_eq_one [Semigroup.IsIdempotentMonoid P] {x : P ⋊ₘ[φ] G} :
    IsIdempotentElem x ↔ x.right = 1 :=
  isIdempotentElem_iff.trans (and_iff_right (Semigroup.IsIdempotentMonoid.isIdempotentElem x.left))

/-- When $P$ is an idempotent monoid and $G$ is a group, $E(P \rtimes_\varphi G) =
\mathrm{im}(\iota_1)$. -/
theorem idempotents_eq_range_inl [Semigroup.IsIdempotentMonoid P] (φ : G →* Monoid.End P) :
    InverseSemigroup.idempotents (P ⋊ₘ[φ] G) = Set.range (inl : P → P ⋊ₘ[φ] G) :=
  Set.ext fun x ↦ by
    rw [InverseSemigroup.mem_idempotents_iff_isIdempotentElem,
      isIdempotentElem_iff_right_eq_one, Set.mem_range]
    exact ⟨fun hr ↦ ⟨x.left, SemidirectProduct.ext rfl hr.symm⟩,
      fun ⟨p, hp⟩ ↦ hp ▸ right_inl p⟩

/-- If $N \le P \rtimes_\varphi G$ contains $\mathrm{im}(\iota_2)$, then $x \in N$ iff
$x_1 \in P^N$. -/
theorem mem_iff_left_mem {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) {x : P ⋊ₘ[φ] G} :
    x ∈ N ↔ x.left ∈ leftSubmonoid N := by
  refine ⟨fun hx ↦ mem_leftSubmonoid_iff.mpr ?_, fun hp ↦ ?_⟩
  · have h_eq : (inl x.left : P ⋊ₘ[φ] G) = x * inr x.right⁻¹ := by ext <;> simp
    rw [h_eq]; exact N.mul_mem hx (hG ⟨x.right⁻¹, rfl⟩)
  · rw [eq_inl_mul_inr x]
    exact N.mul_mem (mem_leftSubmonoid_iff.mp hp) (hG ⟨x.right, rfl⟩)

/-- If $N \le P \rtimes_\varphi G$ contains $\mathrm{im}(\iota_2)$, then $P^N$ is
$\varphi(G)$-invariant. -/
theorem smul_mem_leftSubmonoid {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) (g : G) {p : P}
    (hp : p ∈ leftSubmonoid N) :
    φ g p ∈ leftSubmonoid N := by
  rw [mem_leftSubmonoid_iff, ← inr_conj_inl]
  exact N.mul_mem (N.mul_mem (hG ⟨g, rfl⟩) (mem_leftSubmonoid_iff.mp hp)) (hG ⟨g⁻¹, rfl⟩)

/-- Restriction of the action $\varphi : G \to^* \mathrm{End}_{\mathrm{Mon}}(P)$ to the
$\varphi(G)$-invariant submonoid `leftSubmonoid N` when $\mathrm{im}(\iota_2) \le N$. -/
def restrictAction {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) :
    G →* Monoid.End (leftSubmonoid N) where
  toFun g :=
    { toFun := fun p ↦ ⟨φ g p.val, smul_mem_leftSubmonoid hG g p.property⟩
      map_one' := Subtype.ext (map_one (φ g))
      map_mul' := fun p₁ p₂ ↦ Subtype.ext (map_mul (φ g) p₁.val p₂.val) }
  map_one' := MonoidHom.ext fun p ↦ Subtype.ext (by change φ 1 p.val = p.val; rw [map_one]; rfl)
  map_mul' g₁ g₂ := MonoidHom.ext fun p ↦ Subtype.ext
    (by change φ (g₁ * g₂) p.val = φ g₁ (φ g₂ p.val); rw [map_mul]; rfl)

/-- Definitional unfolding of `Monoid.SemidirectProduct.restrictAction`. -/
lemma restrictAction_def {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) (g : G) (p : leftSubmonoid N) :
    restrictAction hG g p = ⟨φ g p.val, smul_mem_leftSubmonoid hG g p.property⟩ := rfl

/-- Underlying $P$-value of `Monoid.SemidirectProduct.restrictAction`. -/
@[simp, grind =] theorem coe_restrictAction_apply {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) (g : G) (p : leftSubmonoid N) :
    ((restrictAction hG g p : leftSubmonoid N) : P) = φ g p.val := rfl

/-- Monoid isomorphism $(P^N) \rtimes_{\varphi|_{P^N}} G \simeq^* N$ for any submonoid
$N \le P \rtimes_\varphi G$ containing $\mathrm{im}(\iota_2)$. -/
def submonoidSemidirectEquiv {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) :
    (leftSubmonoid N) ⋊ₘ[restrictAction hG] G ≃* N where
  toFun x := ⟨⟨x.left.val, x.right⟩, (mem_iff_left_mem hG).mpr x.left.property⟩
  invFun y := ⟨⟨y.val.left, (mem_iff_left_mem hG).mp y.property⟩, y.val.right⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

/-- Definitional unfolding of `Monoid.SemidirectProduct.submonoidSemidirectEquiv`. -/
lemma submonoidSemidirectEquiv_def {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N)
    (x : (leftSubmonoid N) ⋊ₘ[restrictAction hG] G) :
    submonoidSemidirectEquiv hG x =
      ⟨⟨x.left.val, x.right⟩, (mem_iff_left_mem hG).mpr x.left.property⟩ := rfl

/-- Forward evaluation of `Monoid.SemidirectProduct.submonoidSemidirectEquiv`. -/
@[simp, grind =] theorem submonoidSemidirectEquiv_apply {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N)
    (x : (leftSubmonoid N) ⋊ₘ[restrictAction hG] G) :
    submonoidSemidirectEquiv hG x =
      ⟨⟨x.left.val, x.right⟩, (mem_iff_left_mem hG).mpr x.left.property⟩ := rfl

/-- Inverse evaluation of `Monoid.SemidirectProduct.submonoidSemidirectEquiv`. -/
@[simp, grind =] theorem submonoidSemidirectEquiv_symm_apply {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) (y : N) :
    (submonoidSemidirectEquiv hG).symm y =
      ⟨⟨y.val.left, (mem_iff_left_mem hG).mp y.property⟩, y.val.right⟩ := rfl

/-- Every element $x = (p, g) \in P \rtimes_\varphi G$ is $\mathcal{R}$-related to
$\iota_1(p) = (p, 1)$. -/
theorem greenR_inl_left (x : P ⋊ₘ[φ] G) : Semigroup.GreenR x (inl x.left) :=
  Semigroup.greenR_monoid_iff.mpr
    ⟨⟨inr x.right, (eq_inl_mul_inr x).symm⟩, ⟨inr x.right⁻¹, by ext <;> simp⟩⟩

/-- Inverse-semigroup involution $(p, g)^* = (\varphi(g^{-1})(p), g^{-1})$ on $P \rtimes_\varphi G$
for an idempotent monoid $P$ and group $G$. -/
instance instStar : Star (P ⋊ₘ[φ] G) where
  star x := ⟨φ x.right⁻¹ x.left, x.right⁻¹⟩

/-- Definitional unfolding of `star` on `P ⋊ₘ[φ] G`. -/
lemma star_def (x : P ⋊ₘ[φ] G) : star x = ⟨φ x.right⁻¹ x.left, x.right⁻¹⟩ := rfl

/-- Left component of `star x` in $P \rtimes_\varphi G$. -/
@[simp, grind =] theorem star_left (x : P ⋊ₘ[φ] G) : (star x).left = φ x.right⁻¹ x.left := rfl

/-- Right component of `star x` in $P \rtimes_\varphi G$. -/
@[simp, grind =] theorem star_right (x : P ⋊ₘ[φ] G) : (star x).right = x.right⁻¹ := rfl

/-- Factorization of $(p, g)^*$ as $\iota_2(g^{-1})\,\iota_1(p)$ in $P \rtimes_\varphi G$. -/
theorem star_eq_inr_inv_mul_inl (x : P ⋊ₘ[φ] G) : star x = inr x.right⁻¹ * inl x.left := by
  ext <;> simp

/-- Involutive star instance $((p, g)^*)^* = (p, g)$ on $P \rtimes_\varphi G$. -/
instance instInvolutiveStar : InvolutiveStar (P ⋊ₘ[φ] G) where
  star_involutive x := by ext <;> simp [apply_inv_self]

/-- Any submonoid $N \le P \rtimes_\varphi G$ containing $\mathrm{im}(\iota_2)$ is closed under
`star`. -/
theorem star_mem_of_mrange_inr_le {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) {x : P ⋊ₘ[φ] G} (hx : x ∈ N) :
    star x ∈ N := by
  rw [star_eq_inr_inv_mul_inl]
  exact N.mul_mem (hG ⟨x.right⁻¹, rfl⟩) (mem_leftSubmonoid_iff.mp ((mem_iff_left_mem hG).mp hx))


end GroupRightFactor

/-! ### 5. Inverse Monoid Structure and Green's Relations on Supremum Semidirect Products -/

section InverseMonoidStructure
variable {P G : Type*} [CommMonoid P] [Group G] {φ : G →* Monoid.End P}

/-- Anti-multiplicative involution `StarMul` on $P \rtimes_\varphi G$ when $P$ is commutative. -/
instance instStarMul : StarMul (P ⋊ₘ[φ] G) where
  star_mul x y := by
    ext
    · change φ (x.right * y.right)⁻¹ (x.left * φ x.right y.left) =
        φ y.right⁻¹ y.left * φ y.right⁻¹ (φ x.right⁻¹ x.left)
      rw [mul_inv_rev, map_mul, map_mul]
      change φ y.right⁻¹ (φ x.right⁻¹ x.left) * φ y.right⁻¹ (φ x.right⁻¹ (φ x.right y.left)) =
        φ y.right⁻¹ y.left * φ y.right⁻¹ (φ x.right⁻¹ x.left)
      rw [inv_apply_self, mul_comm]
    · simp

/-- Inverse semigroup structure on $P \rtimes_\varphi G$ for a commutative idempotent monoid $P$
and group $G$. -/
instance instInverseSemigroup [Semigroup.IsIdempotentMonoid P] : InverseSemigroup (P ⋊ₘ[φ] G) where
  mul_star_mul_self x := by
    ext
    · change (x.left * φ x.right (φ x.right⁻¹ x.left)) * φ (x.right * x.right⁻¹) x.left = x.left
      rw [apply_inv_self, mul_inv_cancel, map_one, Semigroup.IsIdempotentMonoid.mul_self]
      exact Semigroup.IsIdempotentMonoid.mul_self x.left
    · simp
  comm_of_idempotent {e f} he hf := by
    have he' : IsIdempotentElem e := he; have hf' : IsIdempotentElem f := hf
    have her : e.right = 1 := isIdempotentElem_iff_right_eq_one.mp he'
    have hfr : f.right = 1 := isIdempotentElem_iff_right_eq_one.mp hf'
    ext
    · change e.left * φ e.right f.left = f.left * φ f.right e.left
      rw [her, hfr, map_one]; exact mul_comm e.left f.left
    · simp [her, hfr]

/-- Inverse monoid structure on $P \rtimes_\varphi G$ for a commutative idempotent monoid $P$ and
group $G$. -/
instance instInverseMonoid [Semigroup.IsIdempotentMonoid P] : InverseMonoid (P ⋊ₘ[φ] G) := {}

/-- Every submonoid $N \le P \rtimes_\varphi G$ containing $\mathrm{im}(\iota_2)$ inherits an
`InverseMonoid` structure without multiplication diamond. -/
@[instance_reducible]
def submonoidInverseMonoid [Semigroup.IsIdempotentMonoid P] {N : Submonoid (P ⋊ₘ[φ] G)}
    (hG : MonoidHom.mrange (inr : G →* P ⋊ₘ[φ] G) ≤ N) : InverseMonoid N where
  toMonoid := inferInstance
  star x := ⟨star x.val, star_mem_of_mrange_inr_le hG x.property⟩
  star_involutive x := Subtype.ext (star_star x.val)
  star_mul x y := Subtype.ext (star_mul x.val y.val)
  mul_star_mul_self x := Subtype.ext (InverseSemigroup.mul_star_mul_self x.val)
  comm_of_idempotent {_ _} he hf :=
    Subtype.ext (InverseSemigroup.comm_of_idempotent
      (congrArg Subtype.val he) (congrArg Subtype.val hf))

end InverseMonoidStructure

section SupMonoidSemidirect
variable {L G : Type*} [SemilatticeSup L] [OrderBot L] [Group G]
  {φ : G →* Monoid.End (Semigroup.SupMonoid L)}

/-- On $\mathrm{SupMonoid}(L) \rtimes_\varphi G$, an element $x$ is a unit iff $x_1 = 1$. -/
theorem isUnit_supMonoid_iff {x : Semigroup.SupMonoid L ⋊ₘ[φ] G} : IsUnit x ↔ x.left = 1 :=
  isUnit_iff_isUnit_left.trans Semigroup.SupMonoid.isUnit_iff_eq_one

/-- The set of units of $\mathrm{SupMonoid}(L) \rtimes_\varphi G$ equals $\mathrm{im}(\iota_2)$. -/
theorem setOf_isUnit_supMonoid_eq_range_inr
    (φ : G →* Monoid.End (Semigroup.SupMonoid L)) :
    {x : Semigroup.SupMonoid L ⋊ₘ[φ] G | IsUnit x} =
      Set.range (inr : G → Semigroup.SupMonoid L ⋊ₘ[φ] G) :=
  Set.ext fun x ↦ by
    rw [Set.mem_ofPred_eq, isUnit_supMonoid_iff, Set.mem_range]
    exact ⟨fun h ↦ ⟨x.right, SemidirectProduct.ext h.symm rfl⟩,
      fun ⟨g, hg⟩ ↦ hg ▸ left_inr g⟩

/-- On $\mathrm{SupMonoid}(L) \rtimes_\varphi G$, $x \le_{\mathcal{R}} y$ holds iff $y_1 \le x_1$
in $L$. -/
theorem greenRLE_supMonoid_iff {x y : Semigroup.SupMonoid L ⋊ₘ[φ] G} :
    Semigroup.GreenRLE x y ↔ y.left ≤ x.left := by
  rw [Semigroup.greenRLE_monoid_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hl : y.left.toSup ⊔ (φ y.right u.left).toSup = x.left.toSup := by
      simpa only [mul_left, Semigroup.SupMonoid.toSup_mul] using
        congrArg (fun z ↦ z.left.toSup) hu
    exact Semigroup.SupMonoid.le_iff.mpr (hl ▸ le_sup_left)
  · refine ⟨⟨φ y.right⁻¹ x.left, y.right⁻¹ * x.right⟩, ?_⟩
    refine SemidirectProduct.ext ?_ (by simp)
    simp only [mul_left, apply_inv_self]
    exact Semigroup.SupMonoid.le_iff_mul_eq_right.mp hle

/-- On $\mathrm{SupMonoid}(L) \rtimes_\varphi G$, $x \mathrel{\mathcal{R}} y$ holds iff
$x_1 = y_1$. -/
theorem greenR_supMonoid_iff {x y : Semigroup.SupMonoid L ⋊ₘ[φ] G} :
    Semigroup.GreenR x y ↔ x.left = y.left := by
  rw [Semigroup.greenR_iff, greenRLE_supMonoid_iff, greenRLE_supMonoid_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- On $\mathrm{SupMonoid}(L) \rtimes_\varphi G$, $x \le_{\mathcal{J}} y$ holds iff
$\exists g \in G,\; \varphi(g)(y_1) \le x_1$. -/
theorem greenJLE_supMonoid_iff {x y : Semigroup.SupMonoid L ⋊ₘ[φ] G} :
    Semigroup.GreenJLE x y ↔ ∃ g : G, φ g y.left ≤ x.left := by
  rw [Semigroup.greenJLE_monoid_iff]
  refine ⟨fun ⟨u, v, huv⟩ ↦ ⟨u.right, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hl : (u.left.toSup ⊔ (φ u.right y.left).toSup) ⊔
        (φ (u.right * y.right) v.left).toSup = x.left.toSup := by
      simpa only [mul_left, mul_right, Semigroup.SupMonoid.toSup_mul] using
        congrArg (fun z ↦ z.left.toSup) huv
    exact Semigroup.SupMonoid.le_iff.mpr (hl ▸ le_sup_right.trans le_sup_left)
  · refine ⟨⟨x.left, g⟩, inr ((g * y.right)⁻¹ * x.right), ?_⟩
    have hmul : x.left * φ g y.left = x.left := by
      rw [mul_comm]; exact Semigroup.SupMonoid.le_iff_mul_eq_right.mp hg
    exact SemidirectProduct.ext (by simp [hmul]) (by simp [mul_assoc])

/-- On $\mathrm{SupMonoid}(L) \rtimes_\varphi G$, $x \mathrel{\mathcal{J}} y$ holds iff each left
component dominates a $G$-translate of the other in $L$. -/
theorem greenJ_supMonoid_iff {x y : Semigroup.SupMonoid L ⋊ₘ[φ] G} :
    Semigroup.GreenJ x y ↔
      (∃ g : G, φ g y.left ≤ x.left) ∧ ∃ h : G, φ h x.left ≤ y.left :=
  Semigroup.greenJ_iff.trans (and_congr greenJLE_supMonoid_iff greenJLE_supMonoid_iff)

end SupMonoidSemidirect

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses on `Finset (Fin 2) ⋊ Perm (Fin 2)` -/

section ConcreteWitnesses

/-- Order automorphism of `Finset α` induced by a permutation $\sigma \in \mathrm{Perm}(\alpha)$
via direct image. -/
def finsetPermOrderIso {α : Type*} (σ : Equiv.Perm α) : Finset α ≃o Finset α where
  toFun s := s.map σ.toEmbedding
  invFun s := s.map σ⁻¹.toEmbedding
  left_inv s := by
    ext x
    simp only [Finset.mem_map_equiv, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv s := by
    ext x
    simp only [Finset.mem_map_equiv, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.apply_symm_apply]
  map_rel_iff' := Finset.map_subset_map

/-- Definitional unfolding of `Monoid.SemidirectProduct.finsetPermOrderIso`. -/
lemma finsetPermOrderIso_def {α : Type*} (σ : Equiv.Perm α) (s : Finset α) :
    finsetPermOrderIso σ s = s.map σ.toEmbedding := rfl

/-- Evaluation of `Monoid.SemidirectProduct.finsetPermOrderIso`. -/
@[simp, grind =] theorem finsetPermOrderIso_apply {α : Type*} (σ : Equiv.Perm α) (s : Finset α) :
    finsetPermOrderIso σ s = s.map σ.toEmbedding := rfl

/-- Action of $\mathrm{Perm}(\alpha)$ on `Semigroup.SupMonoid (Finset α)` by monoid
endomorphisms. -/
def finsetPermAction (α : Type*) [DecidableEq α] :
    Equiv.Perm α →* Monoid.End (Semigroup.SupMonoid (Finset α)) where
  toFun σ := Semigroup.SupMonoid.endOfOrderIso (finsetPermOrderIso σ)
  map_one' := MonoidHom.ext fun s ↦ Semigroup.SupMonoid.ext <| by
    change s.toSup.map (1 : Equiv.Perm α).toEmbedding = s.toSup; ext x; simp [← Equiv.Perm.inv_def]
  map_mul' σ τ := MonoidHom.ext fun s ↦ Semigroup.SupMonoid.ext <| by
    change s.toSup.map (σ * τ).toEmbedding = (s.toSup.map τ.toEmbedding).map σ.toEmbedding
    ext x; simp only [Finset.mem_map_equiv, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

/-- Definitional unfolding of `Monoid.SemidirectProduct.finsetPermAction`. -/
lemma finsetPermAction_def (α : Type*) [DecidableEq α] (σ : Equiv.Perm α) :
    finsetPermAction α σ = Semigroup.SupMonoid.endOfOrderIso (finsetPermOrderIso σ) := rfl

/-- Evaluation of `Monoid.SemidirectProduct.finsetPermAction`. -/
@[simp, grind =] theorem finsetPermAction_apply {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    (s : Semigroup.SupMonoid (Finset α)) :
    finsetPermAction α σ s = Semigroup.SupMonoid.ofSup (s.toSup.map σ.toEmbedding) := rfl

/-- The Boolean semidirect product
$\mathrm{SupMonoid}(\mathrm{Finset}(\mathrm{Fin}\,2)) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2)$ has
cardinality $8$. -/
theorem card_finsetFinTwo_semidirect :
    Fintype.card
      (Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2)) =
      8 := by
  rw [card, Semigroup.SupMonoid.card, Fintype.card_finset, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Noncommutativity witness on
$\mathrm{SupMonoid}(\mathrm{Finset}(\mathrm{Fin}\,2)) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2)$. -/
theorem exists_mul_comm_ne_finsetFinTwo :
    ∃ x y : Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2),
      x * y ≠ y * x := by
  refine ⟨⟨Semigroup.SupMonoid.ofSup {0}, Equiv.swap 0 1⟩,
    ⟨Semigroup.SupMonoid.ofSup {0}, 1⟩, fun h ↦ ?_⟩
  have hl := congrArg (fun z ↦ z.left.toSup) h
  rw [mk_mul_mk, mk_mul_mk, finsetPermAction_apply, finsetPermAction_apply,
    Semigroup.SupMonoid.ofSup_mul_ofSup, Semigroup.SupMonoid.ofSup_mul_ofSup,
    Semigroup.SupMonoid.toSup_ofSup, Semigroup.SupMonoid.toSup_ofSup] at hl
  revert hl; decide

/-- Non-idempotent unit witness $(\emptyset, (0\;1))$ in
$\mathrm{SupMonoid}(\mathrm{Finset}(\mathrm{Fin}\,2)) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2)$. -/
theorem exists_isUnit_and_not_isIdempotentElem_finsetFinTwo :
    ∃ x : Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2),
      IsUnit x ∧ ¬ IsIdempotentElem x := by
  refine ⟨inr (Equiv.swap 0 1), isUnit_supMonoid_iff.mpr rfl, ?_⟩
  rw [isIdempotentElem_iff_right_eq_one, right_inr]; decide

/-- Non-unit idempotent witness $(\{0\}, 1)$ in
$\mathrm{SupMonoid}(\mathrm{Finset}(\mathrm{Fin}\,2)) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2)$. -/
theorem exists_isIdempotentElem_and_not_isUnit_finsetFinTwo :
    ∃ x : Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2),
      IsIdempotentElem x ∧ ¬ IsUnit x := by
  refine ⟨inl (Semigroup.SupMonoid.ofSup ({0} : Finset (Fin 2))),
    isIdempotentElem_iff_right_eq_one.mpr rfl, ?_⟩
  rw [isUnit_supMonoid_iff, left_inl, Semigroup.SupMonoid.ext_iff, Semigroup.SupMonoid.toSup_ofSup,
    Semigroup.SupMonoid.toSup_one]; decide

/-- Strict separation between Green's $\mathcal{R}$ and $\mathcal{J}$ relations on
$\mathrm{SupMonoid}(\mathrm{Finset}(\mathrm{Fin}\,2)) \rtimes \mathrm{Perm}(\mathrm{Fin}\,2)$. -/
theorem exists_greenJ_and_not_greenR_finsetFinTwo :
    ∃ x y : Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2),
      Semigroup.GreenJ x y ∧ ¬ Semigroup.GreenR x y := by
  refine ⟨inl (Semigroup.SupMonoid.ofSup ({0} : Finset (Fin 2))),
    inl (Semigroup.SupMonoid.ofSup ({1} : Finset (Fin 2))), ?_, ?_⟩
  · rw [greenJ_supMonoid_iff]
    refine ⟨⟨Equiv.swap 0 1, ?_⟩, ⟨Equiv.swap 0 1, ?_⟩⟩ <;>
      · rw [left_inl, left_inl, finsetPermAction_apply, Semigroup.SupMonoid.le_iff,
          Semigroup.SupMonoid.toSup_ofSup, Semigroup.SupMonoid.toSup_ofSup]; decide
  · rw [greenR_supMonoid_iff, left_inl, left_inl, Semigroup.SupMonoid.ofSup_inj]; decide

/-- Proper $\mathrm{Perm}(\mathrm{Fin}\,2)$-containing submonoid
$\{\emptyset, \{0, 1\}\} \rtimes \mathrm{Perm}(\mathrm{Fin}\,2)$ of order $4$. -/
def finsetFinTwoPureSubmonoid :
    Submonoid
      (Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2)) where
  carrier := {x | x.left.toSup = ⊥ ∨ x.left.toSup = ⊤}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    change (x * y).left.toSup = ⊥ ∨ (x * y).left.toSup = ⊤
    rw [mul_left, Semigroup.SupMonoid.toSup_mul]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · left
      have hy' : y.left = 1 := Semigroup.SupMonoid.ext hy
      rw [hx, hy', map_one, Semigroup.SupMonoid.toSup_one, bot_sup_eq]
    · right
      rw [finsetPermAction_apply, Semigroup.SupMonoid.toSup_ofSup, hx, hy, bot_sup_eq,
        Finset.top_eq_univ, Finset.map_univ_equiv]
    · right; rw [hx, top_sup_eq]
    · right; rw [hx, top_sup_eq]

/-- Membership characterization for `Monoid.SemidirectProduct.finsetFinTwoPureSubmonoid`. -/
@[simp, grind =] theorem mem_finsetFinTwoPureSubmonoid_iff
    {x : Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2)} :
    x ∈ finsetFinTwoPureSubmonoid ↔ x.left.toSup = ⊥ ∨ x.left.toSup = ⊤ := Iff.rfl

/-- `finsetFinTwoPureSubmonoid` contains $\mathrm{im}(\iota_2)$ and hence carries an induced
`InverseMonoid` structure via `submonoidInverseMonoid`. -/
theorem mrange_inr_le_finsetFinTwoPureSubmonoid :
    MonoidHom.mrange
      (inr : Equiv.Perm (Fin 2) →*
        Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2)) ≤
      finsetFinTwoPureSubmonoid := by
  rintro x ⟨g, rfl⟩; exact Or.inl rfl

/-- `finsetFinTwoPureSubmonoid` is a proper submonoid ($N \ne \top$). -/
theorem finsetFinTwoPureSubmonoid_ne_top : finsetFinTwoPureSubmonoid ≠ ⊤ := by
  intro h
  have hmem : (inl (Semigroup.SupMonoid.ofSup ({0} : Finset (Fin 2))) :
      Semigroup.SupMonoid (Finset (Fin 2)) ⋊ₘ[finsetPermAction (Fin 2)] Equiv.Perm (Fin 2)) ∈
      finsetFinTwoPureSubmonoid := h.symm ▸ Submonoid.mem_top _
  rw [mem_finsetFinTwoPureSubmonoid_iff, left_inl, Semigroup.SupMonoid.toSup_ofSup,
    Finset.bot_eq_empty, Finset.top_eq_univ] at hmem
  revert hmem; decide

end ConcreteWitnesses

end Monoid.SemidirectProduct
