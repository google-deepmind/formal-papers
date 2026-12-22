module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.CompleteLattice

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Small.Basic

/-!
# Quantale Morphisms, Isomorphisms, Subquantales, Units, and Simplicity

This module develops foundational non-involutive quantale infrastructure on top of
`Mathlib.Algebra.Order.Quantale`:
- Left, right, and two-sided units in multiplicative structures and quantales
  (`Quantale.IsLeftUnit`, `Quantale.IsRightUnit`, `Quantale.IsTwoSidedUnit`);
- Predicate and `SetLike` bundled subquantales (`Quantale.IsSubquantale`, `Quantale.Subquantale`),
  with their inherited complete lattice, semigroup, and quantale structures (`sSup` coinciding with
  the ambient quantale's `sSup`), canonical inclusion `Quantale.Subquantale.subtype`, and complete
  lattice structure on `Quantale.Subquantale Q`;
- Non-involutive quantale homomorphisms (`Quantale.Hom`), homomorphic ranges (`Quantale.Hom.range`,
  `Quantale.Hom.rangeRestrict`), and quantale isomorphisms (`Quantale.Iso`, including
  `Quantale.Iso.ofBijective`);
- Simple quantales (`Quantale.IsSimple`), the universe-polymorphic quotient dichotomy
  (`Quantale.IsSimple.bijective_or_subsingleton_of_surjective`), isomorphism invariance
  (`Quantale.IsSimple.of_quantaleIso`), and positive/negative non-vacuity and non-tautology
  witnesses.

## Main declarations

- `Quantale.IsLeftUnit`, `Quantale.IsRightUnit`, `Quantale.IsTwoSidedUnit`,
  `Quantale.isTwoSidedUnit_one`.
- `Quantale.IsSubquantale`, `Quantale.isSubquantale_iff_sSup_mul`, `Quantale.Subquantale`,
  `Quantale.Subquantale.subtype`.
- `Quantale.Hom`, `Quantale.Hom.toMulHom`, `Quantale.Hom.id`, `Quantale.Hom.comp`,
  `Quantale.Hom.range`, `Quantale.Hom.rangeRestrict`, `Quantale.Hom.rangeRestrict_surjective`.
- `Quantale.Iso`, `Quantale.Iso.toOrderIso`, `Quantale.Iso.toMulEquiv`,
  `Quantale.Iso.toQuantaleHom`, `Quantale.Iso.refl`, `Quantale.Iso.symm`, `Quantale.Iso.trans`,
  `Quantale.Iso.ofBijective`.
- `Quantale.IsSimple`, `Quantale.IsSimple.bijective_or_subsingleton_of_surjective`,
  `Quantale.isSimple_of_forall_eq_bot_or_top`, `Quantale.isSimple_of_subsingleton`,
  `Quantale.IsSimple.of_quantaleIso`, `Quantale.Iso.isSimple_iff`.
- `Quantale.instIsQuantalePUnit`, `Quantale.isSimple_punit`,
  `Quantale.exists_nontrivial_unital_isSimple`, `Quantale.exists_nontrivial_unital_not_isSimple`,
  `Quantale.exists_isLeftUnit_and_not_isRightUnit`,
  `Quantale.exists_proper_nontrivial_subquantale`,
  `Quantale.exists_not_isSubquantale_of_mul_closed`.

## References

* Hongwei Wu, *The quantale of order-preserving maps*, arXiv:2202.08018 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Left, right, and two-sided units and subquantale predicates -/

namespace Quantale

section Units

variable {Q : Type*} [Mul Q]

/-- An element `e : Q` is a **left unit** if `e * a = a` for every `a : Q`. -/
def IsLeftUnit (e : Q) : Prop := ∀ a : Q, e * a = a

/-- Definitional formula for `Quantale.IsLeftUnit`. -/
theorem isLeftUnit_def (e : Q) : IsLeftUnit e = (∀ a : Q, e * a = a) := rfl

/-- Characterization of `Quantale.IsLeftUnit`. -/
@[simp, grind =]
theorem isLeftUnit_iff {e : Q} : IsLeftUnit e ↔ ∀ a : Q, e * a = a := Iff.rfl

/-- An element `e : Q` is a **right unit** if `a * e = a` for every `a : Q`. -/
def IsRightUnit (e : Q) : Prop := ∀ a : Q, a * e = a

/-- Definitional formula for `Quantale.IsRightUnit`. -/
theorem isRightUnit_def (e : Q) : IsRightUnit e = (∀ a : Q, a * e = a) := rfl

/-- Characterization of `Quantale.IsRightUnit`. -/
@[simp, grind =]
theorem isRightUnit_iff {e : Q} : IsRightUnit e ↔ ∀ a : Q, a * e = a := Iff.rfl

/-- An element `e : Q` is a **two-sided unit** if it is both a left unit and a right unit. -/
def IsTwoSidedUnit (e : Q) : Prop := IsLeftUnit e ∧ IsRightUnit e

/-- Definitional formula for `Quantale.IsTwoSidedUnit`. -/
theorem isTwoSidedUnit_def (e : Q) : IsTwoSidedUnit e = (IsLeftUnit e ∧ IsRightUnit e) := rfl

/-- Characterization of `Quantale.IsTwoSidedUnit`. -/
@[simp, grind =]
theorem isTwoSidedUnit_iff {e : Q} : IsTwoSidedUnit e ↔ IsLeftUnit e ∧ IsRightUnit e := Iff.rfl

/-- Any left unit coincides with any right unit. -/
theorem IsLeftUnit.eq_of_isRightUnit {e₁ e₂ : Q} (h₁ : IsLeftUnit e₁) (h₂ : IsRightUnit e₂) :
    e₁ = e₂ :=
  (h₂ e₁).symm.trans (h₁ e₂)

/-- Two-sided units are unique when they exist. -/
theorem IsTwoSidedUnit.eq_of_isTwoSidedUnit {e₁ e₂ : Q} (h₁ : IsTwoSidedUnit e₁)
    (h₂ : IsTwoSidedUnit e₂) : e₁ = e₂ :=
  h₁.1.eq_of_isRightUnit h₂.2

end Units

section MulOneClassUnits

variable {Q : Type*} [MulOneClass Q]

/-- The multiplicative identity `1` of a `MulOneClass` (in particular, a unital quantale) is a
left unit. -/
theorem isLeftUnit_one : IsLeftUnit (1 : Q) := one_mul

/-- The multiplicative identity `1` of a `MulOneClass` (in particular, a unital quantale) is a
right unit. -/
theorem isRightUnit_one : IsRightUnit (1 : Q) := mul_one

/-- The multiplicative identity `1` of a `MulOneClass` (in particular, a unital quantale) is a
two-sided unit. -/
theorem isTwoSidedUnit_one : IsTwoSidedUnit (1 : Q) := ⟨one_mul, mul_one⟩

/-- Any left unit in a `MulOneClass` equals `1`. -/
theorem IsLeftUnit.eq_one {e : Q} (h : IsLeftUnit e) : e = 1 :=
  h.eq_of_isRightUnit isRightUnit_one

/-- Any right unit in a `MulOneClass` equals `1`. -/
theorem IsRightUnit.eq_one {e : Q} (h : IsRightUnit e) : e = 1 :=
  (isLeftUnit_one.eq_of_isRightUnit h).symm

end MulOneClassUnits

section IsSubquantale

/-- A subset `T` of a quantale `Q` is a **subquantale** if it is nonempty and closed under
arbitrary suprema `sSup` and multiplication `*`. -/
def IsSubquantale {Q : Type*} [SupSet Q] [Mul Q] (T : Set Q) : Prop :=
  T.Nonempty ∧ (∀ s : Set Q, s ⊆ T → sSup s ∈ T) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)

section IsSubquantaleDefs

variable {Q : Type*} [SupSet Q] [Mul Q]

/-- Definitional formula for `Quantale.IsSubquantale`. -/
theorem isSubquantale_def (T : Set Q) :
    IsSubquantale T =
      (T.Nonempty ∧ (∀ s : Set Q, s ⊆ T → sSup s ∈ T) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)) :=
  rfl

/-- Characterization of `Quantale.IsSubquantale`. -/
@[simp, grind =]
theorem isSubquantale_iff {T : Set Q} :
    IsSubquantale T ↔
      T.Nonempty ∧ (∀ s : Set Q, s ⊆ T → sSup s ∈ T) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) :=
  Iff.rfl

/-- Every subquantale is nonempty. -/
theorem IsSubquantale.nonempty {T : Set Q} (hT : IsSubquantale T) : T.Nonempty := hT.1

/-- Every subquantale is closed under arbitrary suprema `sSup`. -/
theorem IsSubquantale.sSup_mem {T : Set Q} (hT : IsSubquantale T) {s : Set Q} (hs : s ⊆ T) :
    sSup s ∈ T :=
  hT.2.1 s hs

/-- Every subquantale is closed under multiplication `*`. -/
theorem IsSubquantale.mul_mem {T : Set Q} (hT : IsSubquantale T) {a b : Q} (ha : a ∈ T)
    (hb : b ∈ T) : a * b ∈ T :=
  hT.2.2 a ha b hb

end IsSubquantaleDefs

section IsSubquantaleCompleteLattice

variable {Q : Type*} [CompleteLattice Q] [Mul Q]

/-- Every subquantale contains `⊥ = sSup ∅`. -/
theorem IsSubquantale.bot_mem {T : Set Q} (hT : IsSubquantale T) : (⊥ : Q) ∈ T := by
  simpa only [sSup_empty] using hT.sSup_mem (Set.empty_subset T)

/-- Every subquantale is closed under binary joins `a ⊔ b = sSup {a, b}`. -/
theorem IsSubquantale.sup_mem {T : Set Q} (hT : IsSubquantale T) {a b : Q} (ha : a ∈ T)
    (hb : b ∈ T) : a ⊔ b ∈ T := by
  rw [← sSup_pair]
  exact hT.sSup_mem (Set.pair_subset ha hb)

/-- Every subquantale is closed under arbitrary indexed joins `⨆ i, f i`. -/
theorem IsSubquantale.iSup_mem {ι : Sort*} {T : Set Q} (hT : IsSubquantale T) {f : ι → Q}
    (hf : ∀ i, f i ∈ T) : ⨆ i, f i ∈ T :=
  hT.sSup_mem (Set.range_subset_iff.mpr hf)

/-- Nonemptiness in `Quantale.IsSubquantale` is automatic from `sSup ∅ = ⊥ ∈ T`: `T` is a
subquantale if and only if it is closed under `sSup` and `*`. -/
theorem isSubquantale_iff_sSup_mul {T : Set Q} :
    IsSubquantale T ↔ (∀ s : Set Q, s ⊆ T → sSup s ∈ T) ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) :=
  ⟨fun hT ↦ ⟨hT.2.1, hT.2.2⟩,
    fun ⟨hsSup, hmul⟩ ↦ ⟨⟨(⊥ : Q), (sSup_empty (α := Q)) ▸ hsSup ∅ (Set.empty_subset T)⟩,
      hsSup, hmul⟩⟩

/-- The full carrier `Set.univ` is a subquantale of `Q`. -/
theorem isSubquantale_univ : IsSubquantale (Set.univ : Set Q) :=
  ⟨⟨⊥, trivial⟩, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

end IsSubquantaleCompleteLattice

section IsSubquantaleBot

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- The singleton `{⊥}` is a subquantale of `Q`. -/
theorem isSubquantale_singleton_bot : IsSubquantale ({⊥} : Set Q) := by
  refine isSubquantale_iff_sSup_mul.mpr ⟨fun s hs ↦ ?_, ?_⟩
  · have hle : sSup s ≤ ⊥ := sSup_le fun x hx ↦ (Set.mem_singleton_iff.mp (hs hx)).le
    rw [le_bot_iff.mp hle]
    exact rfl
  · rintro _ rfl _ rfl
    rw [bot_mul]
    exact rfl

end IsSubquantaleBot

end IsSubquantale

/-! ### Quantale homomorphisms -/

/-- Bundled homomorphism between types equipped with `sSup` and `*`, preserving arbitrary suprema
`sSup` and multiplication `*`. -/
structure Hom (Q R : Type*) [SupSet Q] [Mul Q] [SupSet R] [Mul R] extends
    sSupHom Q R where
  /-- A quantale homomorphism preserves multiplication. -/
  map_mul' : ∀ a b : Q, toFun (a * b) = toFun a * toFun b

/-- Underlying `sSupHom` of a `Quantale.Hom`. -/
add_decl_doc Hom.tosSupHom

namespace Hom

section Basic

variable {Q R S T : Type*} [SupSet Q] [Mul Q] [SupSet R] [Mul R] [SupSet S] [Mul S]
  [SupSet T] [Mul T]

/-- `FunLike` instance for `Quantale.Hom`. -/
instance instFunLike : FunLike (Hom Q R) Q R where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨⟨_, _⟩, _⟩ := f; obtain ⟨⟨_, _⟩, _⟩ := g; congr

/-- `sSupHomClass` instance for `Quantale.Hom`. -/
instance instsSupHomClass : sSupHomClass (Hom Q R) Q R where
  map_sSup f := f.map_sSup'

/-- `MulHomClass` instance for `Quantale.Hom`. -/
instance instMulHomClass : MulHomClass (Hom Q R) Q R where
  map_mul f := f.map_mul'

/-- Underlying `toFun` field of `Quantale.Hom` agrees with coercion. -/
@[simp]
theorem toFun_eq_coe (f : Hom Q R) : f.toFun = f := rfl

/-- Coercion of `Quantale.Hom.tosSupHom` to a function agrees with `f`. -/
@[simp, grind =]
theorem coe_tosSupHom (f : Hom Q R) : ⇑f.tosSupHom = f := rfl

/-- Coercion of `Quantale.Hom.mk` to a function recovers `f`. -/
@[simp, grind =]
theorem coe_mk (f : sSupHom Q R) (hmul : ∀ a b : Q, f (a * b) = f a * f b) :
    ⇑(mk f hmul) = f := rfl

/-- Reinterpret a `Quantale.Hom` as a semigroup homomorphism `Q →ₙ* R`. -/
def toMulHom (f : Hom Q R) : Q →ₙ* R := ⟨f, map_mul f⟩

/-- Coercion of `Quantale.Hom.toMulHom` to a function agrees with `f`. -/
@[simp, grind =]
theorem coe_toMulHom (f : Hom Q R) : ⇑f.toMulHom = f := rfl

/-- Two quantale homomorphisms are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {f g : Hom Q R} (h : ∀ a : Q, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Copy of a `Quantale.Hom` with a new `toFun` equal to the old one. -/
protected def copy (f : Hom Q R) (f' : Q → R) (h : f' = f) : Hom Q R :=
  { f.tosSupHom.copy f' h with map_mul' := h.symm ▸ f.map_mul' }

/-- Coercion of `Quantale.Hom.copy` returns the supplied function `f'`. -/
@[simp, grind =]
theorem coe_copy (f : Hom Q R) (f' : Q → R) (h : f' = f) : ⇑(f.copy f' h) = f' := rfl

/-- `Quantale.Hom.copy` is equal to the original homomorphism `f`. -/
theorem copy_eq (f : Hom Q R) (f' : Q → R) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (Q) in
/-- Identity `Quantale.Hom` on `Q`. -/
protected def id : Hom Q Q :=
  { sSupHom.id Q with map_mul' := fun _ _ ↦ rfl }

/-- `Quantale.Hom Q Q` is inhabited by `Quantale.Hom.id Q`. -/
instance instInhabited : Inhabited (Hom Q Q) := ⟨Hom.id Q⟩

/-- Coercion of `Quantale.Hom.id Q` is the identity function. -/
@[norm_cast]
theorem coe_id : ⇑(Hom.id Q) = _root_.id := rfl

/-- Evaluation of `Quantale.Hom.id Q`. -/
@[simp, grind =]
theorem id_apply (a : Q) : Hom.id Q a = a := rfl

/-- Composition of `Quantale.Hom`s. -/
def comp (g : Hom R S) (f : Hom Q R) : Hom Q S :=
  { g.tosSupHom.comp f.tosSupHom with
    map_mul' := fun a b ↦ (congrArg g (map_mul f a b)).trans (map_mul g (f a) (f b)) }

/-- Coercion of `Quantale.Hom.comp` is function composition. -/
@[norm_cast]
theorem coe_comp (g : Hom R S) (f : Hom Q R) : ⇑(g.comp f) = g ∘ f := rfl

/-- Evaluation formula for `Quantale.Hom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : Hom R S) (f : Hom Q R) (a : Q) :
    g.comp f a = g (f a) := rfl

/-- Associativity of `Quantale.Hom.comp`. -/
@[simp, grind =]
theorem comp_assoc (h : Hom S T) (g : Hom R S) (f : Hom Q R) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `Quantale.Hom.comp`. -/
@[simp, grind =]
theorem comp_id (f : Hom Q R) : f.comp (Hom.id Q) = f := rfl

/-- Left identity law for `Quantale.Hom.comp`. -/
@[simp, grind =]
theorem id_comp (f : Hom Q R) : (Hom.id R).comp f = f := rfl

/-- Right cancellation for `Quantale.Hom.comp` along a surjective homomorphism. -/
@[simp]
theorem cancel_right {g₁ g₂ : Hom R S} {f : Hom Q R} (hf : Function.Surjective f) :
    g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h ↦ ext <| hf.forall.2 <| DFunLike.ext_iff.1 h, fun h ↦ h ▸ rfl⟩

/-- Left cancellation for `Quantale.Hom.comp` along an injective homomorphism. -/
@[simp]
theorem cancel_left {g : Hom R S} {f₁ f₂ : Hom Q R} (hg : Function.Injective g) :
    g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h ↦ ext fun a ↦ hg <| by rw [← comp_apply, h, comp_apply], fun h ↦ h ▸ rfl⟩

end Basic

section OrderReflection

variable {Q R : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice R] [Mul R]

/-- Every injective `Quantale.Hom` between complete lattices reflects and preserves order. -/
theorem map_le_map_iff_of_injective (f : Hom Q R) (hinj : Function.Injective f)
    {a b : Q} : f a ≤ f b ↔ a ≤ b := by
  rw [← sup_eq_right, ← sup_eq_right (a := a), ← map_sup]
  exact hinj.eq_iff

/-- A `Quantale.Hom` between complete lattices is injective if and only if it is an order
embedding. -/
theorem injective_iff_forall_le_iff (f : Hom Q R) :
    Function.Injective f ↔ ∀ a b : Q, f a ≤ f b ↔ a ≤ b :=
  ⟨fun hinj _ _ ↦ map_le_map_iff_of_injective f hinj,
    fun h a b hab ↦ le_antisymm ((h a b).mp hab.le) ((h b a).mp hab.ge)⟩

end OrderReflection

end Hom

/-! ### Bundled subquantales -/

/-- A bundled **subquantale** of a quantale `Q`, consisting of a subset closed under arbitrary
suprema `sSup` and multiplication `*`. -/
@[ext]
structure Subquantale (Q : Type*) [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] where
  /-- The underlying subset of `Q`. -/
  carrier : Set Q
  /-- Closure under arbitrary suprema `sSup`. -/
  sSup_mem' : ∀ ⦃s : Set Q⦄, s ⊆ carrier → sSup s ∈ carrier
  /-- Closure under multiplication `*`. -/
  mul_mem' : ∀ ⦃a b : Q⦄, a ∈ carrier → b ∈ carrier → a * b ∈ carrier

namespace Subquantale

section SubtypeStructure

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- Construct a `Subquantale Q` from a carrier set and a `Quantale.IsSubquantale` proof. -/
def ofSet (T : Set Q) (hT : IsSubquantale T) : Subquantale Q :=
  ⟨T, fun _ hs ↦ hT.sSup_mem hs, fun _ _ ha hb ↦ hT.mul_mem ha hb⟩

/-- Definitional formula for `Quantale.Subquantale.ofSet`. -/
theorem ofSet_def (T : Set Q) (hT : IsSubquantale T) :
    ofSet T hT = ⟨T, fun _ hs ↦ hT.sSup_mem hs, fun _ _ ha hb ↦ hT.mul_mem ha hb⟩ := rfl

/-- `SetLike` instance on `Quantale.Subquantale Q`. -/
instance instSetLike : SetLike (Subquantale Q) Q where
  coe T := T.carrier
  coe_injective _ _ := Subquantale.ext

/-- Inclusion partial order on `Quantale.Subquantale Q`. -/
instance instPartialOrder : PartialOrder (Subquantale Q) := .ofSetLike (Subquantale Q)

/-- Two subquantales coincide if and only if they have the same elements. -/
@[ext]
theorem ext' {S T : Subquantale Q} (h : ∀ a : Q, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h

/-- Coercion of `Subquantale.mk` to `Set Q` returns its carrier. -/
@[simp, norm_cast]
theorem coe_mk (c : Set Q) (hs : ∀ ⦃s : Set Q⦄, s ⊆ c → sSup s ∈ c)
    (hm : ∀ ⦃a b : Q⦄, a ∈ c → b ∈ c → a * b ∈ c) :
    ((⟨c, hs, hm⟩ : Subquantale Q) : Set Q) = c := rfl

/-- Membership in `Subquantale.mk` is membership in its carrier. -/
@[simp, grind =]
theorem mem_mk {c : Set Q} {hs : ∀ ⦃s : Set Q⦄, s ⊆ c → sSup s ∈ c}
    {hm : ∀ ⦃a b : Q⦄, a ∈ c → b ∈ c → a * b ∈ c} {a : Q} :
    a ∈ (⟨c, hs, hm⟩ : Subquantale Q) ↔ a ∈ c := Iff.rfl

/-- Coercion of `Subquantale.ofSet` to `Set Q` returns `T`. -/
@[simp, norm_cast]
theorem coe_ofSet (T : Set Q) (hT : IsSubquantale T) : (ofSet T hT : Set Q) = T := rfl

/-- Membership in `Subquantale.ofSet T hT` is membership in `T`. -/
@[simp, grind =]
theorem mem_ofSet {T : Set Q} (hT : IsSubquantale T) {a : Q} : a ∈ ofSet T hT ↔ a ∈ T := Iff.rfl

/-- Two subquantales are equal if and only if their carrier sets are equal. -/
theorem coe_inj {S T : Subquantale Q} : (S : Set Q) = T ↔ S = T := SetLike.coe_set_eq

/-- Every bundled `Subquantale Q` satisfies `Quantale.IsSubquantale`. -/
theorem isSubquantale (T : Subquantale Q) : IsSubquantale (T : Set Q) :=
  isSubquantale_iff_sSup_mul.mpr ⟨fun _ hs ↦ T.sSup_mem' hs, fun _ ha _ hb ↦ T.mul_mem' ha hb⟩

/-- Every bundled `Subquantale Q` has nonempty carrier. -/
theorem nonempty (T : Subquantale Q) : (T : Set Q).Nonempty := T.isSubquantale.nonempty

/-- Every bundled `Subquantale Q` is closed under arbitrary suprema `sSup`. -/
theorem sSup_mem {T : Subquantale Q} {s : Set Q} (hs : s ⊆ T) : sSup s ∈ T := T.sSup_mem' hs

/-- Every bundled `Subquantale Q` is closed under multiplication `*`. -/
theorem mul_mem {T : Subquantale Q} {a b : Q} (ha : a ∈ T) (hb : b ∈ T) : a * b ∈ T :=
  T.mul_mem' ha hb

/-- Every bundled `Subquantale Q` contains `⊥`. -/
@[simp]
theorem bot_mem (T : Subquantale Q) : (⊥ : Q) ∈ T := T.isSubquantale.bot_mem

/-- Every bundled `Subquantale Q` is closed under binary joins `⊔`. -/
theorem sup_mem {T : Subquantale Q} {a b : Q} (ha : a ∈ T) (hb : b ∈ T) : a ⊔ b ∈ T :=
  T.isSubquantale.sup_mem ha hb

/-- Every bundled `Subquantale Q` is closed under indexed joins `⨆ i, f i`. -/
theorem iSup_mem {ι : Sort*} {T : Subquantale Q} {f : ι → Q} (hf : ∀ i, f i ∈ T) :
    ⨆ i, f i ∈ T :=
  T.isSubquantale.iSup_mem hf

/-- Arbitrary supremum on the carrier subtype `T : Subquantale Q`, computed in `Q`. -/
instance instSupSetCoe (T : Subquantale Q) : SupSet T where
  sSup s := ⟨sSup ((↑) '' s), T.sSup_mem (Subtype.coe_image_subset (T : Set Q) s)⟩

/-- Coercion of `sSup s` in `T : Subquantale Q` equals `sSup ((↑) '' s)` in `Q`. -/
@[simp, norm_cast]
theorem val_sSup {T : Subquantale Q} (s : Set T) :
    ((sSup s : T) : Q) = sSup ((↑) '' s) := rfl

/-- Complete lattice structure on `T : Subquantale Q` whose `sSup`, `⊔`, and `⊥` coincide with
those of `Q`. -/
noncomputable instance instCompleteLatticeCoe (T : Subquantale Q) : CompleteLattice T where
  sup a b := ⟨(a : Q) ⊔ b, T.sup_mem a.property b.property⟩
  le_sup_left _ _ := Subtype.coe_le_coe.mp le_sup_left
  le_sup_right _ _ := Subtype.coe_le_coe.mp le_sup_right
  sup_le _ _ _ ha hb := Subtype.coe_le_coe.mp (sup_le ha hb)
  bot := ⟨⊥, T.bot_mem⟩
  bot_le _ := Subtype.coe_le_coe.mp bot_le
  __ := completeLatticeOfSup T fun s ↦ by
    refine ⟨fun x hx ↦ Subtype.coe_le_coe.mp (le_sSup (Set.mem_image_of_mem _ hx)),
      fun b hb ↦ Subtype.coe_le_coe.mp (sSup_le ?_)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hb hx

/-- Coercion of `⊥ : T` for `T : Subquantale Q` equals `⊥ : Q`. -/
@[simp, norm_cast]
theorem val_bot (T : Subquantale Q) : ((⊥ : T) : Q) = ⊥ := rfl

/-- Coercion of `a ⊔ b` in `T : Subquantale Q` equals `(a : Q) ⊔ b` in `Q`. -/
@[simp, norm_cast]
theorem val_sup {T : Subquantale Q} (a b : T) : ((a ⊔ b : T) : Q) = (a : Q) ⊔ b := rfl

/-- Coercion of `⨆ i, f i` in `T : Subquantale Q` equals `⨆ i, (f i : Q)` in `Q`. -/
@[simp, norm_cast]
theorem val_iSup {ι : Sort*} {T : Subquantale Q} (f : ι → T) :
    ((⨆ i, f i : T) : Q) = ⨆ i, (f i : Q) := by
  rw [iSup, val_sSup, sSup_image, iSup_range]

/-- Multiplication on `T : Subquantale Q` inherited from `Q`. -/
instance instMulCoe (T : Subquantale Q) : Mul T where
  mul a b := ⟨(a : Q) * b, T.mul_mem a.property b.property⟩

/-- Coercion of `a * b` in `T : Subquantale Q` equals `(a : Q) * b` in `Q`. -/
@[simp, norm_cast]
theorem val_mul {T : Subquantale Q} (a b : T) : ((a * b : T) : Q) = (a : Q) * b := rfl

/-- Semigroup structure on `T : Subquantale Q`. -/
instance instSemigroupCoe (T : Subquantale Q) : Semigroup T where
  mul_assoc a b c := Subtype.ext (mul_assoc (a : Q) b c)

/-- Quantale structure on `T : Subquantale Q`. -/
instance instIsQuantaleCoe (T : Subquantale Q) : IsQuantale T where
  mul_sSup_distrib a s := Subtype.ext <| by
    rw [val_mul, val_sSup, mul_sSup_distrib]
    simp only [val_iSup, val_mul, iSup_image]
  sSup_mul_distrib s a := Subtype.ext <| by
    rw [val_mul, val_sSup, sSup_mul_distrib]
    simp only [val_iSup, val_mul, iSup_image]

/-- Canonical subtype inclusion `Quantale.Hom T Q` of a subquantale `T : Subquantale Q`. -/
def subtype (T : Subquantale Q) : Hom T Q where
  toFun := ((↑) : T → Q)
  map_sSup' _ := rfl
  map_mul' _ _ := rfl

/-- Coercion of `Subquantale.subtype` to a function is `Subtype.val`. -/
@[simp, norm_cast]
theorem coe_subtype (T : Subquantale Q) : ⇑T.subtype = ((↑) : T → Q) := rfl

/-- Evaluation formula for `Subquantale.subtype`. -/
@[simp, grind =]
theorem subtype_apply (T : Subquantale Q) (x : T) : T.subtype x = (x : Q) := rfl

/-- The canonical inclusion `Subquantale.subtype : Quantale.Hom T Q` is injective. -/
theorem subtype_injective (T : Subquantale Q) : Function.Injective T.subtype :=
  Subtype.coe_injective

end SubtypeStructure

section LatticeOfSubquantales

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- The largest subquantale `⊤` of `Q` with carrier `Set.univ`. -/
instance instTop : Top (Subquantale Q) where
  top := ofSet Set.univ isSubquantale_univ

/-- The smallest subquantale `⊥` of `Q` with carrier `{⊥}`. -/
instance instBot : Bot (Subquantale Q) where
  bot := ofSet {⊥} isSubquantale_singleton_bot

/-- Binary intersection of subquantales. -/
instance instInf : Min (Subquantale Q) where
  min S T :=
    { carrier := (S : Set Q) ∩ T
      sSup_mem' := fun _ hs ↦
        ⟨S.sSup_mem (hs.trans Set.inter_subset_left),
          T.sSup_mem (hs.trans Set.inter_subset_right)⟩
      mul_mem' := fun _ _ ha hb ↦ ⟨S.mul_mem ha.1 hb.1, T.mul_mem ha.2 hb.2⟩ }

/-- Arbitrary intersection of a family of subquantales. -/
instance instInfSet : InfSet (Subquantale Q) where
  sInf 𝒯 :=
    { carrier := ⋂ T ∈ 𝒯, (T : Set Q)
      sSup_mem' := fun _ hs ↦ Set.mem_iInter₂.mpr fun T hT ↦
        T.sSup_mem fun _ hx ↦ Set.mem_iInter₂.mp (hs hx) T hT
      mul_mem' := fun _ _ ha hb ↦ Set.mem_iInter₂.mpr fun T hT ↦
        T.mul_mem (Set.mem_iInter₂.mp ha T hT) (Set.mem_iInter₂.mp hb T hT) }

/-- `Subquantale Q` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Subquantale Q) := ⟨⊥⟩

@[simp, norm_cast] theorem coe_top : ((⊤ : Subquantale Q) : Set Q) = Set.univ := rfl

@[simp, norm_cast] theorem coe_bot : ((⊥ : Subquantale Q) : Set Q) = {⊥} := rfl

@[simp, norm_cast] theorem coe_inf (S T : Subquantale Q) :
    ((S ⊓ T : Subquantale Q) : Set Q) = (S : Set Q) ∩ T := rfl

@[simp, norm_cast] theorem coe_sInf (𝒯 : Set (Subquantale Q)) :
    ((sInf 𝒯 : Subquantale Q) : Set Q) = ⋂ T ∈ 𝒯, (T : Set Q) := rfl

@[simp] theorem mem_top (a : Q) : a ∈ (⊤ : Subquantale Q) := trivial

@[simp] theorem mem_bot {a : Q} : a ∈ (⊥ : Subquantale Q) ↔ a = ⊥ := Iff.rfl

@[simp] theorem mem_inf {S T : Subquantale Q} {a : Q} : a ∈ S ⊓ T ↔ a ∈ S ∧ a ∈ T := Iff.rfl

@[simp] theorem mem_sInf {𝒯 : Set (Subquantale Q)} {a : Q} :
    a ∈ sInf 𝒯 ↔ ∀ T ∈ 𝒯, a ∈ T := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Complete lattice structure on `Quantale.Subquantale Q` ordered by inclusion. -/
noncomputable instance instCompleteLattice : CompleteLattice (Subquantale Q) where
  bot := ⊥
  bot_le T _ ha := by rw [mem_bot.mp ha]; exact T.bot_mem
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (Subquantale Q)
    fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- A subquantale equals `⊤` if and only if it contains every element of `Q`. -/
@[simp]
theorem eq_top_iff {T : Subquantale Q} : T = ⊤ ↔ ∀ a : Q, a ∈ T :=
  ⟨fun h a ↦ h ▸ mem_top a, fun h ↦ ext' fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ h a⟩⟩

end LatticeOfSubquantales

end Subquantale

/-! ### Homomorphic range and corestriction -/

namespace Hom

section Range

variable {Q R : Type*} [SupSet Q] [Mul Q] [Semigroup R] [CompleteLattice R] [IsQuantale R]

/-- The image `Set.range f` of a `Quantale.Hom` bundled as a `Quantale.Subquantale R`. -/
def range (f : Hom Q R) : Subquantale R where
  carrier := Set.range f
  sSup_mem' s hs := by
    let U : Set Q := f ⁻¹' s
    have hfU : f '' U = s := Set.Subset.antisymm
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      (fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hs hy
        exact ⟨x, hy, rfl⟩)
    exact ⟨sSup U, by rw [map_sSup, hfU]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul f a b⟩

/-- Definitional formula for `Quantale.Hom.range`. -/
theorem range_def (f : Hom Q R) :
    f.range =
      { carrier := Set.range f
        sSup_mem' := f.range.sSup_mem'
        mul_mem' := f.range.mul_mem' } := rfl

/-- Underlying set of `f.range` is `Set.range f`. -/
@[simp, norm_cast]
theorem coe_range (f : Hom Q R) : (f.range : Set R) = Set.range f := rfl

/-- Membership characterization for `Quantale.Hom.range`. -/
@[simp, grind =]
theorem mem_range {f : Hom Q R} {y : R} : y ∈ f.range ↔ ∃ x : Q, f x = y := Iff.rfl

/-- Corestriction of a `Quantale.Hom Q R` onto its range subquantale `f.range`. -/
def rangeRestrict (f : Hom Q R) : Hom Q f.range where
  toFun x := ⟨f x, mem_range.mpr ⟨x, rfl⟩⟩
  map_sSup' U := Subtype.ext <| by
    change f (sSup U) = ((sSup ((fun x ↦ (⟨f x, mem_range.mpr ⟨x, rfl⟩⟩ : f.range)) '' U) :
      f.range) : R)
    rw [Subquantale.val_sSup, map_sSup, ← Set.image_comp]
    rfl
  map_mul' a b := Subtype.ext (map_mul f a b)

/-- Coercion of `f.rangeRestrict x` to `R` equals `f x`. -/
@[simp, norm_cast, grind =]
theorem coe_rangeRestrict (f : Hom Q R) (x : Q) : (f.rangeRestrict x : R) = f x := rfl

/-- Factoring `f` through its range subquantale recovers `f`. -/
@[simp]
theorem subtype_comp_rangeRestrict (f : Hom Q R) :
    f.range.subtype.comp f.rangeRestrict = f := rfl

/-- The corestriction `f.rangeRestrict : Quantale.Hom Q f.range` is surjective. -/
theorem rangeRestrict_surjective (f : Hom Q R) :
    Function.Surjective f.rangeRestrict := fun ⟨_, hy⟩ ↦
  let ⟨x, hx⟩ := mem_range.mp hy
  ⟨x, Subtype.ext hx⟩

/-- `f.range = ⊤` if and only if `f` is surjective. -/
theorem range_eq_top_iff_surjective (f : Hom Q R) :
    f.range = ⊤ ↔ Function.Surjective f := by
  rw [Subquantale.eq_top_iff]
  rfl

end Range

end Hom

/-! ### Quantale isomorphisms -/

/-- Bundled isomorphism between types with `≤` and `*`, consisting of an order isomorphism
`Q ≃o R` that preserves multiplication `*`. -/
structure Iso (Q R : Type*) [LE Q] [Mul Q] [LE R] [Mul R] extends Q ≃o R where
  /-- A quantale isomorphism preserves multiplication. -/
  map_mul' : ∀ a b : Q, toFun (a * b) = toFun a * toFun b

namespace Iso

section Basic

variable {Q R S T : Type*} [LE Q] [Mul Q] [LE R] [Mul R] [LE S] [Mul S] [LE T] [Mul T]

/-- `EquivLike` instance for `Quantale.Iso`. -/
instance instEquivLike : EquivLike (Iso Q R) Q R where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact RelIso.coe_fn_injective h₁

/-- `OrderIsoClass` instance for `Quantale.Iso`. -/
instance instOrderIsoClass : OrderIsoClass (Iso Q R) Q R where
  map_le_map_iff e := e.map_rel_iff'

/-- `MulEquivClass` instance for `Quantale.Iso`. -/
instance instMulEquivClass : MulEquivClass (Iso Q R) Q R where
  map_mul e := e.map_mul'

/-- Underlying `OrderIso` of a `Quantale.Iso`. -/
def toOrderIso (e : Iso Q R) : Q ≃o R := e.toRelIso

/-- Underlying `toFun` field of `Quantale.Iso` agrees with coercion. -/
theorem toFun_eq_coe (e : Iso Q R) : e.toFun = e := rfl

/-- Coercion of `e.toOrderIso` to a function agrees with `e`. -/
@[simp, grind =]
theorem coe_toOrderIso (e : Iso Q R) : ⇑e.toOrderIso = e := rfl

/-- Reinterpret a `Quantale.Iso` as a multiplicative equivalence `Q ≃* R`. -/
def toMulEquiv (e : Iso Q R) : Q ≃* R := MulEquivClass.toMulEquiv e

/-- Coercion of `e.toMulEquiv` to a function agrees with `e`. -/
@[simp, grind =]
theorem coe_toMulEquiv (e : Iso Q R) : ⇑e.toMulEquiv = e := rfl

/-- Two quantale isomorphisms are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : Iso Q R} (h : ∀ a : Q, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A quantale isomorphism is bijective. -/
protected theorem bijective (e : Iso Q R) : Function.Bijective e :=
  EquivLike.bijective e

/-- A quantale isomorphism is injective. -/
protected theorem injective (e : Iso Q R) : Function.Injective e :=
  EquivLike.injective e

/-- A quantale isomorphism is surjective. -/
protected theorem surjective (e : Iso Q R) : Function.Surjective e :=
  EquivLike.surjective e

variable (Q) in
/-- Identity quantale isomorphism on `Q`. -/
def refl : Iso Q Q :=
  { RelIso.refl ((· ≤ ·) : Q → Q → Prop) with map_mul' := fun _ _ ↦ rfl }

/-- `Quantale.Iso Q Q` is inhabited by `Quantale.Iso.refl Q`. -/
instance instInhabited : Inhabited (Iso Q Q) := ⟨refl Q⟩

/-- Coercion of `Quantale.Iso.refl Q` is the identity function. -/
@[norm_cast]
theorem coe_refl : ⇑(refl Q) = _root_.id := rfl

/-- Evaluation of `Quantale.Iso.refl Q`. -/
@[simp, grind =]
theorem refl_apply (a : Q) : refl Q a = a := rfl

/-- Inverse quantale isomorphism `R ≃ Q`. -/
def symm (e : Iso Q R) : Iso R Q :=
  { e.toRelIso.symm with
    map_mul' := fun u v ↦ e.injective <| by
      change e (e.invFun (u * v)) = e (e.invFun u * e.invFun v)
      rw [map_mul]
      exact (e.right_inv (u * v)).trans
        (congrArg₂ (· * ·) (e.right_inv u).symm (e.right_inv v).symm) }

/-- Coercion of `e.toOrderIso.symm` agrees with `e.symm`. -/
@[simp]
theorem coe_toOrderIso_symm (e : Iso Q R) : ⇑e.toOrderIso.symm = e.symm := rfl

/-- Coercion of `e.invFun` agrees with `e.symm`. -/
theorem invFun_eq_symm (e : Iso Q R) : e.invFun = e.symm := rfl

/-- Double inversion recovers the original quantale isomorphism. -/
@[simp, grind =]
theorem symm_symm (e : Iso Q R) : e.symm.symm = e := rfl

/-- Left inverse cancellation `e.symm (e a) = a`. -/
@[simp, grind =]
theorem symm_apply_apply (e : Iso Q R) (a : Q) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Right inverse cancellation `e (e.symm b) = b`. -/
@[simp, grind =]
theorem apply_symm_apply (e : Iso Q R) (b : R) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Inverse of the identity quantale isomorphism is itself. -/
@[simp]
theorem refl_symm : (refl Q).symm = refl Q := rfl

/-- Composition of quantale isomorphisms in diagram order: `(e₁.trans e₂) a = e₂ (e₁ a)`. -/
def trans (e₁ : Iso Q R) (e₂ : Iso R S) : Iso Q S :=
  { e₁.toRelIso.trans e₂.toRelIso with
    map_mul' := fun a b ↦ by
      change e₂ (e₁ (a * b)) = e₂ (e₁ a) * e₂ (e₁ b)
      rw [map_mul, map_mul] }

/-- Coercion of `e₁.trans e₂` is `e₂ ∘ e₁`. -/
@[norm_cast]
theorem coe_trans (e₁ : Iso Q R) (e₂ : Iso R S) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Evaluation formula for `Quantale.Iso.trans`. -/
@[simp, grind =]
theorem trans_apply (e₁ : Iso Q R) (e₂ : Iso R S) (a : Q) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Right identity law for `Quantale.Iso.trans`. -/
@[simp, grind =]
theorem trans_refl (e : Iso Q R) : e.trans (refl R) = e := by ext a; rfl

/-- Left identity law for `Quantale.Iso.trans`. -/
@[simp, grind =]
theorem refl_trans (e : Iso Q R) : (refl Q).trans e = e := by ext a; rfl

/-- Associativity of `Quantale.Iso.trans`. -/
theorem trans_assoc (e₁ : Iso Q R) (e₂ : Iso R S) (e₃ : Iso S T) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext a; rfl

/-- Left inverse cancellation for `Quantale.Iso.trans`. -/
@[simp, grind =]
theorem symm_trans_self (e : Iso Q R) : e.symm.trans e = refl R := by ext b; simp

/-- Right inverse cancellation for `Quantale.Iso.trans`. -/
@[simp, grind =]
theorem self_trans_symm (e : Iso Q R) : e.trans e.symm = refl Q := by ext a; simp

end Basic

section CompleteLattice

variable {Q R : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice R] [Mul R]

/-- Reinterpret a `Quantale.Iso` between complete lattices as a `Quantale.Hom`. -/
def toQuantaleHom (e : Iso Q R) : Hom Q R :=
  { toFun := e
    map_sSup' := sSupHomClass.map_sSup e
    map_mul' := e.map_mul' }

/-- Coercion of `e.toQuantaleHom` to a function agrees with `e`. -/
@[simp, grind =]
theorem coe_toQuantaleHom (e : Iso Q R) : ⇑e.toQuantaleHom = e := rfl

/-- Every bijective `Quantale.Hom` between complete lattices upgrades to a `Quantale.Iso`
(reflecting order via `x ≤ y ↔ x ⊔ y = y`). -/
noncomputable def ofBijective (f : Hom Q R) (hf : Function.Surjective f)
    (hinj : Function.Injective f) : Iso Q R :=
  { toRelIso :=
      { toEquiv := Equiv.ofBijective f ⟨hinj, hf⟩
        map_rel_iff' := Hom.map_le_map_iff_of_injective f hinj }
    map_mul' := map_mul f }

/-- Evaluation formula for `Quantale.Iso.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : Hom Q R) (hf : Function.Surjective f)
    (hinj : Function.Injective f) (a : Q) :
    ofBijective f hf hinj a = f a := rfl

/-- Right inverse cancellation for `Quantale.Iso.ofBijective`. -/
@[simp, grind =]
theorem apply_ofBijective_symm (f : Hom Q R) (hf : Function.Surjective f)
    (hinj : Function.Injective f) (b : R) :
    f ((ofBijective f hf hinj).symm b) = b :=
  (ofBijective f hf hinj).apply_symm_apply b

/-- Left inverse cancellation for `Quantale.Iso.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_symm_apply (f : Hom Q R) (hf : Function.Surjective f)
    (hinj : Function.Injective f) (a : Q) :
    (ofBijective f hf hinj).symm (f a) = a :=
  (ofBijective f hf hinj).symm_apply_apply a

/-- Coercion of `(ofBijective f hf hinj).toQuantaleHom` recovers `f`. -/
@[simp]
theorem toQuantaleHom_ofBijective (f : Hom Q R) (hf : Function.Surjective f)
    (hinj : Function.Injective f) :
    (ofBijective f hf hinj).toQuantaleHom = f :=
  Hom.ext fun _ ↦ rfl

/-- `toQuantaleHom` sends `Quantale.Iso.refl Q` to `Quantale.Hom.id Q`. -/
@[simp]
theorem toQuantaleHom_refl : (refl Q).toQuantaleHom = Hom.id Q := rfl

/-- `toQuantaleHom` sends `e₁.trans e₂` to `e₂.toQuantaleHom.comp e₁.toQuantaleHom`. -/
@[simp]
theorem toQuantaleHom_trans {S : Type*} [CompleteLattice S] [Mul S]
    (e₁ : Iso Q R) (e₂ : Iso R S) :
    (e₁.trans e₂).toQuantaleHom = e₂.toQuantaleHom.comp e₁.toQuantaleHom := rfl

end CompleteLattice

end Iso

/-! ### Simple quantales -/

section IsSimpleDefs

universe u v

/-- A quantale `Q` is **simple** if every surjective quantale homomorphism out of `Q` (into a
quantale in the same universe) is either bijective or constant. -/
def IsSimple (Q : Type u) [SupSet Q] [Mul Q] : Prop :=
  ∀ {M : Type u} [Semigroup M] [CompleteLattice M] [IsQuantale M] (f : Hom Q M),
    Function.Surjective f → Function.Bijective f ∨ ∃ c : M, ∀ x : Q, f x = c

/-- Definitional formula for `Quantale.IsSimple`. -/
theorem isSimple_def (Q : Type u) [SupSet Q] [Mul Q] :
    IsSimple Q =
      ∀ {M : Type u} [Semigroup M] [CompleteLattice M] [IsQuantale M] (f : Hom Q M),
        Function.Surjective f → Function.Bijective f ∨ ∃ c : M, ∀ x : Q, f x = c :=
  rfl

/-- Characterization of `Quantale.IsSimple`. -/
theorem isSimple_iff (Q : Type u) [SupSet Q] [Mul Q] :
    IsSimple Q ↔
      ∀ {M : Type u} [Semigroup M] [CompleteLattice M] [IsQuantale M] (f : Hom Q M),
        Function.Surjective f → Function.Bijective f ∨ ∃ c : M, ∀ x : Q, f x = c :=
  Iff.rfl

section UniversePolymorphic

private structure ShrinkQuantale (M : Type v) [Small.{u} M] where
  val : Shrink.{u} M

private noncomputable def shrinkEquiv (M : Type v) [Small.{u} M] : M ≃ ShrinkQuantale.{u, v} M where
  toFun m := ⟨equivShrink M m⟩
  invFun s := (equivShrink M).symm s.val
  left_inv m := (equivShrink M).symm_apply_apply m
  right_inv s := by simp

private noncomputable instance instCompleteLattice_ShrinkQuantale
    {M : Type v} [Small.{u} M] [CompleteLattice M] :
    CompleteLattice (ShrinkQuantale.{u, v} M) :=
  (shrinkEquiv M).symm.completeLattice

private noncomputable instance instSemigroup_ShrinkQuantale
    {M : Type v} [Small.{u} M] [Semigroup M] :
    Semigroup (ShrinkQuantale.{u, v} M) :=
  (shrinkEquiv M).symm.semigroup

private lemma shrinkEquiv_symm_mul {M : Type v} [Small.{u} M] [Semigroup M]
    (a b : ShrinkQuantale.{u, v} M) :
    (shrinkEquiv M).symm (a * b) = (shrinkEquiv M).symm a * (shrinkEquiv M).symm b :=
  (shrinkEquiv M).symm_apply_apply _

private noncomputable def shrinkOrderIso (M : Type v) [Small.{u} M] [CompleteLattice M] :
    ShrinkQuantale.{u, v} M ≃o M where
  toEquiv := (shrinkEquiv M).symm
  map_rel_iff' := Iff.rfl

private lemma shrinkEquiv_symm_sSup {M : Type v} [Small.{u} M] [CompleteLattice M]
    (s : Set (ShrinkQuantale.{u, v} M)) :
    (shrinkEquiv M).symm (sSup s) = sSup ((shrinkEquiv M).symm '' s) :=
  sSupHomClass.map_sSup (shrinkOrderIso M) s

private lemma shrinkEquiv_symm_iSup {M : Type v} {ι : Sort*} [Small.{u} M] [CompleteLattice M]
    (g : ι → ShrinkQuantale.{u, v} M) :
    (shrinkEquiv M).symm (⨆ i, g i) = ⨆ i, (shrinkEquiv M).symm (g i) :=
  map_iSup (shrinkOrderIso M) g

private instance instIsQuantale_ShrinkQuantale {M : Type v} [Small.{u} M]
    [Semigroup M] [CompleteLattice M] [IsQuantale M] :
    IsQuantale (ShrinkQuantale.{u, v} M) where
  mul_sSup_distrib x s := (shrinkEquiv M).symm.injective <| by
    rw [shrinkEquiv_symm_mul, shrinkEquiv_symm_sSup, mul_sSup_distrib]
    simp only [shrinkEquiv_symm_iSup, shrinkEquiv_symm_mul, iSup_image]
  sSup_mul_distrib s x := (shrinkEquiv M).symm.injective <| by
    rw [shrinkEquiv_symm_mul, shrinkEquiv_symm_sSup, sSup_mul_distrib]
    simp only [shrinkEquiv_symm_iSup, shrinkEquiv_symm_mul, iSup_image]

private noncomputable def shrinkQuantaleHom {M : Type v} [Small.{u} M]
    [Semigroup M] [CompleteLattice M] :
    Hom M (ShrinkQuantale.{u, v} M) where
  toFun := shrinkEquiv M
  map_sSup' s := (shrinkEquiv M).symm.injective <| by
    rw [shrinkEquiv_symm_sSup, (shrinkEquiv M).symm_apply_apply, ← Set.image_comp]
    simp
  map_mul' a b := (shrinkEquiv M).symm.injective <| by
    rw [shrinkEquiv_symm_mul]
    simp

/-- Universe-polymorphic simplicity dichotomy: for any surjective `Quantale.Hom f : Hom Q M`
into a quantale `M` in an arbitrary universe `v`, either `f` is bijective or `M` is subsingleton. -/
theorem IsSimple.bijective_or_subsingleton_of_surjective {Q : Type u} [SupSet Q] [Mul Q]
    (hQ : IsSimple Q) {M : Type v} [Semigroup M]
    [CompleteLattice M] [IsQuantale M] (f : Hom Q M) (hf : Function.Surjective f) :
    Function.Bijective f ∨ Subsingleton M := by
  have : Small.{u} M := small_of_surjective hf
  let eHom : Hom M (ShrinkQuantale.{u, v} M) := shrinkQuantaleHom
  have hcomp : Function.Surjective (eHom.comp f) := (shrinkEquiv M).surjective.comp hf
  rcases hQ (eHom.comp f) hcomp with hbij | ⟨c, hc⟩
  · exact Or.inl ⟨((shrinkEquiv M).injective.of_comp_iff f).mp hbij.1, hf⟩
  · refine Or.inr ⟨fun y₁ y₂ ↦ ?_⟩
    obtain ⟨x₁, rfl⟩ := hf y₁
    obtain ⟨x₂, rfl⟩ := hf y₂
    exact (shrinkEquiv M).injective ((hc x₁).trans (hc x₂).symm)

/-- Universe-polymorphic constant-or-bijective dichotomy for simple quantales: every surjective
`Quantale.Hom` out of a simple quantale `Q : Type u` into a quantale `M : Type v` in any universe
is either bijective or constant. -/
theorem IsSimple.bijective_or_exists_eq_of_surjective {Q : Type u} [SupSet Q] [Mul Q]
    (hQ : IsSimple Q) {M : Type v} [Semigroup M]
    [CompleteLattice M] [IsQuantale M] (f : Hom Q M) (hf : Function.Surjective f) :
    Function.Bijective f ∨ ∃ c : M, ∀ x : Q, f x = c :=
  (hQ.bijective_or_subsingleton_of_surjective f hf).imp_right
    fun hM ↦ ⟨(⊥ : M), fun _ ↦ @Subsingleton.elim M hM _ _⟩

end UniversePolymorphic

section GeneralCriteria

/-- Any quantale in which every element is either `⊥` or `⊤` is simple. -/
theorem isSimple_of_forall_eq_bot_or_top {Q : Type u} [CompleteLattice Q] [Mul Q]
    (h : ∀ x : Q, x = ⊥ ∨ x = ⊤) : IsSimple Q := by
  intro M _ _ _ f hf
  by_cases hbt : f ⊥ = f ⊤
  · refine Or.inr ⟨f ⊥, fun x ↦ ?_⟩
    rcases h x with rfl | rfl
    · rfl
    · exact hbt.symm
  · refine Or.inl ⟨fun x y hxy ↦ ?_, hf⟩
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl
    · rfl
    · exact absurd hxy hbt
    · exact absurd hxy.symm hbt
    · rfl

/-- Every subsingleton quantale is simple. -/
theorem isSimple_of_subsingleton {Q : Type u} [CompleteLattice Q] [Mul Q]
    [Subsingleton Q] : IsSimple Q :=
  isSimple_of_forall_eq_bot_or_top fun x ↦ Or.inl (Subsingleton.elim x ⊥)

/-- Simplicity of quantales is preserved by quantale isomorphisms across universes. -/
theorem IsSimple.of_quantaleIso {Q : Type u} {R : Type v} [CompleteLattice Q] [Mul Q]
    [CompleteLattice R] [Mul R] (e : Iso Q R)
    (hQ : IsSimple Q) : IsSimple R := by
  intro M _ _ _ f hf
  have hcomp : Function.Surjective (f.comp e.toQuantaleHom) := by
    simpa only [Hom.coe_comp, Iso.coe_toQuantaleHom] using hf.comp e.surjective
  rcases hQ.bijective_or_exists_eq_of_surjective (f.comp e.toQuantaleHom) hcomp with
      hbij | ⟨c, hc⟩
  · refine Or.inl ⟨fun y₁ y₂ hy ↦ ?_, hf⟩
    obtain ⟨x₁, rfl⟩ := e.surjective y₁
    obtain ⟨x₂, rfl⟩ := e.surjective y₂
    exact congrArg e (hbij.1 hy)
  · exact Or.inr ⟨c, fun y ↦ by obtain ⟨x, rfl⟩ := e.surjective y; exact hc x⟩

end GeneralCriteria

end IsSimpleDefs

/-- Quantale simplicity is invariant under `Quantale.Iso` across universes. -/
theorem Iso.isSimple_iff {Q : Type*} {R : Type*} [CompleteLattice Q] [Mul Q]
    [CompleteLattice R] [Mul R] (e : Iso Q R) :
    IsSimple Q ↔ IsSimple R :=
  ⟨IsSimple.of_quantaleIso e, IsSimple.of_quantaleIso e.symm⟩

/-! ### Concrete positive and negative witnesses -/

/-- The unique one-element quantale `PUnit` satisfies `IsQuantale`. -/
scoped instance instIsQuantalePUnit : IsQuantale PUnit where
  mul_sSup_distrib _ _ := rfl
  sSup_mul_distrib _ _ := rfl

/-- Positive witness (subsingleton): `PUnit` is a simple unital quantale. -/
theorem isSimple_punit : IsSimple PUnit := isSimple_of_subsingleton

section ConcreteWitnesses

@[ext]
private structure BoolQuantale where
  val : Bool

private def boolQuantaleEquiv : BoolQuantale ≃ Bool where
  toFun := BoolQuantale.val
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instCompleteDistribLattice_BoolQuantale :
    CompleteDistribLattice BoolQuantale :=
  boolQuantaleEquiv.completeDistribLattice

private noncomputable instance instMul_BoolQuantale : Mul BoolQuantale := ⟨(· ⊓ ·)⟩

private noncomputable instance instOne_BoolQuantale : One BoolQuantale := ⟨⊤⟩

private noncomputable instance instMonoid_BoolQuantale : Monoid BoolQuantale where
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq

private instance instIsQuantale_BoolQuantale : IsQuantale BoolQuantale where
  mul_sSup_distrib _ _ := inf_sSup_eq
  sSup_mul_distrib _ _ := sSup_inf_eq

private lemma boolQuantale_eq_bot_or_top (x : BoolQuantale) : x = ⊥ ∨ x = ⊤ := by
  cases hx : x.val
  · exact Or.inl (BoolQuantale.ext hx)
  · exact Or.inr (BoolQuantale.ext hx)

/-- Positive non-vacuity witness: there exists a nontrivial unital simple quantale. -/
theorem exists_nontrivial_unital_isSimple :
    ∃ (Q : Type) (_ : Monoid Q) (_ : CompleteLattice Q) (_ : IsQuantale Q),
      Nontrivial Q ∧ IsSimple Q :=
  ⟨BoolQuantale, inferInstance, inferInstance, inferInstance,
    ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg BoolQuantale.val h)⟩⟩,
    isSimple_of_forall_eq_bot_or_top boolQuantale_eq_bot_or_top⟩

@[ext]
private structure BoolProdQuantale where
  fst : BoolQuantale
  snd : BoolQuantale

private def boolProdEquiv : BoolProdQuantale ≃ (BoolQuantale × BoolQuantale) where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instCompleteDistribLattice_BoolProdQuantale :
    CompleteDistribLattice BoolProdQuantale :=
  boolProdEquiv.completeDistribLattice

private noncomputable instance instMul_BoolProdQuantale : Mul BoolProdQuantale := ⟨(· ⊓ ·)⟩

private noncomputable instance instOne_BoolProdQuantale : One BoolProdQuantale := ⟨⊤⟩

private noncomputable instance instMonoid_BoolProdQuantale : Monoid BoolProdQuantale where
  mul_assoc := inf_assoc
  one_mul := top_inf_eq
  mul_one := inf_top_eq

private instance instIsQuantale_BoolProdQuantale : IsQuantale BoolProdQuantale where
  mul_sSup_distrib _ _ := inf_sSup_eq
  sSup_mul_distrib _ _ := sSup_inf_eq

private noncomputable def boolProdOrderIso :
    BoolProdQuantale ≃o (BoolQuantale × BoolQuantale) where
  toEquiv := boolProdEquiv
  map_rel_iff' := Iff.rfl

private noncomputable def fstBoolProdHom : Hom BoolProdQuantale BoolQuantale where
  toFun := BoolProdQuantale.fst
  map_sSup' s := by
    change (boolProdOrderIso (sSup s)).1 = sSup (BoolProdQuantale.fst '' s)
    simp [boolProdOrderIso, boolProdEquiv, Prod.fst_sSup, Set.image_image]
  map_mul' a b := by
    have h := map_inf (α := BoolProdQuantale) (β := BoolQuantale × BoolQuantale)
      boolProdOrderIso a b
    exact congrArg Prod.fst h

/-- Negative non-tautology witness: there exists a nontrivial unital quantale that is not
simple (realized by `Bool × Bool` with coordinatewise meet multiplication via `Prod.fst`). -/
theorem exists_nontrivial_unital_not_isSimple :
    ∃ (Q : Type) (_ : Monoid Q) (_ : CompleteLattice Q) (_ : IsQuantale Q),
      Nontrivial Q ∧ ¬ IsSimple Q := by
  have hnt : Nontrivial BoolProdQuantale :=
    ⟨⟨⟨⟨false⟩, ⟨false⟩⟩, ⟨⟨true⟩, ⟨false⟩⟩,
      fun h ↦ Bool.false_ne_true (congrArg (fun x : BoolProdQuantale ↦ x.fst.val) h)⟩⟩
  refine ⟨BoolProdQuantale, inferInstance, inferInstance, inferInstance, hnt, fun hS ↦ ?_⟩
  have hsurj : Function.Surjective fstBoolProdHom := fun a ↦ ⟨⟨a, ⟨false⟩⟩, rfl⟩
  rcases hS fstBoolProdHom hsurj with hbij | ⟨c, hc⟩
  · have hEq : (⟨⟨true⟩, ⟨false⟩⟩ : BoolProdQuantale) = ⟨⟨true⟩, ⟨true⟩⟩ := hbij.1 rfl
    exact Bool.false_ne_true (congrArg (fun x : BoolProdQuantale ↦ x.snd.val) hEq)
  · have h0 : fstBoolProdHom ⟨⟨false⟩, ⟨false⟩⟩ = ⟨false⟩ := rfl
    have h1 : fstBoolProdHom ⟨⟨true⟩, ⟨false⟩⟩ = ⟨true⟩ := rfl
    have hft : (⟨false⟩ : BoolQuantale) = ⟨true⟩ :=
      (h0.symm.trans (hc ⟨⟨false⟩, ⟨false⟩⟩)).trans ((hc ⟨⟨true⟩, ⟨false⟩⟩).symm.trans h1)
    exact Bool.false_ne_true (congrArg BoolQuantale.val hft)

/-- Proper nontrivial subquantale witness: there exists a quantale `Q` and a subquantale
`T : Subquantale Q` such that `T` is nontrivial and `T ≠ ⊤`. -/
theorem exists_proper_nontrivial_subquantale :
    ∃ (Q : Type) (_ : Semigroup Q) (_ : CompleteLattice Q) (_ : IsQuantale Q)
      (T : Subquantale Q), Nontrivial T ∧ T ≠ ⊤ := by
  let diag : Subquantale BoolProdQuantale :=
    { carrier := {x : BoolProdQuantale | x.fst = x.snd}
      sSup_mem' := fun s hs ↦ by
        rw [Set.mem_ofPred_eq]
        have hfst : (boolProdOrderIso (sSup s)).1 = sSup (BoolProdQuantale.fst '' s) := by
          simp [boolProdOrderIso, boolProdEquiv, Prod.fst_sSup, Set.image_image]
        have hsnd : (boolProdOrderIso (sSup s)).2 = sSup (BoolProdQuantale.snd '' s) := by
          simp [boolProdOrderIso, boolProdEquiv, Prod.snd_sSup, Set.image_image]
        have himg : BoolProdQuantale.fst '' s = BoolProdQuantale.snd '' s := by
          ext y
          simp only [Set.mem_image]
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hs hx).symm.trans hxy⟩,
            fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hs hx).trans hxy⟩⟩
        rw [← himg] at hsnd
        exact hfst.trans hsnd.symm
      mul_mem' := fun a b ha hb ↦ by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        have h := map_inf (α := BoolProdQuantale) (β := BoolQuantale × BoolQuantale)
          boolProdOrderIso a b
        have h1 : (a * b).fst = a.fst ⊓ b.fst := congrArg Prod.fst h
        have h2 : (a * b).snd = a.snd ⊓ b.snd := congrArg Prod.snd h
        rw [h1, h2, ha, hb] }
  have hnt : Nontrivial diag :=
    ⟨⟨⟨⟨⟨false⟩, ⟨false⟩⟩, rfl⟩, ⟨⟨⟨true⟩, ⟨true⟩⟩, rfl⟩, fun h ↦
      Bool.false_ne_true (congrArg (fun x : diag ↦ x.val.fst.val) h)⟩⟩
  have hne : diag ≠ ⊤ := fun h ↦ by
    have hmem : (⟨⟨true⟩, ⟨false⟩⟩ : BoolProdQuantale) ∈ diag := h ▸ trivial
    exact Bool.false_ne_true.symm (congrArg BoolQuantale.val hmem)
  exact ⟨BoolProdQuantale, inferInstance, inferInstance, inferInstance, diag, hnt, hne⟩

/-- Non-tautology witness for `IsSubquantale`: closure under `*` and nonemptiness does not
imply `IsSubquantale`. -/
theorem exists_not_isSubquantale_of_mul_closed :
    ∃ (Q : Type) (_ : Semigroup Q) (_ : CompleteLattice Q) (_ : IsQuantale Q)
      (T : Set Q), T.Nonempty ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) ∧ ¬ IsSubquantale T := by
  let T : Set BoolQuantale := {⟨true⟩}
  refine ⟨BoolQuantale, inferInstance, inferInstance, inferInstance, T, ⟨⟨true⟩, rfl⟩, ?_, ?_⟩
  · rintro _ rfl _ rfl
    change (⟨true⟩ ⊓ ⟨true⟩ : BoolQuantale) ∈ T
    rw [inf_idem]
    exact rfl
  · intro hsub
    have hbot : (⊥ : BoolQuantale) ∈ T := hsub.bot_mem
    have hfalse : (⟨false⟩ : BoolQuantale) = ⊥ :=
      boolQuantaleEquiv.injective rfl
    rw [← hfalse] at hbot
    exact Bool.false_ne_true (congrArg BoolQuantale.val hbot)

@[ext]
private structure ThreeLeftUnit where
  val : Fin 3

private def threeLeftUnitEquiv : ThreeLeftUnit ≃ Fin 3 where
  toFun := ThreeLeftUnit.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instCompleteLattice_ThreeLeftUnit :
    CompleteLattice ThreeLeftUnit :=
  threeLeftUnitEquiv.completeLattice

private instance instMul_ThreeLeftUnit : Mul ThreeLeftUnit where
  mul a b := if a.val = 0 ∨ b.val = 0 then ⟨0⟩ else b

private instance instSemigroup_ThreeLeftUnit : Semigroup ThreeLeftUnit where
  mul_assoc a b c := ThreeLeftUnit.ext <| by
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> by_cases hc : c.val = 0 <;>
      simp [HMul.hMul, Mul.mul, ha, hb, hc]

private lemma threeLeftUnit_bot_eq : (⊥ : ThreeLeftUnit) = ⟨0⟩ :=
  threeLeftUnitEquiv.injective rfl

private lemma threeLeftUnit_zero_mul (b : ThreeLeftUnit) : (⟨0⟩ : ThreeLeftUnit) * b = ⊥ :=
  (ThreeLeftUnit.ext (by simp [HMul.hMul, Mul.mul])).trans threeLeftUnit_bot_eq.symm

private lemma threeLeftUnit_mul_zero (a : ThreeLeftUnit) : a * (⟨0⟩ : ThreeLeftUnit) = ⊥ :=
  (ThreeLeftUnit.ext (by simp [HMul.hMul, Mul.mul])).trans threeLeftUnit_bot_eq.symm

private lemma threeLeftUnit_mul_of_ne {a b : ThreeLeftUnit} (ha : a.val ≠ 0) (hb : b.val ≠ 0) :
    a * b = b :=
  ThreeLeftUnit.ext (by simp [HMul.hMul, Mul.mul, ha, hb])

private instance instIsQuantale_ThreeLeftUnit : IsQuantale ThreeLeftUnit where
  mul_sSup_distrib a s := by
    by_cases ha : a.val = 0
    · have ha0 : a = ⟨0⟩ := ThreeLeftUnit.ext ha
      subst ha0
      rw [threeLeftUnit_zero_mul]
      symm
      exact le_bot_iff.mp (iSup₂_le fun y _ ↦ (threeLeftUnit_zero_mul y).le)
    · have hid : ∀ y : ThreeLeftUnit, a * y = y := fun y ↦ by
        by_cases hy : y.val = 0
        · have hy0 : y = ⟨0⟩ := ThreeLeftUnit.ext hy
          subst hy0
          exact (threeLeftUnit_mul_zero a).trans threeLeftUnit_bot_eq
        · exact threeLeftUnit_mul_of_ne ha hy
      simp only [hid]
      exact le_antisymm (sSup_le fun y hy ↦ le_iSup₂ (f := fun y (_ : y ∈ s) ↦ y) y hy)
        (iSup₂_le fun y hy ↦ le_sSup hy)
  sSup_mul_distrib s b := by
    by_cases hb : b.val = 0
    · have hb0 : b = ⟨0⟩ := ThreeLeftUnit.ext hb
      subst hb0
      rw [threeLeftUnit_mul_zero]
      symm
      exact le_bot_iff.mp (iSup₂_le fun x _ ↦ (threeLeftUnit_mul_zero x).le)
    · by_cases hs : sSup s = ⊥
      · have hs0 : ∀ x ∈ s, x = (⟨0⟩ : ThreeLeftUnit) := fun x hx ↦
          (sSup_eq_bot.mp hs x hx).trans threeLeftUnit_bot_eq
        rw [hs, threeLeftUnit_bot_eq, threeLeftUnit_zero_mul]
        symm
        exact le_bot_iff.mp <| iSup₂_le fun x hx ↦ by
          rw [hs0 x hx, threeLeftUnit_zero_mul]
      · have hs_ne : (sSup s).val ≠ 0 :=
          fun h ↦ hs ((ThreeLeftUnit.ext h).trans threeLeftUnit_bot_eq.symm)
        rw [threeLeftUnit_mul_of_ne hs_ne hb]
        have hex : ∃ x ∈ s, x.val ≠ 0 := by
          by_contra! hzero
          exact hs (sSup_eq_bot.mpr fun x hx ↦ (ThreeLeftUnit.ext (hzero x hx)).trans
            threeLeftUnit_bot_eq.symm)
        rcases hex with ⟨x₀, hx₀, hx₀_ne⟩
        refine le_antisymm ?_ (iSup₂_le fun x _ ↦ ?_)
        · exact (threeLeftUnit_mul_of_ne hx₀_ne hb).symm.trans_le
            (le_iSup₂ (f := fun x (_ : x ∈ s) ↦ x * b) x₀ hx₀)
        · by_cases hx : x.val = 0
          · have hx0 : x = ⟨0⟩ := ThreeLeftUnit.ext hx
            rw [hx0, threeLeftUnit_zero_mul]
            exact bot_le
          · rw [threeLeftUnit_mul_of_ne hx hb]

/-- Unit separation witness: there exists a quantale possessing a left unit that is not a right
unit. -/
theorem exists_isLeftUnit_and_not_isRightUnit :
    ∃ (Q : Type) (_ : Semigroup Q) (_ : CompleteLattice Q) (_ : IsQuantale Q) (e : Q),
      IsLeftUnit e ∧ ¬ IsRightUnit e := by
  refine ⟨ThreeLeftUnit, inferInstance, inferInstance, inferInstance, ⟨1⟩, fun a ↦ ?_, fun hr ↦ ?_⟩
  · by_cases ha : a.val = 0
    · have ha0 : a = ⟨0⟩ := ThreeLeftUnit.ext ha
      rw [ha0, threeLeftUnit_mul_zero, threeLeftUnit_bot_eq]
    · exact threeLeftUnit_mul_of_ne (by decide) ha
  · have h21 : (⟨2⟩ : ThreeLeftUnit) * ⟨1⟩ = ⟨2⟩ := hr ⟨2⟩
    have h21' : (⟨2⟩ : ThreeLeftUnit) * ⟨1⟩ = ⟨1⟩ :=
      threeLeftUnit_mul_of_ne (by decide) (by decide)
    exact (by decide : (1 : Fin 3) ≠ 2) (congrArg ThreeLeftUnit.val (h21'.symm.trans h21))

end ConcreteWitnesses

end Quantale
