module

public import PaperLib.Algebra.Band.Defs
public import PaperLib.Algebra.Band.FormalSum
public import PaperLib.Algebra.Band.Morphisms
public import Mathlib.Algebra.Group.Submonoid.Defs

import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Pointed Submonoids and Subbands

This module defines `SubmonoidWithZeroClass`, bundled `SubmonoidWithZero`, and `Subband C` over
any band `C`:

1. **`SubmonoidWithZeroClass` and `SubmonoidWithZero`**: mixin class extending `SubmonoidClass`
   and `ZeroMemClass`, sharing `SubmonoidClass.toCommMonoid` cleanly in
   `SubmonoidWithZeroClass.toCommMonoidWithZero` to avoid `One`/`Mul`/`Pow`/`CommMonoid` diamonds,
   together with the bundled `SubmonoidWithZero` structure and its canonical inclusion `→*₀`.
2. **Subbands (`Subband C`)**: pointed submonoids of `C` containing `Band.eps C`, hence closed
   under `Band.addInv`, carrying the induced `Band` structure with multiset null set
   `{m | m.map Subtype.val ∈ Band.nullSet}` and null-reflecting inclusion `Subband.subtypeBandHom`.
3. **Complete lattice, functoriality, and idylls**: `CompleteLattice (Subband C)` with
   `⊥ = {0, 1, Band.eps C}`, pullback `Subband.comap`, pushforward `Subband.map`, inclusion maps,
   and `Band.IsIdyll` criteria (`Subband.instIsIdyllBot`, `Subband.isIdyll`).

## Main declarations

- `SubmonoidWithZeroClass`, `SubmonoidWithZeroClass.toCommMonoidWithZero`,
  `SubmonoidWithZeroClass.subtype`, `SubmonoidWithZero`, `SubmonoidWithZero.subtype`.
- `Subband`, `Subband.eps_mem`, `Subband.addInv_mem`, `Subband.addInv_mem_iff`, `Subband.instBand`,
  `Subband.mem_nullSet_iff`, `Subband.mem_nullIdeal_iff`, `Subband.isNullFamily_iff`,
  `Subband.sum_of_mem_nullIdeal_iff`, `Subband.coe_addInv`, `Subband.coe_eps`.
- `Subband.subtypeBandHom`, `Subband.subtypeBandHom_reflectsNull`, `Subband.inclusion`,
  `Subband.instCompleteLattice`, `Subband.mem_bot`, `Subband.comap`, `Subband.map`,
  `Subband.instIsIdyllBot`, `Subband.isIdyll`.

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

universe u v w

open scoped Band

section SubmonoidWithZeroClass

/-- A type `S` of subsets of `M` forms a `SubmonoidWithZeroClass` if every `s : S` contains `0`,
`1`, and is closed under multiplication. -/
public class SubmonoidWithZeroClass (S : Type*) (M : outParam Type*) [MulZeroOneClass M]
    [SetLike S M] : Prop extends SubmonoidClass S M, ZeroMemClass S M

namespace SubmonoidWithZeroClass

@[expose] public section

/-- A pointed submonoid of a `MulZeroOneClass` inherits `MulZeroOneClass`, sharing `One` and
`Mul` with `SubmonoidClass.toMulOneClass` and `Zero` with `ZeroMemClass.zero`. -/
instance (priority := 75) toMulZeroOneClass {M : Type*} [MulZeroOneClass M] {S : Type*}
    [SetLike S M] [SubmonoidWithZeroClass S M] (s : S) : MulZeroOneClass s :=
  { SubmonoidClass.toMulOneClass s, ZeroMemClass.zero s with
    zero_mul := fun a ↦ Subtype.ext (zero_mul (a : M))
    mul_zero := fun a ↦ Subtype.ext (mul_zero (a : M)) }

/-- A pointed submonoid of a `MonoidWithZero` inherits `MonoidWithZero`, sharing `Monoid` with
`SubmonoidClass.toMonoid` and `Zero` with `ZeroMemClass.zero`. -/
instance (priority := 75) toMonoidWithZero {M : Type*} [MonoidWithZero M] {S : Type*}
    [SetLike S M] [SubmonoidWithZeroClass S M] (s : S) : MonoidWithZero s :=
  { SubmonoidClass.toMonoid s, ZeroMemClass.zero s with
    zero_mul := fun a ↦ Subtype.ext (zero_mul (a : M))
    mul_zero := fun a ↦ Subtype.ext (mul_zero (a : M)) }

/-- A pointed submonoid of a `CommMonoidWithZero` inherits `CommMonoidWithZero`, sharing
`CommMonoid` with `SubmonoidClass.toCommMonoid` and `Zero` with `ZeroMemClass.zero`. -/
instance (priority := 75) toCommMonoidWithZero {M : Type*} [CommMonoidWithZero M] {S : Type*}
    [SetLike S M] [SubmonoidWithZeroClass S M] (s : S) : CommMonoidWithZero s :=
  { SubmonoidClass.toCommMonoid s, ZeroMemClass.zero s with
    zero_mul := fun a ↦ Subtype.ext (zero_mul (a : M))
    mul_zero := fun a ↦ Subtype.ext (mul_zero (a : M)) }

end

/-- Canonical pointed multiplicative inclusion `s →*₀ M` of a member of a
`SubmonoidWithZeroClass`. -/
public def subtype {M : Type*} [MulZeroOneClass M] {S : Type*} [SetLike S M]
    [SubmonoidWithZeroClass S M] (s : S) : s →*₀ M where
  toFun := Subtype.val
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
public lemma subtype_apply {M : Type*} [MulZeroOneClass M] {S : Type*} [SetLike S M]
    [SubmonoidWithZeroClass S M] {s : S} (x : s) : subtype s x = x := by
  rfl

@[simp]
public lemma coe_subtype {M : Type*} [MulZeroOneClass M] {S : Type*} [SetLike S M]
    [SubmonoidWithZeroClass S M] (s : S) : ⇑(subtype s) = Subtype.val := by
  rfl

public lemma subtype_injective {M : Type*} [MulZeroOneClass M] {S : Type*} [SetLike S M]
    [SubmonoidWithZeroClass S M] (s : S) : Function.Injective (subtype s) :=
  Subtype.coe_injective

end SubmonoidWithZeroClass

end SubmonoidWithZeroClass

/-- A bundled pointed submonoid of `M`, i.e. a multiplicative submonoid containing `0`. -/
public structure SubmonoidWithZero (M : Type u) [MulZeroOneClass M] extends Submonoid M where
  /-- A pointed submonoid contains `0`. -/
  zero_mem' : (0 : M) ∈ carrier

/-- Reinterpret a `SubmonoidWithZero` as a `Submonoid`. -/
add_decl_doc SubmonoidWithZero.toSubmonoid

namespace SubmonoidWithZero

section Basic

variable {M : Type u} [MulZeroOneClass M]

@[expose] public section

instance instSetLike : SetLike (SubmonoidWithZero M) M where
  coe S := S.carrier
  coe_injective S T h := by
    cases S with
    | mk s₀ _ =>
      cases T with
      | mk t₀ _ =>
        congr
        exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (SubmonoidWithZero M) :=
  .ofSetLike (SubmonoidWithZero M)

instance instSubmonoidWithZeroClass : SubmonoidWithZeroClass (SubmonoidWithZero M) M where
  one_mem S := S.one_mem'
  mul_mem {S} := S.mul_mem'
  zero_mem S := S.zero_mem'

end

@[simp]
public lemma mem_toSubmonoid {S : SubmonoidWithZero M} {x : M} :
    x ∈ S.toSubmonoid ↔ x ∈ S :=
  Iff.rfl

/-- Two pointed submonoids are equal if they contain the same elements. -/
@[ext]
public theorem ext {S T : SubmonoidWithZero M} (h : ∀ x : M, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

protected theorem zero_mem (S : SubmonoidWithZero M) : (0 : M) ∈ S :=
  S.zero_mem'

protected theorem one_mem (S : SubmonoidWithZero M) : (1 : M) ∈ S :=
  S.one_mem'

protected theorem mul_mem (S : SubmonoidWithZero M) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    x * y ∈ S :=
  S.mul_mem' hx hy

/-- Canonical pointed inclusion `S →*₀ M` of a `SubmonoidWithZero`. -/
public def subtype (S : SubmonoidWithZero M) : S →*₀ M :=
  SubmonoidWithZeroClass.subtype S

public lemma subtype_def (S : SubmonoidWithZero M) :
    S.subtype = SubmonoidWithZeroClass.subtype S := by
  rfl

@[simp, grind =]
public lemma subtype_apply {S : SubmonoidWithZero M} (x : S) : S.subtype x = x := by
  rfl

@[simp]
public lemma coe_subtype (S : SubmonoidWithZero M) : ⇑S.subtype = Subtype.val := by
  rfl

public lemma subtype_injective (S : SubmonoidWithZero M) : Function.Injective S.subtype :=
  Subtype.coe_injective

end Basic

end SubmonoidWithZero

/-- A subband of an ambient band `C` is a pointed submonoid `S ⊆ C` containing `Band.eps C`,
equipped with the induced multiset null set `{m | m.map Subtype.val ∈ Band.nullSet}`. -/
public structure Subband (C : Type u) [Band C] extends SubmonoidWithZero C where
  /-- A subband contains the fundamental involution `Band.eps C`. -/
  eps_mem' : Band.eps C ∈ carrier

/-- Reinterpret a `Subband` as a `SubmonoidWithZero`. -/
add_decl_doc Subband.toSubmonoidWithZero

namespace Subband

section BandStructure

variable {C : Type u} [Band C]

@[expose] public section

instance instSetLike : SetLike (Subband C) C where
  coe S := S.carrier
  coe_injective S T h := by
    cases S with
    | mk s₀ _ =>
      cases T with
      | mk t₀ _ =>
        congr
        exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (Subband C) :=
  .ofSetLike (Subband C)

instance instSubmonoidWithZeroClass : SubmonoidWithZeroClass (Subband C) C where
  one_mem S := S.one_mem'
  mul_mem {S} := S.mul_mem'
  zero_mem S := S.zero_mem'

end

@[simp]
public lemma mem_toSubmonoidWithZero {S : Subband C} {x : C} :
    x ∈ S.toSubmonoidWithZero ↔ x ∈ S :=
  Iff.rfl

/-- Two subbands of `C` are equal if they contain the same elements. -/
@[ext]
public theorem ext {S T : Subband C} (h : ∀ x : C, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- Every subband contains `Band.eps C`. -/
public theorem eps_mem (S : Subband C) : Band.eps C ∈ S :=
  S.eps_mem'

/-- Every subband is closed under additive inversion `Band.addInv`. -/
public theorem addInv_mem (S : Subband C) {a : C} (ha : a ∈ S) : Band.addInv a ∈ S := by
  rw [Band.addInv_eq_eps_mul]
  exact mul_mem S.eps_mem ha

@[simp, grind =]
public theorem addInv_mem_iff {S : Subband C} {a : C} : Band.addInv a ∈ S ↔ a ∈ S :=
  ⟨fun h ↦ Band.addInv_addInv a ▸ S.addInv_mem h, S.addInv_mem⟩

@[expose] public section

/-- Canonical `Band` instance on a subband `S : Subband C`, sharing `CommMonoidWithZero` with
`SubmonoidWithZeroClass.toCommMonoidWithZero S` and carrying the induced multiset null set. -/
instance instBand (S : Subband C) : Band S where
  toCommMonoidWithZero := SubmonoidWithZeroClass.toCommMonoidWithZero S
  nullSet := {m : Multiset S | m.map Subtype.val ∈ Band.nullSet}
  zero_mem_nullSet := by simp
  zero_cons_mem_nullSet m := by
    change ((0 : S) ::ₘ m).map Subtype.val ∈ Band.nullSet ↔ m.map Subtype.val ∈ Band.nullSet
    rw [Multiset.map_cons, ZeroMemClass.coe_zero, Band.zero_cons_mem_nullSet]
  add_mem_nullSet m₁ m₂ hm₁ hm₂ := by
    change (m₁ + m₂).map Subtype.val ∈ Band.nullSet
    rw [Multiset.map_add]
    exact Band.add_mem_nullSet _ _ hm₁ hm₂
  mul_mem_nullSet a m hm := by
    change (m.map (a * ·)).map Subtype.val ∈ Band.nullSet
    have hmap : (m.map (a * ·)).map Subtype.val = (m.map Subtype.val).map ((a : C) * ·) := by
      rw [Multiset.map_map, Multiset.map_map]
      rfl
    rw [hmap]
    exact Band.mul_mem_nullSet (a : C) _ hm
  existsUnique_add_mem_nullSet a := by
    refine ⟨⟨Band.addInv (a : C), S.addInv_mem a.property⟩, ?_, fun b hb ↦ ?_⟩
    · change ({a, ⟨Band.addInv (a : C), S.addInv_mem a.property⟩} : Multiset S).map Subtype.val ∈
        Band.nullSet
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        ← Multiset.insert_eq_cons]
      exact Band.add_addInv_mem_nullSet (a : C)
    · change ({a, b} : Multiset S).map Subtype.val ∈ Band.nullSet at hb
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        ← Multiset.insert_eq_cons] at hb
      exact Subtype.ext (Band.addInv_unique hb)

end

public lemma nullSet_def (S : Subband C) :
    Band.nullSet (B := S) = {m : Multiset S | m.map Subtype.val ∈ Band.nullSet} := by
  rfl

/-- A multiset in a subband `S` is null iff its image in `C` is null. -/
@[simp, grind =]
public theorem mem_nullSet_iff (S : Subband C) {m : Multiset S} :
    m ∈ Band.nullSet ↔ m.map Subtype.val ∈ Band.nullSet :=
  Iff.rfl

/-- A pointed formal sum in a subband `S` lies in `Band.nullIdeal S` iff its pushforward along
the subtype inclusion lies in `Band.nullIdeal C`. -/
@[grind =]
public theorem mem_nullIdeal_iff (S : Subband C) {s : PointedFormalSum S} :
    s ∈ Band.nullIdeal S ↔
      PointedFormalSum.map S.toSubmonoidWithZero.subtype s ∈ Band.nullIdeal C := by
  classical
  rw [Band.mem_nullIdeal_iff, Band.mem_nullIdeal_iff, PointedFormalSum.toMultiset_map,
    Band.filter_ne_zero_mem_nullSet, mem_nullSet_iff]
  rfl

/-- A finite family in a subband `S` is null iff its coerced family in `C` is null. -/
public theorem isNullFamily_iff (S : Subband C) {ι : Type*} {t : Finset ι} {a : ι → S} :
    Band.IsNullFamily t a ↔ Band.IsNullFamily t (fun i ↦ (a i : C)) := by
  rw [Band.isNullFamily_def, Band.isNullFamily_def, mem_nullSet_iff, Multiset.map_map]
  rfl

/-- A finite formal sum in a subband `S` lies in `Band.nullIdeal S` iff the coerced formal sum
lies in `Band.nullIdeal C`. -/
public theorem sum_of_mem_nullIdeal_iff (S : Subband C) {ι : Type*} {t : Finset ι} {a : ι → S} :
    (∑ i ∈ t, PointedFormalSum.of (a i)) ∈ Band.nullIdeal S ↔
      (∑ i ∈ t, PointedFormalSum.of (a i : C)) ∈ Band.nullIdeal C := by
  rw [Band.sum_of_mem_nullIdeal_iff, Band.sum_of_mem_nullIdeal_iff, isNullFamily_iff]

/-- Canonical inclusion band morphism `S →ᵇ C` of a subband. -/
public def subtypeBandHom (S : Subband C) : S →ᵇ C where
  toMonoidWithZeroHom := S.toSubmonoidWithZero.subtype
  map_nullSet' _ hs := hs

public lemma subtypeBandHom_def (S : Subband C) :
    S.subtypeBandHom.toMonoidWithZeroHom = S.toSubmonoidWithZero.subtype := by
  rfl

@[simp, grind =]
public lemma subtypeBandHom_apply (S : Subband C) (a : S) : S.subtypeBandHom a = a := by
  rfl

@[simp]
public lemma coe_subtypeBandHom (S : Subband C) : ⇑S.subtypeBandHom = Subtype.val := by
  rfl

public lemma subtypeBandHom_injective (S : Subband C) : Function.Injective S.subtypeBandHom :=
  Subtype.coe_injective

/-- The canonical inclusion `S.subtypeBandHom : S →ᵇ C` of a subband reflects null relations. -/
public theorem subtypeBandHom_reflectsNull (S : Subband C) : S.subtypeBandHom.ReflectsNull := by
  rw [BandHom.reflectsNull_def]
  intro _ hs
  exact hs

/-- Additive inversion in a subband `S` agrees with `Band.addInv` in `C`. -/
@[simp, norm_cast]
public theorem coe_addInv (S : Subband C) (a : S) :
    ((Band.addInv a : S) : C) = Band.addInv (a : C) :=
  S.subtypeBandHom.map_addInv a

@[simp]
public theorem mk_addInv (S : Subband C) (a : C) (ha : a ∈ S) :
    Band.addInv (⟨a, ha⟩ : S) = ⟨Band.addInv a, S.addInv_mem ha⟩ :=
  Subtype.ext (S.coe_addInv ⟨a, ha⟩)

/-- The fundamental involution `Band.eps S` coincides with `Band.eps C` in `C`. -/
@[simp, norm_cast]
public theorem coe_eps (S : Subband C) : ((Band.eps S : S) : C) = Band.eps C :=
  S.subtypeBandHom.map_eps

/-- Canonical inclusion band morphism `S →ᵇ T` between nested subbands `S ≤ T`. -/
public def inclusion {S T : Subband C} (h : S ≤ T) : S →ᵇ T where
  toMonoidWithZeroHom :=
    { toFun := fun a ↦ ⟨a.val, h a.property⟩
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  map_nullSet' m hm := by
    change (m.map fun a ↦ (⟨a.val, h a.property⟩ : T)).map Subtype.val ∈ Band.nullSet
    rw [Multiset.map_map]
    exact hm

@[simp, grind =]
public lemma inclusion_apply {S T : Subband C} (h : S ≤ T) (a : S) :
    (inclusion h a : C) = a := by
  rfl

public lemma inclusion_injective {S T : Subband C} (h : S ≤ T) :
    Function.Injective (inclusion h) :=
  fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : T → C) hab)

public theorem inclusion_reflectsNull {S T : Subband C} (h : S ≤ T) :
    (inclusion h).ReflectsNull := by
  rw [BandHom.reflectsNull_def]
  intro m hm
  change (m.map fun a ↦ (⟨a.val, h a.property⟩ : T)).map Subtype.val ∈ Band.nullSet at hm
  rw [Multiset.map_map] at hm
  exact hm

end BandStructure

section CompleteLattice

variable {C : Type u} [Band C]

@[expose] public section

/-- The top subband `⊤` of `C`, whose carrier is all of `C`. -/
instance instTop : Top (Subband C) :=
  ⟨{ carrier := Set.univ
     one_mem' := trivial
     mul_mem' := fun _ _ ↦ trivial
     zero_mem' := trivial
     eps_mem' := trivial }⟩

/-- The least subband `⊥` of `C`, with carrier `{0, 1, Band.eps C}`. -/
instance instBot : Bot (Subband C) :=
  ⟨{ carrier := {x : C | x = 0 ∨ x = 1 ∨ x = Band.eps C}
     one_mem' := Or.inr (Or.inl rfl)
     mul_mem' := by
       rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl)
       · exact Or.inl (zero_mul 0)
       · exact Or.inl (zero_mul 1)
       · exact Or.inl (zero_mul _)
       · exact Or.inl (mul_zero 1)
       · exact Or.inr (Or.inl (one_mul 1))
       · exact Or.inr (Or.inr (one_mul _))
       · exact Or.inl (mul_zero _)
       · exact Or.inr (Or.inr (mul_one _))
       · exact Or.inr (Or.inl Band.eps_mul_eps)
     zero_mem' := Or.inl rfl
     eps_mem' := Or.inr (Or.inr rfl) }⟩

/-- Binary intersection `S₁ ⊓ S₂` of subbands. -/
instance instMin : Min (Subband C) :=
  ⟨fun S₁ S₂ ↦
    { carrier := S₁ ∩ S₂
      one_mem' := ⟨one_mem S₁, one_mem S₂⟩
      mul_mem' := fun hx hy ↦ ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩
      zero_mem' := ⟨zero_mem S₁, zero_mem S₂⟩
      eps_mem' := ⟨S₁.eps_mem, S₂.eps_mem⟩ }⟩

/-- Arbitrary intersection `sInf 𝒮` of a set of subbands. -/
instance instInfSet : InfSet (Subband C) :=
  ⟨fun 𝒮 ↦
    { carrier := ⋂ S ∈ 𝒮, (S : Set C)
      one_mem' := Set.mem_biInter fun S _ ↦ one_mem S
      mul_mem' := fun hx hy ↦ Set.mem_biInter fun S hS ↦
        mul_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      zero_mem' := Set.mem_biInter fun S _ ↦ zero_mem S
      eps_mem' := Set.mem_biInter fun S _ ↦ S.eps_mem }⟩

/-- Complete lattice structure on `Subband C`, with intersections given set-theoretically. -/
instance instCompleteLattice : CompleteLattice (Subband C) :=
  { completeLatticeOfInf (Subband C) fun _ ↦
      ⟨fun S hS _ hx ↦ Set.mem_iInter₂.mp hx S hS,
       fun _ hT _ hx ↦ Set.mem_iInter₂.mpr fun _ hS ↦ hT hS hx⟩ with
    top := ⊤
    le_top := fun _ _ _ ↦ trivial
    bot := ⊥
    bot_le := by
      rintro S x (rfl | rfl | rfl)
      · exact zero_mem S
      · exact one_mem S
      · exact S.eps_mem
    inf := (· ⊓ ·)
    inf_le_left := fun _ _ _ ↦ And.left
    inf_le_right := fun _ _ _ ↦ And.right
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩ }

instance instInhabited : Inhabited (Subband C) :=
  ⟨⊤⟩

end

@[simp]
public lemma mem_top (x : C) : x ∈ (⊤ : Subband C) :=
  trivial

@[simp, norm_cast]
public lemma coe_top : ((⊤ : Subband C) : Set C) = Set.univ := by
  rfl

@[simp, grind =]
public theorem mem_bot {x : C} : x ∈ (⊥ : Subband C) ↔ x = 0 ∨ x = 1 ∨ x = Band.eps C := by
  rfl

@[simp, norm_cast]
public lemma coe_bot : ((⊥ : Subband C) : Set C) = {x : C | x = 0 ∨ x = 1 ∨ x = Band.eps C} := by
  rfl

@[simp, norm_cast]
public lemma coe_inf (S₁ S₂ : Subband C) : ((S₁ ⊓ S₂ : Subband C) : Set C) = (S₁ : Set C) ∩ S₂ := by
  rfl

@[simp, grind =]
public lemma mem_inf {S₁ S₂ : Subband C} {x : C} : x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := by
  rfl

@[simp, norm_cast]
public lemma coe_sInf (𝒮 : Set (Subband C)) :
    ((sInf 𝒮 : Subband C) : Set C) = ⋂ S ∈ 𝒮, (S : Set C) := by
  rfl

@[simp, grind =]
public lemma mem_sInf {𝒮 : Set (Subband C)} {x : C} : x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S :=
  Set.mem_iInter₂

@[simp, norm_cast]
public lemma coe_iInf {ι : Sort*} (S : ι → Subband C) :
    (↑(⨅ i, S i) : Set C) = ⋂ i, (S i : Set C) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

@[simp, grind =]
public lemma mem_iInf {ι : Sort*} {S : ι → Subband C} {x : C} : x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by
  simp only [iInf, mem_sInf, Set.forall_mem_range]

end CompleteLattice

section Maps

variable {B : Type u} {C : Type v} {D : Type w} [Band B] [Band C] [Band D]

/-- Preimage subband `S.comap f` of `S : Subband C` along a band morphism `f : B →ᵇ C`. -/
public def comap (f : B →ᵇ C) (S : Subband C) : Subband B where
  carrier := f ⁻¹' S
  one_mem' := by change f 1 ∈ S; rw [f.map_one]; exact one_mem S
  mul_mem' hx hy := by change f (_ * _) ∈ S; rw [f.map_mul]; exact mul_mem hx hy
  zero_mem' := by change f 0 ∈ S; rw [f.map_zero]; exact zero_mem S
  eps_mem' := by change f (Band.eps B) ∈ S; rw [f.map_eps]; exact S.eps_mem

@[simp, norm_cast]
public lemma coe_comap (f : B →ᵇ C) (S : Subband C) :
    ((S.comap f : Subband B) : Set B) = f ⁻¹' S := by
  rfl

@[simp, grind =]
public lemma mem_comap {f : B →ᵇ C} {S : Subband C} {x : B} : x ∈ S.comap f ↔ f x ∈ S := by
  rfl

@[simp]
public lemma comap_id (S : Subband B) : S.comap (.id B) = S := by
  ext; rfl

public lemma comap_comp (g : C →ᵇ D) (f : B →ᵇ C) (S : Subband D) :
    S.comap (g.comp f) = (S.comap g).comap f := by
  ext; rfl

@[simp]
public lemma comap_top (f : B →ᵇ C) : (⊤ : Subband C).comap f = ⊤ := by
  ext; rfl

public lemma comap_inf (f : B →ᵇ C) (S₁ S₂ : Subband C) :
    (S₁ ⊓ S₂).comap f = S₁.comap f ⊓ S₂.comap f := by
  ext; rfl

/-- Image subband `S.map f` of `S : Subband B` along a band morphism `f : B →ᵇ C`. -/
public def map (f : B →ᵇ C) (S : Subband B) : Subband C where
  carrier := f '' S
  one_mem' := ⟨1, one_mem S, f.map_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, f.map_mul a b⟩
  zero_mem' := ⟨0, zero_mem S, f.map_zero⟩
  eps_mem' := ⟨Band.eps B, S.eps_mem, f.map_eps⟩

@[simp, norm_cast]
public lemma coe_map (f : B →ᵇ C) (S : Subband B) : ((S.map f : Subband C) : Set C) = f '' S := by
  rfl

@[simp, grind =]
public lemma mem_map {f : B →ᵇ C} {S : Subband B} {y : C} : y ∈ S.map f ↔ ∃ x ∈ S, f x = y := by
  rfl

@[simp]
public lemma map_id (S : Subband B) : S.map (.id B) = S := by
  ext x; simp

public lemma map_comp (g : C →ᵇ D) (f : B →ᵇ C) (S : Subband B) :
    S.map (g.comp f) = (S.map f).map g := by
  ext z
  simp only [mem_map, BandHom.comp_apply]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hxz⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hyz⟩ ↦ ⟨x, hx, hyz⟩⟩

public lemma map_le_iff_le_comap {f : B →ᵇ C} {S : Subband B} {T : Subband C} :
    S.map f ≤ T ↔ S ≤ T.comap f :=
  Set.image_subset_iff

end Maps

section Idyll

variable {C : Type u} [Band C]

@[expose]
public instance instNontrivial [Nontrivial C] (S : Subband C) : Nontrivial S :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- A subband `S` of a nontrivial band `C` is an idyll iff every nonzero element of `S` admits a
multiplicative inverse in `S`. -/
public theorem isIdyll_iff [Nontrivial C] (S : Subband C) :
    Band.IsIdyll S ↔ ∀ a ∈ S, a ≠ 0 → ∃ b ∈ S, a * b = 1 := by
  rw [Band.isIdyll_iff]
  refine ⟨fun ⟨_, hu⟩ a ha ha0 ↦ ?_, fun h ↦ ⟨inferInstance, fun a ha0 ↦ ?_⟩⟩
  · obtain ⟨u, huS⟩ := hu ⟨a, ha⟩ (fun hsub ↦ ha0 (congrArg Subtype.val hsub))
    refine ⟨(u⁻¹ : Sˣ).val, (u⁻¹ : Sˣ).val.property, ?_⟩
    have hmul : (u : S) * u⁻¹ = 1 := u.mul_inv
    simpa [huS] using congrArg Subtype.val hmul
  · obtain ⟨b, hb, hab⟩ := h a.val a.property (fun ha1 ↦ ha0 (Subtype.ext ha1))
    refine ⟨⟨a, ⟨b, hb⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change (a : C) * b = 1; exact hab
    · change b * (a : C) = 1; rw [mul_comm]; exact hab

/-- Construct `Band.IsIdyll S` on a subband `S` of a nontrivial band `C` when every nonzero
element of `S` has an inverse inside `S`. -/
public theorem isIdyll [Nontrivial C] (S : Subband C)
    (hinv : ∀ a ∈ S, a ≠ 0 → ∃ b ∈ S, a * b = 1) : Band.IsIdyll S :=
  (isIdyll_iff S).mpr hinv

/-- Over any nontrivial band `C`, the least subband `⊥ = {0, 1, Band.eps C}` is an idyll. -/
@[expose]
public instance instIsIdyllBot [Nontrivial C] : Band.IsIdyll (⊥ : Subband C) :=
  isIdyll ⊥ fun a ha ha0 ↦ by
    rcases mem_bot.mp ha with rfl | rfl | rfl
    · exact (ha0 rfl).elim
    · exact ⟨1, one_mem _, mul_one 1⟩
    · exact ⟨Band.eps C, (⊥ : Subband C).eps_mem, Band.eps_mul_eps⟩

end Idyll

end Subband
