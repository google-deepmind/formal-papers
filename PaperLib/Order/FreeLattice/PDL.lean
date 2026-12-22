module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Sublattice
public import Mathlib.Order.UpperLower.Basic

/-!
# Partially Defined Lattices, Partial Completions, and Skolem's Algorithm

This module develops partially defined lattices (`PartiallyDefinedLattice`), their homomorphisms
(`PDLHom`) and congruences (`PDLCon`), Day's partial completion `PDL.PC` inside
`PDL.Ideal S × PDL.Fil S`, and Skolem's relational quasilattice closure (`QuasilatticeRel`,
`skolemLe`, `skolemPDL`) for deciding universal Horn implications in lattice theory.

## Main declarations

- `PartiallyDefinedLattice`, `PartiallyDefinedLattice.ofLattice`: partially defined lattices with
  partial join `sup?` and partial meet `inf?` agreeing with `IsLUB` and `IsGLB`, and the canonical
  instance on any `Lattice`.
- `PDLHom`, `PDLHom.id`, `PDLHom.comp`, `PDLHom.prod`: order-preserving maps respecting defined
  joins and meets, and products into `L₁ × L₂`.
- `PDLCon`, `PDLCon.ker`, `PDLCon.ker_prod`, `PDLCon.leRel`, `PDLCon.Quotient`: PDL congruences
  forming a complete lattice, homomorphism kernels, and order-quotienting.
- `PDL.Ideal`, `PDL.Fil`, `PDL.toIdeal`, `PDL.toFil`, `PDL.PC`, `PDL.toPC`: complete lattices of
  ideals (including `∅`) and filters (ordered by reverse inclusion, including `∅`), canonical
  order-embedding homomorphisms, and Day's partial completion `PC(S)`.
- `QuasilatticeRel`, `QuasilatticeRel.Quotient`, `PDLTerm`, `skolemLe`, `skolemSup`, `skolemInf`,
  `skolemQuasilatticeRel`, `skolemPDL`, `skolem_iff_holds_all_lattices`, `instDecidableRelSkolemLe`:
  Skolem's relational quasilattice closure, decidability on finite carriers, quotient PDL, and
  soundness and completeness for lattice Horn formulas.
- `ThreeVee`, `ThreeVee.sup?_left_right_eq_none`, `skolem_inconsistent_example`,
  `skolem_consistent_example`: `[Nontrivial]` positive and negative witnesses.

## References

* J. B. Nation, Gianluca Paolini, *Elementary properties of free lattices II: Decidability of
  the universal theory*, arXiv:2504.09128 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

section PartiallyDefinedLattice

/-- A **partially defined lattice** (PDL) on a partial order `S` equips `S` with partial binary
join `sup?` and partial binary meet `inf?` such that every defined value is the exact least upper
bound or greatest lower bound of `{a, b}`. -/
class PartiallyDefinedLattice (S : Type*) [PartialOrder S] where
  /-- Partial binary join operation. -/
  sup? : S → S → Option S
  /-- Partial binary meet operation. -/
  inf? : S → S → Option S
  /-- Whenever `sup? a b = some c`, `c` is the least upper bound of `{a, b}`. -/
  sup?_sound : ∀ {a b c : S}, sup? a b = some c → IsLUB {a, b} c
  /-- Whenever `inf? a b = some d`, `d` is the greatest lower bound of `{a, b}`. -/
  inf?_sound : ∀ {a b d : S}, inf? a b = some d → IsGLB {a, b} d

namespace PartiallyDefinedLattice

variable {S : Type*} [PartialOrder S] [PartiallyDefinedLattice S]

lemma le_sup?_left {a b c : S} (h : sup? a b = some c) : a ≤ c := (sup?_sound h).1 (by simp)
lemma le_sup?_right {a b c : S} (h : sup? a b = some c) : b ≤ c := (sup?_sound h).1 (by simp)
lemma sup?_le {a b c u : S} (h : sup? a b = some c) (ha : a ≤ u) (hb : b ≤ u) : c ≤ u :=
  (sup?_sound h).2 (by rintro x (rfl | rfl) <;> assumption)

lemma inf?_le_left {a b d : S} (h : inf? a b = some d) : d ≤ a := (inf?_sound h).1 (by simp)
lemma inf?_le_right {a b d : S} (h : inf? a b = some d) : d ≤ b := (inf?_sound h).1 (by simp)
lemma le_inf? {a b d u : S} (h : inf? a b = some d) (ha : u ≤ a) (hb : u ≤ b) : u ≤ d :=
  (inf?_sound h).2 (by rintro x (rfl | rfl) <;> assumption)

/-- Every lattice `L` is canonically a `PartiallyDefinedLattice` with total `sup?` and `inf?`. -/
instance (priority := 100) ofLattice (L : Type*) [Lattice L] : PartiallyDefinedLattice L where
  sup? a b := some (a ⊔ b)
  inf? a b := some (a ⊓ b)
  sup?_sound h := by cases h; exact isLUB_pair
  inf?_sound h := by cases h; exact isGLB_pair

@[simp, grind =] lemma sup?_ofLattice {L : Type*} [Lattice L] (a b : L) :
    (sup? a b : Option L) = some (a ⊔ b) := rfl
@[simp, grind =] lemma inf?_ofLattice {L : Type*} [Lattice L] (a b : L) :
    (inf? a b : Option L) = some (a ⊓ b) := rfl

end PartiallyDefinedLattice

end PartiallyDefinedLattice

section PDLHomSection

/-- A homomorphism of partially defined lattices `S → T` is a monotone map preserving all defined
binary joins and meets. -/
structure PDLHom (S T : Type*) [PartialOrder S] [PartialOrder T]
    [PartiallyDefinedLattice S] [PartiallyDefinedLattice T] where
  /-- Underlying function of a `PDLHom`. -/
  toFun : S → T
  /-- Order-preservation of `toFun`. -/
  monotone' : Monotone toFun
  /-- Preservation of defined joins. -/
  map_sup?' : ∀ {a b c : S}, PartiallyDefinedLattice.sup? a b = some c →
    PartiallyDefinedLattice.sup? (toFun a) (toFun b) = some (toFun c)
  /-- Preservation of defined meets. -/
  map_inf?' : ∀ {a b d : S}, PartiallyDefinedLattice.inf? a b = some d →
    PartiallyDefinedLattice.inf? (toFun a) (toFun b) = some (toFun d)

namespace PDLHom

section

variable {S T U : Type*} [PartialOrder S] [PartialOrder T] [PartialOrder U]
  [PartiallyDefinedLattice S] [PartiallyDefinedLattice T] [PartiallyDefinedLattice U]

/-- Function coercion for PDL homomorphisms `PDLHom S T`. -/
instance instFunLike : FunLike (PDLHom S T) S T :=
  { coe := PDLHom.toFun, coe_injective := fun f g h ↦ by cases f; cases g; congr }

/-- Order-homomorphism class instance for `PDLHom S T`. -/
instance instOrderHomClass : OrderHomClass (PDLHom S T) S T :=
  { map_rel := fun f _ _ h ↦ f.monotone' h }

@[simp] lemma toFun_eq_coe (f : PDLHom S T) : f.toFun = f := rfl
@[simp, norm_cast] lemma coe_mk (f : S → T) (hm hs hi) : ⇑(mk f hm hs hi) = f := rfl

/-- Two `PDLHom`s are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : PDLHom S T} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h
lemma monotone (f : PDLHom S T) : Monotone f := f.monotone'
lemma map_sup? (f : PDLHom S T) {a b c : S} (h : PartiallyDefinedLattice.sup? a b = some c) :
    PartiallyDefinedLattice.sup? (f a) (f b) = some (f c) := f.map_sup?' h
lemma map_inf? (f : PDLHom S T) {a b d : S} (h : PartiallyDefinedLattice.inf? a b = some d) :
    PartiallyDefinedLattice.inf? (f a) (f b) = some (f d) := f.map_inf?' h

variable (S) in
/-- Identity `PDLHom` on a partially defined lattice `S`. -/
def id : PDLHom S S := ⟨_root_.id, monotone_id, fun h ↦ h, fun h ↦ h⟩

/-- Composition of `PDLHom`s. -/
def comp (g : PDLHom T U) (f : PDLHom S T) : PDLHom S U :=
  ⟨g ∘ f, g.monotone.comp f.monotone, fun h ↦ g.map_sup? (f.map_sup? h),
    fun h ↦ g.map_inf? (f.map_inf? h)⟩

@[simp] lemma id_apply (a : S) : PDLHom.id S a = a := rfl
@[simp] lemma comp_apply (g : PDLHom T U) (f : PDLHom S T) (a : S) : g.comp f a = g (f a) := rfl
@[simp] lemma comp_id (f : PDLHom S T) : f.comp (PDLHom.id S) = f := rfl
@[simp] lemma id_comp (f : PDLHom S T) : (PDLHom.id T).comp f = f := rfl

end

section LatticeTarget

variable {S L L₁ L₂ : Type*} [PartialOrder S] [PartiallyDefinedLattice S]
  [Lattice L] [Lattice L₁] [Lattice L₂]

lemma map_sup?_eq (f : PDLHom S L) {a b c : S}
    (h : PartiallyDefinedLattice.sup? a b = some c) : f c = f a ⊔ f b :=
  Option.some.inj (f.map_sup? h).symm

lemma map_inf?_eq (f : PDLHom S L) {a b d : S}
    (h : PartiallyDefinedLattice.inf? a b = some d) : f d = f a ⊓ f b :=
  Option.some.inj (f.map_inf? h).symm

/-- Every `LatticeHom` induces a `PDLHom`. -/
def ofLatticeHom (f : LatticeHom L₁ L₂) : PDLHom L₁ L₂ where
  toFun := f
  monotone' := OrderHomClass.mono f
  map_sup?' h := by cases h; simp [PartiallyDefinedLattice.sup?_ofLattice, map_sup]
  map_inf?' h := by cases h; simp [PartiallyDefinedLattice.inf?_ofLattice, map_inf]

@[simp] lemma ofLatticeHom_apply (f : LatticeHom L₁ L₂) (a : L₁) : ofLatticeHom f a = f a := rfl

/-- Product of two `PDLHom`s into lattices `L₁` and `L₂`, landing in `L₁ × L₂`. -/
def prod (f₁ : PDLHom S L₁) (f₂ : PDLHom S L₂) : PDLHom S (L₁ × L₂) where
  toFun a := (f₁ a, f₂ a)
  monotone' _ _ hab := ⟨f₁.monotone hab, f₂.monotone hab⟩
  map_sup?' h := by
    simp only [PartiallyDefinedLattice.sup?_ofLattice, Option.some.injEq]
    exact Prod.ext (f₁.map_sup?_eq h).symm (f₂.map_sup?_eq h).symm
  map_inf?' h := by
    simp only [PartiallyDefinedLattice.inf?_ofLattice, Option.some.injEq]
    exact Prod.ext (f₁.map_inf?_eq h).symm (f₂.map_inf?_eq h).symm

@[simp] lemma prod_apply (f₁ : PDLHom S L₁) (f₂ : PDLHom S L₂) (a : S) :
    f₁.prod f₂ a = (f₁ a, f₂ a) := rfl

end LatticeTarget

end PDLHom

end PDLHomSection

section PDLConSection

namespace PDLCon

/-- Order-quotient preorder generated on a PDL `S` by a binary relation `r`. -/
inductive LeClosure (S : Type*) [PartialOrder S] [PartiallyDefinedLattice S]
    (r : S → S → Prop) : S → S → Prop
  | of_le {a b : S} : a ≤ b → LeClosure S r a b
  | of_rel {a b : S} : r a b → LeClosure S r a b
  | of_sup? {a b c : S} : PartiallyDefinedLattice.sup? a b = some c → r c b → LeClosure S r a b
  | of_inf? {a b d : S} : PartiallyDefinedLattice.inf? a b = some d → r d a → LeClosure S r a b
  | trans {a b c : S} : LeClosure S r a b → LeClosure S r b c → LeClosure S r a c

lemma leClosure_mono {S : Type*} [PartialOrder S] [PartiallyDefinedLattice S]
    {r₁ r₂ : S → S → Prop} (hr : ∀ ⦃x y⦄, r₁ x y → r₂ x y) {a b : S}
    (h : LeClosure S r₁ a b) : LeClosure S r₂ a b := by
  induction h with
  | of_le h => exact .of_le h
  | of_rel h => exact .of_rel (hr h)
  | of_sup? hsup hc => exact .of_sup? hsup (hr hc)
  | of_inf? hinf hd => exact .of_inf? hinf (hr hd)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

lemma leClosure_eq_iff {S : Type*} [PartialOrder S] [PartiallyDefinedLattice S] {a b : S} :
    LeClosure S Eq a b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, .of_le⟩
  induction h with
  | of_le h => exact h
  | of_rel h => exact h.le
  | of_sup? hsup hc => exact hc ▸ PartiallyDefinedLattice.le_sup?_left hsup
  | of_inf? hinf hd => exact hd ▸ PartiallyDefinedLattice.inf?_le_right hinf
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end PDLCon

/-- A **PDL congruence** on a partially defined lattice `S` is an equivalence relation compatible
with defined joins and meets whose induced quotient relation `PDLCon.LeClosure` is
antisymmetric modulo the equivalence relation. -/
structure PDLCon (S : Type*) [PartialOrder S] [PartiallyDefinedLattice S] extends Setoid S where
  /-- Compatibility with defined joins. -/
  sup? : ∀ {w x y z u v : S}, r w x → r y z →
    PartiallyDefinedLattice.sup? w y = some u →
    PartiallyDefinedLattice.sup? x z = some v → r u v
  /-- Compatibility with defined meets. -/
  inf? : ∀ {w x y z u v : S}, r w x → r y z →
    PartiallyDefinedLattice.inf? w y = some u →
    PartiallyDefinedLattice.inf? x z = some v → r u v
  /-- Antisymmetry of the induced quotient order modulo `r`. -/
  antisymm : ∀ {a b : S}, PDLCon.LeClosure S r a b → PDLCon.LeClosure S r b a → r a b

namespace PDLCon

section Core

variable {S : Type*} [PartialOrder S] [PartiallyDefinedLattice S]

/-- Function coercion viewing a PDL congruence as a binary relation on `S`. -/
instance instFunLike : FunLike (PDLCon S) S (S → Prop) where
  coe φ := φ.r
  coe_injective φ₁ φ₂ h := by
    rcases φ₁ with ⟨⟨r₁, _⟩, _, _, _⟩; rcases φ₂ with ⟨⟨r₂, _⟩, _, _, _⟩; subst h; rfl

@[simp] lemma rel_eq_coe (φ : PDLCon S) : φ.r = φ := rfl

/-- Two PDL congruences on `S` are equal iff they relate the same pairs. -/
@[ext] theorem ext {φ₁ φ₂ : PDLCon S} (h : ∀ x y : S, φ₁ x y ↔ φ₂ x y) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ fun x ↦ funext fun y ↦ propext (h x y)

lemma refl (φ : PDLCon S) (x : S) : φ x x := φ.iseqv.refl x
lemma symm (φ : PDLCon S) {x y : S} (h : φ x y) : φ y x := φ.iseqv.symm h
lemma trans (φ : PDLCon S) {x y z : S} (h₁ : φ x y) (h₂ : φ y z) : φ x z := φ.iseqv.trans h₁ h₂

/-- The quotient preorder `a ≤ b mod φ` induced by `φ : PDLCon S`. -/
def leRel (φ : PDLCon S) (a b : S) : Prop := LeClosure S φ a b

lemma leRel_def (φ : PDLCon S) : φ.leRel = LeClosure S φ := rfl
lemma leRel_refl (φ : PDLCon S) (a : S) : φ.leRel a a := .of_le le_rfl
lemma leRel_trans (φ : PDLCon S) {a b c : S} (h₁ : φ.leRel a b) (h₂ : φ.leRel b c) :
    φ.leRel a c := .trans h₁ h₂
lemma leRel_of_sup? (φ : PDLCon S) {a b c : S}
    (hsup : PartiallyDefinedLattice.sup? a b = some c) (hc : φ c b) : φ.leRel a b :=
  .of_sup? hsup hc
lemma leRel_of_inf? (φ : PDLCon S) {a b d : S}
    (hinf : PartiallyDefinedLattice.inf? a b = some d) (hd : φ d a) : φ.leRel a b :=
  .of_inf? hinf hd
lemma leRel_antisymm (φ : PDLCon S) {a b : S} (h₁ : φ.leRel a b) (h₂ : φ.leRel b a) :
    φ a b := φ.antisymm h₁ h₂

/-- Partial order on `PDLCon S` by inclusion of binary relations. -/
instance instPartialOrder : PartialOrder (PDLCon S) where
  le φ₁ φ₂ := ∀ ⦃x y : S⦄, φ₁ x y → φ₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

@[simp, grind =] lemma le_def {φ₁ φ₂ : PDLCon S} :
    φ₁ ≤ φ₂ ↔ ∀ ⦃x y : S⦄, φ₁ x y → φ₂ x y := Iff.rfl

/-- Bounded order structure on `PDLCon S` (`⊥` is equality, `⊤` is universal). -/
instance instBoundedOrder : BoundedOrder (PDLCon S) where
  bot :=
    { r := Eq, iseqv := eq_equivalence
      sup? := fun h₁ h₂ hu hv ↦ by
        change _ = _ at h₁ h₂; subst h₁; subst h₂; exact Option.some.inj (hu.symm.trans hv)
      inf? := fun h₁ h₂ hu hv ↦ by
        change _ = _ at h₁ h₂; subst h₁; subst h₂; exact Option.some.inj (hu.symm.trans hv)
      antisymm := fun h₁ h₂ ↦ le_antisymm (leClosure_eq_iff.mp h₁) (leClosure_eq_iff.mp h₂) }
  bot_le φ _ _ h := h ▸ φ.refl _
  top :=
    { r := fun _ _ ↦ True, iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      sup? := fun _ _ _ _ ↦ trivial, inf? := fun _ _ _ _ ↦ trivial, antisymm := fun _ _ ↦ trivial }
  le_top _ _ _ _ := trivial

@[simp, grind =] theorem bot_apply (x y : S) : (⊥ : PDLCon S) x y ↔ x = y := Iff.rfl
@[simp, grind =] theorem top_apply (x y : S) : (⊤ : PDLCon S) x y ↔ True := Iff.rfl

/-- Binary meet (intersection) of PDL congruences. -/
instance instMin : Min (PDLCon S) where
  min φ₁ φ₂ :=
    { r := fun x y ↦ φ₁ x y ∧ φ₂ x y
      iseqv := ⟨fun x ↦ ⟨φ₁.refl x, φ₂.refl x⟩, fun h ↦ ⟨φ₁.symm h.1, φ₂.symm h.2⟩,
        fun h₁ h₂ ↦ ⟨φ₁.trans h₁.1 h₂.1, φ₂.trans h₁.2 h₂.2⟩⟩
      sup? := fun h₁ h₂ hu hv ↦ ⟨φ₁.sup? h₁.1 h₂.1 hu hv, φ₂.sup? h₁.2 h₂.2 hu hv⟩
      inf? := fun h₁ h₂ hu hv ↦ ⟨φ₁.inf? h₁.1 h₂.1 hu hv, φ₂.inf? h₁.2 h₂.2 hu hv⟩
      antisymm := fun h₁ h₂ ↦
        ⟨φ₁.antisymm (leClosure_mono (fun _ _ h ↦ h.1) h₁) (leClosure_mono (fun _ _ h ↦ h.1) h₂),
         φ₂.antisymm (leClosure_mono (fun _ _ h ↦ h.2) h₁) (leClosure_mono (fun _ _ h ↦ h.2) h₂)⟩ }

/-- Arbitrary infimum (intersection) of a set of PDL congruences. -/
instance instInfSet : InfSet (PDLCon S) where
  sInf C :=
    { r := fun x y ↦ ∀ φ ∈ C, φ x y
      iseqv := ⟨fun x φ _ ↦ φ.refl x, fun h φ hφ ↦ φ.symm (h φ hφ),
        fun h₁ h₂ φ hφ ↦ φ.trans (h₁ φ hφ) (h₂ φ hφ)⟩
      sup? := fun h₁ h₂ hu hv φ hφ ↦ φ.sup? (h₁ φ hφ) (h₂ φ hφ) hu hv
      inf? := fun h₁ h₂ hu hv φ hφ ↦ φ.inf? (h₁ φ hφ) (h₂ φ hφ) hu hv
      antisymm := fun h₁ h₂ φ hφ ↦
        φ.antisymm (leClosure_mono (fun _ _ h ↦ h φ hφ) h₁)
          (leClosure_mono (fun _ _ h ↦ h φ hφ) h₂) }

@[simp, grind =] lemma inf_rel (φ₁ φ₂ : PDLCon S) (x y : S) :
    (φ₁ ⊓ φ₂) x y ↔ φ₁ x y ∧ φ₂ x y := Iff.rfl
@[simp, grind =] lemma sInf_rel (C : Set (PDLCon S)) (x y : S) :
    sInf C x y ↔ ∀ φ ∈ C, φ x y := Iff.rfl

/-- Complete lattice structure on `PDLCon S`. -/
noncomputable instance instCompleteLattice : CompleteLattice (PDLCon S) where
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le φ _ _ h := h ▸ φ.refl _
  __ := completeLatticeOfInf (PDLCon S) fun _ ↦
    ⟨fun φ hφ _ _ h ↦ h φ hφ, fun _ hb _ _ h _ hφ ↦ hb hφ h⟩

/-- Quotient of `S` by a PDL congruence `φ : PDLCon S`, equipped with its induced `PartialOrder`. -/
def Quotient (φ : PDLCon S) : Type _ := _root_.Quotient φ.toSetoid

/-- Canonical projection `S → φ.Quotient`. -/
def mkQuotient (φ : PDLCon S) (x : S) : φ.Quotient := _root_.Quotient.mk φ.toSetoid x

@[simp, grind =] lemma mkQuotient_eq_iff {φ : PDLCon S} {x y : S} :
    φ.mkQuotient x = φ.mkQuotient y ↔ φ x y := _root_.Quotient.eq

/-- Induced partial order on `PDLCon.Quotient φ` given by `φ.leRel`. -/
instance instPartialOrderQuotient (φ : PDLCon S) : PartialOrder φ.Quotient where
  le := _root_.Quotient.lift₂ φ.leRel fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ φ.leRel_trans (.of_rel (φ.symm ha)) (φ.leRel_trans h (.of_rel hb)),
     fun h ↦ φ.leRel_trans (.of_rel ha) (φ.leRel_trans h (.of_rel (φ.symm hb)))⟩
  le_refl q := Quotient.inductionOn q fun a ↦ φ.leRel_refl a
  le_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦ φ.leRel_trans
  le_antisymm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ h₁ h₂ ↦
    _root_.Quotient.sound' (φ.leRel_antisymm h₁ h₂)

@[simp, grind =] lemma mkQuotient_le_iff {φ : PDLCon S} {x y : S} :
    φ.mkQuotient x ≤ φ.mkQuotient y ↔ φ.leRel x y := by
  change _root_.Quotient.lift₂ φ.leRel _ (_root_.Quotient.mk φ.toSetoid x)
    (_root_.Quotient.mk φ.toSetoid y) ↔ φ.leRel x y
  rfl

end Core

section Ker

variable {S T L₁ L₂ : Type*} [PartialOrder S] [PartiallyDefinedLattice S]
  [PartialOrder T] [PartiallyDefinedLattice T] [Lattice L₁] [Lattice L₂]

lemma leClosure_ker_le (h : PDLHom S T) {a b : S}
    (hle : LeClosure S (fun x y ↦ h x = h y) a b) : h a ≤ h b := by
  induction hle with
  | of_le hab => exact h.monotone hab
  | of_rel hab => exact hab.le
  | of_sup? hsup hcb =>
    have hs := PartiallyDefinedLattice.le_sup?_left (h.map_sup? hsup); rwa [hcb] at hs
  | of_inf? hinf hda =>
    have hi := PartiallyDefinedLattice.inf?_le_right (h.map_inf? hinf); rwa [hda] at hi
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Kernel of a `PDLHom S T` as a `PDLCon S`. -/
def ker (h : PDLHom S T) : PDLCon S where
  r x y := h x = h y
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  sup? {w x y z u v} hwx hyz hwy hxz := by
    have h₁ := h.map_sup? hwy; have h₂ := h.map_sup? hxz
    change h w = h x at hwx; change h y = h z at hyz
    rw [hwx, hyz] at h₁; exact Option.some.inj (h₁.symm.trans h₂)
  inf? {w x y z u v} hwx hyz hwy hxz := by
    have h₁ := h.map_inf? hwy; have h₂ := h.map_inf? hxz
    change h w = h x at hwx; change h y = h z at hyz
    rw [hwx, hyz] at h₁; exact Option.some.inj (h₁.symm.trans h₂)
  antisymm h₁ h₂ := le_antisymm (leClosure_ker_le h h₁) (leClosure_ker_le h h₂)

@[simp, grind =] lemma ker_apply (h : PDLHom S T) (x y : S) : ker h x y ↔ h x = h y := Iff.rfl

/-- `PDLCon.leRel` along a homomorphism kernel implies order comparison in the target. -/
lemma leRel_ker_le (h : PDLHom S T) {a b : S} (hle : (ker h).leRel a b) : h a ≤ h b :=
  leClosure_ker_le h hle

/-- Kernel of a product homomorphism `h₁.prod h₂` equals `ker h₁ ⊓ ker h₂`. -/
@[simp, grind =] theorem ker_prod (h₁ : PDLHom S L₁) (h₂ : PDLHom S L₂) :
    ker (h₁.prod h₂) = ker h₁ ⊓ ker h₂ := ext fun _ _ ↦ Prod.ext_iff

/-- When `sup? a b = some c`, `(ker h) c b` tests `h a ≤ h b` for any `h : PDLHom S L₁`. -/
theorem ker_sup?_le_iff (h : PDLHom S L₁) {a b c : S}
    (hsup : PartiallyDefinedLattice.sup? a b = some c) : h a ≤ h b ↔ ker h c b := by
  rw [ker_apply, h.map_sup?_eq hsup, sup_eq_right]

/-- Dual meet test: when `inf? a b = some d`, `(ker h) d a` tests `h a ≤ h b`. -/
theorem ker_inf?_le_iff (h : PDLHom S L₁) {a b d : S}
    (hinf : PartiallyDefinedLattice.inf? a b = some d) : h a ≤ h b ↔ ker h d a := by
  rw [ker_apply, h.map_inf?_eq hinf, inf_eq_left]

end Ker

end PDLCon

end PDLConSection

section IdealFilterPC

namespace PDL

section Ideal

variable (S : Type*) [PartialOrder S] [PartiallyDefinedLattice S]

/-- An **ideal** of a partially defined lattice `S` is a downward-closed subset closed under all
defined binary joins (including the empty ideal `∅`). -/
structure Ideal where
  /-- Underlying subset of elements of the ideal. -/
  carrier : Set S
  /-- Downward closure. -/
  lower' : IsLowerSet carrier
  /-- Closure under defined binary joins. -/
  sup?_mem' : ∀ {a b c : S}, a ∈ carrier → b ∈ carrier →
    PartiallyDefinedLattice.sup? a b = some c → c ∈ carrier

end Ideal

namespace Ideal

variable {S : Type*} [PartialOrder S] [PartiallyDefinedLattice S]

/-- Set-like membership coercion for ideals `PDL.Ideal S`. -/
instance instSetLike : SetLike (Ideal S) S :=
  { coe := Ideal.carrier, coe_injective := fun I J h ↦ by cases I; cases J; congr }

/-- Inclusion partial order on `PDL.Ideal S`. -/
instance instPartialOrder : PartialOrder (Ideal S) := .ofSetLike (Ideal S)

@[ext] theorem ext {I J : Ideal S} (h : ∀ a, a ∈ I ↔ a ∈ J) : I = J := SetLike.ext h
@[simp] lemma carrier_eq_coe (I : Ideal S) : I.carrier = I := rfl
@[simp, norm_cast] lemma coe_mk (s : Set S) (hl hs) : (mk s hl hs : Set S) = s := rfl
@[simp] lemma mem_mk {s : Set S} {hl hs a} : a ∈ mk s hl hs ↔ a ∈ s := Iff.rfl

lemma lower (I : Ideal S) : IsLowerSet (I : Set S) := I.lower'
lemma mem_of_le {I : Ideal S} {a b : S} (h : a ≤ b) (hb : b ∈ I) : a ∈ I := I.lower h hb
lemma sup?_mem (I : Ideal S) {a b c : S} (ha : a ∈ I) (hb : b ∈ I)
    (h : PartiallyDefinedLattice.sup? a b = some c) : c ∈ I := I.sup?_mem' ha hb h

/-- Empty ideal `⊥` in `PDL.Ideal S`. -/
instance instBot : Bot (Ideal S) := ⟨⟨∅, isLowerSet_empty, fun ha _ _ ↦ False.elim ha⟩⟩
/-- Full ideal `⊤` in `PDL.Ideal S`. -/
instance instTop : Top (Ideal S) := ⟨⟨Set.univ, isLowerSet_univ, fun _ _ _ ↦ trivial⟩⟩
/-- Intersection meet on `PDL.Ideal S`. -/
instance instMin : Min (Ideal S) where
  min I J := ⟨I ∩ J, IsLowerSet.inter I.lower J.lower,
    fun ha hb h ↦ ⟨I.sup?_mem ha.1 hb.1 h, J.sup?_mem ha.2 hb.2 h⟩⟩
/-- Arbitrary intersection infimum on `PDL.Ideal S`. -/
instance instInfSet : InfSet (Ideal S) where
  sInf ℐ := ⟨⋂ I ∈ ℐ, (I : Set S), isLowerSet_iInter₂ fun I _ ↦ I.lower,
    fun ha hb h ↦ Set.mem_iInter₂.2 fun I hI ↦
      I.sup?_mem (Set.mem_iInter₂.1 ha I hI) (Set.mem_iInter₂.1 hb I hI) h⟩

@[simp, norm_cast] lemma coe_bot : ((⊥ : Ideal S) : Set S) = ∅ := rfl
@[simp, norm_cast] lemma coe_top : ((⊤ : Ideal S) : Set S) = Set.univ := rfl
@[simp, norm_cast] lemma coe_inf (I J : Ideal S) : (I ⊓ J : Ideal S) = (I : Set S) ∩ J := rfl
@[simp, norm_cast] lemma coe_sInf (ℐ : Set (Ideal S)) :
    (sInf ℐ : Ideal S) = ⋂ I ∈ ℐ, (I : Set S) := rfl
@[simp] lemma notMem_bot (a : S) : a ∉ (⊥ : Ideal S) := id
@[simp] lemma mem_top (a : S) : a ∈ (⊤ : Ideal S) := trivial
@[simp] lemma mem_inf {I J : Ideal S} {a : S} : a ∈ I ⊓ J ↔ a ∈ I ∧ a ∈ J := Iff.rfl
@[simp] lemma mem_sInf {ℐ : Set (Ideal S)} {a : S} : a ∈ sInf ℐ ↔ ∀ I ∈ ℐ, a ∈ I := Set.mem_iInter₂

/-- Ideals of a partially defined lattice `S` form a complete lattice under inclusion. -/
noncomputable instance instCompleteLattice : CompleteLattice (Ideal S) where
  bot := ⊥; bot_le _ _ h := False.elim h; top := ⊤; le_top _ _ _ := trivial
  inf := (· ⊓ ·); inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  __ := completeLatticeOfInf (Ideal S) fun _ ↦
    ⟨fun _ hI _ ha ↦ mem_sInf.mp ha _ hI, fun _ hb _ ha ↦ mem_sInf.mpr fun _ hI ↦ hb hI ha⟩

end Ideal

section Fil

variable (S : Type*) [PartialOrder S] [PartiallyDefinedLattice S]

/-- A **filter** of a partially defined lattice `S` is an upward-closed subset closed under all
defined binary meets (including the empty filter `∅`), ordered by **reverse inclusion**
(`F₁ ≤ F₂ ↔ F₂ ⊆ F₁`). -/
structure Fil where
  /-- Underlying subset of elements of the filter. -/
  carrier : Set S
  /-- Upward closure. -/
  upper' : IsUpperSet carrier
  /-- Closure under defined binary meets. -/
  inf?_mem' : ∀ {a b d : S}, a ∈ carrier → b ∈ carrier →
    PartiallyDefinedLattice.inf? a b = some d → d ∈ carrier

end Fil

namespace Fil

variable {S : Type*} [PartialOrder S] [PartiallyDefinedLattice S]

/-- Set-like membership coercion for filters `PDL.Fil S`. -/
instance instSetLike : SetLike (Fil S) S :=
  { coe := Fil.carrier, coe_injective := fun F G h ↦ by cases F; cases G; congr }

/-- Reverse-inclusion partial order on `PDL.Fil S`: `F₁ ≤ F₂ ↔ (F₂ : Set S) ⊆ F₁`. -/
instance instPartialOrder : PartialOrder (Fil S) where
  le F₁ F₂ := (F₂ : Set S) ⊆ F₁
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₂ h₁)

@[simp, grind =] lemma le_iff_subset {F₁ F₂ : Fil S} :
    F₁ ≤ F₂ ↔ (F₂ : Set S) ⊆ F₁ := Iff.rfl
@[ext] theorem ext {F₁ F₂ : Fil S} (h : ∀ a, a ∈ F₁ ↔ a ∈ F₂) : F₁ = F₂ := SetLike.ext h
@[simp] lemma carrier_eq_coe (F : Fil S) : F.carrier = F := rfl
@[simp, norm_cast] lemma coe_mk (s : Set S) (hu hi) : (mk s hu hi : Set S) = s := rfl
@[simp] lemma mem_mk {s : Set S} {hu hi a} : a ∈ mk s hu hi ↔ a ∈ s := Iff.rfl

lemma upper (F : Fil S) : IsUpperSet (F : Set S) := F.upper'
lemma mem_of_le {F : Fil S} {a b : S} (h : a ≤ b) (ha : a ∈ F) : b ∈ F := F.upper h ha
lemma inf?_mem (F : Fil S) {a b d : S} (ha : a ∈ F) (hb : b ∈ F)
    (h : PartiallyDefinedLattice.inf? a b = some d) : d ∈ F := F.inf?_mem' ha hb h

/-- Empty filter `⊤` (greatest under reverse inclusion) in `PDL.Fil S`. -/
instance instTop : Top (Fil S) := ⟨⟨∅, isUpperSet_empty, fun ha _ _ ↦ False.elim ha⟩⟩
/-- Full filter `⊥` (least under reverse inclusion) in `PDL.Fil S`. -/
instance instBot : Bot (Fil S) := ⟨⟨Set.univ, isUpperSet_univ, fun _ _ _ ↦ trivial⟩⟩
/-- Intersection join under reverse inclusion on `PDL.Fil S`. -/
instance instMax : Max (Fil S) where
  max F₁ F₂ := ⟨F₁ ∩ F₂, IsUpperSet.inter F₁.upper F₂.upper,
    fun ha hb h ↦ ⟨F₁.inf?_mem ha.1 hb.1 h, F₂.inf?_mem ha.2 hb.2 h⟩⟩
/-- Arbitrary intersection supremum under reverse inclusion on `PDL.Fil S`. -/
instance instSupSet : SupSet (Fil S) where
  sSup ℱ := ⟨⋂ F ∈ ℱ, (F : Set S), isUpperSet_iInter₂ fun F _ ↦ F.upper,
    fun ha hb h ↦ Set.mem_iInter₂.2 fun F hF ↦
      F.inf?_mem (Set.mem_iInter₂.1 ha F hF) (Set.mem_iInter₂.1 hb F hF) h⟩

@[simp, norm_cast] lemma coe_top : ((⊤ : Fil S) : Set S) = ∅ := rfl
@[simp, norm_cast] lemma coe_bot : ((⊥ : Fil S) : Set S) = Set.univ := rfl
@[simp, norm_cast] lemma coe_sup (F₁ F₂ : Fil S) : (F₁ ⊔ F₂ : Fil S) = (F₁ : Set S) ∩ F₂ := rfl
@[simp, norm_cast] lemma coe_sSup (ℱ : Set (Fil S)) :
    (sSup ℱ : Fil S) = ⋂ F ∈ ℱ, (F : Set S) := rfl
@[simp] lemma notMem_top (a : S) : a ∉ (⊤ : Fil S) := id
@[simp] lemma mem_bot (a : S) : a ∈ (⊥ : Fil S) := trivial
@[simp] lemma mem_sup {F₁ F₂ : Fil S} {a : S} : a ∈ F₁ ⊔ F₂ ↔ a ∈ F₁ ∧ a ∈ F₂ := Iff.rfl
@[simp] lemma mem_sSup {ℱ : Set (Fil S)} {a : S} : a ∈ sSup ℱ ↔ ∀ F ∈ ℱ, a ∈ F := Set.mem_iInter₂

/-- Filters of a partially defined lattice `S`, ordered by reverse inclusion, form a complete
lattice. -/
noncomputable instance instCompleteLattice : CompleteLattice (Fil S) where
  top := ⊤
  le_top _ _ h := False.elim h
  bot := ⊥
  bot_le _ _ _ := trivial
  sup := (· ⊔ ·)
  le_sup_left _ _ _ h := h.1
  le_sup_right _ _ _ h := h.2
  sup_le _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  __ := completeLatticeOfSup (Fil S) fun _ ↦
    ⟨fun _ hF _ ha ↦ mem_sSup.mp ha _ hF, fun _ hb _ ha ↦ mem_sSup.mpr fun _ hF ↦ hb hF ha⟩

end Fil

section EmbeddingsAndPC

variable {S : Type*} [PartialOrder S] [PartiallyDefinedLattice S]

/-- Principal ideal `↓s` of `s : S` as an element of `PDL.Ideal S`. -/
def principalIdeal (s : S) : Ideal S :=
  ⟨Set.Iic s, IsLowerSet.Iic s, fun ha hb h ↦ PartiallyDefinedLattice.sup?_le h ha hb⟩

@[simp] lemma mem_principalIdeal {s x : S} : x ∈ principalIdeal s ↔ x ≤ s := Iff.rfl

/-- Canonical PDL homomorphism `s ↦ ↓s` embedding `S` into `PDL.Ideal S`. -/
noncomputable def toIdeal : PDLHom S (Ideal S) where
  toFun := principalIdeal
  monotone' _ _ h _ hx := le_trans hx h
  map_sup?' {a b c} h := by
    simp only [PartiallyDefinedLattice.sup?_ofLattice, Option.some.injEq]
    refine le_antisymm (sup_le (fun _ hx ↦ le_trans hx (PartiallyDefinedLattice.le_sup?_left h))
        (fun _ hx ↦ le_trans hx (PartiallyDefinedLattice.le_sup?_right h))) fun x hx ↦ ?_
    exact (principalIdeal a ⊔ principalIdeal b).mem_of_le hx
      ((principalIdeal a ⊔ principalIdeal b).sup?_mem
        (le_sup_left (a := principalIdeal a) (b := principalIdeal b) (le_rfl : a ≤ a))
        (le_sup_right (a := principalIdeal a) (b := principalIdeal b) (le_rfl : b ≤ b)) h)
  map_inf?' {a b d} h := by
    simp only [PartiallyDefinedLattice.inf?_ofLattice, Option.some.injEq]
    ext x; simp only [Ideal.mem_inf, mem_principalIdeal]
    exact ⟨fun ⟨ha, hb⟩ ↦ PartiallyDefinedLattice.le_inf? h ha hb, fun hd ↦
      ⟨hd.trans (PartiallyDefinedLattice.inf?_le_left h),
        hd.trans (PartiallyDefinedLattice.inf?_le_right h)⟩⟩

lemma toIdeal_def : (toIdeal : S → Ideal S) = principalIdeal := rfl
@[simp] lemma mem_toIdeal {s x : S} : x ∈ toIdeal s ↔ x ≤ s := Iff.rfl

/-- `PDL.toIdeal` is an order-embedding `s ≤ t ↔ toIdeal s ≤ toIdeal t`. -/
@[simp, grind =] theorem toIdeal_le_iff {s t : S} : toIdeal s ≤ toIdeal t ↔ s ≤ t :=
  ⟨fun h ↦ h (le_rfl : s ≤ s), fun h ↦ toIdeal.monotone h⟩

/-- `PDL.toIdeal` packaged as an `OrderEmbedding S (PDL.Ideal S)`. -/
noncomputable def toIdealOrderEmbedding : S ↪o Ideal S :=
  OrderEmbedding.ofMapLEIff toIdeal fun _ _ ↦ toIdeal_le_iff

@[simp] lemma toIdealOrderEmbedding_apply (s : S) : toIdealOrderEmbedding s = toIdeal s := rfl

/-- Principal filter `↑s` of `s : S` as an element of `PDL.Fil S`. -/
def principalFil (s : S) : Fil S :=
  ⟨Set.Ici s, IsUpperSet.Ici s, fun ha hb h ↦ PartiallyDefinedLattice.le_inf? h ha hb⟩

@[simp] lemma mem_principalFil {s x : S} : x ∈ principalFil s ↔ s ≤ x := Iff.rfl

/-- Canonical PDL homomorphism `s ↦ ↑s` embedding `S` into `PDL.Fil S` (ordered by reverse
inclusion). -/
noncomputable def toFil : PDLHom S (Fil S) where
  toFun := principalFil
  monotone' _ _ h _ hx := le_trans h hx
  map_sup?' {a b c} h := by
    simp only [PartiallyDefinedLattice.sup?_ofLattice, Option.some.injEq]
    ext x; simp only [Fil.mem_sup, mem_principalFil]
    exact ⟨fun ⟨ha, hb⟩ ↦ PartiallyDefinedLattice.sup?_le h ha hb, fun hc ↦
      ⟨(PartiallyDefinedLattice.le_sup?_left h).trans hc,
        (PartiallyDefinedLattice.le_sup?_right h).trans hc⟩⟩
  map_inf?' {a b d} h := by
    simp only [PartiallyDefinedLattice.inf?_ofLattice, Option.some.injEq]
    refine le_antisymm (fun x hx ↦ (principalFil a ⊓ principalFil b).mem_of_le hx
        ((principalFil a ⊓ principalFil b).inf?_mem
          ((inf_le_left (a := principalFil a) (b := principalFil b)) (le_rfl : a ≤ a))
          ((inf_le_right (a := principalFil a) (b := principalFil b)) (le_rfl : b ≤ b)) h)) ?_
    exact le_inf (fun _ hx ↦ le_trans (PartiallyDefinedLattice.inf?_le_left h) hx)
      (fun _ hx ↦ le_trans (PartiallyDefinedLattice.inf?_le_right h) hx)

lemma toFil_def : (toFil : S → Fil S) = principalFil := rfl
@[simp] lemma mem_toFil {s x : S} : x ∈ toFil s ↔ s ≤ x := Iff.rfl

/-- `PDL.toFil` is an order-embedding `s ≤ t ↔ toFil s ≤ toFil t` under reverse inclusion. -/
@[grind =] theorem toFil_le_iff {s t : S} : toFil s ≤ toFil t ↔ s ≤ t :=
  ⟨fun h ↦ h (le_rfl : t ≤ t), fun h ↦ toFil.monotone h⟩

/-- `PDL.toFil` packaged as an `OrderEmbedding S (PDL.Fil S)`. -/
noncomputable def toFilOrderEmbedding : S ↪o Fil S :=
  OrderEmbedding.ofMapLEIff toFil fun _ _ ↦ toFil_le_iff

@[simp] lemma toFilOrderEmbedding_apply (s : S) : toFilOrderEmbedding s = toFil s := rfl

variable (S) in
/-- Day's partial completion sublattice `PC(S)` as the sublattice of `PDL.Ideal S × PDL.Fil S`
generated by the diagonal `{(toIdeal s, toFil s) | s ∈ S}`. -/
noncomputable def pcSublattice : Sublattice (Ideal S × Fil S) :=
  Sublattice.ofIsSublattice
    (latticeClosure (Set.range fun s : S ↦ (toIdeal s, toFil s)))
    isSublattice_latticeClosure

variable (S) in
/-- Carrier type of Day's partial completion `PC(S)`. -/
abbrev PC : Type _ := pcSublattice S

/-- Canonical PDL homomorphism embedding `S` into Day's partial completion `PDL.PC S`. -/
noncomputable def toPC : PDLHom S (PC S) where
  toFun s := ⟨(toIdeal s, toFil s), subset_latticeClosure ⟨s, rfl⟩⟩
  monotone' _ _ h := ⟨toIdeal.monotone h, toFil.monotone h⟩
  map_sup?' h := by
    simp only [PartiallyDefinedLattice.sup?_ofLattice, Option.some.injEq]
    exact Subtype.ext (Prod.ext (toIdeal.map_sup?_eq h).symm (toFil.map_sup?_eq h).symm)
  map_inf?' h := by
    simp only [PartiallyDefinedLattice.inf?_ofLattice, Option.some.injEq]
    exact Subtype.ext (Prod.ext (toIdeal.map_inf?_eq h).symm (toFil.map_inf?_eq h).symm)

@[simp] lemma toPC_coe (s : S) : (toPC s : Ideal S × Fil S) = (toIdeal s, toFil s) := rfl

/-- `PDL.toPC` is an order-embedding `toPC a ≤ toPC b ↔ a ≤ b`. -/
@[simp, grind =] theorem toPC_le_iff {a b : S} : toPC a ≤ toPC b ↔ a ≤ b :=
  ⟨fun h ↦ toIdeal_le_iff.mp h.1, fun h ↦ toPC.monotone h⟩

/-- `PDL.toPC` is injective. -/
theorem toPC_injective : Function.Injective (toPC (S := S)) :=
  fun _ _ h ↦ le_antisymm (toPC_le_iff.mp h.le) (toPC_le_iff.mp h.ge)

end EmbeddingsAndPC

end PDL

end IdealFilterPC

section SkolemSection

/-- A **relational quasilattice** on a set `U` consists of relations `leRel`, `supRel`, and `infRel`
satisfying Skolem's axioms (i)–(v) and the duals of (iii)–(v). -/
structure QuasilatticeRel (U : Type*) where
  /-- Binary quasiorder relation. -/
  leRel : U → U → Prop
  /-- Ternary join relation `(x, y, z) ∈ ∨`. -/
  supRel : U → U → U → Prop
  /-- Ternary meet relation `(x, y, z) ∈ ∧`. -/
  infRel : U → U → U → Prop
  /-- Axiom (i): reflexivity of `leRel`. -/
  le_refl : ∀ x, leRel x x
  /-- Axiom (ii): transitivity of `leRel`. -/
  le_trans : ∀ {x y z}, leRel x y → leRel y z → leRel x z
  /-- Axiom (iii): if `(x, y, z) ∈ ∧`, then `z ≤ x` and `z ≤ y`. -/
  inf_le : ∀ {x y z}, infRel x y z → leRel z x ∧ leRel z y
  /-- Axiom (iv): if `(x, y, z) ∈ ∧` and `u ≤ x`, `u ≤ y`, then `u ≤ z`. -/
  le_inf : ∀ {x y z u}, infRel x y z → leRel u x → leRel u y → leRel u z
  /-- Axiom (v): congruence invariance of `infRel` under mutual `leRel`-equivalence. -/
  inf_congr : ∀ {x y z x' y' z'}, infRel x y z →
    (leRel x x' ∧ leRel x' x) → (leRel y y' ∧ leRel y' y) → (leRel z z' ∧ leRel z' z) →
    infRel x' y' z'
  /-- Dual of axiom (iii): if `(x, y, z) ∈ ∨`, then `x ≤ z` and `y ≤ z`. -/
  le_sup : ∀ {x y z}, supRel x y z → leRel x z ∧ leRel y z
  /-- Dual of axiom (iv): if `(x, y, z) ∈ ∨` and `x ≤ u`, `y ≤ u`, then `z ≤ u`. -/
  sup_le : ∀ {x y z u}, supRel x y z → leRel x u → leRel y u → leRel z u
  /-- Dual of axiom (v): congruence invariance of `supRel` under mutual `leRel`-equivalence. -/
  sup_congr : ∀ {x y z x' y' z'}, supRel x y z →
    (leRel x x' ∧ leRel x' x) → (leRel y y' ∧ leRel y' y) → (leRel z z' ∧ leRel z' z) →
    supRel x' y' z'

namespace QuasilatticeRel

variable {U : Type*} (Q : QuasilatticeRel U)

/-- Equivalence relation `u ≡ v ↔ leRel u v ∧ leRel v u` associated with `Q : QuasilatticeRel U`. -/
def setoid : Setoid U where
  r x y := Q.leRel x y ∧ Q.leRel y x
  iseqv := ⟨fun x ↦ ⟨Q.le_refl x, Q.le_refl x⟩, And.symm,
    fun h₁ h₂ ↦ ⟨Q.le_trans h₁.1 h₂.1, Q.le_trans h₂.2 h₁.2⟩⟩

/-- Quotient poset `U / ≡` associated with a relational quasilattice `Q`. -/
def Quotient : Type _ := _root_.Quotient Q.setoid

/-- Canonical projection `U → Q.Quotient`. -/
def mkQuotient (x : U) : Q.Quotient := _root_.Quotient.mk Q.setoid x

@[simp, grind =] lemma mkQuotient_eq_iff {x y : U} :
    Q.mkQuotient x = Q.mkQuotient y ↔ Q.leRel x y ∧ Q.leRel y x := _root_.Quotient.eq

/-- Canonical partial order on `Q.Quotient` induced by `Q.leRel`. -/
instance instPartialOrderQuotient : PartialOrder Q.Quotient where
  le := _root_.Quotient.lift₂ Q.leRel fun _ _ _ _ hx hy ↦ propext
    ⟨fun h ↦ Q.le_trans hx.2 (Q.le_trans h hy.1), fun h ↦ Q.le_trans hx.1 (Q.le_trans h hy.2)⟩
  le_refl q := Quotient.inductionOn q fun a ↦ Q.le_refl a
  le_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦ Q.le_trans
  le_antisymm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ h₁ h₂ ↦
    _root_.Quotient.sound' ⟨h₁, h₂⟩

@[simp, grind =] lemma mkQuotient_le_iff {x y : U} :
    Q.mkQuotient x ≤ Q.mkQuotient y ↔ Q.leRel x y := by
  change _root_.Quotient.lift₂ Q.leRel _ (_root_.Quotient.mk Q.setoid x)
    (_root_.Quotient.mk Q.setoid y) ↔ Q.leRel x y
  rfl

private lemma supRel_unique {a b c₁ c₂ : U}
    (h₁ : Q.supRel a b c₁) (h₂ : Q.supRel a b c₂) : Q.mkQuotient c₁ = Q.mkQuotient c₂ :=
  Q.mkQuotient_eq_iff.mpr
    ⟨Q.sup_le h₁ (Q.le_sup h₂).1 (Q.le_sup h₂).2,
     Q.sup_le h₂ (Q.le_sup h₁).1 (Q.le_sup h₁).2⟩

private lemma infRel_unique {a b d₁ d₂ : U}
    (h₁ : Q.infRel a b d₁) (h₂ : Q.infRel a b d₂) : Q.mkQuotient d₁ = Q.mkQuotient d₂ :=
  Q.mkQuotient_eq_iff.mpr
    ⟨Q.le_inf h₂ (Q.inf_le h₁).1 (Q.inf_le h₁).2,
     Q.le_inf h₁ (Q.inf_le h₂).1 (Q.inf_le h₂).2⟩

/-- Underlying partial join operation on `Q.Quotient`. -/
noncomputable def qSup? (q₁ q₂ : Q.Quotient) : Option Q.Quotient := by
  classical
  exact if h : ∃ a b c : U, Q.mkQuotient a = q₁ ∧ Q.mkQuotient b = q₂ ∧ Q.supRel a b c then
    some (Q.mkQuotient h.choose_spec.choose_spec.choose) else none

/-- Underlying partial meet operation on `Q.Quotient`. -/
noncomputable def qInf? (q₁ q₂ : Q.Quotient) : Option Q.Quotient := by
  classical
  exact if h : ∃ a b d : U, Q.mkQuotient a = q₁ ∧ Q.mkQuotient b = q₂ ∧ Q.infRel a b d then
    some (Q.mkQuotient h.choose_spec.choose_spec.choose) else none

/-- Partially defined lattice structure on `Q.Quotient` defined by `sup? [a] [b] = some [c]`
when `Q.supRel a b c` and `inf? [a] [b] = some [d]` when `Q.infRel a b d`. -/
noncomputable instance instPartiallyDefinedLatticeQuotient :
    PartiallyDefinedLattice Q.Quotient where
  sup? := Q.qSup?
  inf? := Q.qInf?
  sup?_sound {q₁ q₂ q₃} hsup := by
    classical
    dsimp only [qSup?] at hsup
    split_ifs at hsup with h
    obtain ⟨ha, hb, hrel⟩ := h.choose_spec.choose_spec.choose_spec
    have hq₃ : Q.mkQuotient h.choose_spec.choose_spec.choose = q₃ := Option.some.inj hsup
    refine ⟨?_, fun q hq ↦ Quotient.inductionOn q (fun u hu ↦ ?_) hq⟩
    · rintro q (rfl | rfl)
      · rw [← ha, ← hq₃]; exact Q.mkQuotient_le_iff.mpr (Q.le_sup hrel).1
      · rw [← hb, ← hq₃]; exact Q.mkQuotient_le_iff.mpr (Q.le_sup hrel).2
    · rw [← hq₃]
      exact Q.mkQuotient_le_iff.mpr (Q.sup_le hrel
        (Q.mkQuotient_le_iff.mp (by rw [ha]; exact hu (by simp)))
        (Q.mkQuotient_le_iff.mp (by rw [hb]; exact hu (by simp))))
  inf?_sound {q₁ q₂ q₃} hinf := by
    classical
    dsimp only [qInf?] at hinf
    split_ifs at hinf with h
    obtain ⟨ha, hb, hrel⟩ := h.choose_spec.choose_spec.choose_spec
    have hq₃ : Q.mkQuotient h.choose_spec.choose_spec.choose = q₃ := Option.some.inj hinf
    refine ⟨?_, fun q hq ↦ Quotient.inductionOn q (fun u hu ↦ ?_) hq⟩
    · rintro q (rfl | rfl)
      · rw [← ha, ← hq₃]; exact Q.mkQuotient_le_iff.mpr (Q.inf_le hrel).1
      · rw [← hb, ← hq₃]; exact Q.mkQuotient_le_iff.mpr (Q.inf_le hrel).2
    · rw [← hq₃]
      exact Q.mkQuotient_le_iff.mpr (Q.le_inf hrel
        (Q.mkQuotient_le_iff.mp (by rw [ha]; exact hu (by simp)))
        (Q.mkQuotient_le_iff.mp (by rw [hb]; exact hu (by simp))))

/-- Any `Q.supRel a b c` witnesses `sup? [a] [b] = some [c]` in `Q.Quotient`. -/
lemma sup?_mkQuotient {a b c : U} (h : Q.supRel a b c) :
    PartiallyDefinedLattice.sup? (Q.mkQuotient a) (Q.mkQuotient b) = some (Q.mkQuotient c) := by
  classical
  have hex : ∃ a' b' c' : U,
      Q.mkQuotient a' = Q.mkQuotient a ∧ Q.mkQuotient b' = Q.mkQuotient b ∧ Q.supRel a' b' c' :=
    ⟨a, b, c, rfl, rfl, h⟩
  change Q.qSup? (Q.mkQuotient a) (Q.mkQuotient b) = some (Q.mkQuotient c)
  simp only [qSup?, hex, ↓reduceDIte, Option.some.injEq]
  exact Q.supRel_unique (Q.sup_congr (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec hex))).2.2
    (Q.mkQuotient_eq_iff.mp (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hex))).1)
    (Q.mkQuotient_eq_iff.mp (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hex))).2.1)
    ⟨Q.le_refl _, Q.le_refl _⟩) h

/-- Any `Q.infRel a b d` witnesses `inf? [a] [b] = some [d]` in `Q.Quotient`. -/
lemma inf?_mkQuotient {a b d : U} (h : Q.infRel a b d) :
    PartiallyDefinedLattice.inf? (Q.mkQuotient a) (Q.mkQuotient b) = some (Q.mkQuotient d) := by
  classical
  have hex : ∃ a' b' d' : U,
      Q.mkQuotient a' = Q.mkQuotient a ∧ Q.mkQuotient b' = Q.mkQuotient b ∧ Q.infRel a' b' d' :=
    ⟨a, b, d, rfl, rfl, h⟩
  change Q.qInf? (Q.mkQuotient a) (Q.mkQuotient b) = some (Q.mkQuotient d)
  simp only [qInf?, hex, ↓reduceDIte, Option.some.injEq]
  exact Q.infRel_unique (Q.inf_congr (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec hex))).2.2
    (Q.mkQuotient_eq_iff.mp (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hex))).1)
    (Q.mkQuotient_eq_iff.mp (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hex))).2.1)
    ⟨Q.le_refl _, Q.le_refl _⟩) h

/-- Inversion lemma for `PartiallyDefinedLattice.sup?` on `Q.Quotient`: any defined join comes
from a witness `Q.supRel a b c`. -/
lemma sup?_eq_some_imp {q₁ q₂ q₃ : Q.Quotient}
    (h : PartiallyDefinedLattice.sup? q₁ q₂ = some q₃) :
    ∃ a b c : U, Q.mkQuotient a = q₁ ∧ Q.mkQuotient b = q₂ ∧
      Q.mkQuotient c = q₃ ∧ Q.supRel a b c := by
  classical
  by_cases hex : ∃ a b c : U, Q.mkQuotient a = q₁ ∧ Q.mkQuotient b = q₂ ∧ Q.supRel a b c
  · obtain ⟨a, b, c, ha, hb, hrel⟩ := hex
    have hsup := Q.sup?_mkQuotient hrel; rw [ha, hb] at hsup
    exact ⟨a, b, c, ha, hb, Option.some.inj (hsup.symm.trans h), hrel⟩
  · have hnone : PartiallyDefinedLattice.sup? q₁ q₂ = none := by
      change (if h : _ then _ else none) = none; exact dite_eq_right_iff.mpr fun hx ↦ absurd hx hex
    cases h.symm.trans hnone

/-- Inversion lemma for `PartiallyDefinedLattice.inf?` on `Q.Quotient`: any defined meet comes
from a witness `Q.infRel a b d`. -/
lemma inf?_eq_some_imp {q₁ q₂ q₃ : Q.Quotient}
    (h : PartiallyDefinedLattice.inf? q₁ q₂ = some q₃) :
    ∃ a b d : U, Q.mkQuotient a = q₁ ∧ Q.mkQuotient b = q₂ ∧
      Q.mkQuotient d = q₃ ∧ Q.infRel a b d := by
  classical
  by_cases hex : ∃ a b d : U, Q.mkQuotient a = q₁ ∧ Q.mkQuotient b = q₂ ∧ Q.infRel a b d
  · obtain ⟨a, b, d, ha, hb, hrel⟩ := hex
    have hinf := Q.inf?_mkQuotient hrel; rw [ha, hb] at hinf
    exact ⟨a, b, d, ha, hb, Option.some.inj (hinf.symm.trans h), hrel⟩
  · have hnone : PartiallyDefinedLattice.inf? q₁ q₂ = none := by
      change (if h : _ then _ else none) = none; exact dite_eq_right_iff.mpr fun hx ↦ absurd hx hex
    cases h.symm.trans hnone

end QuasilatticeRel

section PDLTermSection

/-- Binary lattice terms over a variable alphabet `α`. -/
inductive PDLTerm (α : Type*) : Type _
  | var (x : α) : PDLTerm α
  | sup (s t : PDLTerm α) : PDLTerm α
  | inf (s t : PDLTerm α) : PDLTerm α
  deriving DecidableEq

namespace PDLTerm

/-- Evaluation of a `PDLTerm α` in a lattice `L` under a variable assignment `val : α → L`. -/
def eval {α L : Type*} [Lattice L] (val : α → L) : PDLTerm α → L
  | var x => val x
  | sup s t => eval val s ⊔ eval val t
  | inf s t => eval val s ⊓ eval val t

@[simp, grind =] lemma eval_var {α L : Type*} [Lattice L] (val : α → L) (x : α) :
    eval val (var x) = val x := rfl
@[simp, grind =] lemma eval_sup {α L : Type*} [Lattice L] (val : α → L) (s t : PDLTerm α) :
    eval val (sup s t) = eval val s ⊔ eval val t := rfl
@[simp, grind =] lemma eval_inf {α L : Type*} [Lattice L] (val : α → L) (s t : PDLTerm α) :
    eval val (inf s t) = eval val s ⊓ eval val t := rfl

/-- Finite set of all subterms of a `PDLTerm α`. -/
def subterms {α : Type*} [DecidableEq α] : PDLTerm α → Finset (PDLTerm α)
  | var x => {var x}
  | sup s t => insert (sup s t) (subterms s ∪ subterms t)
  | inf s t => insert (inf s t) (subterms s ∪ subterms t)

@[simp] lemma self_mem_subterms {α : Type*} [DecidableEq α] (t : PDLTerm α) :
    t ∈ t.subterms := by cases t <;> simp [subterms]

lemma subterms_trans {α : Type*} [DecidableEq α] {u v w : PDLTerm α}
    (huv : u ∈ v.subterms) (hvw : v ∈ w.subterms) : u ∈ w.subterms := by
  induction w with
  | var _ =>
    simp only [subterms, Finset.mem_singleton] at hvw
    rwa [← hvw]
  | sup a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at hvw ⊢
    rcases hvw with rfl | ha | hb
    · simp only [subterms, Finset.mem_insert, Finset.mem_union] at huv
      exact huv
    · exact Or.inr (Or.inl (iha ha))
    · exact Or.inr (Or.inr (ihb hb))
  | inf a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at hvw ⊢
    rcases hvw with rfl | ha | hb
    · simp only [subterms, Finset.mem_insert, Finset.mem_union] at huv
      exact huv
    · exact Or.inr (Or.inl (iha ha))
    · exact Or.inr (Or.inr (ihb hb))

/-- Finite universe of all subterms occurring in a presentation `(Rpos, Rneg)`. -/
def termUniverse {α : Type*} [DecidableEq α]
    (Rpos Rneg : List (PDLTerm α × PDLTerm α)) : Finset (PDLTerm α) :=
  (Rpos ++ Rneg).toFinset.biUnion fun p ↦ p.1.subterms ∪ p.2.subterms

lemma mem_termUniverse_of_mem_left {α : Type*} [DecidableEq α]
    {Rpos Rneg : List (PDLTerm α × PDLTerm α)} {p : PDLTerm α × PDLTerm α}
    (hp : p ∈ Rpos) : p.1 ∈ termUniverse Rpos Rneg ∧ p.2 ∈ termUniverse Rpos Rneg := by
  have hmem : p ∈ (Rpos ++ Rneg).toFinset := List.mem_toFinset.mpr (List.mem_append_left _ hp)
  exact ⟨Finset.mem_biUnion.mpr ⟨p, hmem, Finset.mem_union_left _ p.1.self_mem_subterms⟩,
    Finset.mem_biUnion.mpr ⟨p, hmem, Finset.mem_union_right _ p.2.self_mem_subterms⟩⟩

lemma mem_termUniverse_of_mem_right {α : Type*} [DecidableEq α]
    {Rpos Rneg : List (PDLTerm α × PDLTerm α)} {p : PDLTerm α × PDLTerm α}
    (hp : p ∈ Rneg) : p.1 ∈ termUniverse Rpos Rneg ∧ p.2 ∈ termUniverse Rpos Rneg := by
  have hmem : p ∈ (Rpos ++ Rneg).toFinset := List.mem_toFinset.mpr (List.mem_append_right _ hp)
  exact ⟨Finset.mem_biUnion.mpr ⟨p, hmem, Finset.mem_union_left _ p.1.self_mem_subterms⟩,
    Finset.mem_biUnion.mpr ⟨p, hmem, Finset.mem_union_right _ p.2.self_mem_subterms⟩⟩

lemma mem_termUniverse_of_subterm {α : Type*} [DecidableEq α]
    {Rpos Rneg : List (PDLTerm α × PDLTerm α)} {s t : PDLTerm α}
    (hst : s ∈ t.subterms) (ht : t ∈ termUniverse Rpos Rneg) : s ∈ termUniverse Rpos Rneg := by
  obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp ht
  rcases Finset.mem_union.mp hmem with h1 | h2
  · exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_left _ (subterms_trans hst h1)⟩
  · exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_right _ (subterms_trans hst h2)⟩

lemma mem_termUniverse_sup_args {α : Type*} [DecidableEq α]
    {Rpos Rneg : List (PDLTerm α × PDLTerm α)} {s t : PDLTerm α}
    (h : sup s t ∈ termUniverse Rpos Rneg) :
    s ∈ termUniverse Rpos Rneg ∧ t ∈ termUniverse Rpos Rneg :=
  ⟨mem_termUniverse_of_subterm (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ s.self_mem_subterms)) h,
   mem_termUniverse_of_subterm (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ t.self_mem_subterms)) h⟩

lemma mem_termUniverse_inf_args {α : Type*} [DecidableEq α]
    {Rpos Rneg : List (PDLTerm α × PDLTerm α)} {s t : PDLTerm α}
    (h : inf s t ∈ termUniverse Rpos Rneg) :
    s ∈ termUniverse Rpos Rneg ∧ t ∈ termUniverse Rpos Rneg :=
  ⟨mem_termUniverse_of_subterm (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ s.self_mem_subterms)) h,
   mem_termUniverse_of_subterm (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ t.self_mem_subterms)) h⟩

end PDLTerm

end PDLTermSection

section SkolemClosure

/-- Inductive Skolem closure `skolemLe R₀ J₀ M₀` of an initial relation `R₀` on `U` under rules
(i)–(iv) and the duals of (iii)–(iv) with respect to join triples `J₀` and meet triples `M₀`. -/
inductive skolemLe {U : Type*} (R₀ : U → U → Prop)
    (J₀ M₀ : U → U → U → Prop) : U → U → Prop
  | base {x y : U} : R₀ x y → skolemLe R₀ J₀ M₀ x y
  | refl (x : U) : skolemLe R₀ J₀ M₀ x x
  | trans {x y z : U} : skolemLe R₀ J₀ M₀ x y → skolemLe R₀ J₀ M₀ y z → skolemLe R₀ J₀ M₀ x z
  | inf_left {x y z : U} : M₀ x y z → skolemLe R₀ J₀ M₀ z x
  | inf_right {x y z : U} : M₀ x y z → skolemLe R₀ J₀ M₀ z y
  | le_inf {x y z u : U} : M₀ x y z →
      skolemLe R₀ J₀ M₀ u x → skolemLe R₀ J₀ M₀ u y → skolemLe R₀ J₀ M₀ u z
  | sup_left {x y z : U} : J₀ x y z → skolemLe R₀ J₀ M₀ x z
  | sup_right {x y z : U} : J₀ x y z → skolemLe R₀ J₀ M₀ y z
  | sup_le {x y z u : U} : J₀ x y z →
      skolemLe R₀ J₀ M₀ x u → skolemLe R₀ J₀ M₀ y u → skolemLe R₀ J₀ M₀ z u

/-- Saturated join relation `skolemSup` closing `J₀` under `skolemLe`-equivalence (axiom (v)'). -/
def skolemSup {U : Type*} (R₀ : U → U → Prop) (J₀ M₀ : U → U → U → Prop)
    (x y z : U) : Prop :=
  ∃ x' y' z',
    (skolemLe R₀ J₀ M₀ x x' ∧ skolemLe R₀ J₀ M₀ x' x) ∧
    (skolemLe R₀ J₀ M₀ y y' ∧ skolemLe R₀ J₀ M₀ y' y) ∧
    (skolemLe R₀ J₀ M₀ z z' ∧ skolemLe R₀ J₀ M₀ z' z) ∧ J₀ x' y' z'

/-- Saturated meet relation `skolemInf` closing `M₀` under `skolemLe`-equivalence (axiom (v)). -/
def skolemInf {U : Type*} (R₀ : U → U → Prop) (J₀ M₀ : U → U → U → Prop)
    (x y z : U) : Prop :=
  ∃ x' y' z',
    (skolemLe R₀ J₀ M₀ x x' ∧ skolemLe R₀ J₀ M₀ x' x) ∧
    (skolemLe R₀ J₀ M₀ y y' ∧ skolemLe R₀ J₀ M₀ y' y) ∧
    (skolemLe R₀ J₀ M₀ z z' ∧ skolemLe R₀ J₀ M₀ z' z) ∧ M₀ x' y' z'

lemma skolemSup_of_base {U : Type*} {R₀ : U → U → Prop} {J₀ M₀ : U → U → U → Prop}
    {x y z : U} (h : J₀ x y z) : skolemSup R₀ J₀ M₀ x y z :=
  ⟨x, y, z, ⟨.refl x, .refl x⟩, ⟨.refl y, .refl y⟩, ⟨.refl z, .refl z⟩, h⟩

lemma skolemInf_of_base {U : Type*} {R₀ : U → U → Prop} {J₀ M₀ : U → U → U → Prop}
    {x y z : U} (h : M₀ x y z) : skolemInf R₀ J₀ M₀ x y z :=
  ⟨x, y, z, ⟨.refl x, .refl x⟩, ⟨.refl y, .refl y⟩, ⟨.refl z, .refl z⟩, h⟩

/-- Skolem's relational quasilattice closure `(skolemLe, skolemSup, skolemInf)` satisfies all
quasilattice axioms (i)–(v) and duals of (iii)–(v). -/
def skolemQuasilatticeRel {U : Type*} (R₀ : U → U → Prop) (J₀ M₀ : U → U → U → Prop) :
    QuasilatticeRel U where
  leRel := skolemLe R₀ J₀ M₀
  supRel := skolemSup R₀ J₀ M₀
  infRel := skolemInf R₀ J₀ M₀
  le_refl := .refl
  le_trans := .trans
  inf_le := by
    rintro x y z ⟨x', y', z', hx, hy, hz, hM⟩
    exact ⟨.trans hz.1 (.trans (.inf_left hM) hx.2), .trans hz.1 (.trans (.inf_right hM) hy.2)⟩
  le_inf := by
    rintro x y z u ⟨x', y', z', hx, hy, hz, hM⟩ hux huy
    exact .trans (.le_inf hM (.trans hux hx.1) (.trans huy hy.1)) hz.2
  inf_congr := by
    rintro x y z x' y' z' ⟨a, b, c, hx, hy, hz, hM⟩ hxx' hyy' hzz'
    exact ⟨a, b, c, ⟨.trans hxx'.2 hx.1, .trans hx.2 hxx'.1⟩,
      ⟨.trans hyy'.2 hy.1, .trans hy.2 hyy'.1⟩, ⟨.trans hzz'.2 hz.1, .trans hz.2 hzz'.1⟩, hM⟩
  le_sup := by
    rintro x y z ⟨x', y', z', hx, hy, hz, hJ⟩
    exact ⟨.trans hx.1 (.trans (.sup_left hJ) hz.2), .trans hy.1 (.trans (.sup_right hJ) hz.2)⟩
  sup_le := by
    rintro x y z u ⟨x', y', z', hx, hy, hz, hJ⟩ hxu hyu
    exact .trans hz.1 (.sup_le hJ (.trans hx.2 hxu) (.trans hy.2 hyu))
  sup_congr := by
    rintro x y z x' y' z' ⟨a, b, c, hx, hy, hz, hJ⟩ hxx' hyy' hzz'
    exact ⟨a, b, c, ⟨.trans hxx'.2 hx.1, .trans hx.2 hxx'.1⟩,
      ⟨.trans hyy'.2 hy.1, .trans hy.2 hyy'.1⟩, ⟨.trans hzz'.2 hz.1, .trans hz.2 hzz'.1⟩, hJ⟩

/-- Closing `skolemLe` again under the full saturated `skolemSup` and `skolemInf` produces no new
inequalities. -/
theorem skolemLe_idem_saturated {U : Type*} (R₀ : U → U → Prop) (J₀ M₀ : U → U → U → Prop)
    {x y : U} :
    skolemLe (skolemLe R₀ J₀ M₀) (skolemSup R₀ J₀ M₀) (skolemInf R₀ J₀ M₀) x y ↔
      skolemLe R₀ J₀ M₀ x y := by
  refine ⟨fun h ↦ ?_, .base⟩
  let Q := skolemQuasilatticeRel R₀ J₀ M₀
  induction h with
  | base h => exact h | refl x => exact Q.le_refl x | trans _ _ ih₁ ih₂ => exact Q.le_trans ih₁ ih₂
  | inf_left h => exact (Q.inf_le h).1 | inf_right h => exact (Q.inf_le h).2
  | le_inf h _ _ ih₁ ih₂ => exact Q.le_inf h ih₁ ih₂
  | sup_left h => exact (Q.le_sup h).1 | sup_right h => exact (Q.le_sup h).2
  | sup_le h _ _ ih₁ ih₂ => exact Q.sup_le h ih₁ ih₂

section Decidability

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- One step of Skolem's relational closure on finite carrier `U`. -/
def skolemStepFinset (J₀ M₀ : U → U → U → Prop)
    [∀ a b c, Decidable (J₀ a b c)] [∀ a b c, Decidable (M₀ a b c)]
    (S : Finset (U × U)) : Finset (U × U) :=
  ((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter fun p ↦
    p ∈ S ∨ p.1 = p.2 ∨
    (∃ y : U, (p.1, y) ∈ S ∧ (y, p.2) ∈ S) ∨
    (∃ a b : U, M₀ a b p.1 ∧ (p.2 = a ∨ p.2 = b)) ∨
    (∃ a b : U, M₀ a b p.2 ∧ (p.1, a) ∈ S ∧ (p.1, b) ∈ S) ∨
    (∃ a b : U, J₀ a b p.2 ∧ (p.1 = a ∨ p.1 = b)) ∨
    (∃ a b : U, J₀ a b p.1 ∧ (a, p.2) ∈ S ∧ (b, p.2) ∈ S)

lemma subset_skolemStepFinset (J₀ M₀ : U → U → U → Prop)
    [∀ a b c, Decidable (J₀ a b c)] [∀ a b c, Decidable (M₀ a b c)]
    (S : Finset (U × U)) : S ⊆ skolemStepFinset J₀ M₀ S := fun _ hp ↦
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Or.inl hp⟩

lemma skolemStepFinset_fixpoint (J₀ M₀ : U → U → U → Prop)
    [∀ a b c, Decidable (J₀ a b c)] [∀ a b c, Decidable (M₀ a b c)]
    (S₀ : Finset (U × U)) :
    let f := skolemStepFinset J₀ M₀
    let n := Fintype.card U * Fintype.card U
    f (f^[n] S₀) = f^[n] S₀ := by
  intro f n
  by_contra hne
  have hsub : ∀ k, f^[k] S₀ ⊆ f^[k + 1] S₀ := fun k ↦ by
    rw [Function.iterate_succ_apply']; exact subset_skolemStepFinset J₀ M₀ _
  have hstrict : ∀ k ≤ n, f^[k] S₀ ⊂ f^[k + 1] S₀ := fun k hk ↦ by
    refine ssubset_iff_subset_ne.mpr ⟨hsub k, fun heq ↦ hne ?_⟩
    have hconst : ∀ m, f^[k + m] S₀ = f^[k] S₀ := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Nat.add_succ, Function.iterate_succ_apply' f (k + m) S₀, ih,
          ← Function.iterate_succ_apply' f k S₀, ← heq]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, hconst m, ← Function.iterate_succ_apply' f k S₀, ← heq]
  have hcard : ∀ k ≤ n + 1, k ≤ (f^[k] S₀).card := fun k hk ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk1 := ih (Nat.le_of_succ_le hk)
      have hlt := Finset.card_lt_card (hstrict k (Nat.lt_succ_iff.mp hk))
      omega
  have hle : (f^[n + 1] S₀).card ≤ n := by
    have hsubU : f^[n + 1] S₀ ⊆ (Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U) := by
      rw [Function.iterate_succ_apply']; exact Finset.filter_subset _ _
    simpa [n, Finset.card_product] using Finset.card_le_card hsubU
  have hge := hcard (n + 1) le_rfl
  omega

lemma skolemLe_iff_mem_skolemStepIterate (R₀ : U → U → Prop)
    (J₀ M₀ : U → U → U → Prop) [DecidableRel R₀]
    [∀ a b c, Decidable (J₀ a b c)] [∀ a b c, Decidable (M₀ a b c)]
    {a b : U} :
    skolemLe R₀ J₀ M₀ a b ↔
      (a, b) ∈ (skolemStepFinset J₀ M₀)^[Fintype.card U * Fintype.card U]
        (((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter fun p ↦ R₀ p.1 p.2) := by
  let S₀ : Finset (U × U) :=
    ((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter fun p ↦ R₀ p.1 p.2
  let f := skolemStepFinset J₀ M₀
  let n := Fintype.card U * Fintype.card U
  have hfix : f (f^[n] S₀) = f^[n] S₀ := skolemStepFinset_fixpoint J₀ M₀ S₀
  have hmemU : ∀ p : U × U, p ∈ (Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U) :=
    fun _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hS₀_sub : S₀ ⊆ f^[n] S₀ := by
    clear a b
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']; exact ih.trans (subset_skolemStepFinset J₀ M₀ _)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | base h => exact hS₀_sub (Finset.mem_filter.mpr ⟨hmemU _, h⟩)
    | refl _ => rw [← hfix]; exact Finset.mem_filter.mpr ⟨hmemU _, Or.inr (Or.inl rfl)⟩
    | trans _ _ ih₁ ih₂ =>
      rw [← hfix]
      exact Finset.mem_filter.mpr ⟨hmemU _, Or.inr (Or.inr (Or.inl ⟨_, ih₁, ih₂⟩))⟩
    | inf_left hM =>
      rw [← hfix]; exact Finset.mem_filter.mpr
        ⟨hmemU _, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hM, Or.inl rfl⟩)))⟩
    | inf_right hM =>
      rw [← hfix]; exact Finset.mem_filter.mpr
        ⟨hmemU _, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hM, Or.inr rfl⟩)))⟩
    | le_inf hM _ _ ih₁ ih₂ =>
      rw [← hfix]; exact Finset.mem_filter.mpr
        ⟨hmemU _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hM, ih₁, ih₂⟩))))⟩
    | sup_left hJ =>
      rw [← hfix]; exact Finset.mem_filter.mpr ⟨hmemU _,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hJ, Or.inl rfl⟩)))))⟩
    | sup_right hJ =>
      rw [← hfix]; exact Finset.mem_filter.mpr ⟨hmemU _,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hJ, Or.inr rfl⟩)))))⟩
    | sup_le hJ _ _ ih₁ ih₂ =>
      rw [← hfix]; exact Finset.mem_filter.mpr ⟨hmemU _,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hJ, ih₁, ih₂⟩)))))⟩
  · have hsound : ∀ k (p : U × U), p ∈ f^[k] S₀ → skolemLe R₀ J₀ M₀ p.1 p.2 := by
      intro k
      induction k with
      | zero => exact fun p hp ↦ .base (Finset.mem_filter.mp hp).2
      | succ k ih =>
        intro p hp
        rw [Function.iterate_succ_apply'] at hp
        have hp' : p ∈ skolemStepFinset J₀ M₀ (f^[k] S₀) := hp
        rcases (Finset.mem_filter.mp hp').2 with h0 | h1 | ⟨y, hpy, hyq⟩ |
          ⟨x, y, hM, rfl | rfl⟩ | ⟨x, y, hM, hx, hy⟩ |
          ⟨x, y, hJ, rfl | rfl⟩ | ⟨x, y, hJ, hx, hy⟩
        · exact ih p h0
        · rw [h1]; exact .refl _
        · exact .trans (ih (p.1, y) hpy) (ih (y, p.2) hyq)
        · exact .inf_left hM
        · exact .inf_right hM
        · exact .le_inf hM (ih (p.1, x) hx) (ih (p.1, y) hy)
        · exact .sup_left hJ
        · exact .sup_right hJ
        · exact .sup_le hJ (ih (x, p.2) hx) (ih (y, p.2) hy)
    exact hsound n (a, b) h

/-- Computable decidability of `skolemLe R₀ J₀ M₀` on any finite type `U` with decidable initial
relations. -/
instance instDecidableRelSkolemLe (R₀ : U → U → Prop) (J₀ M₀ : U → U → U → Prop)
    [DecidableRel R₀] [∀ a b c, Decidable (J₀ a b c)] [∀ a b c, Decidable (M₀ a b c)] :
    DecidableRel (skolemLe R₀ J₀ M₀) :=
  fun _ _ ↦ decidable_of_iff _ (skolemLe_iff_mem_skolemStepIterate R₀ J₀ M₀).symm

/-- Noncomputable decidability of `skolemLe R₀ J₀ M₀` assuming `[Finite U] [DecidableEq U]`. -/
@[instance_reducible] noncomputable def decidableRelSkolemLeOfFinite
    {V : Type*} [Finite V] [DecidableEq V] (R₀ : V → V → Prop) (J₀ M₀ : V → V → V → Prop)
    [DecidableRel R₀] [∀ a b c, Decidable (J₀ a b c)] [∀ a b c, Decidable (M₀ a b c)] :
    DecidableRel (skolemLe R₀ J₀ M₀) :=
  @instDecidableRelSkolemLe V (Fintype.ofFinite V) _ R₀ J₀ M₀ _ _ _

end Decidability

section PresentationPDL

universe u

variable {α : Type u} [DecidableEq α] (Rpos Rneg : List (PDLTerm α × PDLTerm α))

/-- Subterm universe `U` of a presentation `(Rpos, Rneg)` as a subtype of `PDLTerm α`. -/
abbrev SkolemSubterm : Type u := {t : PDLTerm α // t ∈ PDLTerm.termUniverse Rpos Rneg}

/-- Initial inequality relation `R₀` on `SkolemSubterm Rpos Rneg` induced by `Rpos`. -/
def skolemInitLe (x y : SkolemSubterm Rpos Rneg) : Prop := (x.val, y.val) ∈ Rpos

/-- Initial join triples `J₀` on `SkolemSubterm Rpos Rneg`. -/
def skolemInitSup (x y z : SkolemSubterm Rpos Rneg) : Prop := z.val = PDLTerm.sup x.val y.val

/-- Initial meet triples `M₀` on `SkolemSubterm Rpos Rneg`. -/
def skolemInitInf (x y z : SkolemSubterm Rpos Rneg) : Prop := z.val = PDLTerm.inf x.val y.val

/-- Decidability of the initial inequality relation `skolemInitLe Rpos Rneg`. -/
instance instDecidableRelSkolemInitLe : DecidableRel (skolemInitLe Rpos Rneg) :=
  fun x y ↦ inferInstanceAs (Decidable ((x.val, y.val) ∈ Rpos))

/-- Decidability of the initial join relation `skolemInitSup Rpos Rneg`. -/
instance instDecidableSkolemInitSup (x y z : SkolemSubterm Rpos Rneg) :
    Decidable (skolemInitSup Rpos Rneg x y z) :=
  inferInstanceAs (Decidable (z.val = PDLTerm.sup x.val y.val))

/-- Decidability of the initial meet relation `skolemInitInf Rpos Rneg`. -/
instance instDecidableSkolemInitInf (x y z : SkolemSubterm Rpos Rneg) :
    Decidable (skolemInitInf Rpos Rneg x y z) :=
  inferInstanceAs (Decidable (z.val = PDLTerm.inf x.val y.val))

/-- Relational quasilattice associated with a finite presentation `(Rpos, Rneg)`. -/
def skolemRel : QuasilatticeRel (SkolemSubterm Rpos Rneg) :=
  skolemQuasilatticeRel (skolemInitLe Rpos Rneg) (skolemInitSup Rpos Rneg)
    (skolemInitInf Rpos Rneg)

/-- Partially defined lattice `skolemPDL Rpos Rneg` constructed by quotienting the subterm
universe of `(Rpos, Rneg)` by mutual Skolem inequality. -/
abbrev skolemPDL : Type u := (skolemRel Rpos Rneg).Quotient

/-- Soundness of Skolem's closure: every derived inequality holds under every lattice valuation
satisfying `Rpos`. -/
theorem skolemLe_sound {L : Type*} [Lattice L] (val : α → L)
    (hpos : ∀ p ∈ Rpos, PDLTerm.eval val p.1 ≤ PDLTerm.eval val p.2)
    {x y : SkolemSubterm Rpos Rneg}
    (h : skolemLe (skolemInitLe Rpos Rneg) (skolemInitSup Rpos Rneg)
      (skolemInitInf Rpos Rneg) x y) :
    PDLTerm.eval val x.val ≤ PDLTerm.eval val y.val := by
  induction h with
  | base h => exact hpos _ h
  | refl _ => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inf_left hM => rw [hM]; exact inf_le_left
  | inf_right hM => rw [hM]; exact inf_le_right
  | le_inf hM _ _ ih₁ ih₂ => rw [hM]; exact le_inf ih₁ ih₂
  | sup_left hJ => rw [hJ]; exact le_sup_left
  | sup_right hJ => rw [hJ]; exact le_sup_right
  | sup_le hJ _ _ ih₁ ih₂ => rw [hJ]; exact sup_le ih₁ ih₂

private lemma eval_canonicalIdeal {t : PDLTerm α} (ht : t ∈ PDLTerm.termUniverse Rpos Rneg) :
    PDLTerm.eval (fun x ↦ if hx : PDLTerm.var x ∈ PDLTerm.termUniverse Rpos Rneg then
      PDL.toIdeal ((skolemRel Rpos Rneg).mkQuotient ⟨PDLTerm.var x, hx⟩) else ⊥) t =
      PDL.toIdeal ((skolemRel Rpos Rneg).mkQuotient ⟨t, ht⟩) := by
  let Q := skolemRel Rpos Rneg
  induction t with
  | var x => simp [ht]
  | sup s₁ s₂ ih₁ ih₂ =>
    obtain ⟨hs₁, hs₂⟩ := PDLTerm.mem_termUniverse_sup_args ht
    have hsup : PartiallyDefinedLattice.sup?
        (Q.mkQuotient ⟨s₁, hs₁⟩) (Q.mkQuotient ⟨s₂, hs₂⟩) =
        some (Q.mkQuotient ⟨PDLTerm.sup s₁ s₂, ht⟩) :=
      Q.sup?_mkQuotient (skolemSup_of_base rfl)
    rw [PDLTerm.eval_sup, ih₁ hs₁, ih₂ hs₂, ← PDL.toIdeal.map_sup?_eq hsup]
  | inf s₁ s₂ ih₁ ih₂ =>
    obtain ⟨hs₁, hs₂⟩ := PDLTerm.mem_termUniverse_inf_args ht
    have hinf : PartiallyDefinedLattice.inf?
        (Q.mkQuotient ⟨s₁, hs₁⟩) (Q.mkQuotient ⟨s₂, hs₂⟩) =
        some (Q.mkQuotient ⟨PDLTerm.inf s₁ s₂, ht⟩) :=
      Q.inf?_mkQuotient (skolemInf_of_base rfl)
    rw [PDLTerm.eval_inf, ih₁ hs₁, ih₂ hs₂, ← PDL.toIdeal.map_inf?_eq hinf]

/-- **Skolem's soundness and completeness theorem**: the universal Horn implication
`(∀ p ∈ Rpos, p.1 ≤ p.2) → ∃ q ∈ Rneg, q.1 ≤ q.2` holds in all lattices `L` if and only if
`skolemLe` derives `q.1 ≤ q.2` for some `q ∈ Rneg`. -/
theorem skolem_iff_holds_all_lattices :
    (∀ (L : Type u) [Lattice L] (val : α → L),
      (∀ p ∈ Rpos, PDLTerm.eval val p.1 ≤ PDLTerm.eval val p.2) →
      ∃ q ∈ Rneg, PDLTerm.eval val q.1 ≤ PDLTerm.eval val q.2) ↔
    ∃ q ∈ Rneg, ∃ hu hv,
      skolemLe (skolemInitLe Rpos Rneg) (skolemInitSup Rpos Rneg) (skolemInitInf Rpos Rneg)
        ⟨q.1, hu⟩ ⟨q.2, hv⟩ := by
  refine ⟨fun h ↦ ?_,
    fun ⟨q, hq, hu, hv, hsk⟩ L _ val hpos ↦ ⟨q, hq, skolemLe_sound Rpos Rneg val hpos hsk⟩⟩
  let Q := skolemRel Rpos Rneg
  let val : α → PDL.Ideal Q.Quotient := fun x ↦
    if hx : PDLTerm.var x ∈ PDLTerm.termUniverse Rpos Rneg then
      PDL.toIdeal (Q.mkQuotient ⟨PDLTerm.var x, hx⟩) else ⊥
  have hpos : ∀ p ∈ Rpos, PDLTerm.eval val p.1 ≤ PDLTerm.eval val p.2 := by
    intro p hp
    obtain ⟨hs, ht⟩ := PDLTerm.mem_termUniverse_of_mem_left hp
    rw [eval_canonicalIdeal Rpos Rneg hs, eval_canonicalIdeal Rpos Rneg ht]
    exact PDL.toIdeal.monotone (Q.mkQuotient_le_iff.mpr (.base hp))
  obtain ⟨q, hq, hle⟩ := h (PDL.Ideal Q.Quotient) val hpos
  obtain ⟨hu, hv⟩ := PDLTerm.mem_termUniverse_of_mem_right hq
  rw [eval_canonicalIdeal Rpos Rneg hu, eval_canonicalIdeal Rpos Rneg hv,
    PDL.toIdeal_le_iff, Q.mkQuotient_le_iff] at hle
  exact ⟨q, hq, hu, hv, hle⟩

/-- Consistency of a finite presentation `(Rpos, Rneg)` in some lattice is equivalent to none of
the negated pairs in `Rneg` being derived by `skolemLe`. -/
theorem skolem_consistent_iff_exists_model :
    (∃ (L : Type u) (_ : Lattice L) (val : α → L),
      (∀ p ∈ Rpos, PDLTerm.eval val p.1 ≤ PDLTerm.eval val p.2) ∧
      (∀ q ∈ Rneg, ¬ PDLTerm.eval val q.1 ≤ PDLTerm.eval val q.2)) ↔
    ∀ q ∈ Rneg, ∀ hu hv,
      ¬ skolemLe (skolemInitLe Rpos Rneg) (skolemInitSup Rpos Rneg) (skolemInitInf Rpos Rneg)
        ⟨q.1, hu⟩ ⟨q.2, hv⟩ := by
  have hiff := (skolem_iff_holds_all_lattices Rpos Rneg).not
  push Not at hiff
  simpa only [not_and] using hiff

end PresentationPDL

end SkolemClosure

end SkolemSection

section Witnesses

/-- Three-element V-poset `{bot, left, right}` with `bot < left`, `bot < right`, and `left, right`
incomparable, serving as a `[Nontrivial]` non-lattice partially defined lattice. -/
inductive ThreeVee : Type
  | bot | left | right
  deriving DecidableEq

namespace ThreeVee

/-- `ThreeVee` is nontrivial (`left ≠ right`). -/
instance instNontrivial : Nontrivial ThreeVee := ⟨⟨.left, .right, by decide⟩⟩

/-- Boolean order table for `ThreeVee` (`bot ≤ _`, `left ≤ left`, `right ≤ right`). -/
def leBool : ThreeVee → ThreeVee → Bool
  | .bot, _ => true | .left, .left => true | .right, .right => true | _, _ => false

/-- Partial order on `ThreeVee` induced by `leBool`. -/
instance instPartialOrder : PartialOrder ThreeVee where
  le a b := leBool a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c h₁ h₂ := by cases a <;> cases b <;> cases c <;> simp_all [leBool]
  le_antisymm a b h₁ h₂ := by cases a <;> cases b <;> simp_all [leBool]

/-- Decidability of `≤` on `ThreeVee`. -/
instance instDecidableLE : DecidableRel (· ≤ · : ThreeVee → ThreeVee → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (leBool a b = true))

/-- Canonical partially defined lattice on `ThreeVee` (`sup? left right = none`). -/
instance instPartiallyDefinedLattice : PartiallyDefinedLattice ThreeVee where
  sup? a b := match a, b with
    | .bot, x => some x | x, .bot => some x
    | .left, .left => some .left | .right, .right => some .right | _, _ => none
  inf? a b := match a, b with
    | .bot, _ => some .bot | _, .bot => some .bot
    | .left, .left => some .left | .right, .right => some .right
    | .left, .right => some .bot | .right, .left => some .bot
  sup?_sound {a b c} h := by
    cases a <;> cases b <;> cases c <;> try exact absurd h (by decide)
    all_goals
      refine ⟨by rintro x (rfl | rfl) <;> decide, fun x hx ↦ ?_⟩
      have h1 : _ ≤ x := hx (Set.mem_insert _ _)
      have h2 : _ ≤ x := hx (Set.mem_insert_of_mem _ rfl)
      cases x <;> revert h1 h2 <;> decide
  inf?_sound {a b d} h := by
    cases a <;> cases b <;> cases d <;> try exact absurd h (by decide)
    all_goals
      refine ⟨by rintro x (rfl | rfl) <;> decide, fun x hx ↦ ?_⟩
      have h1 : x ≤ _ := hx (Set.mem_insert _ _)
      have h2 : x ≤ _ := hx (Set.mem_insert_of_mem _ rfl)
      cases x <;> revert h1 h2 <;> decide

/-- Negative witness: `ThreeVee` has genuinely partial joins (`sup? left right = none`). -/
theorem sup?_left_right_eq_none :
    PartiallyDefinedLattice.sup? ThreeVee.left ThreeVee.right = none := rfl

/-- Order-embedding witness: `PDL.toIdeal` preserves the incomparability of `left` and `right`
in `ThreeVee`. -/
theorem not_toIdeal_left_le_right :
    ¬ PDL.toIdeal ThreeVee.left ≤ PDL.toIdeal ThreeVee.right := by
  rw [PDL.toIdeal_le_iff]; decide

/-- Order-embedding witness: `PDL.toPC` preserves the incomparability of `left` and `right`
in `ThreeVee`. -/
theorem not_toPC_left_le_right :
    ¬ PDL.toPC ThreeVee.left ≤ PDL.toPC ThreeVee.right := by
  rw [PDL.toPC_le_iff]; decide

/-- `[Nontrivial]` `PDLCon` separation witness: `(⊥ : PDLCon ThreeVee) ≠ ⊤`. -/
theorem bot_con_ne_top : (⊥ : PDLCon ThreeVee) ≠ ⊤ := by
  intro h
  have hrel : (⊥ : PDLCon ThreeVee) ThreeVee.left ThreeVee.right := by
    rw [h, PDLCon.top_apply]; trivial
  exact absurd ((PDLCon.bot_apply _ _).mp hrel) (by decide)

end ThreeVee

/-- Positive Skolem witness (inconsistent presentation):
`a ≤ b ⊔ c ∧ d ≤ a ⊔ b → d ≤ b ⊔ c` holds in all lattices and is derived by `skolemLe`. -/
theorem skolem_inconsistent_example :
    let a : PDLTerm (Fin 4) := .var 0
    let b : PDLTerm (Fin 4) := .var 1
    let c : PDLTerm (Fin 4) := .var 2
    let d : PDLTerm (Fin 4) := .var 3
    let Rpos := [(a, .sup b c), (d, .sup a b)]
    let Rneg := [(d, .sup b c)]
    ∀ (L : Type) [Lattice L] (val : Fin 4 → L),
      (∀ p ∈ Rpos, PDLTerm.eval val p.1 ≤ PDLTerm.eval val p.2) →
      ∃ q ∈ Rneg, PDLTerm.eval val q.1 ≤ PDLTerm.eval val q.2 := by
  intro a b c d Rpos Rneg; rw [skolem_iff_holds_all_lattices]
  let R₀ := skolemInitLe Rpos Rneg; let J₀ := skolemInitSup Rpos Rneg
  let M₀ := skolemInitInf Rpos Rneg; let S := SkolemSubterm Rpos Rneg
  have hmem := PDLTerm.mem_termUniverse_of_mem_right (Rpos := Rpos) (Rneg := Rneg)
    (p := (d, .sup b c)) (by simp [Rneg])
  have hd := hmem.1; have hbc := hmem.2; have hbc_args := PDLTerm.mem_termUniverse_sup_args hbc
  have hab : .sup a b ∈ PDLTerm.termUniverse Rpos Rneg :=
    (PDLTerm.mem_termUniverse_of_mem_left (Rpos := Rpos) (Rneg := Rneg)
      (p := (d, .sup a b)) (by simp [Rpos])).2
  have hab_args := PDLTerm.mem_termUniverse_sup_args hab
  have h1 : skolemLe R₀ J₀ M₀ ⟨d, hd⟩ ⟨.sup a b, hab⟩ := .base (by simp [Rpos, R₀, skolemInitLe])
  have h2 : skolemLe R₀ J₀ M₀ ⟨a, hab_args.1⟩ ⟨.sup b c, hbc⟩ :=
    .base (by simp [Rpos, R₀, skolemInitLe])
  have h3 : skolemLe R₀ J₀ M₀ ⟨b, hab_args.2⟩ ⟨.sup b c, hbc⟩ :=
    .sup_left (x := (⟨b, hbc_args.1⟩ : S)) (y := (⟨c, hbc_args.2⟩ : S))
      (z := (⟨.sup b c, hbc⟩ : S)) rfl
  have h4 : skolemLe R₀ J₀ M₀ ⟨.sup a b, hab⟩ ⟨.sup b c, hbc⟩ :=
    .sup_le (x := (⟨a, hab_args.1⟩ : S)) (y := (⟨b, hab_args.2⟩ : S)) rfl h2 h3
  exact ⟨(d, .sup b c), by simp [Rneg], hd, hbc, h1.trans h4⟩

/-- Negative Skolem witness (consistent presentation):
`a ≤ b ⊔ c ∧ d ≤ a ⊔ b ∧ a ≰ b` is satisfiable in `Bool` (`[Nontrivial]`), so `skolemLe` does not
derive `a ≤ b`. -/
theorem skolem_consistent_example :
    let a : PDLTerm (Fin 4) := .var 0; let b : PDLTerm (Fin 4) := .var 1
    let c : PDLTerm (Fin 4) := .var 2; let d : PDLTerm (Fin 4) := .var 3
    let Rpos := [(a, .sup b c), (d, .sup a b)]; let Rneg := [(a, b)]
    ∀ hu hv, ¬ skolemLe (skolemInitLe Rpos Rneg) (skolemInitSup Rpos Rneg)
      (skolemInitInf Rpos Rneg) ⟨a, hu⟩ ⟨b, hv⟩ := by
  intro a b c d Rpos Rneg hu hv hsk
  let val : Fin 4 → Bool := fun | 0 => true | 1 => false | 2 => true | 3 => true
  have hpos : ∀ p ∈ Rpos, PDLTerm.eval val p.1 ≤ PDLTerm.eval val p.2 := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · decide
    · rcases List.mem_singleton.mp hp' with rfl; decide
  have hle : val 0 ≤ val 1 := skolemLe_sound Rpos Rneg val hpos hsk
  exact absurd hle (by decide)

end Witnesses
