module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Transfer Orders on Partial Orders

This module introduces transfer orders (also known as transfer systems or indexing systems on
posets) on an arbitrary partial order `P`, develops their complete lattice structure and
categorical equivalence with multiplicative, base-change-stable morphism properties on the
preorder category `P`, defines the downward extension morphism property
`TransferOrder.downwardExt`, and provides nontriviality witnesses on `Fin 3`.

## Main declarations

- `Order.IsTransferRel`: typeclass predicate characterizing binary relations `R : P → P → Prop`
  that respect `≤`, are reflexive and transitive, and are closed under greatest lower bounds
  (`IsGLB`).
- `Order.TransferOrder`: bundled transfer order on a partial order `P`, with `@[ext]`
  extensionality, `Order.TransferOrder.mkOfInf` for meet-semilattices, `Order.TransferOrder.ofRel`
  from `IsTransferRel`, and `@[simp]`/`@[grind]` relation APIs.
- `Order.TransferOrder.instPartialOrder`, `Order.TransferOrder.instCompleteLattice`: the
  complete lattice (and bounded order) of transfer orders on `P` ordered by inclusion, with `⊥`
  equality, `⊤` the ambient order `≤`, pointwise infima, and suprema via infima of upper bounds.
- `Order.TransferOrder.toMorphismProperty`, `Order.isPullback_iff_isGLB`,
  `Order.TransferOrder.exists_toMorphismProperty_eq_iff`: monotone embedding of `TransferOrder P`
  into `CategoryTheory.MorphismProperty P` identifying transfer orders with multiplicative,
  base-change-stable morphism properties.
- `Order.TransferOrder.downwardExtRel`, `Order.TransferOrder.downwardExt`: the downward extension
  relation `∃ x, z ≤ x ∧ x < y ∧ R.rel x y` and its associated morphism property on `P`.
- `Order.TransferOrder.finThreeZeroOne`, `Order.TransferOrder.bot_lt_finThreeZeroOne`,
  `Order.TransferOrder.finThreeZeroOne_lt_top`, `Order.TransferOrder.bot_ne_top_finThree`,
  `Order.TransferOrder.instNontrivialFinThree`: concrete nontriviality witnesses on `Fin 3`.

## References

* Evan E. Franchere, Kyle Ormsby, Angélica M Osorno, Weihang Qin, Riley Waugh, *Self-duality of
  the lattice of transfer systems via weak factorization systems*, arXiv:2102.04415 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

universe u

section IsTransferRel

/-- A binary relation `R` on a partial order `P` is a transfer relation if it is a reflexive,
transitive subrelation of `≤` that is closed under pulling back along `z ≤ y` via greatest lower
bounds. -/
class IsTransferRel {P : Type u} [PartialOrder P] (R : P → P → Prop) : Prop where
  /-- Every related pair respects the underlying partial order `≤`. -/
  le_of_rel : ∀ {x y : P}, R x y → x ≤ y
  /-- Reflexivity of `R`. -/
  refl' : ∀ x : P, R x x
  /-- Transitivity of `R`. -/
  trans' : ∀ {x y z : P}, R x y → R y z → R x z
  /-- Pullback stability: if `R x y`, `z ≤ y`, and `w` is the GLB of `{x, z}`, then `R w z`. -/
  glb_closed : ∀ {x y z w : P}, R x y → z ≤ y → IsGLB {x, z} w → R w z

namespace IsTransferRel

/-- Reflexivity of a transfer relation `R`. -/
theorem refl {P : Type u} [PartialOrder P] (R : P → P → Prop) [IsTransferRel R] (x : P) :
    R x x :=
  IsTransferRel.refl' x

/-- Transitivity of a transfer relation `R`. -/
theorem trans {P : Type u} [PartialOrder P] {R : P → P → Prop} [IsTransferRel R]
    {x y z : P} (hxy : R x y) (hyz : R y z) : R x z :=
  IsTransferRel.trans' hxy hyz

/-- On a meet-semilattice `P`, a transfer relation is closed under meets `x ⊓ z` when `z ≤ y`. -/
theorem inf_closed {P : Type u} [SemilatticeInf P] {R : P → P → Prop} [IsTransferRel R]
    {x y z : P} (hxy : R x y) (hzy : z ≤ y) : R (x ⊓ z) z :=
  IsTransferRel.glb_closed hxy hzy isGLB_pair

end IsTransferRel

end IsTransferRel

/-- A bundled transfer order on a partial order `P`: a reflexive, transitive subrelation of `≤`
that is stable under greatest lower bounds (pullbacks in the preorder category `P`). -/
@[ext]
structure TransferOrder (P : Type u) [PartialOrder P] : Type u where
  /-- The underlying binary transfer relation on `P`. -/
  rel : P → P → Prop
  /-- Every related pair satisfies `x ≤ y`. -/
  le_of_rel' : ∀ {x y : P}, rel x y → x ≤ y
  /-- Reflexivity of the transfer relation. -/
  refl' : ∀ x : P, rel x x
  /-- Transitivity of the transfer relation. -/
  trans' : ∀ {x y z : P}, rel x y → rel y z → rel x z
  /-- Stability under greatest lower bounds along `z ≤ y`. -/
  glb_closed' : ∀ {x y z w : P}, rel x y → z ≤ y → IsGLB {x, z} w → rel w z

namespace TransferOrder

section BasicAPI

variable {P : Type u} [PartialOrder P]

/-- Definitional unfolding of the `rel` field of `TransferOrder.mk`. -/
lemma rel_def {r : P → P → Prop} (hle : ∀ {x y : P}, r x y → x ≤ y)
    (hrefl : ∀ x : P, r x x) (htrans : ∀ {x y z : P}, r x y → r y z → r x z)
    (hglb : ∀ {x y z w : P}, r x y → z ≤ y → IsGLB {x, z} w → r w z) :
    (TransferOrder.mk r hle hrefl htrans hglb).rel = r := rfl

/-- Pointwise relation evaluation of `TransferOrder.mk`. -/
lemma mk_rel {r : P → P → Prop} (hle : ∀ {x y : P}, r x y → x ≤ y)
    (hrefl : ∀ x : P, r x x) (htrans : ∀ {x y z : P}, r x y → r y z → r x z)
    (hglb : ∀ {x y z w : P}, r x y → z ≤ y → IsGLB {x, z} w → r w z) (x y : P) :
    (TransferOrder.mk r hle hrefl htrans hglb).rel x y ↔ r x y := Iff.rfl

/-- Pointwise extensionality for transfer orders. -/
lemma ext_rel {R₁ R₂ : TransferOrder P} (h : ∀ x y : P, R₁.rel x y ↔ R₂.rel x y) :
    R₁ = R₂ := by
  ext x y
  exact h x y

/-- Pointwise extensionality equivalence for transfer orders. -/
lemma ext_rel_iff {R₁ R₂ : TransferOrder P} :
    R₁ = R₂ ↔ ∀ x y : P, R₁.rel x y ↔ R₂.rel x y :=
  ⟨fun h _ _ ↦ h ▸ Iff.rfl, ext_rel⟩

/-- The underlying relation of a `TransferOrder P` satisfies `IsTransferRel`. -/
instance instIsTransferRelRel (R : TransferOrder P) : IsTransferRel R.rel where
  le_of_rel := R.le_of_rel'
  refl' := R.refl'
  trans' := R.trans'
  glb_closed := R.glb_closed'

/-- Every pair related by a transfer order satisfies `x ≤ y`. -/
theorem le_of_rel (R : TransferOrder P) {x y : P} (h : R.rel x y) : x ≤ y :=
  R.le_of_rel' h

/-- Reflexivity of a transfer order. -/
@[simp, grind .]
theorem rel_refl (R : TransferOrder P) (x : P) : R.rel x x :=
  R.refl' x

/-- Equality implies relatedness in any transfer order. -/
theorem rel_of_eq (R : TransferOrder P) {x y : P} (h : x = y) : R.rel x y :=
  h ▸ R.rel_refl x

/-- Transitivity of a transfer order. -/
theorem rel_trans (R : TransferOrder P) {x y z : P} (hxy : R.rel x y) (hyz : R.rel y z) :
    R.rel x z :=
  R.trans' hxy hyz

/-- `Trans` instance enabling `calc` chains on `R.rel`. -/
instance instTransRel (R : TransferOrder P) : Trans R.rel R.rel R.rel where
  trans hxy hyz := R.rel_trans hxy hyz

/-- Antisymmetry of a transfer order inherited from `P`. -/
theorem rel_antisymm (R : TransferOrder P) {x y : P} (hxy : R.rel x y) (hyx : R.rel y x) :
    x = y :=
  le_antisymm (R.le_of_rel hxy) (R.le_of_rel hyx)

/-- Stability under greatest lower bounds for a transfer order. -/
theorem glb_closed (R : TransferOrder P) {x y z w : P} (hxy : R.rel x y) (hzy : z ≤ y)
    (hglb : IsGLB {x, z} w) : R.rel w z :=
  R.glb_closed' hxy hzy hglb

/-- Packages a relation `R` satisfying `IsTransferRel R` as a `TransferOrder P`. -/
def ofRel (R : P → P → Prop) [IsTransferRel R] : TransferOrder P where
  rel := R
  le_of_rel' := IsTransferRel.le_of_rel
  refl' := IsTransferRel.refl R
  trans' := IsTransferRel.trans
  glb_closed' := IsTransferRel.glb_closed

/-- Definitional unfolding of `TransferOrder.ofRel`. -/
lemma ofRel_def (R : P → P → Prop) [IsTransferRel R] :
    (ofRel R).rel = R := rfl

/-- Pointwise evaluation of `TransferOrder.ofRel`. -/
@[simp, grind =]
lemma ofRel_rel (R : P → P → Prop) [IsTransferRel R] (x y : P) :
    (ofRel R).rel x y ↔ R x y := Iff.rfl

end BasicAPI

section SemilatticeInf

variable {P : Type u} [SemilatticeInf P]

/-- On a meet-semilattice `P`, a transfer order is closed under meets `x ⊓ z` along `z ≤ y`. -/
theorem inf_closed (R : TransferOrder P) {x y z : P} (hxy : R.rel x y) (hzy : z ≤ y) :
    R.rel (x ⊓ z) z :=
  R.glb_closed hxy hzy isGLB_pair

/-- Constructs a `TransferOrder P` on a meet-semilattice `P` from meet-closure `R (x ⊓ z) z`. -/
def mkOfInf (rel : P → P → Prop) (hle : ∀ {x y : P}, rel x y → x ≤ y)
    (hrefl : ∀ x : P, rel x x) (htrans : ∀ {x y z : P}, rel x y → rel y z → rel x z)
    (hinf : ∀ {x y z : P}, rel x y → z ≤ y → rel (x ⊓ z) z) : TransferOrder P where
  rel := rel
  le_of_rel' := hle
  refl' := hrefl
  trans' := htrans
  glb_closed' hxy hzy hglb := by
    obtain rfl : _ = _ := hglb.unique isGLB_pair
    exact hinf hxy hzy

/-- Definitional unfolding of `TransferOrder.mkOfInf`. -/
lemma mkOfInf_def (rel : P → P → Prop) (hle : ∀ {x y : P}, rel x y → x ≤ y)
    (hrefl : ∀ x : P, rel x x) (htrans : ∀ {x y z : P}, rel x y → rel y z → rel x z)
    (hinf : ∀ {x y z : P}, rel x y → z ≤ y → rel (x ⊓ z) z) :
    (mkOfInf rel hle hrefl htrans hinf).rel = rel := rfl

/-- Pointwise relation characterization for `TransferOrder.mkOfInf`. -/
@[simp, grind =]
lemma mkOfInf_rel (rel : P → P → Prop) (hle : ∀ {x y : P}, rel x y → x ≤ y)
    (hrefl : ∀ x : P, rel x x) (htrans : ∀ {x y z : P}, rel x y → rel y z → rel x z)
    (hinf : ∀ {x y z : P}, rel x y → z ≤ y → rel (x ⊓ z) z) (x y : P) :
    (mkOfInf rel hle hrefl htrans hinf).rel x y ↔ rel x y := Iff.rfl

end SemilatticeInf

section CompleteLattice

variable {P : Type u} [PartialOrder P]

/-- Inclusion partial order on `TransferOrder P`: `R₁ ≤ R₂` iff `R₁.rel x y → R₂.rel x y`. -/
instance instPartialOrder : PartialOrder (TransferOrder P) where
  le R₁ R₂ := ∀ ⦃x y : P⦄, R₁.rel x y → R₂.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := ext_rel fun _ _ ↦ ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩

/-- Definitional characterization of `≤` on `TransferOrder P`. -/
lemma le_def {R₁ R₂ : TransferOrder P} :
    R₁ ≤ R₂ ↔ ∀ ⦃x y : P⦄, R₁.rel x y → R₂.rel x y := Iff.rfl

/-- Strict order characterization on `TransferOrder P`. -/
lemma lt_iff_exists_not_rel {R₁ R₂ : TransferOrder P} :
    R₁ < R₂ ↔ R₁ ≤ R₂ ∧ ∃ x y : P, R₂.rel x y ∧ ¬ R₁.rel x y := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  push Not
  rfl

/-- Discrete transfer order `⊥` relating only equal elements. -/
instance instBot : Bot (TransferOrder P) where
  bot :=
    { rel := (· = ·)
      le_of_rel' := fun h ↦ h ▸ le_rfl
      refl' := fun _ ↦ rfl
      trans' := Eq.trans
      glb_closed' := fun hxy hzy hglb ↦ by
        refine le_antisymm (hglb.1 (Set.mem_insert_of_mem _ rfl)) (hglb.2 fun _ ha ↦ ?_)
        rcases ha with rfl | rfl
        · exact hxy ▸ hzy
        · exact le_rfl }

/-- Complete transfer order `⊤` given by the ambient partial order `≤`. -/
instance instTop : Top (TransferOrder P) where
  top :=
    { rel := (· ≤ ·)
      le_of_rel' := id
      refl' := fun _ ↦ le_rfl
      trans' := le_trans
      glb_closed' := fun _ _ hglb ↦ hglb.1 (Set.mem_insert_of_mem _ rfl) }

/-- `Inhabited` instance on `TransferOrder P` via `⊥`. -/
instance instInhabited : Inhabited (TransferOrder P) := ⟨⊥⟩

/-- Pointwise relation characterization for `⊥ : TransferOrder P`. -/
@[simp, grind =]
lemma bot_rel (x y : P) : (⊥ : TransferOrder P).rel x y ↔ x = y := Iff.rfl

/-- Pointwise relation characterization for `⊤ : TransferOrder P`. -/
@[simp, grind =]
lemma top_rel (x y : P) : (⊤ : TransferOrder P).rel x y ↔ x ≤ y := Iff.rfl

/-- Binary meet (intersection) of transfer orders. -/
instance instMin : Min (TransferOrder P) where
  min R₁ R₂ :=
    { rel := fun x y ↦ R₁.rel x y ∧ R₂.rel x y
      le_of_rel' := fun h ↦ R₁.le_of_rel h.1
      refl' := fun x ↦ ⟨R₁.rel_refl x, R₂.rel_refl x⟩
      trans' := fun h₁ h₂ ↦ ⟨R₁.rel_trans h₁.1 h₂.1, R₂.rel_trans h₁.2 h₂.2⟩
      glb_closed' := fun hxy hzy hglb ↦
        ⟨R₁.glb_closed hxy.1 hzy hglb, R₂.glb_closed hxy.2 hzy hglb⟩ }

/-- Pointwise relation characterization for `R₁ ⊓ R₂`. -/
@[simp, grind =]
lemma inf_rel (R₁ R₂ : TransferOrder P) (x y : P) :
    (R₁ ⊓ R₂).rel x y ↔ R₁.rel x y ∧ R₂.rel x y := Iff.rfl

/-- Arbitrary infimum of a set of transfer orders, intersecting with `≤` so `sInf ∅ = ⊤`. -/
instance instInfSet : InfSet (TransferOrder P) where
  sInf S :=
    { rel := fun x y ↦ x ≤ y ∧ ∀ R ∈ S, R.rel x y
      le_of_rel' := fun h ↦ h.1
      refl' := fun x ↦ ⟨le_rfl, fun R _ ↦ R.rel_refl x⟩
      trans' := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun R hR ↦ R.rel_trans (h₁.2 R hR) (h₂.2 R hR)⟩
      glb_closed' := fun hxy hzy hglb ↦
        ⟨hglb.1 (Set.mem_insert_of_mem _ rfl), fun R hR ↦ R.glb_closed (hxy.2 R hR) hzy hglb⟩ }

/-- Pointwise relation characterization for `sInf S`. -/
@[simp, grind =]
lemma sInf_rel (S : Set (TransferOrder P)) (x y : P) :
    (sInf S).rel x y ↔ x ≤ y ∧ ∀ R ∈ S, R.rel x y := Iff.rfl

/-- On a nonempty family of transfer orders, `sInf S` is pure pointwise intersection. -/
lemma sInf_rel_of_nonempty {S : Set (TransferOrder P)} (hS : S.Nonempty) (x y : P) :
    (sInf S).rel x y ↔ ∀ R ∈ S, R.rel x y :=
  ⟨fun h ↦ h.2, fun h ↦ let ⟨R, hR⟩ := hS; ⟨R.le_of_rel (h R hR), h⟩⟩

/-- Complete lattice (and bounded order) structure on `TransferOrder P`. -/
instance instCompleteLattice : CompleteLattice (TransferOrder P) where
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top R _ _ h := R.le_of_rel h
  bot := ⊥
  bot_le R _ _ h := h ▸ R.rel_refl _
  __ := completeLatticeOfInf (TransferOrder P) fun S ↦
    ⟨fun R hR _ _ h ↦ (sInf_rel S _ _).mp h |>.2 R hR,
      fun B hB _ _ h ↦ (sInf_rel S _ _).mpr ⟨B.le_of_rel h, fun _ hR ↦ hB hR h⟩⟩

/-- Definitional characterization of `sSup S` on `TransferOrder P` as `sInf (upperBounds S)`. -/
lemma sSup_def (S : Set (TransferOrder P)) :
    sSup S = sInf (upperBounds S) := rfl

/-- Definitional characterization of `R₁ ⊔ R₂` on `TransferOrder P` as the infimum of upper
bounds. -/
lemma sup_def (R₁ R₂ : TransferOrder P) :
    R₁ ⊔ R₂ = sInf {R : TransferOrder P | R₁ ≤ R ∧ R₂ ≤ R} := rfl

/-- Pointwise relation characterization for `⨅ i, f i`. -/
@[simp, grind =]
lemma iInf_rel {ι : Sort*} (f : ι → TransferOrder P) (x y : P) :
    (⨅ i, f i).rel x y ↔ x ≤ y ∧ ∀ i, (f i).rel x y := by
  simp [iInf]

/-- Pointwise relation characterization for `sSup S` via upper bounds. -/
lemma sSup_rel (S : Set (TransferOrder P)) (x y : P) :
    (sSup S).rel x y ↔ ∀ R : TransferOrder P, (∀ R' ∈ S, R' ≤ R) → R.rel x y := by
  have hne : (upperBounds S).Nonempty := ⟨⊤, fun _ _ ↦ le_top⟩
  rw [sSup_def, sInf_rel_of_nonempty hne]
  rfl

/-- Pointwise relation characterization for `R₁ ⊔ R₂` via upper bounds. -/
lemma sup_rel (R₁ R₂ : TransferOrder P) (x y : P) :
    (R₁ ⊔ R₂).rel x y ↔ ∀ R : TransferOrder P, R₁ ≤ R → R₂ ≤ R → R.rel x y := by
  have hne : {R : TransferOrder P | R₁ ≤ R ∧ R₂ ≤ R}.Nonempty := ⟨⊤, le_top, le_top⟩
  rw [sup_def, sInf_rel_of_nonempty hne]
  simp

end CompleteLattice

end TransferOrder

section PullbackCorrespondence

open CategoryTheory

/-- In the preorder category associated to a preorder `P`, a commuting square is a pullback square
if and only if its top-left vertex is a greatest lower bound of the two middle vertices. -/
theorem isPullback_iff_isGLB {P : Type u} [Preorder P] {w x z y : P}
    {fst : w ⟶ x} {snd : w ⟶ z} {f : x ⟶ y} {g : z ⟶ y} :
    IsPullback fst snd f g ↔ IsGLB {x, z} w := by
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, fun h ↦ ?_⟩
  · rcases hu with rfl | rfl
    · exact fst.le
    · exact snd.le
  · exact (h.lift (homOfLE (hu (Set.mem_insert _ _)))
      (homOfLE (hu (Set.mem_insert_of_mem _ rfl))) (Subsingleton.elim _ _)).le
  · refine ⟨⟨Subsingleton.elim _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk (Subsingleton.elim _ _)
      (fun s ↦ homOfLE (h.2 fun u hu ↦ ?_)) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩⟩
    rcases hu with rfl | rfl
    · exact s.fst.le
    · exact s.snd.le

namespace TransferOrder

variable {P : Type u} [PartialOrder P]

/-- Monotone embedding sending a transfer order `R` on `P` to the corresponding morphism property on
the preorder category `P`. -/
def toMorphismProperty : TransferOrder P →o MorphismProperty P where
  toFun R {x y} _ := R.rel x y
  monotone' _ _ h _ _ _ hf := h hf

/-- Definitional unfolding of `TransferOrder.toMorphismProperty`. -/
lemma toMorphismProperty_def (R : TransferOrder P) :
    R.toMorphismProperty = fun {x y} _ ↦ R.rel x y := rfl

/-- Evaluation of `R.toMorphismProperty` on a morphism `f : x ⟶ y`. -/
@[simp, grind =]
lemma toMorphismProperty_apply (R : TransferOrder P) {x y : P} (f : x ⟶ y) :
    R.toMorphismProperty f ↔ R.rel x y := Iff.rfl

/-- `TransferOrder.toMorphismProperty` reflects and preserves order. -/
@[simp]
lemma toMorphismProperty_le_iff {R₁ R₂ : TransferOrder P} :
    R₁.toMorphismProperty ≤ R₂.toMorphismProperty ↔ R₁ ≤ R₂ :=
  ⟨fun h _ _ hxy ↦ h (homOfLE (R₁.le_of_rel hxy)) hxy, fun h _ _ _ hf ↦ h hf⟩

/-- `TransferOrder.toMorphismProperty` is injective. -/
theorem toMorphismProperty_injective :
    Function.Injective (toMorphismProperty (P := P)) :=
  fun _ _ h ↦ le_antisymm
    (toMorphismProperty_le_iff.mp h.le) (toMorphismProperty_le_iff.mp h.ge)

/-- `R.toMorphismProperty` is multiplicative for every transfer order `R`. -/
instance instIsMultiplicativeToMorphismProperty (R : TransferOrder P) :
    R.toMorphismProperty.IsMultiplicative where
  id_mem x := R.rel_refl x
  comp_mem _ _ hf hg := R.rel_trans hf hg

/-- `R.toMorphismProperty` is stable under base change for every transfer order `R`. -/
instance instIsStableUnderBaseChangeToMorphismProperty (R : TransferOrder P) :
    R.toMorphismProperty.IsStableUnderBaseChange where
  of_isPullback {X Y Y' S} {f : X ⟶ S} {_ : Y ⟶ S} {_ : Y' ⟶ Y} {_ : Y' ⟶ X} sq hg :=
    R.glb_closed hg f.le (isPullback_iff_isGLB.mp sq)

/-- `TransferOrder.toMorphismProperty` sends `⊤` to `⊤`. -/
@[simp]
lemma toMorphismProperty_top :
    (⊤ : TransferOrder P).toMorphismProperty = ⊤ := by
  ext _ _ f
  exact ⟨fun _ ↦ trivial, fun _ ↦ f.le⟩

/-- `TransferOrder.toMorphismProperty` sends `⊥` to `MorphismProperty.isomorphisms P`. -/
@[simp]
lemma toMorphismProperty_bot :
    (⊥ : TransferOrder P).toMorphismProperty = MorphismProperty.isomorphisms P := by
  ext _ _ f
  exact (PartialOrder.isIso_iff_eq f).symm

/-- `TransferOrder.toMorphismProperty` preserves binary infima. -/
@[simp]
lemma toMorphismProperty_inf (R₁ R₂ : TransferOrder P) :
    (R₁ ⊓ R₂).toMorphismProperty = R₁.toMorphismProperty ⊓ R₂.toMorphismProperty := rfl

/-- `TransferOrder.toMorphismProperty` preserves arbitrary infima. -/
lemma toMorphismProperty_sInf (S : Set (TransferOrder P)) :
    (sInf S).toMorphismProperty = ⨅ R ∈ S, R.toMorphismProperty :=
  le_antisymm (le_iInf₂ fun R hR _ _ _ hf ↦ hf.2 R hR)
    fun _ _ f hf ↦ ⟨f.le, fun R hR ↦
      (iInf₂_le (f := fun R _ ↦ R.toMorphismProperty) R hR) f hf⟩

/-- A morphism property `W` on the preorder category `P` arises from a transfer order on `P` if
and only if `W` is multiplicative and stable under base change. -/
theorem exists_toMorphismProperty_eq_iff (W : MorphismProperty P) :
    (∃ R : TransferOrder P, R.toMorphismProperty = W) ↔
      W.IsMultiplicative ∧ W.IsStableUnderBaseChange := by
  refine ⟨?_, ?_⟩
  · rintro ⟨R, rfl⟩
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hmult, hbc⟩
    refine ⟨{
      rel := fun x y ↦ ∃ f : x ⟶ y, W f
      le_of_rel' := fun ⟨f, _⟩ ↦ f.le
      refl' := fun x ↦ ⟨𝟙 x, W.id_mem x⟩
      trans' := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨f ≫ g, W.comp_mem f g hf hg⟩
      glb_closed' := fun {x y z w} ⟨f, hf⟩ hzy hglb ↦ ?_ }, ?_⟩
    · refine ⟨homOfLE (hglb.1 (Set.mem_insert_of_mem _ rfl)), ?_⟩
      exact W.of_isPullback
        (f := homOfLE hzy) (g := f) (f' := homOfLE (hglb.1 (Set.mem_insert _ _)))
        (g' := homOfLE (hglb.1 (Set.mem_insert_of_mem _ rfl)))
        (isPullback_iff_isGLB.mpr hglb) hf
    · ext _ _ f
      exact ⟨fun ⟨g, hg⟩ ↦ Subsingleton.elim f g ▸ hg, fun hf ↦ ⟨f, hf⟩⟩

end TransferOrder

end PullbackCorrespondence

section DownwardExtension

open CategoryTheory

namespace TransferOrder

variable {P : Type u} [PartialOrder P]

/-- Downward extension relation associated to a transfer order `R`: `z` relates to `y` if there is
an intermediate element `x` with `z ≤ x < y` and `R.rel x y`. -/
def downwardExtRel (R : TransferOrder P) (z y : P) : Prop :=
  ∃ x : P, z ≤ x ∧ x < y ∧ R.rel x y

/-- Definitional unfolding of `TransferOrder.downwardExtRel`. -/
lemma downwardExtRel_def (R : TransferOrder P) (z y : P) :
    R.downwardExtRel z y = ∃ x : P, z ≤ x ∧ x < y ∧ R.rel x y := rfl

/-- Predicate characterization of `TransferOrder.downwardExtRel`. -/
@[simp, grind =]
lemma downwardExtRel_iff (R : TransferOrder P) (z y : P) :
    R.downwardExtRel z y ↔ ∃ x : P, z ≤ x ∧ x < y ∧ R.rel x y := Iff.rfl

/-- Downward extension strictly increases in `P`: `R.downwardExtRel z y` implies `z < y`. -/
theorem downwardExtRel.lt {R : TransferOrder P} {z y : P} (h : R.downwardExtRel z y) :
    z < y := by
  obtain ⟨x, hzx, hxy, _⟩ := h
  exact lt_of_le_of_lt hzx hxy

/-- `R.downwardExtRel z y` implies `z ≤ y`. -/
theorem downwardExtRel.le {R : TransferOrder P} {z y : P} (h : R.downwardExtRel z y) :
    z ≤ y :=
  h.lt.le

/-- `R.downwardExtRel` is irreflexive. -/
theorem downwardExtRel.irrefl (R : TransferOrder P) (z : P) : ¬ R.downwardExtRel z z :=
  fun h ↦ h.lt.false

/-- Monotonicity of `downwardExtRel` in the transfer order `R`. -/
theorem downwardExtRel_mono {R₁ R₂ : TransferOrder P} (h : R₁ ≤ R₂) {z y : P}
    (hzy : R₁.downwardExtRel z y) : R₂.downwardExtRel z y := by
  obtain ⟨x, hzx, hxy, hr⟩ := hzy
  exact ⟨x, hzx, hxy, h hr⟩

/-- The discrete transfer order `⊥` has empty downward extension relation. -/
lemma downwardExtRel_bot (z y : P) : ¬ (⊥ : TransferOrder P).downwardExtRel z y := by
  rintro ⟨x, _, hxy, rfl⟩
  exact hxy.false

/-- The downward extension relation of `⊤ : TransferOrder P` is strict order `<`. -/
lemma downwardExtRel_top (z y : P) : (⊤ : TransferOrder P).downwardExtRel z y ↔ z < y :=
  ⟨downwardExtRel.lt, fun hzy ↦ ⟨z, le_rfl, hzy, hzy.le⟩⟩

/-- The downward extension morphism property on the preorder category `P` associated to a transfer
order `R`. -/
def downwardExt (R : TransferOrder P) : MorphismProperty P :=
  fun {z y} _ ↦ R.downwardExtRel z y

/-- Definitional unfolding of `TransferOrder.downwardExt`. -/
lemma downwardExt_def (R : TransferOrder P) :
    R.downwardExt = fun {z y} _ ↦ R.downwardExtRel z y := rfl

/-- Evaluation of `R.downwardExt` on a morphism `f : z ⟶ y`. -/
@[simp, grind =]
lemma downwardExt_iff (R : TransferOrder P) {z y : P} (f : z ⟶ y) :
    R.downwardExt f ↔ R.downwardExtRel z y := Iff.rfl

/-- Monotonicity of `downwardExt` in the transfer order `R`. -/
theorem downwardExt_mono {R₁ R₂ : TransferOrder P} (h : R₁ ≤ R₂) :
    R₁.downwardExt ≤ R₂.downwardExt :=
  fun _ _ _ hf ↦ downwardExtRel_mono h hf

end TransferOrder

end DownwardExtension

section FinThreeWitnesses

namespace TransferOrder

/-- Proper intermediate transfer order on `Fin 3` generated by the single arrow `0 → 1`. -/
def finThreeZeroOne : TransferOrder (Fin 3) :=
  mkOfInf (fun x y : Fin 3 ↦ x = y ∨ x = 0 ∧ y = 1)
    (by
      rintro x y (rfl | ⟨rfl, rfl⟩)
      · exact le_rfl
      · decide)
    (fun x ↦ Or.inl rfl)
    (by
      rintro x y z (rfl | ⟨rfl, rfl⟩) h₂
      · exact h₂
      · rcases h₂ with rfl | ⟨h0, _⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · contradiction)
    (by
      rintro x y z (rfl | ⟨rfl, rfl⟩) hzy
      · rw [inf_of_le_right hzy]; exact Or.inl rfl
      · have hz : z = 0 ∨ z = 1 := by omega
        rcases hz with rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inr ⟨by decide, rfl⟩)

/-- Pointwise relation characterization for `finThreeZeroOne`. -/
@[simp, grind =]
lemma finThreeZeroOne_rel (x y : Fin 3) :
    finThreeZeroOne.rel x y ↔ x = y ∨ x = 0 ∧ y = 1 := Iff.rfl

/-- `⊥ < finThreeZeroOne` on `Fin 3`. -/
theorem bot_lt_finThreeZeroOne : (⊥ : TransferOrder (Fin 3)) < finThreeZeroOne :=
  lt_of_le_of_ne bot_le fun h ↦ by
    have h01 : (⊥ : TransferOrder (Fin 3)).rel 0 1 := h ▸ Or.inr ⟨rfl, rfl⟩
    simp at h01

/-- `finThreeZeroOne < ⊤` on `Fin 3`. -/
theorem finThreeZeroOne_lt_top : finThreeZeroOne < (⊤ : TransferOrder (Fin 3)) :=
  lt_of_le_of_ne le_top fun h ↦ by
    have h12 : finThreeZeroOne.rel 1 2 := h.symm ▸ (by decide : (1 : Fin 3) ≤ 2)
    simp at h12

/-- `⊥ ≠ ⊤` in `TransferOrder (Fin 3)`. -/
theorem bot_ne_top_finThree : (⊥ : TransferOrder (Fin 3)) ≠ (⊤ : TransferOrder (Fin 3)) :=
  (bot_lt_finThreeZeroOne.trans finThreeZeroOne_lt_top).ne

/-- `TransferOrder (Fin 3)` is nontrivial. -/
instance instNontrivialFinThree : Nontrivial (TransferOrder (Fin 3)) :=
  ⟨⟨⊥, ⊤, bot_ne_top_finThree⟩⟩

end TransferOrder

end FinThreeWitnesses

end Order
