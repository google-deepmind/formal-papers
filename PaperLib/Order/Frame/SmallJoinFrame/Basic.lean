module

public import Mathlib.Logic.Small.Defs
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.CompleteLattice

import Mathlib.Logic.Small.Basic

/-!
# Predicative Small-Join Frames and Frame Homomorphisms

Universe-polymorphic frames whose join operation is restricted to families indexed by types in a
specified universe `Type w`, without assuming arbitrary subset joins (`sSup : Set L → L`). When
`L : Type (u + 1)` and `w = u`, this models the large and locally small frames of predicative
locale theory.

## Main definitions

* `PaperLib.Order.Fam`, `PaperLib.Order.Fam.reindex`, `PaperLib.Order.Fam.map`:
  `Type w`-indexed families `(I : Type w) × (I → A)` on a type `A`.
* `PaperLib.Order.IsEmbedding`: proposition-valued fiber characterization of embeddings.
* `PaperLib.Order.FamSup`: typeclass providing `famSup : {I : Type w} → (I → L) → L`.
* `PaperLib.Order.SmallJoinFrame`, `PaperLib.Order.SmallJoinFrame.ofMinimalAxioms`: bounded
  lattice with all `Type w`-indexed joins over which binary meets distribute, plus a minimal-axiom
  constructor recovering `⊥` and `⊔` from empty and binary joins.
* `PaperLib.Order.SmallJoinFrame.ofFrame`, `PaperLib.Order.SmallJoinFrame.instULift`: bridges from
  Mathlib's `Order.Frame` and universe lifting along `ULift`.
* `PaperLib.Order.SmallFrameHom`: morphisms preserving `⊤`, `⊓`, and `Type w`-indexed joins.
* `PaperLib.Order.SmallSubsetOrUniv`: concrete nontrivial `SmallJoinFrame.{u + 1, u}` separating
  small-join frames from complete frames.

## Main results

* `PaperLib.Order.isEmbedding_iff_injective`: equivalence between fiber subsingleton embeddings and
  `Function.Injective`.
* `PaperLib.Order.SmallJoinFrame.bot_eq_famSup`, `PaperLib.Order.SmallJoinFrame.sup_eq_famSup`,
  `PaperLib.Order.SmallJoinFrame.inf_sup_left`, `PaperLib.Order.SmallJoinFrame.famSup_comm`,
  `PaperLib.Order.SmallJoinFrame.famSup_sigma`: small-join calculus and finite distributivity.
* `PaperLib.Order.SmallSubsetOrUniv.not_distrib_lub_smallSubsetOrUniv`: `Type (u + 1)`-indexed
  least upper bounds in `SmallSubsetOrUniv` violate distributivity.

## References

* G. Sambin, *Some points in formal topology*, Theoretical Computer Science **305** (2003),
  347–408, DOI `10.1016/s0304-3975(02)00704-1`.
* J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel (2011), DOI `10.1007/978-3-0348-0154-6`, ISBN `978-3-0348-0153-9`.
* S. Vickers, *Topology via Logic*, Cambridge University Press (1989), ISBN `0-521-57651-2`.
* Igor Arrieta, Martín Hötzel Escardó, Ayberk Tosun, *The Patch Topology in Univalent
  Foundations*, arXiv:2402.03134 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v v' v₁ v₂ v₃ w

namespace PaperLib

namespace Order

section Families

/-- A `Type w`-indexed family on a type `A : Type v`. -/
abbrev Fam (A : Type v) : Type (max v (w + 1)) :=
  Σ I : Type w, I → A

/-- Reindex a family along a map between index types. -/
@[expose]
def Fam.reindex {A : Type v} (f : Fam.{v, w} A) {J : Type w} (g : J → f.1) : Fam.{v, w} A :=
  ⟨J, f.2 ∘ g⟩

@[simp, grind =]
lemma Fam.reindex_fst {A : Type v} (f : Fam.{v, w} A) {J : Type w} (g : J → f.1) :
    (f.reindex g).1 = J :=
  rfl

@[simp, grind =]
lemma Fam.reindex_snd {A : Type v} (f : Fam.{v, w} A) {J : Type w} (g : J → f.1) (j : J) :
    (f.reindex g).2 j = f.2 (g j) :=
  rfl

/-- Map a family along a function `h : A → B`. -/
@[expose]
def Fam.map {A : Type v₁} {B : Type v₂} (h : A → B) (f : Fam.{v₁, w} A) : Fam.{v₂, w} B :=
  ⟨f.1, h ∘ f.2⟩

@[simp, grind =]
lemma Fam.map_fst {A : Type v₁} {B : Type v₂} (h : A → B) (f : Fam.{v₁, w} A) :
    (f.map h).1 = f.1 :=
  rfl

@[simp, grind =]
lemma Fam.map_snd {A : Type v₁} {B : Type v₂} (h : A → B) (f : Fam.{v₁, w} A) (i : f.1) :
    (f.map h).2 i = h (f.2 i) :=
  rfl

/-- A function `f : X → Y` is an embedding if every fiber `{x : X // f x = y}` is a
subsingleton. -/
@[expose]
def IsEmbedding {X : Type v₁} {Y : Type v₂} (f : X → Y) : Prop :=
  ∀ y : Y, Subsingleton {x : X // f x = y}

/-- A function between Lean types is an embedding if and only if it is injective. -/
@[simp, grind =]
theorem isEmbedding_iff_injective {X : Type v₁} {Y : Type v₂} {f : X → Y} :
    IsEmbedding f ↔ Function.Injective f := by
  refine ⟨fun h x₁ x₂ hfx ↦ ?_, fun h y ↦ ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ?_⟩⟩
  · have hsub : Subsingleton {x : X // f x = f x₂} := h (f x₂)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x₁, hfx⟩ : {x : X // f x = f x₂}) ⟨x₂, rfl⟩)
  · exact Subtype.ext (h (hx₁.trans hx₂.symm))

end Families

section SmallJoinFrameClass

/-- Typeclass equipping `L : Type v` with a join operation on `Type w`-indexed families. -/
@[univ_out_params v, pp_with_univ]
class FamSup (L : Type v) where
  /-- Join of a `Type w`-indexed family in `L`. -/
  famSup : {I : Type w} → (I → L) → L

export FamSup (famSup)

/-- A predicative `Type w`-join frame on `L : Type v`: a bounded lattice equipped with joins of
all `Type w`-indexed families over which binary meets distribute. -/
@[univ_out_params v, pp_with_univ]
class SmallJoinFrame (L : Type v) extends FamSup.{v, w} L where
  /-- The underlying lattice structure. -/
  [toLattice : Lattice L]
  /-- The underlying bounded order structure. -/
  [toBoundedOrder : BoundedOrder L]
  /-- Every term of a `Type w`-indexed family lies below its `famSup`. -/
  le_famSup' : ∀ {I : Type w} (f : I → L) (i : I), f i ≤ famSup f
  /-- Any upper bound of a `Type w`-indexed family lies above its `famSup`. -/
  famSup_le' : ∀ {I : Type w} (f : I → L) (a : L), (∀ i, f i ≤ a) → famSup f ≤ a
  /-- Binary meets distribute over `Type w`-indexed joins. -/
  inf_famSup_eq' : ∀ {I : Type w} (a : L) (f : I → L), a ⊓ famSup f = famSup (fun i ↦ a ⊓ f i)

end SmallJoinFrameClass

end Order

attribute [instance_reducible, scoped instance] Order.SmallJoinFrame.toLattice
  Order.SmallJoinFrame.toBoundedOrder

namespace Order

section SmallJoinFrameClass

/-- Construct a `SmallJoinFrame.{v, w}` from a `SemilatticeInf`, `OrderTop`, and `FamSup.{v, w}`
satisfying the small-join universal property and distributivity, defining `⊥` via `PEmpty` and
`⊔` via `ULift Bool`. -/
@[expose, instance_reducible]
def SmallJoinFrame.ofMinimalAxioms (L : Type v) [SemilatticeInf L] [OrderTop L] [FamSup.{v, w} L]
    (h_le : ∀ {I : Type w} (f : I → L) (i : I), f i ≤ famSup f)
    (h_ub : ∀ {I : Type w} (f : I → L) (a : L), (∀ i, f i ≤ a) → famSup f ≤ a)
    (h_dist : ∀ {I : Type w} (a : L) (f : I → L), a ⊓ famSup f = famSup (fun i ↦ a ⊓ f i)) :
    SmallJoinFrame.{v, w} L :=
  let instLat : Lattice L :=
    { (inferInstance : SemilatticeInf L) with
      sup := fun a b ↦ famSup (fun c : ULift.{w} Bool ↦ if c.down then a else b)
      le_sup_left := fun a b ↦ h_le (fun c : ULift.{w} Bool ↦ if c.down then a else b) ⟨true⟩
      le_sup_right := fun a b ↦ h_le (fun c : ULift.{w} Bool ↦ if c.down then a else b) ⟨false⟩
      sup_le := fun a b c ha hb ↦ h_ub _ c fun ⟨d⟩ ↦ by cases d <;> assumption }
  let instBdd : BoundedOrder L :=
    { (inferInstance : OrderTop L) with
      bot := famSup (PEmpty.elim : PEmpty.{w + 1} → L)
      bot_le := fun a ↦ h_ub _ a fun i ↦ i.elim }
  { toLattice := instLat
    toBoundedOrder := instBdd
    le_famSup' := h_le
    famSup_le' := h_ub
    inf_famSup_eq' := h_dist }

end SmallJoinFrameClass

namespace SmallJoinFrame

section BasicAPI

variable {L : Type v} [SmallJoinFrame.{v, w} L]

/-- Every member `f i` lies below `famSup f`. -/
theorem le_famSup {I : Type w} (f : I → L) (i : I) : f i ≤ famSup f :=
  SmallJoinFrame.le_famSup' f i

/-- If `∀ i, f i ≤ a`, then `famSup f ≤ a`. -/
theorem famSup_le {I : Type w} (f : I → L) {a : L} (h : ∀ i, f i ≤ a) : famSup f ≤ a :=
  SmallJoinFrame.famSup_le' f a h

/-- Characterization of `famSup f ≤ a`. -/
@[grind =]
theorem famSup_le_iff {I : Type w} (f : I → L) {a : L} : famSup f ≤ a ↔ ∀ i, f i ≤ a :=
  ⟨fun h i ↦ (le_famSup f i).trans h, famSup_le f⟩

/-- Lower bound characterization of `a ≤ famSup f` when `a` lies below some `f i`. -/
theorem le_famSup_of_le {I : Type w} (f : I → L) (i : I) {a : L} (h : a ≤ f i) : a ≤ famSup f :=
  h.trans (le_famSup f i)

/-- `famSup f` is the least upper bound of `Set.range f`. -/
theorem isLUB_famSup {I : Type w} (f : I → L) : IsLUB (Set.range f) (famSup f) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact le_famSup f i,
   fun _ hb ↦ famSup_le f fun i ↦ hb ⟨i, rfl⟩⟩

/-- Uniqueness of `famSup f` as the least upper bound of `Set.range f`. -/
theorem famSup_eq_of_isLUB {I : Type w} {f : I → L} {a : L} (ha : IsLUB (Set.range f) a) :
    famSup f = a :=
  (isLUB_famSup f).unique ha

/-- Monotonicity of `famSup` in the indexed family. -/
theorem famSup_mono {I : Type w} {f g : I → L} (h : ∀ i, f i ≤ g i) : famSup f ≤ famSup g :=
  famSup_le f fun i ↦ le_famSup_of_le g i (h i)

/-- Reindexing `famSup` along a map whose image covers all indices. -/
theorem famSup_comp_le {I J : Type w} (f : I → L) (g : J → I) :
    famSup (f ∘ g) ≤ famSup f :=
  famSup_le (f ∘ g) fun j ↦ le_famSup f (g j)

/-- Reindexing `famSup` along a surjective map preserves `famSup`. -/
theorem famSup_comp_of_surjective {I J : Type w} (f : I → L) {g : J → I}
    (hg : Function.Surjective g) : famSup (f ∘ g) = famSup f := by
  refine le_antisymm (famSup_comp_le f g) (famSup_le f fun i ↦ ?_)
  obtain ⟨j, rfl⟩ := hg i
  exact le_famSup (f ∘ g) j

/-- Reindexing `famSup` along an equivalence preserves `famSup`. -/
theorem famSup_equiv {I J : Type w} (e : J ≃ I) (f : I → L) :
    famSup (f ∘ e) = famSup f :=
  famSup_comp_of_surjective f e.surjective

/-- Left distributivity of binary meets over `famSup`. -/
theorem inf_famSup_eq {I : Type w} (a : L) (f : I → L) :
    a ⊓ famSup f = famSup (fun i ↦ a ⊓ f i) :=
  SmallJoinFrame.inf_famSup_eq' a f

/-- Right distributivity of binary meets over `famSup`. -/
theorem famSup_inf_eq {I : Type w} (f : I → L) (a : L) :
    famSup f ⊓ a = famSup (fun i ↦ f i ⊓ a) := by
  rw [inf_comm, inf_famSup_eq]
  congr 1
  ext i
  exact inf_comm a (f i)

/-- The bottom element equals the empty join `famSup PEmpty.elim`. -/
theorem bot_eq_famSup : (⊥ : L) = famSup (PEmpty.elim : PEmpty.{w + 1} → L) :=
  le_antisymm bot_le (famSup_le _ fun i ↦ i.elim)

/-- Any join over an empty `Type w` index equals `⊥`. -/
@[simp]
theorem famSup_of_isEmpty {I : Type w} [IsEmpty I] (f : I → L) : famSup f = ⊥ :=
  le_antisymm (famSup_le f fun i ↦ (IsEmpty.false i).elim) bot_le

/-- Binary join equals the `ULift Bool`-indexed `famSup`. -/
theorem sup_eq_famSup (a b : L) :
    a ⊔ b = famSup (fun c : ULift.{w} Bool ↦ if c.down then a else b) :=
  le_antisymm
    (sup_le
      (le_famSup (fun c : ULift.{w} Bool ↦ if c.down then a else b) ⟨true⟩)
      (le_famSup (fun c : ULift.{w} Bool ↦ if c.down then a else b) ⟨false⟩))
    (famSup_le _ fun ⟨c⟩ ↦ by cases c <;> simp [le_sup_left, le_sup_right])

/-- Join of a constant family over a nonempty index type. -/
@[simp]
theorem famSup_const {I : Type w} [Nonempty I] (a : L) : famSup (fun _ : I ↦ a) = a :=
  le_antisymm (famSup_le _ fun _ ↦ le_rfl) (le_famSup (fun _ : I ↦ a) (Classical.arbitrary I))

/-- Join over a singleton / `Unique` index type. -/
@[simp]
theorem famSup_unique {I : Type w} [Unique I] (f : I → L) : famSup f = f default :=
  le_antisymm (famSup_le f fun i ↦ by rw [Unique.eq_default i]) (le_famSup f default)

/-- Commutativity of nested `Type w`-indexed `famSup`. -/
theorem famSup_comm {I J : Type w} (f : I → J → L) :
    famSup (fun i ↦ famSup (f i)) = famSup (fun j ↦ famSup (fun i ↦ f i j)) := by
  refine le_antisymm ?_ ?_
  · exact famSup_le _ fun i ↦ famSup_le _ fun j ↦ le_famSup_of_le _ j (le_famSup (f · j) i)
  · exact famSup_le _ fun j ↦ famSup_le _ fun i ↦ le_famSup_of_le _ i (le_famSup (f i) j)

/-- Flattening a nested `famSup` into a `Sigma`-indexed `famSup`. -/
theorem famSup_sigma {I : Type w} {J : I → Type w} (f : (i : I) → J i → L) :
    famSup (fun i ↦ famSup (f i)) = famSup (fun p : Σ i : I, J i ↦ f p.1 p.2) := by
  refine le_antisymm ?_ ?_
  · exact famSup_le _ fun i ↦ famSup_le _ fun j ↦ le_famSup (fun p : Σ i, J i ↦ f p.1 p.2) ⟨i, j⟩
  · exact famSup_le _ fun p ↦ le_famSup_of_le _ p.1 (le_famSup (f p.1) p.2)

/-- Binary distributivity `a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)` in any `SmallJoinFrame`. -/
theorem inf_sup_left (a b c : L) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  rw [sup_eq_famSup b c, inf_famSup_eq, sup_eq_famSup (a ⊓ b) (a ⊓ c)]
  congr 1
  ext ⟨d⟩
  cases d <;> rfl

/-- Right binary distributivity `(a ⊔ b) ⊓ c = (a ⊓ c) ⊔ (b ⊓ c)` in any `SmallJoinFrame`. -/
theorem inf_sup_right (a b c : L) : (a ⊔ b) ⊓ c = (a ⊓ c) ⊔ (b ⊓ c) := by
  rw [inf_comm, inf_sup_left, inf_comm c a, inf_comm c b]

/-- Dual binary distributivity `a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)` in any `SmallJoinFrame`. -/
theorem sup_inf_left (a b c : L) : a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  rw [inf_sup_right, inf_sup_left, inf_sup_left, inf_idem]
  refine le_antisymm
    (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
    (sup_le (sup_le le_sup_left (inf_le_left.trans le_sup_left))
      (sup_le (inf_le_right.trans le_sup_left) le_sup_right))

/-- View a `SmallJoinFrame` as a `DistribLattice` without creating a global typeclass diamond
with `Order.Frame`. -/
@[expose, instance_reducible]
def toDistribLattice : DistribLattice L where
  __ := (inferInstance : Lattice L)
  le_sup_inf a b c := (sup_inf_left a b c).ge

/-- Distributivity of `famSup` over binary joins of two families. -/
theorem famSup_sup {I : Type w} (f g : I → L) :
    famSup (fun i ↦ f i ⊔ g i) = famSup f ⊔ famSup g :=
  le_antisymm
    (famSup_le _ fun i ↦ sup_le ((le_famSup f i).trans le_sup_left)
      ((le_famSup g i).trans le_sup_right))
    (sup_le (famSup_le _ fun i ↦ le_famSup_of_le _ i le_sup_left)
      (famSup_le _ fun i ↦ le_famSup_of_le _ i le_sup_right))

/-- Distributivity of `famSup` over binary `⊔` on the left. -/
theorem sup_famSup_eq {I : Type w} [Nonempty I] (a : L) (f : I → L) :
    a ⊔ famSup f = famSup (fun i ↦ a ⊔ f i) := by
  conv_lhs => rw [← famSup_const (I := I) a]
  exact (famSup_sup (fun _ ↦ a) f).symm

/-- Any Mathlib `Order.Frame L` gives a `SmallJoinFrame.{v, w} L` via `iSup`. -/
@[expose, instance_reducible]
def ofFrame (L : Type v) [_root_.Order.Frame L] : SmallJoinFrame.{v, w} L where
  toLattice := inferInstance
  toBoundedOrder := inferInstance
  famSup f := ⨆ i, f i
  le_famSup' f i := le_iSup f i
  famSup_le' _ _ h := iSup_le h
  inf_famSup_eq' a f := inf_iSup_eq a f

@[simp]
lemma famSup_of_frame {L : Type v} [_root_.Order.Frame L] {I : Type w} (f : I → L) :
    (@famSup L (@SmallJoinFrame.toFamSup L (ofFrame.{v, w} L)) I f) = ⨆ i, f i :=
  rfl

/-- Universe-lifting of a `SmallJoinFrame` along `ULift`. -/
instance instULift : SmallJoinFrame.{max v v', w} (ULift.{v'} L) :=
  let instLat : Lattice (ULift.{v'} L) :=
    { le := fun a b ↦ a.down ≤ b.down
      lt := fun a b ↦ a.down < b.down
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ ↦ le_trans
      lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
      le_antisymm := fun _ _ h₁ h₂ ↦ ULift.ext (le_antisymm h₁ h₂)
      sup := fun a b ↦ ⟨a.down ⊔ b.down⟩
      le_sup_left := fun _ _ ↦ le_sup_left
      le_sup_right := fun _ _ ↦ le_sup_right
      sup_le := fun _ _ _ ↦ sup_le
      inf := fun a b ↦ ⟨a.down ⊓ b.down⟩
      inf_le_left := fun _ _ ↦ inf_le_left
      inf_le_right := fun _ _ ↦ inf_le_right
      le_inf := fun _ _ _ ↦ le_inf }
  let instBdd : BoundedOrder (ULift.{v'} L) :=
    { top := ⟨⊤⟩
      le_top := fun _ ↦ le_top
      bot := ⟨⊥⟩
      bot_le := fun _ ↦ bot_le }
  { toLattice := instLat
    toBoundedOrder := instBdd
    famSup := fun f ↦ ⟨famSup (fun i ↦ (f i).down)⟩
    le_famSup' := fun f i ↦ le_famSup (fun i ↦ (f i).down) i
    famSup_le' := fun f _ h ↦ famSup_le (fun i ↦ (f i).down) h
    inf_famSup_eq' := fun a f ↦ ULift.ext (inf_famSup_eq a.down (fun i ↦ (f i).down)) }

@[simp]
lemma ulift_famSup {I : Type w} (f : I → ULift.{v'} L) :
    (famSup f : ULift.{v'} L) = ⟨famSup (fun i ↦ (f i).down)⟩ :=
  rfl

lemma ulift_down_le_iff {a b : ULift.{v'} L} : a ≤ b ↔ a.down ≤ b.down :=
  Iff.rfl

@[simp]
lemma ulift_top : (⊤ : ULift.{v'} L).down = ⊤ :=
  rfl

@[simp]
lemma ulift_bot : (⊥ : ULift.{v'} L).down = ⊥ :=
  rfl

@[simp]
lemma ulift_inf (a b : ULift.{v'} L) : (a ⊓ b).down = a.down ⊓ b.down :=
  rfl

@[simp]
lemma ulift_sup (a b : ULift.{v'} L) : (a ⊔ b).down = a.down ⊔ b.down :=
  rfl

end BasicAPI

end SmallJoinFrame

section SmallFrameHom

/-- A morphism of `SmallJoinFrame`s: preserves `⊤`, `⊓`, and `Type w`-indexed joins `famSup`. -/
structure SmallFrameHom (K : Type v₁) (L : Type v₂)
    [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L] where
  /-- The underlying function of a small-join frame homomorphism. -/
  toFun : K → L
  /-- Preservation of the top element. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of binary meets. -/
  map_inf' (a b : K) : toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of `Type w`-indexed joins. -/
  map_famSup' {I : Type w} (f : I → K) : toFun (famSup f) = famSup (fun i ↦ toFun (f i))

namespace SmallFrameHom

variable {K : Type v₁} {L : Type v₂} {M : Type v₃}
  [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L] [SmallJoinFrame.{v₃, w} M]

instance instFunLike : FunLike (SmallFrameHom.{v₁, v₂, w} K L) K L where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
lemma toFun_eq_coe (f : SmallFrameHom.{v₁, v₂, w} K L) : f.toFun = f :=
  rfl

@[simp, norm_cast]
lemma coe_mk (f : K → L) (ht hi hs) :
    ⇑(mk f ht hi hs : SmallFrameHom.{v₁, v₂, w} K L) = f :=
  rfl

/-- Extensionality for `SmallFrameHom`. -/
@[ext]
theorem ext {f g : SmallFrameHom.{v₁, v₂, w} K L} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Preservation of `⊤` by a `SmallFrameHom`. -/
@[simp]
theorem map_top (f : SmallFrameHom.{v₁, v₂, w} K L) : f ⊤ = ⊤ :=
  f.map_top'

/-- Preservation of binary meets by a `SmallFrameHom`. -/
@[simp]
theorem map_inf (f : SmallFrameHom.{v₁, v₂, w} K L) (a b : K) : f (a ⊓ b) = f a ⊓ f b :=
  f.map_inf' a b

/-- Preservation of `Type w`-indexed joins by a `SmallFrameHom`. -/
@[simp]
theorem map_famSup (f : SmallFrameHom.{v₁, v₂, w} K L) {I : Type w} (g : I → K) :
    f (famSup g) = famSup (fun i ↦ f (g i)) :=
  f.map_famSup' g

/-- Preservation of `⊥` by a `SmallFrameHom`. -/
@[simp]
theorem map_bot (f : SmallFrameHom.{v₁, v₂, w} K L) : f ⊥ = ⊥ := by
  rw [SmallJoinFrame.bot_eq_famSup.{v₁, w}, f.map_famSup, SmallJoinFrame.famSup_of_isEmpty]

/-- Preservation of binary joins by a `SmallFrameHom`. -/
@[simp]
theorem map_sup (f : SmallFrameHom.{v₁, v₂, w} K L) (a b : K) : f (a ⊔ b) = f a ⊔ f b := by
  rw [SmallJoinFrame.sup_eq_famSup.{v₁, w}, f.map_famSup, SmallJoinFrame.sup_eq_famSup.{v₂, w}]
  congr 1
  ext ⟨c⟩
  cases c <;> rfl

/-- Every `SmallFrameHom` is monotone. -/
theorem monotone (f : SmallFrameHom.{v₁, v₂, w} K L) : Monotone f := by
  intro a b hab
  have hinf : f (a ⊓ b) = f a := by rw [inf_eq_left.mpr hab]
  rw [← hinf, f.map_inf]
  exact inf_le_right

/-- Identity small-join frame homomorphism. -/
@[expose]
protected def id (A : Type v₁) [SmallJoinFrame.{v₁, w} A] : SmallFrameHom.{v₁, v₁, w} A A where
  toFun := id
  map_top' := rfl
  map_inf' _ _ := rfl
  map_famSup' _ := rfl

@[simp, norm_cast]
lemma coe_id (A : Type v₁) [SmallJoinFrame.{v₁, w} A] :
    ⇑(SmallFrameHom.id A : SmallFrameHom.{v₁, v₁, w} A A) = id :=
  rfl

@[simp]
lemma id_apply (A : Type v₁) [SmallJoinFrame.{v₁, w} A] (a : A) :
    (SmallFrameHom.id A : SmallFrameHom.{v₁, v₁, w} A A) a = a :=
  rfl

/-- Composition of small-join frame homomorphisms. -/
@[expose]
def comp (g : SmallFrameHom.{v₂, v₃, w} L M) (f : SmallFrameHom.{v₁, v₂, w} K L) :
    SmallFrameHom.{v₁, v₃, w} K M where
  toFun := g ∘ f
  map_top' := by simp
  map_inf' _ _ := by simp
  map_famSup' _ := by simp

@[simp]
lemma coe_comp (g : SmallFrameHom.{v₂, v₃, w} L M) (f : SmallFrameHom.{v₁, v₂, w} K L) :
    ⇑(g.comp f) = g ∘ f :=
  rfl

@[simp]
lemma comp_apply (g : SmallFrameHom.{v₂, v₃, w} L M) (f : SmallFrameHom.{v₁, v₂, w} K L)
    (a : K) : g.comp f a = g (f a) :=
  rfl

@[simp]
lemma comp_id (f : SmallFrameHom.{v₁, v₂, w} K L) :
    f.comp (SmallFrameHom.id K) = f :=
  ext fun _ ↦ rfl

@[simp]
lemma id_comp (f : SmallFrameHom.{v₁, v₂, w} K L) :
    (SmallFrameHom.id L).comp f = f :=
  ext fun _ ↦ rfl

@[simp]
lemma comp_assoc {N : Type*} [SmallJoinFrame.{_, w} N]
    (h : SmallFrameHom.{v₃, _, w} M N) (g : SmallFrameHom.{v₂, v₃, w} L M)
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- Convert a Mathlib `FrameHom` between `Order.Frame`s into a `SmallFrameHom`. -/
@[expose]
def ofFrameHom {A : Type v₁} {B : Type v₂} [_root_.Order.Frame A] [_root_.Order.Frame B]
    (f : FrameHom A B) :
    @SmallFrameHom.{v₁, v₂, w} A B
      (SmallJoinFrame.ofFrame.{v₁, w} A) (SmallJoinFrame.ofFrame.{v₂, w} B) :=
  @SmallFrameHom.mk A B
    (SmallJoinFrame.ofFrame.{v₁, w} A) (SmallJoinFrame.ofFrame.{v₂, w} B) f
    (TopHomClass.map_top f) (InfHomClass.map_inf f) fun g ↦ by
      rw [SmallJoinFrame.famSup_of_frame, SmallJoinFrame.famSup_of_frame, map_iSup]

@[simp]
lemma ofFrameHom_apply {A : Type v₁} {B : Type v₂} [_root_.Order.Frame A] [_root_.Order.Frame B]
    (f : FrameHom A B) (a : A) :
    (ofFrameHom.{v₁, v₂, w} f) a = f a :=
  rfl

/-- Lift a `SmallFrameHom` along `ULift`. -/
@[expose]
def uliftMap (f : SmallFrameHom.{v₁, v₂, w} K L) :
    SmallFrameHom.{max v₁ v', max v₂ v', w} (ULift.{v'} K) (ULift.{v'} L) where
  toFun a := ⟨f a.down⟩
  map_top' := ULift.ext f.map_top
  map_inf' _ _ := ULift.ext (f.map_inf _ _)
  map_famSup' _ := ULift.ext (f.map_famSup _)

@[simp]
lemma uliftMap_apply (f : SmallFrameHom.{v₁, v₂, w} K L) (a : ULift.{v'} K) :
    (uliftMap f : SmallFrameHom (ULift.{v'} K) (ULift.{v'} L)) a = ⟨f a.down⟩ :=
  rfl

end SmallFrameHom

end SmallFrameHom

section Witnesses

/-- Subsets of `Type u` that are either `Type u`-small or equal to `Set.univ`. This forms a
genuine nontrivial `SmallJoinFrame.{u + 1, u}` whose `Type (u + 1)`-indexed least upper bounds
fail infinite distributivity, separating `SmallJoinFrame` from Mathlib's `Order.Frame`. -/
@[expose]
def SmallSubsetOrUniv : Type (u + 1) :=
  {S : Set (Type u) // Small.{u} S ∨ S = Set.univ}

namespace SmallSubsetOrUniv

@[ext]
lemma ext {S T : SmallSubsetOrUniv.{u}} (h : S.val = T.val) : S = T :=
  Subtype.ext h

instance instPartialOrder : PartialOrder SmallSubsetOrUniv.{u} :=
  Subtype.partialOrder _

@[simp]
lemma le_iff {S T : SmallSubsetOrUniv.{u}} : S ≤ T ↔ S.val ⊆ T.val :=
  Iff.rfl

instance instSemilatticeInf : SemilatticeInf SmallSubsetOrUniv.{u} where
  inf S T := ⟨S.val ∩ T.val, by
    rcases S.property with hS | hS <;> rcases T.property with hT | hT
    · exact Or.inl (small_of_injective (f :=
      fun x : ↥(S.val ∩ T.val) ↦ (⟨x.val, x.property.1⟩ : S.val))
        fun x y h ↦ Subtype.ext (congrArg (Subtype.val : S.val → Type u) h))
    · exact Or.inl (small_of_injective (f :=
      fun x : ↥(S.val ∩ T.val) ↦ (⟨x.val, x.property.1⟩ : S.val))
        fun x y h ↦ Subtype.ext (congrArg (Subtype.val : S.val → Type u) h))
    · exact Or.inl (small_of_injective (f :=
      fun x : ↥(S.val ∩ T.val) ↦ (⟨x.val, x.property.2⟩ : T.val))
        fun x y h ↦ Subtype.ext (congrArg (Subtype.val : T.val → Type u) h))
    · exact Or.inr (by rw [hS, hT, Set.inter_self])⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

@[simp]
lemma inf_val (S T : SmallSubsetOrUniv.{u}) : (S ⊓ T).val = S.val ∩ T.val :=
  rfl

instance instOrderTop : OrderTop SmallSubsetOrUniv.{u} where
  top := ⟨Set.univ, Or.inr rfl⟩
  le_top _ := Set.subset_univ _

@[simp]
lemma top_val : (⊤ : SmallSubsetOrUniv.{u}).val = Set.univ :=
  rfl

instance instFamSup : FamSup.{u + 1, u} SmallSubsetOrUniv.{u} where
  famSup {I} f := ⟨⋃ i : I, (f i).val, by
    classical
    by_cases h : ∃ i : I, (f i).val = Set.univ
    · obtain ⟨i, hi⟩ := h
      exact Or.inr (Set.eq_univ_of_univ_subset fun x hx ↦
        Set.mem_iUnion.mpr ⟨i, by rw [hi]; exact hx⟩)
    · have : ∀ i : I, Small.{u} (f i).val := fun i ↦
        (f i).property.resolve_right fun hi ↦ h ⟨i, hi⟩
      refine Or.inl (small_of_surjective
        (f := fun p : Σ i : I, (f i).val ↦
          (⟨p.2.val, Set.mem_iUnion.mpr ⟨p.1, p.2.property⟩⟩ : ↥(⋃ i : I, (f i).val))) ?_)
      rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩⟩

@[simp]
lemma famSup_val {I : Type u} (f : I → SmallSubsetOrUniv.{u}) :
    (famSup f).val = ⋃ i : I, (f i).val :=
  rfl

instance instSmallJoinFrame : SmallJoinFrame.{u + 1, u} SmallSubsetOrUniv.{u} :=
  SmallJoinFrame.ofMinimalAxioms SmallSubsetOrUniv.{u}
    (fun f i ↦ Set.subset_iUnion (fun j ↦ (f j).val) i)
    (fun _ _ h ↦ Set.iUnion_subset h)
    (fun _ _ ↦ ext (Set.inter_iUnion _ _))

@[simp]
lemma bot_val : (⊥ : SmallSubsetOrUniv.{u}).val = ∅ := by
  rw [SmallJoinFrame.bot_eq_famSup.{u + 1, u}, famSup_val, Set.iUnion_of_empty]

instance instNontrivial : Nontrivial SmallSubsetOrUniv.{u} :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hv := congrArg Subtype.val h
    rw [bot_val, top_val] at hv
    exact Set.empty_ne_univ hv⟩⟩

/-- Separation witness: `SmallSubsetOrUniv.{u}` is a nontrivial `SmallJoinFrame.{u + 1, u}`,
yet its `Type (u + 1)`-indexed family of singletons `{α | α ≠ PUnit.{u + 1}}` has least upper
bound `⊤`, violating distributivity over `{PUnit.{u + 1}}`. -/
theorem not_distrib_lub_smallSubsetOrUniv :
    ∃ (a : SmallSubsetOrUniv.{u}) (ι : Type (u + 1)) (f : ι → SmallSubsetOrUniv.{u})
      (u : SmallSubsetOrUniv.{u}),
      IsLUB (Set.range f) u ∧ ¬ IsLUB (Set.range (fun i ↦ a ⊓ f i)) (a ⊓ u) := by
  let punitElem : Type u := PUnit.{u + 1}
  let a : SmallSubsetOrUniv.{u} := ⟨{punitElem}, Or.inl inferInstance⟩
  let ι := {α : Type u // α ≠ punitElem}
  let f : ι → SmallSubsetOrUniv.{u} := fun α ↦ ⟨{α.val}, Or.inl inferInstance⟩
  refine ⟨a, ι, f, ⊤, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact le_top
  · intro b hb
    rcases b.property with hsm | huniv
    · exfalso
      have hsub : {α : Type u | α ≠ punitElem} ⊆ b.val := fun α hα ↦
        hb ⟨⟨α, hα⟩, rfl⟩ (Set.mem_singleton α)
      have hsurj : Function.Surjective
          (fun x : PUnit.{u + 1} ⊕ b.val ↦ Sum.elim (fun _ ↦ punitElem) Subtype.val x) := by
        intro α
        by_cases hα : α = punitElem
        · exact ⟨Sum.inl PUnit.unit, hα.symm⟩
        · exact ⟨Sum.inr ⟨α, hsub hα⟩, rfl⟩
      have hsm_type : Small.{u} (Type u) := small_of_surjective hsurj
      exact not_small_type.{u, u} hsm_type
    · rw [le_iff, huniv, top_val]
  · intro hdis
    have hbot : ∀ i : ι, a ⊓ f i = ⊥ := fun i ↦ ext <| by
      rw [inf_val, bot_val, Set.eq_empty_iff_forall_notMem]
      intro x ⟨hx₁, hx₂⟩
      exact i.property ((Set.mem_singleton_iff.mp hx₂).symm.trans (Set.mem_singleton_iff.mp hx₁))
    have hle : a ⊓ (⊤ : SmallSubsetOrUniv.{u}) ≤ ⊥ := hdis.2 (by
      rintro _ ⟨i, rfl⟩
      exact (hbot i).le)
    have hmem : punitElem ∈ (⊥ : SmallSubsetOrUniv.{u}).val := hle ⟨Set.mem_singleton _, trivial⟩
    rw [bot_val] at hmem
    exact hmem

end SmallSubsetOrUniv

end Witnesses

end Order

end PaperLib
