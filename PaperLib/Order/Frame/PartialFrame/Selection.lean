module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Selection Functions and Partial Frames

Foundations of partial frames (`\mathcal{S}`-frames) parameterized by a selection function on
meet-semilattices with top (`\mathrm{InfTop}`). A selection function assigns designated subsets on
every meet-semilattice with top, closed under singletons, binary meets, existing binary joins,
designated unions of designated joins, images and range preimages along `InfTopHom`,
meet-subsemilattices, finite subsets, subsets of covers, and refinements. A partial frame is a
bounded distributive lattice in which every designated subset has a join over which binary meets
distribute (equivalently, a meet-semilattice with top satisfying these two axioms).

## Main definitions

- `PaperLib.Order.InfTopSubsemilattice`, `PaperLib.Order.InfTopSubsemilattice.subtype`,
  `PaperLib.InfTopHom.rangeSubsemilattice`, `PaperLib.InfTopHom.rangeRestrict`:
  meet-subsemilattices with top and range factorization for `InfTopHom`.
- `PaperLib.Order.SelectionFunction`, `PaperLib.Order.SelectionFunction.all`,
  `PaperLib.Order.SelectionFunction.countable`, `PaperLib.Order.SelectionFunction.cardLt`,
  `PaperLib.Order.SelectionFunction.finite`: universe-polymorphic selection functions and the four
  canonical selection functions (full frames, `\sigma`-frames, `\kappa`-frames, bounded
  distributive lattices).
- `PaperLib.Order.PartialFrame`, `PaperLib.Order.PartialFrame.sJoin`,
  `PaperLib.Order.PartialFrameHom`, `PaperLib.Order.SubPartialFrame`: partial frames, designated
  joins, homomorphisms, dense/codense morphisms, and sub-partial frames.

## Main results

- `PaperLib.Order.SelectionFunction.val_image_mem_iff`,
  `PaperLib.Order.SelectionFunction.image_selected_eq_selected_range`,
  `PaperLib.Order.SelectionFunction.image_mem_of_orderIso`: closure and transport properties of
  selection functions.
- `PaperLib.Order.PartialFrame.isLUB_sJoin`, `PaperLib.Order.PartialFrame.inf_sJoin`,
  `PaperLib.Order.PartialFrame.subset_mem_selected`,
  `PaperLib.Order.PartialFrame.union_mem_selected`,
  `PaperLib.Order.PartialFrame.sJoin_biUnion`,
  `PaperLib.Order.PartialFrame.partialFrame_ofInfTop`,
  `PaperLib.Order.PartialFrame.toFrameOfAll`,
  `PaperLib.Order.PartialFrame.instPartialFrameFinite`: join distributivity, subset and finite-union
  closure, meet-semilattice equivalence, and canonical frame instances.

## References

- A. Schauerte and J. Frith, *Partial frames, their free frames and their congruence frames*,
  Electronic Notes in Theoretical Informatics and Computer Science (2023),
  DOI `10.46298/entics.10459`.
- J. J. Madden, *$\kappa$-frames*, Journal of Pure and Applied Algebra **70** (1991), 107–127,
  DOI `10.1016/0022-4049(91)90009-L`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel (2011), ISBN `978-3-0348-0153-9`.
-/

public section

universe u

namespace PaperLib

/-! ### Meet-subsemilattices with top -/

namespace Order

/-- A meet-subsemilattice with top of a meet-semilattice `A` equipped with `⊤`, defined as a subset
containing `⊤` and closed under binary meets `⊓`. -/
structure InfTopSubsemilattice (A : Type u) [SemilatticeInf A] [OrderTop A] where
  /-- The underlying subset of `A`. -/
  carrier : Set A
  /-- A meet-subsemilattice with top contains `⊤`. -/
  top_mem' : (⊤ : A) ∈ carrier
  /-- A meet-subsemilattice with top is closed under binary meets `⊓`. -/
  inf_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier

namespace InfTopSubsemilattice
section Basic
variable {A : Type u} [SemilatticeInf A] [OrderTop A]

/-- `SetLike` instance for `PaperLib.Order.InfTopSubsemilattice A`. -/
instance instSetLike : SetLike (InfTopSubsemilattice A) A where
  coe B := B.carrier
  coe_injective B C h := by cases B; cases C; congr

/-- Partial order on `PaperLib.Order.InfTopSubsemilattice A` by set inclusion. -/
instance instPartialOrder : PartialOrder (InfTopSubsemilattice A) :=
  .ofSetLike (InfTopSubsemilattice A)

@[ext] lemma ext {B C : InfTopSubsemilattice A} (h : ∀ x, x ∈ B ↔ x ∈ C) : B = C := SetLike.ext h

@[simp] lemma mem_mk {s : Set A} {ht hinf} {x : A} : x ∈ mk s ht hinf ↔ x ∈ s := Iff.rfl

@[simp, norm_cast] lemma coe_mk {s : Set A} {ht hinf} : (mk s ht hinf : Set A) = s := rfl

@[simp] lemma top_mem (B : InfTopSubsemilattice A) : (⊤ : A) ∈ B := B.top_mem'

/-- Every `PaperLib.Order.InfTopSubsemilattice A` is closed under binary meets `⊓`. -/
lemma inf_mem {B : InfTopSubsemilattice A} {x y : A} (hx : x ∈ B) (hy : y ∈ B) : x ⊓ y ∈ B :=
  B.inf_mem' hx hy

/-- Top element of a meet-subsemilattice with top. -/
instance instTopCoe (B : InfTopSubsemilattice A) : Top B where top := ⟨⊤, B.top_mem⟩

/-- Binary meet on a meet-subsemilattice with top. -/
instance instInfCoe (B : InfTopSubsemilattice A) : Min B where
  min x y := ⟨x ⊓ y, B.inf_mem x.property y.property⟩

@[simp, norm_cast] lemma val_top (B : InfTopSubsemilattice A) : ((⊤ : B) : A) = ⊤ := rfl

@[simp, norm_cast] lemma val_inf {B : InfTopSubsemilattice A} (x y : B) :
    ((x ⊓ y : B) : A) = (x : A) ⊓ y := rfl

/-- Every `PaperLib.Order.InfTopSubsemilattice A` inherits a `SemilatticeInf` structure from `A`. -/
instance instSemilatticeInfCoe (B : InfTopSubsemilattice A) : SemilatticeInf B where
  inf := (· ⊓ ·)
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ ha hb := Subtype.coe_le_coe.mp (le_inf ha hb)

/-- Every `PaperLib.Order.InfTopSubsemilattice A` inherits an `OrderTop` structure from `A`. -/
instance instOrderTopCoe (B : InfTopSubsemilattice A) : OrderTop B where
  top := ⊤; le_top _ := Subtype.coe_le_coe.mp le_top

/-- Canonical `InfTopHom` inclusion of a meet-subsemilattice with top `B` into `A`. -/
@[expose] def subtype (B : InfTopSubsemilattice A) : InfTopHom B A where
  toFun := ((↑) : B → A); map_inf' _ _ := rfl; map_top' := rfl

@[simp, norm_cast] lemma coe_subtype (B : InfTopSubsemilattice A) :
    ⇑B.subtype = ((↑) : B → A) := rfl

@[simp, grind =] lemma subtype_apply (B : InfTopSubsemilattice A) (x : B) :
    B.subtype x = (x : A) := rfl

/-- The canonical inclusion `PaperLib.Order.InfTopSubsemilattice.subtype` is injective. -/
theorem subtype_injective (B : InfTopSubsemilattice A) : Function.Injective B.subtype :=
  Subtype.coe_injective

end Basic
end InfTopSubsemilattice
end Order

namespace InfTopHom
section Range
variable {A B : Type u} [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]

/-- The range `Set.range f` of an `InfTopHom A B` bundled as a
`PaperLib.Order.InfTopSubsemilattice B`. -/
@[expose] def rangeSubsemilattice (f : InfTopHom A B) : Order.InfTopSubsemilattice B where
  carrier := Set.range f; top_mem' := ⟨⊤, map_top f⟩
  inf_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x ⊓ y, map_inf f x y⟩

@[simp, norm_cast] lemma coe_rangeSubsemilattice (f : InfTopHom A B) :
    (rangeSubsemilattice f : Set B) = Set.range f := rfl

@[simp, grind =] lemma mem_rangeSubsemilattice {f : InfTopHom A B} {y : B} :
    y ∈ rangeSubsemilattice f ↔ y ∈ Set.range f := Iff.rfl

/-- Corestriction of `f : InfTopHom A B` onto its range meet-subsemilattice
`PaperLib.InfTopHom.rangeSubsemilattice f`. -/
@[expose] def rangeRestrict (f : InfTopHom A B) : InfTopHom A (rangeSubsemilattice f) where
  toFun x := ⟨f x, x, rfl⟩; map_inf' x y := Subtype.ext (map_inf f x y)
  map_top' := Subtype.ext (map_top f)

@[simp, norm_cast, grind =] lemma coe_rangeRestrict (f : InfTopHom A B) (x : A) :
    (rangeRestrict f x : B) = f x := rfl

/-- The corestriction `PaperLib.InfTopHom.rangeRestrict` is surjective onto
`PaperLib.InfTopHom.rangeSubsemilattice f`. -/
theorem rangeRestrict_surjective (f : InfTopHom A B) : Function.Surjective (rangeRestrict f) := by
  rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩

end Range
end InfTopHom

/-! ### Selection functions -/

namespace Order

/-- A selection function assigns to every meet-semilattice `A` with top a family `selected A` of
designated subsets of `A`, satisfying axioms `(S1)`–`(S4)`, `(SSub)`, `(SFin)`, `(SCov)`, and
`(SRef)`. -/
structure SelectionFunction : Type (u + 1) where
  /-- The collection of designated subsets of a meet-semilattice with top. -/
  selected : ∀ (A : Type u) [SemilatticeInf A] [OrderTop A], Set (Set A)
  /-- Every singleton subset is designated. -/
  singleton_mem : ∀ {A : Type u} [SemilatticeInf A] [OrderTop A] (x : A), {x} ∈ selected A
  /-- Pairwise meets of designated subsets form a designated subset. -/
  inf_mem : ∀ {A : Type u} [SemilatticeInf A] [OrderTop A] {G H : Set A},
    G ∈ selected A → H ∈ selected A → {z | ∃ x ∈ G, ∃ y ∈ H, z = x ⊓ y} ∈ selected A
  /-- Existing pairwise joins of designated subsets form a designated subset. -/
  sup_mem : ∀ {A : Type u} [SemilatticeInf A] [OrderTop A] {G H : Set A},
    G ∈ selected A → H ∈ selected A → {z | ∃ x ∈ G, ∃ y ∈ H, IsLUB {x, y} z} ∈ selected A
  /-- A designated union of designated subsets whose joins lie in the index set is designated. -/
  sUnion_mem : ∀ {A : Type u} [SemilatticeInf A] [OrderTop A] {G : Set A} (H : A → Set A),
    G ∈ selected A → (∀ x ∈ G, H x ∈ selected A ∧ IsLUB (H x) x) → (⋃ x ∈ G, H x) ∈ selected A
  /-- Direct images of designated subsets along `InfTopHom` maps are designated. -/
  image_mem : ∀ {A B : Type u} [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (f : InfTopHom A B) {G : Set A}, G ∈ selected A → f '' G ∈ selected B
  /-- Every designated subset contained in the range of an `InfTopHom` map is the image of a
  designated subset of the domain. -/
  exists_preimage_mem : ∀ {A B : Type u} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (f : InfTopHom A B) {H : Set B},
    H ⊆ Set.range f → H ∈ selected B → ∃ G ∈ selected A, f '' G = H
  /-- A subset of a meet-subsemilattice with top that is designated in the ambient semilattice is
  designated in the subsemilattice. -/
  sub_mem : ∀ {A : Type u} [SemilatticeInf A] [OrderTop A] (B : InfTopSubsemilattice A)
    {G : Set B}, (Subtype.val '' G) ∈ selected A → G ∈ selected B
  /-- Every finite subset is designated. -/
  finite_mem : ∀ {A : Type u} [SemilatticeInf A] [OrderTop A] {F : Set A},
    F.Finite → F ∈ selected A
  /-- Every subset of a designated cover (a designated subset with join `⊤`) is designated. -/
  subset_of_cover : ∀ {A : Type u} [SemilatticeInf A] [OrderTop A] {G H : Set A},
    G ⊆ H → H ∈ selected A → IsLUB H ⊤ → G ∈ selected A
  /-- Every subset refined by `Y` from a designated subset `X` is refined by a designated subset
  of `Y`. -/
  refinement : ∀ {A : Type u} [SemilatticeInf A] [OrderTop A] {X Y : Set A},
    (∀ x ∈ X, ∃ y ∈ Y, x ≤ y) → X ∈ selected A →
      ∃ C ∈ selected A, C ⊆ Y ∧ ∀ x ∈ X, ∃ c ∈ C, x ≤ c

namespace SelectionFunction

@[ext] lemma ext {S T : SelectionFunction.{u}}
    (h : ∀ (A : Type u) [SemilatticeInf A] [OrderTop A], S.selected A = T.selected A) : S = T := by
  cases S; cases T; congr; funext A _ _; exact h A

section Derived
variable (S : SelectionFunction.{u})

/-- The empty subset is designated in every meet-semilattice with top. -/
theorem empty_mem {A : Type u} [SemilatticeInf A] [OrderTop A] : (∅ : Set A) ∈ S.selected A :=
  S.finite_mem Set.finite_empty

/-- Every unordered pair `{x, y}` is designated in every meet-semilattice with top. -/
theorem pair_mem {A : Type u} [SemilatticeInf A] [OrderTop A] (x y : A) :
    ({x, y} : Set A) ∈ S.selected A := S.finite_mem ((Set.finite_singleton y).insert x)

/-- Pairwise meets `Set.image2 (· ⊓ ·) G H` of designated subsets are designated. -/
theorem inf_mem_image2 {A : Type u} [SemilatticeInf A] [OrderTop A] {G H : Set A}
    (hG : G ∈ S.selected A) (hH : H ∈ S.selected A) : Set.image2 (· ⊓ ·) G H ∈ S.selected A := by
  convert S.inf_mem hG hH using 1; ext z; simp [Set.mem_image2, eq_comm]

/-- In a lattice with top, pairwise joins `Set.image2 (· ⊔ ·) G H` of designated subsets are
designated. -/
theorem sup_mem_image2 {A : Type u} [Lattice A] [OrderTop A] {G H : Set A}
    (hG : G ∈ S.selected A) (hH : H ∈ S.selected A) : Set.image2 (· ⊔ ·) G H ∈ S.selected A := by
  convert S.sup_mem hG hH using 1
  ext z; simp only [Set.mem_image2, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, h ▸ isLUB_pair⟩,
    fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, hx, y, hy, isLUB_pair.unique hz⟩⟩

/-- Translating a designated subset by a binary meet `b ↦ a ⊓ b` yields a designated subset. -/
theorem inf_image_mem {A : Type u} [SemilatticeInf A] [OrderTop A] (a : A) {B : Set A}
    (hB : B ∈ S.selected A) : (fun b ↦ a ⊓ b) '' B ∈ S.selected A := by
  convert S.inf_mem_image2 (S.singleton_mem a) hB using 1; ext z; simp

/-- A subset `G` of a meet-subsemilattice with top `B` is designated in `B` if and only if its
coerced image `Subtype.val '' G` is designated in `A`. -/
theorem val_image_mem_iff {A : Type u} [SemilatticeInf A] [OrderTop A]
    (B : InfTopSubsemilattice A) {G : Set B} :
    (Subtype.val '' G) ∈ S.selected A ↔ G ∈ S.selected B :=
  ⟨S.sub_mem B, fun hG ↦ S.image_mem B.subtype hG⟩

/-- For any `f : InfTopHom A B`, the designated subsets of
`PaperLib.InfTopHom.rangeSubsemilattice f` are precisely the images of designated subsets of `A`
under `PaperLib.InfTopHom.rangeRestrict f`. -/
theorem image_selected_eq_selected_range {A B : Type u} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (f : InfTopHom A B) :
    (fun G ↦ InfTopHom.rangeRestrict f '' G) '' S.selected A =
      S.selected (InfTopHom.rangeSubsemilattice f) := by
  ext H
  refine ⟨by rintro ⟨G, hG, rfl⟩; exact S.image_mem (InfTopHom.rangeRestrict f) hG, fun hH ↦ ?_⟩
  have hval := S.image_mem (InfTopHom.rangeSubsemilattice f).subtype hH
  obtain ⟨G, hG, hGeq⟩ := S.exists_preimage_mem f (Subtype.coe_image_subset _ H) hval
  exact ⟨G, hG, Subtype.val_injective.image_injective (by rw [← Set.image_comp]; exact hGeq)⟩

/-- Pushing the designated subsets of `PaperLib.InfTopHom.rangeSubsemilattice f` into `B` coincides
with taking direct images of designated subsets of `A` under `f`. -/
theorem val_image_selected_range_eq {A B : Type u} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (f : InfTopHom A B) :
    (fun H ↦ Subtype.val '' H) '' S.selected (InfTopHom.rangeSubsemilattice f) =
      (fun G ↦ f '' G) '' S.selected A := by
  rw [← S.image_selected_eq_selected_range f, ← Set.image_comp]
  ext K; simp only [Set.mem_image, Function.comp_apply, ← Set.image_comp]; rfl

/-- Direct images of designated subsets along `f : InfTopHom A B` lie in `S.selected B`. -/
theorem image_selected_subset {A B : Type u} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (f : InfTopHom A B) :
    (fun G ↦ f '' G) '' S.selected A ⊆ S.selected B := by
  rintro _ ⟨G, hG, rfl⟩; exact S.image_mem f hG

/-- Order isomorphisms preserve designated subsets. -/
theorem image_mem_of_orderIso {A B : Type u} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (e : A ≃o B) {G : Set A} (hG : G ∈ S.selected A) :
    e '' G ∈ S.selected B := S.image_mem (InfTopHom.ofClass e) hG

/-- Order isomorphisms preserve and reflect designated subsets. -/
theorem image_mem_iff_of_orderIso {A B : Type u} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (e : A ≃o B) {G : Set A} :
    e '' G ∈ S.selected B ↔ G ∈ S.selected A := by
  refine ⟨fun h ↦ ?_, S.image_mem_of_orderIso e⟩
  have h' := S.image_mem_of_orderIso e.symm h
  have heq : e.symm '' (e '' G) = G := by ext x; simp
  rwa [heq] at h'

end Derived
end SelectionFunction

/-! ### Partial frames and designated joins -/

/-- A partial frame (or `\mathcal{S}`-frame) for a selection function `S` is a bounded distributive
lattice `L` in which every `S`-designated subset has a least upper bound and binary meets distribute
over all `S`-designated joins. -/
class PartialFrame (S : SelectionFunction.{u}) (L : Type u)
    [DistribLattice L] [BoundedOrder L] : Prop where
  /-- Every designated subset of `L` has a least upper bound. -/
  exists_isLUB : ∀ {B : Set L}, B ∈ S.selected L → ∃ s : L, IsLUB B s
  /-- Binary meets distribute over joins of designated subsets. -/
  inf_isLUB : ∀ (a : L) {B : Set L} {s : L},
    B ∈ S.selected L → IsLUB B s → IsLUB ((fun b ↦ a ⊓ b) '' B) (a ⊓ s)

namespace PartialFrame
section SJoin

/-- The least upper bound of a subset `B` when it exists, defaulting to `⊥` otherwise. -/
@[expose] noncomputable def sJoin {L : Type*} [PartialOrder L] [OrderBot L] (B : Set L) : L := by
  classical exact if h : ∃ s : L, IsLUB B s then Classical.choose h else ⊥

/-- Unfolding equation for `PaperLib.Order.PartialFrame.sJoin`. -/
theorem sJoin_def {L : Type*} [PartialOrder L] [OrderBot L] (B : Set L) :
    sJoin B = @dite _ (∃ s : L, IsLUB B s) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ ⊥) := rfl

/-- Whenever `B` admits a least upper bound, `Order.PartialFrame.sJoin B` is a least upper bound of
`B`. -/
theorem isLUB_sJoin_of_exists {L : Type*} [PartialOrder L] [OrderBot L] {B : Set L}
    (h : ∃ s : L, IsLUB B s) : IsLUB B (sJoin B) := by
  rw [sJoin_def]; simp only [h, ↓reduceDIte]; exact Classical.choose_spec h

/-- If `s` is a least upper bound of `B`, then `Order.PartialFrame.sJoin B = s`. -/
theorem sJoin_eq_of_isLUB {L : Type*} [PartialOrder L] [OrderBot L] {B : Set L} {s : L}
    (hs : IsLUB B s) : sJoin B = s := (isLUB_sJoin_of_exists ⟨s, hs⟩).unique hs

@[simp] lemma sJoin_empty {L : Type*} [PartialOrder L] [OrderBot L] :
    sJoin (∅ : Set L) = ⊥ := sJoin_eq_of_isLUB isLUB_empty

@[simp] lemma sJoin_singleton {L : Type*} [PartialOrder L] [OrderBot L] (a : L) :
    sJoin ({a} : Set L) = a := sJoin_eq_of_isLUB isLUB_singleton

@[simp] lemma sJoin_pair {L : Type*} [SemilatticeSup L] [OrderBot L] (a b : L) :
    sJoin ({a, b} : Set L) = a ⊔ b := sJoin_eq_of_isLUB isLUB_pair

/-- On any complete lattice, `Order.PartialFrame.sJoin` agrees with `sSup`. -/
theorem sJoin_eq_sSup {L : Type*} [CompleteLattice L] (B : Set L) : sJoin B = sSup B :=
  sJoin_eq_of_isLUB (isLUB_sSup B)

/-- Order-theoretic associativity of joins: if `s` is the least upper bound of `G` and each
`x ∈ G` is the least upper bound of `H x`, then `s` is the least upper bound of `⋃ x ∈ G, H x`. -/
theorem isLUB_biUnion {L : Type*} [PartialOrder L] {G : Set L} {H : L → Set L} {s : L}
    (hG : IsLUB G s) (hH : ∀ x ∈ G, IsLUB (H x) x) : IsLUB (⋃ x ∈ G, H x) s := by
  refine ⟨fun y hy ↦ ?_, fun u hu ↦ hG.2 fun x hxG ↦ (hH x hxG).2 fun y hyH ↦
    hu (Set.mem_iUnion₂.mpr ⟨x, hxG, hyH⟩)⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨x, hxG, hyH⟩; exact ((hH x hxG).1 hyH).trans (hG.1 hxG)

end SJoin

section Basic
variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- Every designated subset `B ∈ S.selected L` has `Order.PartialFrame.sJoin B` as its least upper
bound. -/
theorem isLUB_sJoin {B : Set L} (hB : B ∈ S.selected L) : IsLUB B (sJoin B) :=
  isLUB_sJoin_of_exists (PartialFrame.exists_isLUB hB)

/-- Every element of a designated subset `B` lies below `Order.PartialFrame.sJoin B`. -/
theorem le_sJoin {B : Set L} (hB : B ∈ S.selected L) {b : L} (hb : b ∈ B) : b ≤ sJoin B :=
  (isLUB_sJoin hB).1 hb

/-- `Order.PartialFrame.sJoin B ≤ c` whenever every element of `B` lies below `c`. -/
theorem sJoin_le {B : Set L} (hB : B ∈ S.selected L) {c : L} (hc : ∀ b ∈ B, b ≤ c) :
    sJoin B ≤ c := (isLUB_sJoin hB).2 hc

/-- Characterization of upper bounds of a designated join `Order.PartialFrame.sJoin B`. -/
theorem sJoin_le_iff {B : Set L} (hB : B ∈ S.selected L) {c : L} :
    sJoin B ≤ c ↔ ∀ b ∈ B, b ≤ c := ⟨fun h _ hb ↦ (le_sJoin hB hb).trans h, sJoin_le hB⟩

/-- Monotonicity of `Order.PartialFrame.sJoin` on designated subsets. -/
theorem sJoin_mono {B C : Set L} (hB : B ∈ S.selected L) (hC : C ∈ S.selected L)
    (hBC : B ⊆ C) : sJoin B ≤ sJoin C := sJoin_le hB fun _ hb ↦ le_sJoin hC (hBC hb)

/-- Left distributivity of `⊓` over designated joins. -/
theorem inf_sJoin (a : L) {B : Set L} (hB : B ∈ S.selected L) :
    a ⊓ sJoin B = sJoin ((fun b ↦ a ⊓ b) '' B) :=
  (sJoin_eq_of_isLUB (PartialFrame.inf_isLUB a hB (isLUB_sJoin hB))).symm

/-- Right distributivity of `⊓` over designated joins. -/
theorem sJoin_inf {B : Set L} (hB : B ∈ S.selected L) (a : L) :
    sJoin B ⊓ a = sJoin ((fun b ↦ b ⊓ a) '' B) := by
  rw [inf_comm, inf_sJoin a hB]; congr 1; ext x; simp [inf_comm]

/-- In a partial frame, every subset of a designated subset is again designated. -/
theorem subset_mem_selected {G H : Set L} (hGH : G ⊆ H) (hH : H ∈ S.selected L) :
    G ∈ S.selected L := by
  classical
  by_cases hs : sJoin H = ⊤
  · exact S.subset_of_cover hGH hH (hs ▸ isLUB_sJoin hH)
  · let F : L → Set L := fun x ↦ if x = sJoin H then H else {⊤}
    have hF : ∀ x ∈ ({sJoin H, ⊤} : Set L), F x ∈ S.selected L ∧ IsLUB (F x) x := by
      rintro x (rfl | rfl)
      · exact ⟨by simp [F, hH], by simp [F, isLUB_sJoin hH]⟩
      · have hne : (⊤ : L) ≠ sJoin H := Ne.symm hs
        exact ⟨by simp [F, hne, S.singleton_mem], by simp [F, hne, isLUB_singleton]⟩
    have hU := S.sUnion_mem F (S.pair_mem (sJoin H) ⊤) hF
    have htop : (⊤ : L) ∈ ⋃ x ∈ ({sJoin H, ⊤} : Set L), F x := Set.mem_iUnion₂.mpr
      ⟨⊤, Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp [F, Ne.symm hs]⟩
    have hGU : G ⊆ ⋃ x ∈ ({sJoin H, ⊤} : Set L), F x := fun g hg ↦
      Set.mem_iUnion₂.mpr ⟨sJoin H, Set.mem_insert _ _, by simp [F, hGH hg]⟩
    exact S.subset_of_cover hGU hU ⟨fun _ _ ↦ le_top, fun _ hu ↦ hu htop⟩

private lemma insert_bot_mem_selected {G : Set L} (hG : G ∈ S.selected L) :
    insert (⊥ : L) G ∈ S.selected L := by
  classical
  by_cases hs : sJoin G = ⊥
  · have hsub : G ⊆ {⊥} := fun x hx ↦ le_bot_iff.mp ((le_sJoin hG hx).trans hs.le)
    have heq : insert (⊥ : L) G = {⊥} := Set.Subset.antisymm
      (Set.insert_subset_iff.mpr ⟨Set.mem_singleton _, hsub⟩)
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    rw [heq]; exact S.singleton_mem ⊥
  · let F : L → Set L := fun x ↦ if x = ⊥ then {⊥} else G
    have hF : ∀ x ∈ ({⊥, sJoin G} : Set L), F x ∈ S.selected L ∧ IsLUB (F x) x := by
      rintro x (rfl | rfl)
      · exact ⟨by simp [F, S.singleton_mem], by simp [F, isLUB_singleton]⟩
      · exact ⟨by simp [F, hs, hG], by simp [F, hs, isLUB_sJoin hG]⟩
    have hU := S.sUnion_mem F (S.pair_mem ⊥ (sJoin G)) hF
    have hUeq : (⋃ x ∈ ({⊥, sJoin G} : Set L), F x) = insert ⊥ G := by ext z; simp [F, hs]
    rwa [hUeq] at hU

/-- In a partial frame, the binary union of two designated subsets is designated. -/
theorem union_mem_selected {G H : Set L} (hG : G ∈ S.selected L) (hH : H ∈ S.selected L) :
    G ∪ H ∈ S.selected L := by
  have hsup := S.sup_mem_image2 (insert_bot_mem_selected hG) (insert_bot_mem_selected hH)
  refine subset_mem_selected ?_ hsup
  rintro x (hx | hx)
  · exact ⟨x, Set.mem_insert_of_mem _ hx, ⊥, Set.mem_insert _ _, sup_bot_eq x⟩
  · exact ⟨⊥, Set.mem_insert _ _, x, Set.mem_insert_of_mem _ hx, bot_sup_eq x⟩

/-- In a partial frame, inserting an element into a designated subset yields a designated
subset. -/
theorem insert_mem_selected (a : L) {G : Set L} (hG : G ∈ S.selected L) :
    insert a G ∈ S.selected L := by
  rw [Set.insert_eq]; exact union_mem_selected (S.singleton_mem a) hG

/-- The designated join of a binary union of designated subsets equals the binary join of their
designated joins. -/
theorem sJoin_union {G H : Set L} (hG : G ∈ S.selected L) (hH : H ∈ S.selected L) :
    sJoin (G ∪ H) = sJoin G ⊔ sJoin H :=
  le_antisymm
    (sJoin_le (union_mem_selected hG hH) fun _ hx ↦ hx.elim
      (fun h ↦ (le_sJoin hG h).trans le_sup_left) (fun h ↦ (le_sJoin hH h).trans le_sup_right))
    (sup_le (sJoin_mono hG (union_mem_selected hG hH) Set.subset_union_left)
      (sJoin_mono hH (union_mem_selected hG hH) Set.subset_union_right))

/-- The designated join of `insert a G` equals `a ⊔ sJoin G` for any designated subset `G`. -/
theorem sJoin_insert (a : L) {G : Set L} (hG : G ∈ S.selected L) :
    sJoin (insert a G) = a ⊔ sJoin G := by
  rw [Set.insert_eq, sJoin_union (S.singleton_mem a) hG, sJoin_singleton]

/-- Associativity of `Order.PartialFrame.sJoin` for a designated union of designated subsets whose
joins form the index set. -/
theorem sJoin_biUnion {G : Set L} {H : L → Set L} (hG : G ∈ S.selected L)
    (hH : ∀ x ∈ G, H x ∈ S.selected L ∧ IsLUB (H x) x) : sJoin (⋃ x ∈ G, H x) = sJoin G :=
  sJoin_eq_of_isLUB (isLUB_biUnion (isLUB_sJoin hG) fun x hx ↦ (hH x hx).2)

/-- For an indexed family `H : ι → Set L` of designated subsets whose joins form a designated
subset, the union `⋃ i, H i` has `sJoin (Set.range (fun i ↦ sJoin (H i)))` as least upper bound. -/
theorem isLUB_iUnion_sJoin {ι : Sort*} {H : ι → Set L} (hH : ∀ i, H i ∈ S.selected L)
    (hR : Set.range (fun i ↦ sJoin (H i)) ∈ S.selected L) :
    IsLUB (⋃ i, H i) (sJoin (Set.range (fun i ↦ sJoin (H i)))) := by
  refine ⟨fun y hy ↦ ?_, fun u hu ↦ sJoin_le hR ?_⟩
  · rcases Set.mem_iUnion.mp hy with ⟨i, hyi⟩
    exact (le_sJoin (hH i) hyi).trans (le_sJoin hR ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩; exact sJoin_le (hH i) fun y hy ↦ hu (Set.mem_iUnion.mpr ⟨i, hy⟩)

/-- Equality `sJoin (⋃ i, H i) = sJoin (Set.range (fun i ↦ sJoin (H i)))` for an indexed family of
designated subsets whose joins form a designated subset. -/
theorem sJoin_iUnion_eq_sJoin_range {ι : Sort*} {H : ι → Set L} (hH : ∀ i, H i ∈ S.selected L)
    (hR : Set.range (fun i ↦ sJoin (H i)) ∈ S.selected L) :
    sJoin (⋃ i, H i) = sJoin (Set.range (fun i ↦ sJoin (H i))) :=
  sJoin_eq_of_isLUB (isLUB_iUnion_sJoin hH hR)

end Basic

section FromInfTop

/-- A meet-semilattice with top in which every `S`-designated subset admits a join canonically
acquires a `BoundedOrder` structure, with `⊥` given by the join of `∅`. -/
@[expose, instance_reducible]
noncomputable def boundedOrderOfInfTop (S : SelectionFunction.{u}) {L : Type u}
    [SemilatticeInf L] [OrderTop L]
    (hex : ∀ {B : Set L}, B ∈ S.selected L → ∃ s : L, IsLUB B s) : BoundedOrder L where
  toOrderTop := ‹OrderTop L›; bot := Classical.choose (hex S.empty_mem)
  bot_le _ := (Classical.choose_spec (hex S.empty_mem)).2 fun _ hy ↦ hy.elim

/-- A meet-semilattice with top in which every `S`-designated subset admits a join over which binary
meets distribute canonically acquires a `DistribLattice` structure. -/
@[expose, instance_reducible]
noncomputable def distribLatticeOfInfTop (S : SelectionFunction.{u}) {L : Type u}
    [SemilatticeInf L] [OrderTop L]
    (hex : ∀ {B : Set L}, B ∈ S.selected L → ∃ s : L, IsLUB B s)
    (hdist : ∀ (a : L) {B : Set L} {s : L},
      B ∈ S.selected L → IsLUB B s → IsLUB ((fun b ↦ a ⊓ b) '' B) (a ⊓ s)) :
    DistribLattice L := by
  let supOp : L → L → L := fun a b ↦ Classical.choose (hex (S.pair_mem a b))
  have hsup : ∀ a b : L, IsLUB ({a, b} : Set L) (supOp a b) :=
    fun a b ↦ Classical.choose_spec (hex (S.pair_mem a b))
  let hLat : Lattice L :=
    { ‹SemilatticeInf L› with
      sup := supOp, le_sup_left := fun a b ↦ (hsup a b).1 (Set.mem_insert a {b})
      le_sup_right := fun a b ↦ (hsup a b).1 (Set.mem_insert_of_mem a (Set.mem_singleton b))
      sup_le := fun a b _ hac hbc ↦ (hsup a b).2 <| by rintro x (rfl | rfl) <;> assumption }
  exact @DistribLattice.ofInfSupLe L hLat fun a b c ↦ by
    refine (hdist a (S.pair_mem b c) (hsup b c)).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | hx
    · exact @le_sup_left L hLat.toSemilatticeSup (a ⊓ x) (a ⊓ c)
    · rw [Set.mem_singleton_iff.mp hx]; exact @le_sup_right L hLat.toSemilatticeSup (a ⊓ b) (a ⊓ c)

/-- Converse equivalence with the meet-semilattice axiomatization: a meet-semilattice with top
having all `S`-designated joins and binary-meet distributivity over them is a
`PaperLib.Order.PartialFrame S L`. -/
theorem partialFrame_ofInfTop (S : SelectionFunction.{u}) {L : Type u}
    [SemilatticeInf L] [OrderTop L]
    (hex : ∀ {B : Set L}, B ∈ S.selected L → ∃ s : L, IsLUB B s)
    (hdist : ∀ (a : L) {B : Set L} {s : L},
      B ∈ S.selected L → IsLUB B s → IsLUB ((fun b ↦ a ⊓ b) '' B) (a ⊓ s)) :
    @PartialFrame S L (distribLatticeOfInfTop S hex hdist) (boundedOrderOfInfTop S hex) :=
  @PartialFrame.mk S L (distribLatticeOfInfTop S hex hdist) (boundedOrderOfInfTop S hex)
    (fun {_} hB ↦ hex hB) (fun a {_} {_} hB hs ↦ hdist a hB hs)

end FromInfTop

/-- Every full frame `Order.Frame L` is a `PaperLib.Order.PartialFrame S L` for any selection
function `S`. -/
instance instPartialFrameOfFrame {S : SelectionFunction.{u}} {L : Type u}
    [_root_.Order.Frame L] : PartialFrame S L where
  exists_isLUB _ := ⟨sSup _, isLUB_sSup _⟩
  inf_isLUB a B _ _ hs := by
    rw [← hs.sSup_eq, inf_sSup_eq, ← sSup_image]; exact isLUB_sSup ((fun b ↦ a ⊓ b) '' B)

end PartialFrame

/-! ### Partial frame homomorphisms -/

/-- A homomorphism of partial frames (or `\mathcal{S}`-frame map) is a bounded lattice homomorphism
preserving least upper bounds of all `S`-designated subsets. -/
structure PartialFrameHom (S : SelectionFunction.{u}) (L M : Type u)
    [DistribLattice L] [BoundedOrder L] [DistribLattice M] [BoundedOrder M]
    extends BoundedLatticeHom L M where
  /-- A partial frame homomorphism preserves joins of all `S`-designated subsets. -/
  map_isLUB' : ∀ {B : Set L} {s : L},
    B ∈ S.selected L → IsLUB B s → IsLUB (toFun '' B) (toFun s)

namespace PartialFrameHom

/-- Identity partial frame homomorphism on `L`. -/
@[expose] protected def id (S : SelectionFunction.{u}) (L : Type u)
    [DistribLattice L] [BoundedOrder L] : PartialFrameHom S L L where
  toBoundedLatticeHom := BoundedLatticeHom.id L; map_isLUB' := fun _ hs ↦ by simpa using hs

section Hom
variable {S : SelectionFunction.{u}} {L M N K : Type u}
  [DistribLattice L] [BoundedOrder L] [DistribLattice M] [BoundedOrder M]
  [DistribLattice N] [BoundedOrder N] [DistribLattice K] [BoundedOrder K]

/-- `FunLike` instance on `PaperLib.Order.PartialFrameHom S L M`. -/
instance instFunLike : FunLike (PartialFrameHom S L M) L M where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk bf hf => cases g with | mk bg hg => congr; exact DFunLike.coe_injective h

/-- `BoundedLatticeHomClass` instance on `PaperLib.Order.PartialFrameHom S L M`. -/
instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (PartialFrameHom S L M) L M where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'
  map_top f := f.map_top'; map_bot f := f.map_bot'

@[simp] lemma coe_toBoundedLatticeHom (f : PartialFrameHom S L M) :
    ⇑f.toBoundedLatticeHom = f := rfl

@[simp] lemma coe_mk (f : BoundedLatticeHom L M)
    (hf : ∀ {B : Set L} {s : L}, B ∈ S.selected L → IsLUB B s → IsLUB (f '' B) (f s)) :
    ⇑(PartialFrameHom.mk (S := S) f hf) = f := rfl

@[ext] lemma ext {f g : PartialFrameHom S L M} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- A partial frame homomorphism preserves least upper bounds of all designated subsets. -/
theorem map_isLUB (f : PartialFrameHom S L M) {B : Set L} {s : L}
    (hB : B ∈ S.selected L) (hs : IsLUB B s) : IsLUB (f '' B) (f s) := f.map_isLUB' hB hs

@[simp] lemma id_apply (a : L) : PartialFrameHom.id S L a = a := rfl

/-- Composition of partial frame homomorphisms. -/
@[expose] def comp (g : PartialFrameHom S M N) (f : PartialFrameHom S L M) :
    PartialFrameHom S L N where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_isLUB' := fun {B} _ hB hs ↦ by
    have hB' : f '' B ∈ S.selected M := S.image_mem (InfTopHom.ofClass f) hB
    simpa [Set.image_image] using g.map_isLUB hB' (f.map_isLUB hB hs)

@[simp] lemma comp_apply (g : PartialFrameHom S M N) (f : PartialFrameHom S L M) (a : L) :
    PartialFrameHom.comp g f a = g (f a) := rfl

@[simp] lemma comp_id (f : PartialFrameHom S L M) :
    PartialFrameHom.comp f (PartialFrameHom.id S L) = f := ext fun _ ↦ rfl

@[simp] lemma id_comp (f : PartialFrameHom S L M) :
    PartialFrameHom.comp (PartialFrameHom.id S M) f = f := ext fun _ ↦ rfl

/-- Composition of partial frame homomorphisms is associative. -/
theorem comp_assoc (h : PartialFrameHom S N K) (g : PartialFrameHom S M N)
    (f : PartialFrameHom S L M) :
    PartialFrameHom.comp (PartialFrameHom.comp h g) f =
      PartialFrameHom.comp h (PartialFrameHom.comp g f) := ext fun _ ↦ rfl

/-- Construct a `PartialFrameHom S L M` from an `InfTopHom L M` preserving least upper bounds of
all designated subsets. -/
@[expose] def ofInfTop (f : InfTopHom L M)
    (hf : ∀ {B : Set L} {s : L}, B ∈ S.selected L → IsLUB B s → IsLUB (f '' B) (f s)) :
    PartialFrameHom S L M where
  toInfTopHom := f
  map_bot' := by
    have h := hf S.empty_mem isLUB_empty; rw [Set.image_empty] at h; exact h.unique isLUB_empty
  map_sup' a b := by
    have h := hf (S.pair_mem a b) isLUB_pair; rw [Set.image_pair] at h; exact h.unique isLUB_pair
  map_isLUB' := hf

@[simp, grind =] lemma ofInfTop_apply (f : InfTopHom L M)
    (hf : ∀ {B : Set L} {s : L}, B ∈ S.selected L → IsLUB B s → IsLUB (f '' B) (f s)) (a : L) :
    ofInfTop f hf a = f a := rfl

/-- A partial frame homomorphism commutes with `PaperLib.Order.PartialFrame.sJoin` on designated
subsets. -/
theorem map_sJoin [PartialFrame S L] (f : PartialFrameHom S L M) {B : Set L}
    (hB : B ∈ S.selected L) : f (PartialFrame.sJoin B) = PartialFrame.sJoin (f '' B) :=
  (PartialFrame.sJoin_eq_of_isLUB (f.map_isLUB hB (PartialFrame.isLUB_sJoin hB))).symm

/-- A partial frame homomorphism commutes with `PaperLib.Order.PartialFrame.sJoin` on designated
images. -/
theorem map_sJoin_image {α : Type*} [PartialFrame S L] (f : PartialFrameHom S L M)
    (g : α → L) {A : Set α} (hA : g '' A ∈ S.selected L) :
    f (PartialFrame.sJoin (g '' A)) = PartialFrame.sJoin ((fun x ↦ f (g x)) '' A) := by
  rw [f.map_sJoin hA, Set.image_image]

/-- A bijective partial frame homomorphism is an order isomorphism `L ≃o M`. -/
@[expose] noncomputable def toOrderIsoOfBijective (f : PartialFrameHom S L M)
    (hf : Function.Bijective f) : L ≃o M where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    exact ⟨fun h ↦ inf_eq_left.mp (hf.1 (by rw [map_inf, inf_eq_left.mpr h])),
      fun h ↦ OrderHomClass.mono f h⟩

@[simp] lemma coe_toOrderIsoOfBijective (f : PartialFrameHom S L M)
    (hf : Function.Bijective f) : ⇑(f.toOrderIsoOfBijective hf) = f := rfl

@[simp, grind =] lemma toOrderIsoOfBijective_apply (f : PartialFrameHom S L M)
    (hf : Function.Bijective f) (a : L) : f.toOrderIsoOfBijective hf a = f a := rfl

/-- A partial frame homomorphism `h` is dense if `h a = ⊥` implies `a = ⊥`. -/
@[expose] def IsDense (h : PartialFrameHom S L M) : Prop := ∀ a : L, h a = ⊥ → a = ⊥

/-- Unfolding equation for `PaperLib.Order.PartialFrameHom.IsDense`. -/
theorem isDense_def (h : PartialFrameHom S L M) :
    h.IsDense = (∀ a : L, h a = ⊥ → a = ⊥) := rfl

@[grind =] lemma isDense_iff {h : PartialFrameHom S L M} :
    h.IsDense ↔ ∀ a : L, h a = ⊥ → a = ⊥ := Iff.rfl

/-- Every injective partial frame homomorphism is dense. -/
theorem IsDense.of_injective {h : PartialFrameHom S L M} (hinj : Function.Injective h) :
    h.IsDense := fun _ ha ↦ hinj (ha.trans (map_bot h).symm)

/-- The identity partial frame homomorphism is dense. -/
theorem isDense_id : (PartialFrameHom.id S L).IsDense := fun _ ha ↦ ha

/-- Composition of dense partial frame homomorphisms is dense. -/
theorem IsDense.comp {g : PartialFrameHom S M N} {f : PartialFrameHom S L M}
    (hg : g.IsDense) (hf : f.IsDense) : (PartialFrameHom.comp g f).IsDense :=
  fun _ ha ↦ hf _ (hg _ ha)

/-- A partial frame homomorphism `h` is codense if `h a = ⊤` implies `a = ⊤`. -/
@[expose] def IsCodense (h : PartialFrameHom S L M) : Prop := ∀ a : L, h a = ⊤ → a = ⊤

/-- Unfolding equation for `PaperLib.Order.PartialFrameHom.IsCodense`. -/
theorem isCodense_def (h : PartialFrameHom S L M) :
    h.IsCodense = (∀ a : L, h a = ⊤ → a = ⊤) := rfl

@[grind =] lemma isCodense_iff {h : PartialFrameHom S L M} :
    h.IsCodense ↔ ∀ a : L, h a = ⊤ → a = ⊤ := Iff.rfl

/-- Every injective partial frame homomorphism is codense. -/
theorem IsCodense.of_injective {h : PartialFrameHom S L M} (hinj : Function.Injective h) :
    h.IsCodense := fun _ ha ↦ hinj (ha.trans (map_top h).symm)

/-- The identity partial frame homomorphism is codense. -/
theorem isCodense_id : (PartialFrameHom.id S L).IsCodense := fun _ ha ↦ ha

/-- Composition of codense partial frame homomorphisms is codense. -/
theorem IsCodense.comp {g : PartialFrameHom S M N} {f : PartialFrameHom S L M}
    (hg : g.IsCodense) (hf : f.IsCodense) : (PartialFrameHom.comp g f).IsCodense :=
  fun _ ha ↦ hf _ (hg _ ha)

end Hom
end PartialFrameHom
end Order

namespace FrameHom

/-- Every frame homomorphism between full frames restricts to a `PaperLib.Order.PartialFrameHom`
for any selection function `S`. -/
@[expose] def toPartialFrameHom {L M : Type u} [_root_.Order.Frame L] [_root_.Order.Frame M]
    (f : FrameHom L M) (S : Order.SelectionFunction.{u}) : Order.PartialFrameHom S L M where
  toFun := f; map_sup' := map_sup f; map_inf' := map_inf f
  map_top' := map_top f; map_bot' := map_bot f
  map_isLUB' := fun {B} _ _ hs ↦ by rw [← hs.sSup_eq, map_sSup]; exact isLUB_sSup (f '' B)

@[simp, grind =] lemma toPartialFrameHom_apply {L M : Type u}
    [_root_.Order.Frame L] [_root_.Order.Frame M]
    (f : FrameHom L M) (S : Order.SelectionFunction.{u}) (a : L) :
    toPartialFrameHom f S a = f a := rfl

end FrameHom

namespace OrderIso

/-- Every order isomorphism between bounded distributive lattices is a
`PaperLib.Order.PartialFrameHom` for any selection function `S`. -/
@[expose] def toPartialFrameHom {L M : Type u} [DistribLattice L] [BoundedOrder L]
    [DistribLattice M] [BoundedOrder M] (e : L ≃o M) (S : Order.SelectionFunction.{u}) :
    Order.PartialFrameHom S L M where
  toFun := e; map_sup' := map_sup e; map_inf' := map_inf e
  map_top' := map_top e; map_bot' := map_bot e
  map_isLUB' := fun _ hs ↦
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.monotone (hs.1 hx),
      fun _ hu ↦ e.le_symm_apply.mp (hs.2 fun x hx ↦ e.le_symm_apply.mpr (hu ⟨x, hx, rfl⟩))⟩

@[simp, grind =] lemma toPartialFrameHom_apply {L M : Type u} [DistribLattice L] [BoundedOrder L]
    [DistribLattice M] [BoundedOrder M] (e : L ≃o M) (S : Order.SelectionFunction.{u}) (a : L) :
    toPartialFrameHom e S a = e a := rfl

end OrderIso

namespace Order
namespace PartialFrameHom
section Inverse
variable {S : SelectionFunction.{u}} {L M : Type u}
  [DistribLattice L] [BoundedOrder L] [DistribLattice M] [BoundedOrder M]

/-- The inverse partial frame homomorphism of a bijective `PaperLib.Order.PartialFrameHom S L M`. -/
@[expose] noncomputable def invOfBijective (f : PartialFrameHom S L M)
    (hf : Function.Bijective f) : PartialFrameHom S M L :=
  OrderIso.toPartialFrameHom (f.toOrderIsoOfBijective hf).symm S

@[simp] theorem invOfBijective_comp (f : PartialFrameHom S L M) (hf : Function.Bijective f) :
    PartialFrameHom.comp (f.invOfBijective hf) f = PartialFrameHom.id S L :=
  ext fun a ↦ (f.toOrderIsoOfBijective hf).symm_apply_apply a

@[simp] theorem comp_invOfBijective (f : PartialFrameHom S L M) (hf : Function.Bijective f) :
    PartialFrameHom.comp f (f.invOfBijective hf) = PartialFrameHom.id S M :=
  ext fun b ↦ (f.toOrderIsoOfBijective hf).apply_symm_apply b

end Inverse
end PartialFrameHom

/-! ### Sub-partial frames -/

/-- A sub-partial frame (or sub-`\mathcal{S}`-frame) of a partial frame `L` is a subset containing
`⊤` and closed under binary meets `⊓` and all `S`-designated joins. -/
structure SubPartialFrame (S : SelectionFunction.{u}) (L : Type u)
    [DistribLattice L] [BoundedOrder L] [PartialFrame S L] where
  /-- The underlying subset of `L`. -/
  carrier : Set L
  /-- A sub-partial frame contains `⊤`. -/
  top_mem' : (⊤ : L) ∈ carrier
  /-- A sub-partial frame is closed under binary meets `⊓`. -/
  inf_mem' : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  /-- A sub-partial frame is closed under joins of designated subsets contained in it. -/
  sJoin_mem' : ∀ {B : Set L}, B ⊆ carrier → B ∈ S.selected L → PartialFrame.sJoin B ∈ carrier

namespace SubPartialFrame
section Basic
variable {S : SelectionFunction.{u}} {L : Type u} [DistribLattice L] [BoundedOrder L]
  [PartialFrame S L]

/-- `SetLike` instance on `PaperLib.Order.SubPartialFrame S L`. -/
instance instSetLike : SetLike (SubPartialFrame S L) L where
  coe T := T.carrier
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

/-- Partial order on `PaperLib.Order.SubPartialFrame S L` by set inclusion. -/
instance instPartialOrder : PartialOrder (SubPartialFrame S L) :=
  .ofSetLike (SubPartialFrame S L)

@[ext] lemma ext {T₁ T₂ : SubPartialFrame S L} (h : ∀ a, a ∈ T₁ ↔ a ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

@[simp] lemma mem_mk {s : Set L} {ht hinf hsj} {a : L} :
    a ∈ SubPartialFrame.mk (S := S) s ht hinf hsj ↔ a ∈ s := Iff.rfl

@[simp, norm_cast] lemma coe_mk {s : Set L} {ht hinf hsj} :
    (SubPartialFrame.mk (S := S) s ht hinf hsj : Set L) = s := rfl

@[simp] lemma top_mem (T : SubPartialFrame S L) : (⊤ : L) ∈ T := T.top_mem'

/-- Every sub-partial frame is closed under binary meets `⊓`. -/
lemma inf_mem {T : SubPartialFrame S L} {a b : L} (ha : a ∈ T) (hb : b ∈ T) : a ⊓ b ∈ T :=
  T.inf_mem' ha hb

/-- Every sub-partial frame is closed under designated joins `PaperLib.Order.PartialFrame.sJoin`. -/
lemma sJoin_mem {T : SubPartialFrame S L} {B : Set L} (hB : B ⊆ T) (hBsel : B ∈ S.selected L) :
    PartialFrame.sJoin B ∈ T := T.sJoin_mem' hB hBsel

@[simp] lemma bot_mem (T : SubPartialFrame S L) : (⊥ : L) ∈ T := by
  simpa [PartialFrame.sJoin_empty] using T.sJoin_mem (Set.empty_subset _) S.empty_mem

/-- Every sub-partial frame is closed under binary joins `⊔`. -/
theorem sup_mem {T : SubPartialFrame S L} {a b : L} (ha : a ∈ T) (hb : b ∈ T) : a ⊔ b ∈ T := by
  simpa [PartialFrame.sJoin_pair] using T.sJoin_mem (Set.pair_subset ha hb) (S.pair_mem a b)

/-- Forgetful map from a sub-partial frame to a meet-subsemilattice with top. -/
@[expose] def toInfTopSubsemilattice (T : SubPartialFrame S L) : InfTopSubsemilattice L where
  carrier := T.carrier; top_mem' := T.top_mem'; inf_mem' := T.inf_mem'

/-- The whole partial frame `Set.univ` as a `PaperLib.Order.SubPartialFrame S L`. -/
instance instTop : Top (SubPartialFrame S L) where
  top := ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Top element of a sub-partial frame. -/
instance instTopCoe (T : SubPartialFrame S L) : Top T where top := ⟨⊤, T.top_mem⟩

/-- Bottom element of a sub-partial frame. -/
instance instBotCoe (T : SubPartialFrame S L) : Bot T where bot := ⟨⊥, T.bot_mem⟩

/-- Binary join on a sub-partial frame. -/
instance instSupCoe (T : SubPartialFrame S L) : Max T where
  max a b := ⟨a ⊔ b, T.sup_mem a.property b.property⟩

/-- Binary meet on a sub-partial frame. -/
instance instInfCoe (T : SubPartialFrame S L) : Min T where
  min a b := ⟨a ⊓ b, T.inf_mem a.property b.property⟩

@[simp, norm_cast] lemma val_top (T : SubPartialFrame S L) : ((⊤ : T) : L) = ⊤ := rfl

@[simp, norm_cast] lemma val_bot (T : SubPartialFrame S L) : ((⊥ : T) : L) = ⊥ := rfl

@[simp, norm_cast] lemma val_sup {T : SubPartialFrame S L} (a b : T) :
    ((a ⊔ b : T) : L) = (a : L) ⊔ b := rfl

@[simp, norm_cast] lemma val_inf {T : SubPartialFrame S L} (a b : T) :
    ((a ⊓ b : T) : L) = (a : L) ⊓ b := rfl

/-- Every `PaperLib.Order.SubPartialFrame S L` inherits a `DistribLattice` structure from `L`. -/
instance instDistribLatticeCoe (T : SubPartialFrame S L) : DistribLattice T :=
  Subtype.coe_injective.distribLattice ((↑) : T → L) .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Every `PaperLib.Order.SubPartialFrame S L` inherits a `BoundedOrder` structure from `L`. -/
instance instBoundedOrderCoe (T : SubPartialFrame S L) : BoundedOrder T where
  top := ⊤; le_top _ := Subtype.coe_le_coe.mp le_top
  bot := ⊥; bot_le _ := Subtype.coe_le_coe.mp bot_le

private lemma val_image_mem_selected (T : SubPartialFrame S L) {G : Set T}
    (hG : G ∈ S.selected T) : ((↑) : T → L) '' G ∈ S.selected L :=
  S.image_mem (⟨⟨((↑) : T → L), fun _ _ ↦ rfl⟩, rfl⟩ : InfTopHom T L) hG

private lemma isLUB_in_sub (T : SubPartialFrame S L) {G : Set T} (hG : G ∈ S.selected T) :
    IsLUB G (⟨PartialFrame.sJoin (((↑) : T → L) '' G),
      T.sJoin_mem (Subtype.coe_image_subset (T : Set L) G) (val_image_mem_selected T hG)⟩ : T) := by
  have hLUB := PartialFrame.isLUB_sJoin (val_image_mem_selected T hG)
  refine ⟨fun x hx ↦ Subtype.coe_le_coe.mp (hLUB.1 ⟨x, hx, rfl⟩), fun y hy ↦
    Subtype.coe_le_coe.mp (hLUB.2 ?_)⟩
  rintro _ ⟨x, hx, rfl⟩; exact hy hx

/-- Every `PaperLib.Order.SubPartialFrame S L` inherits a `PaperLib.Order.PartialFrame S T`
structure from `L`. -/
instance instPartialFrameCoe (T : SubPartialFrame S L) : PartialFrame S T where
  exists_isLUB hG := ⟨_, isLUB_in_sub T hG⟩
  inf_isLUB a G s hG hs := by
    have hG' := val_image_mem_selected T hG
    have hs_val : (s : L) = PartialFrame.sJoin (((↑) : T → L) '' G) :=
      congrArg Subtype.val (hs.unique (isLUB_in_sub T hG))
    have hdist := PartialFrame.inf_isLUB (a : L) hG' (hs_val ▸ PartialFrame.isLUB_sJoin hG')
    refine ⟨?_, fun _ hu ↦ Subtype.coe_le_coe.mp (hdist.2 ?_)⟩
    · rintro _ ⟨b, hb, rfl⟩; exact Subtype.coe_le_coe.mp (hdist.1 ⟨(b : L), ⟨b, hb, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact hu ⟨b, hb, rfl⟩

/-- Designated joins in a sub-partial frame agree with those computed in the ambient partial
frame `L`. -/
theorem val_sJoin {T : SubPartialFrame S L} {G : Set T} (hG : G ∈ S.selected T) :
    ((PartialFrame.sJoin G : T) : L) = PartialFrame.sJoin (((↑) : T → L) '' G) :=
  congrArg Subtype.val (PartialFrame.sJoin_eq_of_isLUB (isLUB_in_sub T hG))

/-- Canonical `PaperLib.Order.PartialFrameHom` inclusion of a sub-partial frame `T` into `L`. -/
@[expose] def subtype (T : SubPartialFrame S L) : PartialFrameHom S T L where
  toFun := ((↑) : T → L)
  map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_top' := rfl; map_bot' := rfl
  map_isLUB' := fun {G} s hG hs ↦ by
    have hG' := val_image_mem_selected T hG
    have hs_val : (s : L) = PartialFrame.sJoin (((↑) : T → L) '' G) :=
      congrArg Subtype.val (hs.unique (isLUB_in_sub T hG))
    rw [hs_val]; exact PartialFrame.isLUB_sJoin hG'

@[simp, norm_cast] lemma coe_subtype (T : SubPartialFrame S L) :
    ⇑T.subtype = ((↑) : T → L) := rfl

@[simp, grind =] lemma subtype_apply (T : SubPartialFrame S L) (a : T) :
    T.subtype a = (a : L) := rfl

/-- The canonical partial frame homomorphism `PaperLib.Order.SubPartialFrame.subtype` is
injective. -/
theorem subtype_injective (T : SubPartialFrame S L) : Function.Injective T.subtype :=
  Subtype.coe_injective

end Basic
end SubPartialFrame

/-! ### The four canonical selection functions -/

private lemma exists_range_lub_of_pair {A : Type u} [PartialOrder A] (G H : Set A) :
    ∃ f : {p : G × H // ∃ z : A, IsLUB {p.1.val, p.2.val} z} → A,
      {z : A | ∃ x ∈ G, ∃ y ∈ H, IsLUB {x, y} z} = Set.range f := by
  refine ⟨fun p ↦ Classical.choose p.property, ?_⟩; ext z
  exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨z, hz⟩⟩,
      (Classical.choose_spec (⟨z, hz⟩ : ∃ w, IsLUB {x, y} w)).unique hz⟩,
    fun ⟨⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩, hEq⟩ ↦ ⟨x, hx, y, hy, hEq ▸ Classical.choose_spec h⟩⟩

private lemma exists_section_of_subset_range {A B : Type u} (f : A → B) {H : Set B}
    (hH : H ⊆ Set.range f) : ∃ g : H → A, f '' Set.range g = H := by
  refine ⟨fun y ↦ Classical.choose (hH y.property), ?_⟩; ext b
  exact ⟨by rintro ⟨_, ⟨y, rfl⟩, rfl⟩; rw [Classical.choose_spec (hH y.property)]; exact y.property,
    fun hb ↦ ⟨Classical.choose (hH hb), ⟨⟨b, hb⟩, rfl⟩, Classical.choose_spec (hH hb)⟩⟩

private lemma exists_refinement_range {A : Type u} [LE A] {X Y : Set A}
    (hXY : ∀ x ∈ X, ∃ y ∈ Y, x ≤ y) :
    ∃ g : X → A, Set.range g ⊆ Y ∧ ∀ x ∈ X, ∃ c ∈ Set.range g, x ≤ c :=
  ⟨fun x ↦ Classical.choose (hXY x.val x.property),
    by rintro _ ⟨x, rfl⟩; exact (Classical.choose_spec (hXY x.val x.property)).1,
    fun x hx ↦ ⟨Classical.choose (hXY x hx), ⟨⟨x, hx⟩, rfl⟩,
      (Classical.choose_spec (hXY x hx)).2⟩⟩

private lemma setOf_inf_eq_image2 {A : Type u} [Min A] (G H : Set A) :
    {z : A | ∃ x ∈ G, ∃ y ∈ H, z = x ⊓ y} = Set.image2 (· ⊓ ·) G H := by
  ext z; simp [Set.mem_image2, eq_comm]

namespace SelectionFunction

/-- The total selection function designating all subsets of every meet-semilattice with top.
Its partial frames are precisely full frames. -/
def all : SelectionFunction.{u} where
  selected _ := Set.univ
  singleton_mem _ := trivial; inf_mem _ _ := trivial; sup_mem _ _ := trivial
  sUnion_mem _ _ _ := trivial; image_mem _ _ _ := trivial
  exists_preimage_mem f _ hH _ := ⟨f ⁻¹' _, trivial, Set.image_preimage_eq_iff.mpr hH⟩
  sub_mem _ _ _ := trivial; finite_mem _ := trivial
  subset_of_cover _ _ _ := trivial; refinement hXY _ := ⟨_, trivial, Set.Subset.rfl, hXY⟩

/-- Unfolding equation for `PaperLib.Order.SelectionFunction.all.selected`. -/
theorem all_selected_def (A : Type u) [SemilatticeInf A] [OrderTop A] :
    all.selected A = Set.univ := by rfl

@[simp] lemma mem_all_selected {A : Type u} [SemilatticeInf A] [OrderTop A] (G : Set A) :
    G ∈ all.selected A := by exact trivial

/-- The countable selection function designating all countable subsets of every meet-semilattice
with top. Its partial frames are `\sigma`-frames. -/
def countable : SelectionFunction.{u} where
  selected _ := {G | G.Countable}
  singleton_mem x := Set.countable_singleton x
  inf_mem hG hH := by rw [setOf_inf_eq_image2]; exact Set.Countable.image2 hG hH (· ⊓ ·)
  sup_mem {A _ _ G H} hG hH := by
    obtain ⟨f, hf⟩ := exists_range_lub_of_pair G H
    have := hG.to_subtype; have := hH.to_subtype
    change ({z : A | ∃ x ∈ G, ∃ y ∈ H, IsLUB {x, y} z}).Countable
    rw [hf]; exact Set.countable_range f
  sUnion_mem _ hG hH := hG.biUnion fun x hx ↦ (hH x hx).1
  image_mem f _ hG := hG.image f
  exists_preimage_mem f _ hH hHsel := by
    obtain ⟨g, hg⟩ := exists_section_of_subset_range f hH
    have := hHsel.to_subtype; exact ⟨Set.range g, Set.countable_range g, hg⟩
  sub_mem B _ hG := by
    have hp := Set.Countable.preimage (f := (Subtype.val : B → _)) hG Subtype.val_injective
    rwa [Set.preimage_image_eq _ Subtype.val_injective] at hp
  finite_mem hF := hF.countable; subset_of_cover hGH hH _ := hH.mono hGH
  refinement hXY hX := by
    obtain ⟨g, hsub, href⟩ := exists_refinement_range hXY
    have := hX.to_subtype; exact ⟨Set.range g, Set.countable_range g, hsub, href⟩

/-- Unfolding equation for `PaperLib.Order.SelectionFunction.countable.selected`. -/
theorem countable_selected_def (A : Type u) [SemilatticeInf A] [OrderTop A] :
    countable.selected A = {G : Set A | G.Countable} := by rfl

@[simp, grind =] lemma mem_countable_selected {A : Type u} [SemilatticeInf A] [OrderTop A]
    {G : Set A} : G ∈ countable.selected A ↔ G.Countable := by rfl

/-- The cardinality-bounded selection function designating subsets of cardinality strictly below a
regular infinite cardinal `κ`. Its partial frames are `κ`-frames. -/
def cardLt (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hreg : κ.IsRegular) :
    SelectionFunction.{u} where
  selected _ := {G | Cardinal.mk G < κ}
  singleton_mem x := by
    change Cardinal.mk ({x} : Set _) < κ; simpa using Cardinal.one_lt_aleph0.trans_le hκ
  inf_mem {A _ _ G H} hG hH := by
    change Cardinal.mk {z : A | ∃ x ∈ G, ∃ y ∈ H, z = x ⊓ y} < κ
    have heq : {z : A | ∃ x ∈ G, ∃ y ∈ H, z = x ⊓ y} =
        Set.range (fun p : G × H ↦ p.1.val ⊓ p.2.val) := by ext z; simp [eq_comm]
    rw [heq]; refine Cardinal.mk_range_le.trans_lt ?_
    simpa [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mul_lt_of_lt hκ hG hH
  sup_mem {A _ _ G H} hG hH := by
    change Cardinal.mk {z : A | ∃ x ∈ G, ∃ y ∈ H, IsLUB {x, y} z} < κ
    obtain ⟨f, hf⟩ := exists_range_lub_of_pair G H
    rw [hf]; refine (Cardinal.mk_range_le.trans (Cardinal.mk_subtype_le _)).trans_lt ?_
    simpa [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mul_lt_of_lt hκ hG hH
  sUnion_mem _ hG hH :=
    (Cardinal.card_biUnion_lt_iff_forall_of_isRegular hreg hG).mpr fun x hx ↦ (hH x hx).1
  image_mem _ _ hG := Cardinal.mk_image_le.trans_lt hG
  exists_preimage_mem f _ hH hHsel := by
    obtain ⟨g, hg⟩ := exists_section_of_subset_range f hH
    exact ⟨Set.range g, Cardinal.mk_range_le.trans_lt hHsel, hg⟩
  sub_mem _ _ hG := by
    change Cardinal.mk _ < κ; change Cardinal.mk (Subtype.val '' _) < κ at hG
    rwa [Cardinal.mk_image_eq Subtype.val_injective] at hG
  finite_mem hF := (Cardinal.mk_set_lt_aleph0_iff.mpr hF).trans_le hκ
  subset_of_cover hGH hH _ := (Cardinal.mk_le_mk_of_subset hGH).trans_lt hH
  refinement hXY hX := by
    obtain ⟨g, hsub, href⟩ := exists_refinement_range hXY
    exact ⟨Set.range g, Cardinal.mk_range_le.trans_lt hX, hsub, href⟩

/-- Unfolding equation for `PaperLib.Order.SelectionFunction.cardLt`. -/
theorem cardLt_selected_def (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hreg : κ.IsRegular)
    (A : Type u) [SemilatticeInf A] [OrderTop A] :
    (cardLt κ hκ hreg).selected A = {G : Set A | Cardinal.mk G < κ} := by rfl

@[simp, grind =] lemma mem_cardLt_selected {κ : Cardinal.{u}} {hκ : Cardinal.aleph0 ≤ κ}
    {hreg : κ.IsRegular} {A : Type u} [SemilatticeInf A] [OrderTop A] {G : Set A} :
    G ∈ (cardLt κ hκ hreg).selected A ↔ Cardinal.mk G < κ := by rfl

/-- The finite selection function designating all finite subsets of every meet-semilattice with
top. Its partial frames are precisely bounded distributive lattices. -/
def finite : SelectionFunction.{u} where
  selected _ := {G | G.Finite}
  singleton_mem x := Set.finite_singleton x
  inf_mem hG hH := by rw [setOf_inf_eq_image2]; exact Set.Finite.image2 (· ⊓ ·) hG hH
  sup_mem {A _ _ G H} hG hH := by
    obtain ⟨f, hf⟩ := exists_range_lub_of_pair G H
    have := hG.to_subtype; have := hH.to_subtype
    change ({z : A | ∃ x ∈ G, ∃ y ∈ H, IsLUB {x, y} z}).Finite
    rw [hf]; exact Set.finite_range f
  sUnion_mem _ hG hH := Set.Finite.biUnion hG fun x hx ↦ (hH x hx).1
  image_mem f _ hG := Set.Finite.image f hG
  exists_preimage_mem f _ hH hHsel := by
    obtain ⟨g, hg⟩ := exists_section_of_subset_range f hH
    have := hHsel.to_subtype; exact ⟨Set.range g, Set.finite_range g, hg⟩
  sub_mem _ _ hG := Set.Finite.of_finite_image hG Subtype.val_injective.injOn
  finite_mem hF := hF; subset_of_cover hGH hH _ := Set.Finite.subset hH hGH
  refinement hXY hX := by
    obtain ⟨g, hsub, href⟩ := exists_refinement_range hXY
    have := hX.to_subtype; exact ⟨Set.range g, Set.finite_range g, hsub, href⟩

/-- Unfolding equation for `PaperLib.Order.SelectionFunction.finite.selected`. -/
theorem finite_selected_def (A : Type u) [SemilatticeInf A] [OrderTop A] :
    finite.selected A = {G : Set A | G.Finite} := by rfl

@[simp, grind =] lemma mem_finite_selected {A : Type u} [SemilatticeInf A] [OrderTop A]
    {G : Set A} : G ∈ finite.selected A ↔ G.Finite := by rfl

/-- The finite selection function coincides with `cardLt` at `Cardinal.aleph0`. -/
theorem finite_eq_cardLt_aleph0 :
    finite.{u} = cardLt Cardinal.aleph0 le_rfl Cardinal.isRegular_aleph0 := by
  ext A _ _ G
  simp only [mem_finite_selected, mem_cardLt_selected, Cardinal.mk_set_lt_aleph0_iff]

end SelectionFunction

namespace PartialFrame

/-- Every `PaperLib.Order.PartialFrame SelectionFunction.all L` carries a full `Order.Frame L`
structure whose `≤`, `⊓`, `⊔`, `⊤`, and `⊥` agree definitionally with those of `L` and whose
`sSup` is `PaperLib.Order.PartialFrame.sJoin`. -/
@[expose, instance_reducible]
noncomputable def toFrameOfAll {L : Type u} [DistribLattice L] [BoundedOrder L]
    [PartialFrame SelectionFunction.all L] : _root_.Order.Frame L :=
  let _ : SupSet L := ⟨PartialFrame.sJoin⟩
  let hLUB : ∀ B : Set L, IsLUB B (sSup B) := fun B ↦
    PartialFrame.isLUB_sJoin (S := SelectionFunction.all) (SelectionFunction.mem_all_selected B)
  let hc : CompleteLattice L :=
    { ‹DistribLattice L›.toLattice, ‹BoundedOrder L› with
      sSup := PartialFrame.sJoin
      sInf := fun s ↦ PartialFrame.sJoin (lowerBounds s)
      isLUB_sSup := hLUB
      isGLB_sInf := fun s ↦ isLUB_lowerBounds.mp (hLUB (lowerBounds s)) }
  @_root_.Order.Frame.ofMinimalAxioms L hc
    { inf_sSup_le_iSup_inf := fun a B ↦ by
        have h := PartialFrame.inf_isLUB (S := SelectionFunction.all) a
          (SelectionFunction.mem_all_selected B) (hLUB B)
        refine h.2 ?_; rintro _ ⟨b, hb, rfl⟩
        exact @le_iSup₂ L L (fun b ↦ b ∈ B) hc (fun b _ ↦ a ⊓ b) b hb }

private lemma inf_finset_sup {L : Type u} [DistribLattice L] [OrderBot L]
    (a : L) (F : Finset L) : a ⊓ F.sup id = F.sup (fun b ↦ a ⊓ b) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert x s _ ih => rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]; rfl

private lemma isLUB_finset_sup {L : Type u} [SemilatticeSup L] [OrderBot L]
    {B : Set L} (hB : B.Finite) : IsLUB B (hB.toFinset.sup id) :=
  ⟨fun _ hb ↦ Finset.le_sup (f := id) (hB.mem_toFinset.mpr hb),
    fun _ hu ↦ Finset.sup_le fun _ hb ↦ hu (hB.mem_toFinset.mp hb)⟩

/-- Every bounded distributive lattice is canonically a partial frame for the finite selection
function `PaperLib.Order.SelectionFunction.finite`. -/
instance instPartialFrameFinite {L : Type u} [DistribLattice L] [BoundedOrder L] :
    PartialFrame SelectionFunction.finite L where
  exists_isLUB hB :=
    have hB' := SelectionFunction.mem_finite_selected.mp hB
    ⟨hB'.toFinset.sup id, isLUB_finset_sup hB'⟩
  inf_isLUB a B s hB hs := by
    have hB' : B.Finite := SelectionFunction.mem_finite_selected.mp hB
    rw [hs.unique (isLUB_finset_sup hB'), inf_finset_sup]
    refine ⟨?_, fun _ hu ↦ Finset.sup_le fun b hb ↦ hu ⟨b, hB'.mem_toFinset.mp hb, rfl⟩⟩
    rintro _ ⟨b, hb, rfl⟩; exact Finset.le_sup (f := fun b ↦ a ⊓ b) (hB'.mem_toFinset.mpr hb)

end PartialFrame
end Order
end PaperLib
