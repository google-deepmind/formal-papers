module

public import Mathlib.Basic.Real.Basic

/-!
# Bishop Sets (Bundled Setoids), Functions, Embeddings, and Subsets

This module develops the foundational setoid layer of Bishop set theory ($\mathrm{BST}$):
bundled Bishop sets (`BishopSet`), equality-preserving Bishop functions (`BishopFun`),
embeddings and surjections, pointwise real-valued function operations, Bishop isomorphisms
(`BishopEquiv` and `BishopSet.Equiv`), Bishop subsets (`BishopSubset`), and the subset-equivalence
theorem showing that mutually witnessing subset inclusions induce a Bishop isomorphism.

## Main declarations

- `PaperLib.Topology.BishopSet`, `PaperLib.Topology.BishopSet.ofType`,
  `PaperLib.Topology.BishopSet.real`, `PaperLib.Topology.BishopSet.nat`,
  `PaperLib.Topology.BishopSet.prod`, `PaperLib.Topology.BishopSet.IsExtensional`,
  `PaperLib.Topology.BishopSet.extSubset`, `PaperLib.Topology.BishopSet.diagonal`,
  `PaperLib.Topology.BishopSet.isExtensional_equiv`, `PaperLib.Topology.BishopSet.opSet`,
  `PaperLib.Topology.BishopSet.depOpSet`, `PaperLib.Topology.BishopSet.funSet`,
  `PaperLib.Topology.BishopSet.Equiv`: bundled setoids and canonical constructions.
- `PaperLib.Topology.BishopFun`, `PaperLib.Topology.BishopFun.id`,
  `PaperLib.Topology.BishopFun.comp`, `PaperLib.Topology.BishopFun.constFun`,
  `PaperLib.Topology.BishopFun.fst`, `PaperLib.Topology.BishopFun.snd`,
  `PaperLib.Topology.BishopFun.prodMk`, `PaperLib.Topology.BishopFun.prodMap`,
  `PaperLib.Topology.BishopFun.extSubtypeVal`, `PaperLib.Topology.BishopFun.IsEmbedding`,
  `PaperLib.Topology.BishopFun.IsSurjective`: equality-preserving maps and combinators.
- `PaperLib.Topology.BishopFun.ofType_equiv_iff_eq`,
  `PaperLib.Topology.BishopFun.real_equiv_iff_eq`, `PaperLib.Topology.BishopFun.const`,
  `PaperLib.Topology.BishopFun.compReal`, `PaperLib.Topology.BishopFun.absFun`,
  `PaperLib.Topology.BishopFun.maxFun`, `PaperLib.Topology.BishopFun.minFun`: real-valued Bishop
  functions and pointwise algebraic/lattice operations.
- `PaperLib.Topology.BishopEquiv`, `PaperLib.Topology.BishopEquiv.refl`,
  `PaperLib.Topology.BishopEquiv.symm`, `PaperLib.Topology.BishopEquiv.trans`: Bishop
  isomorphisms and equivalence of Bishop sets.
- `PaperLib.Topology.BishopSubset`, `PaperLib.Topology.BishopSubset.ofExtSubset`,
  `PaperLib.Topology.BishopSubset.SubsetInclusion`, `PaperLib.Topology.BishopSubset.SubsetEquiv`,
  `PaperLib.Topology.BishopSubset.isEmbedding_of_subsetMap`,
  `PaperLib.Topology.BishopSubset.subsetMap_unique`,
  `PaperLib.Topology.BishopSubset.equivOfWitnesses`,
  `PaperLib.Topology.BishopSubset.equiv_of_subsetEquiv`: subsets of Bishop sets and subset
  equivalence.
- `PaperLib.Topology.BishopSet.intModTwo`, `PaperLib.Topology.BishopFun.intModTwoParity`:
  concrete non-degenerate witnesses on `ℤ`.

## References

* Iosif Petrakis, *Direct spectra of Bishop spaces and their limits*, arXiv:1907.03273 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Topology

/-! ### Bundled Bishop Sets -/

/-- A *Bishop set* is a carrier type equipped with an equivalence relation (`Setoid`). -/
structure BishopSet.{u} where
  /-- The underlying carrier type of a Bishop set. -/
  carrier : Type u
  /-- The equivalence relation witnessing Bishop equality on `carrier`. -/
  setoid : Setoid carrier

section BishopSetTheory

universe u v w t

namespace BishopSet

/-- Coercion of a `BishopSet` to its underlying carrier type. -/
instance instCoeSortType : CoeSort BishopSet.{u} (Type u) := ⟨BishopSet.carrier⟩

/-- The canonical `Setoid` instance on the carrier of a `BishopSet`. -/
instance instSetoid (X : BishopSet.{u}) : Setoid X := X.setoid

/-- Equip any type `α` with propositional equality `Eq` as a `BishopSet`. -/
@[expose] def ofType (α : Type u) : BishopSet.{u} := ⟨α, ⟨(· = ·), eq_equivalence⟩⟩

/-- Equivalence in `BishopSet.ofType α` coincides with propositional equality. -/
@[simp] lemma ofType_equiv_iff {α : Type u} {x y : BishopSet.ofType α} : x ≈ y ↔ x = y := Iff.rfl

/-- The Bishop set of real numbers equipped with propositional equality. -/
@[expose] def real : BishopSet.{0} := ofType ℝ

/-- Equivalence in `BishopSet.real` coincides with propositional equality on $\mathbb{R}$. -/
@[simp] lemma real_equiv_iff {x y : BishopSet.real} : x ≈ y ↔ x = y := Iff.rfl

/-- The Bishop set of natural numbers equipped with propositional equality. -/
@[expose] def nat : BishopSet.{0} := ofType ℕ

/-- Equivalence in `BishopSet.nat` coincides with propositional equality on $\mathbb{N}$. -/
@[simp] lemma nat_equiv_iff {x y : BishopSet.nat} : x ≈ y ↔ x = y := Iff.rfl

/-- Binary Cartesian product of two Bishop sets `X` and `Y` with componentwise equality. -/
@[expose] def prod (X : BishopSet.{u}) (Y : BishopSet.{v}) : BishopSet.{max u v} :=
  ⟨X × Y, ⟨fun p q ↦ p.1 ≈ q.1 ∧ p.2 ≈ q.2,
    ⟨fun p ↦ ⟨Setoid.refl p.1, Setoid.refl p.2⟩,
      fun h ↦ ⟨Setoid.symm h.1, Setoid.symm h.2⟩,
      fun h₁ h₂ ↦ ⟨Setoid.trans h₁.1 h₂.1, Setoid.trans h₁.2 h₂.2⟩⟩⟩⟩

/-- Equivalence in the product Bishop set `X.prod Y` holds componentwise. -/
@[simp] lemma prod_equiv_iff {X : BishopSet.{u}} {Y : BishopSet.{v}} {p q : X.prod Y} :
    p ≈ q ↔ p.1 ≈ q.1 ∧ p.2 ≈ q.2 := Iff.rfl

/-- A predicate `P : X → Prop` on `X` is *extensional* if it respects Bishop equality on `X`. -/
@[expose] def IsExtensional (X : BishopSet.{u}) (P : X → Prop) : Prop :=
  ∀ ⦃x y : X⦄, x ≈ y → P x → P y

/-- Definitional unfolding of `BishopSet.IsExtensional`. -/
lemma isExtensional_def (X : BishopSet.{u}) (P : X → Prop) :
    X.IsExtensional P = ∀ ⦃x y : X⦄, x ≈ y → P x → P y := rfl

/-- Characterization of `BishopSet.IsExtensional`. -/
lemma isExtensional_iff {X : BishopSet.{u}} {P : X → Prop} :
    X.IsExtensional P ↔ ∀ ⦃x y : X⦄, x ≈ y → P x → P y := Iff.rfl

/-- Extensional predicates are invariant under Bishop equivalence. -/
lemma IsExtensional.iff {X : BishopSet.{u}} {P : X → Prop} (hP : X.IsExtensional P)
    {x y : X} (h : x ≈ y) : P x ↔ P y := ⟨hP h, hP (Setoid.symm h)⟩

/-- Subset of `X` carved out by `P : X → Prop`, inheriting the setoid from `X`. -/
@[expose] def extSubset (X : BishopSet.{u}) (P : X → Prop) : BishopSet.{u} :=
  ⟨{x : X // P x}, ⟨fun a b ↦ a.val ≈ b.val,
    ⟨fun a ↦ Setoid.refl a.val, fun h ↦ Setoid.symm h, fun h₁ h₂ ↦ Setoid.trans h₁ h₂⟩⟩⟩

/-- Equivalence in `X.extSubset P` coincides with equivalence of underlying elements in `X`. -/
@[simp] lemma extSubset_equiv_iff {X : BishopSet.{u}} {P : X → Prop} {a b : X.extSubset P} :
    a ≈ b ↔ a.val ≈ b.val := Iff.rfl

/-- Diagonal of `X` as the extensional subset of `X.prod X` where the coordinates match. -/
@[expose] def diagonal (X : BishopSet.{u}) : BishopSet.{u} :=
  (X.prod X).extSubset (fun p ↦ p.1 ≈ p.2)

/-- Equivalence in `X.diagonal` holds componentwise on the underlying pairs. -/
@[simp] lemma diagonal_equiv_iff {X : BishopSet.{u}} {a b : X.diagonal} :
    a ≈ b ↔ a.val.1 ≈ b.val.1 ∧ a.val.2 ≈ b.val.2 := Iff.rfl

/-- The Bishop equality relation on `X` is an extensional predicate on `X.prod X`. -/
theorem isExtensional_equiv (X : BishopSet.{u}) :
    (X.prod X).IsExtensional (fun p ↦ p.1 ≈ p.2) :=
  fun _ _ hpq hp ↦ Setoid.trans (Setoid.symm hpq.1) (Setoid.trans hp hpq.2)

/-- Bishop set of unbundled operations `X → Y` equipped with pointwise equivalence. -/
@[expose] def opSet (X : BishopSet.{u}) (Y : BishopSet.{v}) : BishopSet.{max u v} :=
  ⟨X → Y, ⟨fun f g ↦ ∀ x : X, f x ≈ g x,
    ⟨fun f x ↦ Setoid.refl (f x), fun h x ↦ Setoid.symm (h x),
      fun h₁ h₂ x ↦ Setoid.trans (h₁ x) (h₂ x)⟩⟩⟩

/-- Equivalence in `X.opSet Y` holds pointwise on `X`. -/
lemma opSet_equiv_iff {X : BishopSet.{u}} {Y : BishopSet.{v}} {f g : X.opSet Y} :
    f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- Bishop set of dependent operations over `F : I → BishopSet` with pointwise equivalence. -/
@[expose] def depOpSet {I : BishopSet.{u}} (F : I → BishopSet.{v}) : BishopSet.{max u v} :=
  ⟨∀ i : I, F i, ⟨fun Φ Ψ ↦ ∀ i : I, Φ i ≈ Ψ i,
    ⟨fun Φ i ↦ Setoid.refl (Φ i), fun h i ↦ Setoid.symm (h i),
      fun h₁ h₂ i ↦ Setoid.trans (h₁ i) (h₂ i)⟩⟩⟩

/-- Equivalence in `BishopSet.depOpSet F` holds pointwise at every index `i : I`. -/
lemma depOpSet_equiv_iff {I : BishopSet.{u}} {F : I → BishopSet.{v}}
    {Φ Ψ : BishopSet.depOpSet F} : Φ ≈ Ψ ↔ ∀ i : I, Φ i ≈ Ψ i := Iff.rfl

end BishopSet

/-! ### Bishop Functions, Combinators, Embeddings, and Real-Valued Algebra -/

/-- A *Bishop function* from `X` to `Y` is an operation `X → Y` preserving Bishop equality. -/
structure BishopFun (X : BishopSet.{u}) (Y : BishopSet.{v}) where
  /-- The underlying operation from `X` to `Y`. -/
  toFun : X → Y
  /-- Preservation of Bishop equality under `toFun`. -/
  map_rel' : ∀ ⦃x y : X⦄, x ≈ y → toFun x ≈ toFun y

namespace BishopFun

section Basic

variable {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}} {W : BishopSet.{t}}

/-- Coercion of a `BishopFun X Y` to its underlying operation `X → Y`. -/
instance instFunLike : FunLike (BishopFun X Y) X Y :=
  ⟨BishopFun.toFun, fun f g h ↦ by cases f; cases g; congr⟩

/-- The `toFun` field of a `BishopFun` agrees with its function coercion. -/
@[simp] lemma toFun_eq_coe (f : BishopFun X Y) : f.toFun = ⇑f := rfl

/-- Coercion of `BishopFun.mk f hf` recovers `f`. -/
@[simp] lemma coe_mk (f : X → Y) (hf : ∀ ⦃x y : X⦄, x ≈ y → f x ≈ f y) : ⇑(mk f hf) = f := rfl

/-- Coercion of a `BishopFun` to an operation is injective. -/
lemma coe_injective : Function.Injective ((↑) : BishopFun X Y → X → Y) := DFunLike.coe_injective

/-- Two `BishopFun`s with equal coerced operations are equal. -/
lemma coe_inj {f g : BishopFun X Y} (h : (f : X → Y) = g) : f = g := DFunLike.ext' h

/-- Extensionality for `BishopFun`s: two Bishop functions agreeing at every point are equal. -/
@[ext] lemma ext {f g : BishopFun X Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

/-- A `BishopFun` maps equivalent inputs in `X` to equivalent outputs in `Y`. -/
lemma map_rel (f : BishopFun X Y) {x y : X} (h : x ≈ y) : f x ≈ f y := f.map_rel' h

/-- Pointwise Bishop equivalence on `BishopFun X Y`. -/
instance instSetoid : Setoid (BishopFun X Y) :=
  ⟨fun f g ↦ ∀ x : X, f x ≈ g x,
    ⟨fun f x ↦ Setoid.refl (f x), fun h x ↦ Setoid.symm (h x),
      fun h₁ h₂ x ↦ Setoid.trans (h₁ x) (h₂ x)⟩⟩

/-- Equivalence of `BishopFun`s holds pointwise on `X`. -/
lemma equiv_iff {f g : BishopFun X Y} : f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

end Basic

end BishopFun

namespace BishopSet

/-- The Bishop set of all Bishop functions from `X` to `Y` with pointwise equivalence. -/
@[expose] def funSet (X : BishopSet.{u}) (Y : BishopSet.{v}) : BishopSet.{max u v} :=
  ⟨BishopFun X Y, inferInstance⟩

/-- Morphisms in `X.funSet Y` coerce to functions `X → Y`. -/
instance instFunLikeFunSet (X : BishopSet.{u}) (Y : BishopSet.{v}) :
    FunLike (X.funSet Y) X Y :=
  inferInstanceAs (FunLike (BishopFun X Y) X Y)

/-- Equivalence in `X.funSet Y` holds pointwise on `X`. -/
lemma funSet_equiv_iff {X : BishopSet.{u}} {Y : BishopSet.{v}} {f g : X.funSet Y} :
    f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

end BishopSet

namespace BishopFun

section Basic

variable {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}} {W : BishopSet.{t}}

/-- The identity Bishop function on a Bishop set `X`. -/
@[expose] def id (X : BishopSet.{u}) : BishopFun X X := ⟨_root_.id, fun _ _ h ↦ h⟩

/-- Evaluation of the identity Bishop function `BishopFun.id X`. -/
@[simp] lemma id_apply (X : BishopSet.{u}) (x : X) : BishopFun.id X x = x := rfl

/-- Composition of Bishop functions `g : BishopFun Y Z` and `f : BishopFun X Y`. -/
@[expose] def comp (g : BishopFun Y Z) (f : BishopFun X Y) : BishopFun X Z :=
  ⟨fun x ↦ g (f x), fun _ _ h ↦ g.map_rel (f.map_rel h)⟩

/-- Evaluation of a composite Bishop function `g.comp f`. -/
@[simp] lemma comp_apply (g : BishopFun Y Z) (f : BishopFun X Y) (x : X) : g.comp f x = g (f x) :=
  rfl

/-- Left identity law for `BishopFun.comp`. -/
@[simp] lemma id_comp (f : BishopFun X Y) : (BishopFun.id Y).comp f = f := rfl

/-- Right identity law for `BishopFun.comp`. -/
@[simp] lemma comp_id (f : BishopFun X Y) : f.comp (BishopFun.id X) = f := rfl

/-- Associativity of `BishopFun.comp`. -/
@[simp] lemma comp_assoc (h : BishopFun Z W) (g : BishopFun Y Z) (f : BishopFun X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Composition of Bishop functions respects pointwise Bishop equivalence. -/
lemma comp_congr {g₁ g₂ : BishopFun Y Z} {f₁ f₂ : BishopFun X Y}
    (hg : g₁ ≈ g₂) (hf : f₁ ≈ f₂) : g₁.comp f₁ ≈ g₂.comp f₂ :=
  fun x ↦ Setoid.trans (g₁.map_rel (hf x)) (hg (f₂ x))

/-- Constant Bishop function from `X` to `Y` taking every element to `y : Y`. -/
@[expose] def constFun (X : BishopSet.{u}) {Y : BishopSet.{v}} (y : Y) : BishopFun X Y :=
  ⟨fun _ ↦ y, fun _ _ _ ↦ Setoid.refl y⟩

/-- Evaluation of `BishopFun.constFun`. -/
@[simp] lemma constFun_apply (X : BishopSet.{u}) {Y : BishopSet.{v}} (y : Y) (x : X) :
    constFun X y x = y := rfl

/-- First coordinate projection out of the product Bishop set `X.prod Y`. -/
@[expose] def fst (X : BishopSet.{u}) (Y : BishopSet.{v}) : BishopFun (X.prod Y) X :=
  ⟨Prod.fst, fun _ _ h ↦ h.1⟩

/-- Evaluation of the first projection `BishopFun.fst`. -/
@[simp] lemma fst_apply (X : BishopSet.{u}) (Y : BishopSet.{v}) (p : X.prod Y) : fst X Y p = p.1 :=
  rfl

/-- First projection on a pair in `X.prod Y`. -/
@[simp] lemma fst_mk (X : BishopSet.{u}) (Y : BishopSet.{v}) (x : X) (y : Y) :
    fst X Y (x, y) = x := rfl

/-- Second coordinate projection out of the product Bishop set `X.prod Y`. -/
@[expose] def snd (X : BishopSet.{u}) (Y : BishopSet.{v}) : BishopFun (X.prod Y) Y :=
  ⟨Prod.snd, fun _ _ h ↦ h.2⟩

/-- Evaluation of the second projection `BishopFun.snd`. -/
@[simp] lemma snd_apply (X : BishopSet.{u}) (Y : BishopSet.{v}) (p : X.prod Y) : snd X Y p = p.2 :=
  rfl

/-- Second projection on a pair in `X.prod Y`. -/
@[simp] lemma snd_mk (X : BishopSet.{u}) (Y : BishopSet.{v}) (x : X) (y : Y) :
    snd X Y (x, y) = y := rfl

/-- Pairing of two Bishop functions `f : BishopFun X Y` and `g : BishopFun X Z` into `Y.prod Z`. -/
@[expose] def prodMk (f : BishopFun X Y) (g : BishopFun X Z) : BishopFun X (Y.prod Z) :=
  ⟨fun x ↦ (f x, g x), fun _ _ h ↦ ⟨f.map_rel h, g.map_rel h⟩⟩

/-- Evaluation of `BishopFun.prodMk`. -/
@[simp] lemma prodMk_apply (f : BishopFun X Y) (g : BishopFun X Z) (x : X) :
    f.prodMk g x = (f x, g x) := rfl

/-- Product map of two Bishop functions `f : BishopFun X Y` and `g : BishopFun Z W`. -/
@[expose] def prodMap (f : BishopFun X Y) (g : BishopFun Z W) : BishopFun (X.prod Z) (Y.prod W) :=
  ⟨fun p ↦ (f p.1, g p.2), fun _ _ h ↦ ⟨f.map_rel h.1, g.map_rel h.2⟩⟩

/-- Evaluation of `BishopFun.prodMap`. -/
@[simp] lemma prodMap_apply (f : BishopFun X Y) (g : BishopFun Z W) (p : X.prod Z) :
    f.prodMap g p = (f p.1, g p.2) := rfl

/-- Canonical inclusion Bishop function from `X.extSubset P` into `X`. -/
@[expose] def extSubtypeVal (X : BishopSet.{u}) (P : X → Prop) : BishopFun (X.extSubset P) X :=
  ⟨Subtype.val, fun _ _ h ↦ h⟩

/-- Evaluation of `BishopFun.extSubtypeVal`. -/
@[simp] lemma extSubtypeVal_apply (X : BishopSet.{u}) (P : X → Prop) (a : X.extSubset P) :
    extSubtypeVal X P a = a.val := rfl

end Basic

section EmbeddingAndSurjective

variable {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}} {W : BishopSet.{t}}

/-- A Bishop function `f : BishopFun X Y` is an *embedding* if `f x ≈ f y → x ≈ y`. -/
@[expose] def IsEmbedding (f : BishopFun X Y) : Prop := ∀ ⦃x y : X⦄, f x ≈ f y → x ≈ y

/-- Definitional unfolding of `BishopFun.IsEmbedding`. -/
lemma isEmbedding_def (f : BishopFun X Y) :
    f.IsEmbedding = ∀ ⦃x y : X⦄, f x ≈ f y → x ≈ y := rfl

/-- Characterization of `BishopFun.IsEmbedding`. -/
lemma isEmbedding_iff (f : BishopFun X Y) :
    f.IsEmbedding ↔ ∀ ⦃x y : X⦄, f x ≈ f y → x ≈ y := Iff.rfl

/-- The identity Bishop function `BishopFun.id X` is an embedding. -/
lemma isEmbedding_id (X : BishopSet.{u}) : (BishopFun.id X).IsEmbedding := fun _ _ h ↦ h

/-- The composition of two Bishop embeddings is an embedding. -/
lemma IsEmbedding.comp {g : BishopFun Y Z} {f : BishopFun X Y}
    (hg : g.IsEmbedding) (hf : f.IsEmbedding) : (g.comp f).IsEmbedding := fun _ _ h ↦ hf (hg h)

/-- If a composite `g.comp f` is a Bishop embedding, then `f` is a Bishop embedding. -/
lemma IsEmbedding.of_comp {g : BishopFun Y Z} {f : BishopFun X Y}
    (hgf : (g.comp f).IsEmbedding) : f.IsEmbedding := fun _ _ h ↦ hgf (g.map_rel h)

/-- The canonical inclusion `BishopFun.extSubtypeVal X P` is a Bishop embedding. -/
lemma isEmbedding_extSubtypeVal (X : BishopSet.{u}) (P : X → Prop) :
    (extSubtypeVal X P).IsEmbedding := fun _ _ h ↦ h

/-- The product map of two Bishop embeddings is a Bishop embedding. -/
lemma IsEmbedding.prodMap {f : BishopFun X Y} {g : BishopFun Z W}
    (hf : f.IsEmbedding) (hg : g.IsEmbedding) : (f.prodMap g).IsEmbedding :=
  fun _ _ h ↦ ⟨hf h.1, hg h.2⟩

/-- A Bishop function `f : BishopFun X Y` is *surjective* if `∀ y : Y, ∃ x : X, f x ≈ y`. -/
@[expose] def IsSurjective (f : BishopFun X Y) : Prop := ∀ y : Y, ∃ x : X, f x ≈ y

/-- Definitional unfolding of `BishopFun.IsSurjective`. -/
lemma isSurjective_def (f : BishopFun X Y) : f.IsSurjective = ∀ y : Y, ∃ x : X, f x ≈ y := rfl

/-- Characterization of `BishopFun.IsSurjective`. -/
lemma isSurjective_iff (f : BishopFun X Y) : f.IsSurjective ↔ ∀ y : Y, ∃ x : X, f x ≈ y := Iff.rfl

/-- The identity Bishop function `BishopFun.id X` is surjective. -/
lemma isSurjective_id (X : BishopSet.{u}) : (BishopFun.id X).IsSurjective :=
  fun y ↦ ⟨y, Setoid.refl y⟩

/-- The composition of two surjective Bishop functions is surjective. -/
lemma IsSurjective.comp {g : BishopFun Y Z} {f : BishopFun X Y}
    (hg : g.IsSurjective) (hf : f.IsSurjective) : (g.comp f).IsSurjective := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, Setoid.trans (g.map_rel hx) hy⟩

/-- The product map of two surjective Bishop functions is surjective. -/
lemma IsSurjective.prodMap {f : BishopFun X Y} {g : BishopFun Z W}
    (hf : f.IsSurjective) (hg : g.IsSurjective) : (f.prodMap g).IsSurjective := by
  intro p
  obtain ⟨x, hx⟩ := hf p.1
  obtain ⟨z, hz⟩ := hg p.2
  exact ⟨(x, z), ⟨hx, hz⟩⟩

end EmbeddingAndSurjective

section RealValued

variable {X : BishopSet.{u}} {Y : BishopSet.{v}}

/-- Pointwise equivalence of Bishop functions into `BishopSet.ofType α` coincides with equality. -/
theorem ofType_equiv_iff_eq {α : Type w} {f g : BishopFun X (BishopSet.ofType α)} :
    f ≈ g ↔ f = g :=
  ⟨fun h ↦ ext fun x ↦ BishopSet.ofType_equiv_iff.mp (h x), fun h ↦ h ▸ Setoid.refl f⟩

/-- Pointwise equivalence of real-valued Bishop functions coincides with equality. -/
theorem real_equiv_iff_eq {f g : BishopFun X BishopSet.real} : f ≈ g ↔ f = g :=
  ofType_equiv_iff_eq

/-- The constant real-valued Bishop function on `X` with value `a : ℝ`. -/
@[expose] def const (X : BishopSet.{u}) (a : ℝ) : BishopFun X BishopSet.real :=
  ⟨fun _ ↦ a, fun _ _ _ ↦ rfl⟩

/-- Evaluation of `BishopFun.const`. -/
@[simp] lemma const_apply (X : BishopSet.{u}) (a : ℝ) (x : X) : const X a x = a := rfl

/-- Post-composition of `f : BishopFun X BishopSet.real` with `φ : ℝ → ℝ`. -/
@[expose] def compReal (φ : ℝ → ℝ) (f : BishopFun X BishopSet.real) :
    BishopFun X BishopSet.real :=
  ⟨fun x ↦ φ (f x), fun _ _ h ↦ congrArg φ (f.map_rel h)⟩

/-- Evaluation of `BishopFun.compReal`. -/
@[simp] lemma compReal_apply (φ : ℝ → ℝ) (f : BishopFun X BishopSet.real) (x : X) :
    f.compReal φ x = φ (f x) := rfl

/-- Pointwise zero real-valued Bishop function. -/
instance instZeroReal : Zero (BishopFun X BishopSet.real) := ⟨⟨fun _ ↦ (0 : ℝ), fun _ _ _ ↦ rfl⟩⟩

/-- Evaluation of `0 : BishopFun X BishopSet.real`. -/
@[simp] lemma zero_apply (x : X) : (0 : BishopFun X BishopSet.real) x = (0 : ℝ) := rfl

/-- Pointwise unit real-valued Bishop function. -/
instance instOneReal : One (BishopFun X BishopSet.real) := ⟨⟨fun _ ↦ (1 : ℝ), fun _ _ _ ↦ rfl⟩⟩

/-- Evaluation of `1 : BishopFun X BishopSet.real`. -/
@[simp] lemma one_apply (x : X) : (1 : BishopFun X BishopSet.real) x = (1 : ℝ) := rfl

/-- Pointwise addition of real-valued Bishop functions. -/
instance instAddReal : Add (BishopFun X BishopSet.real) :=
  ⟨fun f g ↦ ⟨fun x ↦ @HAdd.hAdd ℝ ℝ ℝ _ (f x) (g x),
    fun _ _ h ↦ congrArg₂ (@HAdd.hAdd ℝ ℝ ℝ _) (f.map_rel h) (g.map_rel h)⟩⟩

/-- Evaluation of pointwise addition on `BishopFun X BishopSet.real`. -/
@[simp] lemma add_apply (f g : BishopFun X BishopSet.real) (x : X) :
    (f + g) x = @HAdd.hAdd ℝ ℝ ℝ _ (f x) (g x) := rfl

/-- Pointwise negation of a real-valued Bishop function. -/
instance instNegReal : Neg (BishopFun X BishopSet.real) :=
  ⟨fun f ↦ ⟨fun x ↦ @Neg.neg ℝ _ (f x), fun _ _ h ↦ congrArg (@Neg.neg ℝ _) (f.map_rel h)⟩⟩

/-- Evaluation of pointwise negation on `BishopFun X BishopSet.real`. -/
@[simp] lemma neg_apply (f : BishopFun X BishopSet.real) (x : X) :
    (-f) x = @Neg.neg ℝ _ (f x) := rfl

/-- Pointwise subtraction of real-valued Bishop functions. -/
instance instSubReal : Sub (BishopFun X BishopSet.real) :=
  ⟨fun f g ↦ ⟨fun x ↦ @HSub.hSub ℝ ℝ ℝ _ (f x) (g x),
    fun _ _ h ↦ congrArg₂ (@HSub.hSub ℝ ℝ ℝ _) (f.map_rel h) (g.map_rel h)⟩⟩

/-- Evaluation of pointwise subtraction on `BishopFun X BishopSet.real`. -/
@[simp] lemma sub_apply (f g : BishopFun X BishopSet.real) (x : X) :
    (f - g) x = @HSub.hSub ℝ ℝ ℝ _ (f x) (g x) := rfl

/-- Pointwise multiplication of real-valued Bishop functions. -/
instance instMulReal : Mul (BishopFun X BishopSet.real) :=
  ⟨fun f g ↦ ⟨fun x ↦ @HMul.hMul ℝ ℝ ℝ _ (f x) (g x),
    fun _ _ h ↦ congrArg₂ (@HMul.hMul ℝ ℝ ℝ _) (f.map_rel h) (g.map_rel h)⟩⟩

/-- Evaluation of pointwise multiplication on `BishopFun X BishopSet.real`. -/
@[simp] lemma mul_apply (f g : BishopFun X BishopSet.real) (x : X) :
    (f * g) x = @HMul.hMul ℝ ℝ ℝ _ (f x) (g x) := rfl

/-- Pointwise scalar multiplication of a real-valued Bishop function by `c : ℝ`. -/
instance instSMulReal : SMul ℝ (BishopFun X BishopSet.real) :=
  ⟨fun c f ↦ ⟨fun x ↦ @HMul.hMul ℝ ℝ ℝ _ c (f x),
    fun _ _ h ↦ congrArg (@HMul.hMul ℝ ℝ ℝ _ c) (f.map_rel h)⟩⟩

/-- Evaluation of pointwise `ℝ`-scalar multiplication on `BishopFun X BishopSet.real`. -/
@[simp] lemma smul_apply (c : ℝ) (f : BishopFun X BishopSet.real) (x : X) :
    (c • f) x = @HMul.hMul ℝ ℝ ℝ _ c (f x) := rfl

/-- Pointwise absolute value of a real-valued Bishop function. -/
@[expose] def absFun (f : BishopFun X BishopSet.real) : BishopFun X BishopSet.real :=
  ⟨fun x ↦ @abs ℝ _ _ (f x), fun _ _ h ↦ congrArg (@abs ℝ _ _) (f.map_rel h)⟩

/-- Evaluation of `BishopFun.absFun`. -/
@[simp] lemma absFun_apply (f : BishopFun X BishopSet.real) (x : X) :
    f.absFun x = @abs ℝ _ _ (f x) := rfl

/-- Pointwise maximum of two real-valued Bishop functions. -/
@[expose] def maxFun (f g : BishopFun X BishopSet.real) : BishopFun X BishopSet.real :=
  ⟨fun x ↦ @max ℝ _ (f x) (g x), fun _ _ h ↦ congrArg₂ (@max ℝ _) (f.map_rel h) (g.map_rel h)⟩

/-- Evaluation of `BishopFun.maxFun`. -/
@[simp] lemma maxFun_apply (f g : BishopFun X BishopSet.real) (x : X) :
    (f.maxFun g) x = @max ℝ _ (f x) (g x) := rfl

/-- Pointwise minimum of two real-valued Bishop functions. -/
@[expose] def minFun (f g : BishopFun X BishopSet.real) : BishopFun X BishopSet.real :=
  ⟨fun x ↦ @min ℝ _ (f x) (g x), fun _ _ h ↦ congrArg₂ (@min ℝ _) (f.map_rel h) (g.map_rel h)⟩

/-- Evaluation of `BishopFun.minFun`. -/
@[simp] lemma minFun_apply (f g : BishopFun X BishopSet.real) (x : X) :
    (f.minFun g) x = @min ℝ _ (f x) (g x) := rfl

/-- Pre-composition commutes with `BishopFun.compReal`. -/
@[simp] lemma compReal_comp (φ : ℝ → ℝ) (f : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    (f.compReal φ).comp g = (f.comp g).compReal φ := rfl

/-- Pre-composition of `BishopFun.const` yields `BishopFun.const` on the domain. -/
@[simp] lemma const_comp (a : ℝ) (g : BishopFun X Y) : (const Y a).comp g = const X a := rfl

/-- Pre-composition distributes over pointwise addition of real-valued Bishop functions. -/
@[simp] lemma add_comp (f₁ f₂ : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    (f₁ + f₂).comp g = f₁.comp g + f₂.comp g := rfl

/-- Pre-composition distributes over pointwise subtraction of real-valued Bishop functions. -/
@[simp] lemma sub_comp (f₁ f₂ : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    (f₁ - f₂).comp g = f₁.comp g - f₂.comp g := rfl

/-- Pre-composition distributes over pointwise multiplication of real-valued Bishop functions. -/
@[simp] lemma mul_comp (f₁ f₂ : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    (f₁ * f₂).comp g = f₁.comp g * f₂.comp g := rfl

/-- Pre-composition commutes with pointwise `ℝ`-scalar multiplication. -/
@[simp] lemma smul_comp (c : ℝ) (f : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    (c • f).comp g = c • (f.comp g) := rfl

/-- Pre-composition commutes with pointwise negation. -/
@[simp] lemma neg_comp (f : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    (-f).comp g = -(f.comp g) := rfl

/-- Pre-composition preserves the zero real-valued Bishop function. -/
@[simp] lemma zero_comp (g : BishopFun X Y) : (0 : BishopFun Y BishopSet.real).comp g = 0 := rfl

/-- Pre-composition preserves the unit real-valued Bishop function. -/
@[simp] lemma one_comp (g : BishopFun X Y) : (1 : BishopFun Y BishopSet.real).comp g = 1 := rfl

/-- Pre-composition commutes with `BishopFun.absFun`. -/
@[simp] lemma absFun_comp (f : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    f.absFun.comp g = (f.comp g).absFun := rfl

/-- Pre-composition commutes with `BishopFun.maxFun`. -/
@[simp] lemma maxFun_comp (f₁ f₂ : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    (f₁.maxFun f₂).comp g = (f₁.comp g).maxFun (f₂.comp g) := rfl

/-- Pre-composition commutes with `BishopFun.minFun`. -/
@[simp] lemma minFun_comp (f₁ f₂ : BishopFun Y BishopSet.real) (g : BishopFun X Y) :
    (f₁.minFun f₂).comp g = (f₁.comp g).minFun (f₂.comp g) := rfl

end RealValued

end BishopFun

/-! ### Bishop Isomorphisms -/

/-- A *Bishop isomorphism* between `X` and `Y` consists of mutually inverse Bishop functions
up to Bishop equivalence. -/
structure BishopEquiv (X : BishopSet.{u}) (Y : BishopSet.{v}) where
  /-- The forward Bishop function from `X` to `Y`. -/
  toFun : BishopFun X Y
  /-- The inverse Bishop function from `Y` to `X`. -/
  invFun : BishopFun Y X
  /-- Left-inverse witness up to Bishop equivalence on `X`. -/
  left_inv : ∀ x : X, invFun (toFun x) ≈ x
  /-- Right-inverse witness up to Bishop equivalence on `Y`. -/
  right_inv : ∀ y : Y, toFun (invFun y) ≈ y

namespace BishopEquiv

variable {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}}

/-- Identity Bishop isomorphism on a Bishop set `X`. -/
@[expose] def refl (X : BishopSet.{u}) : BishopEquiv X X :=
  ⟨BishopFun.id X, BishopFun.id X, Setoid.refl, Setoid.refl⟩

/-- The forward map of `BishopEquiv.refl X` is `BishopFun.id X`. -/
@[simp] lemma refl_toFun (X : BishopSet.{u}) : (BishopEquiv.refl X).toFun = BishopFun.id X := rfl

/-- The inverse map of `BishopEquiv.refl X` is `BishopFun.id X`. -/
@[simp] lemma refl_invFun (X : BishopSet.{u}) : (BishopEquiv.refl X).invFun = BishopFun.id X := rfl

/-- Symmetry (inversion) of a Bishop isomorphism. -/
@[expose] def symm (e : BishopEquiv X Y) : BishopEquiv Y X :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

/-- The forward map of `e.symm` is `e.invFun`. -/
@[simp] lemma symm_toFun (e : BishopEquiv X Y) : e.symm.toFun = e.invFun := rfl

/-- The inverse map of `e.symm` is `e.toFun`. -/
@[simp] lemma symm_invFun (e : BishopEquiv X Y) : e.symm.invFun = e.toFun := rfl

/-- Double symmetry of a Bishop isomorphism is the identity. -/
@[simp] lemma symm_symm (e : BishopEquiv X Y) : e.symm.symm = e := rfl

/-- Transitivity (composition) of Bishop isomorphisms. -/
@[expose] def trans (e₁ : BishopEquiv X Y) (e₂ : BishopEquiv Y Z) : BishopEquiv X Z where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv x := Setoid.trans (e₁.invFun.map_rel (e₂.left_inv (e₁.toFun x))) (e₁.left_inv x)
  right_inv z := Setoid.trans (e₂.toFun.map_rel (e₁.right_inv (e₂.invFun z))) (e₂.right_inv z)

/-- The forward map of `e₁.trans e₂` is `e₂.toFun.comp e₁.toFun`. -/
@[simp] lemma trans_toFun (e₁ : BishopEquiv X Y) (e₂ : BishopEquiv Y Z) :
    (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := rfl

/-- The inverse map of `e₁.trans e₂` is `e₁.invFun.comp e₂.invFun`. -/
@[simp] lemma trans_invFun (e₁ : BishopEquiv X Y) (e₂ : BishopEquiv Y Z) :
    (e₁.trans e₂).invFun = e₁.invFun.comp e₂.invFun := rfl

/-- The forward map of a Bishop isomorphism is an embedding. -/
theorem isEmbedding_toFun (e : BishopEquiv X Y) : e.toFun.IsEmbedding := fun x₁ x₂ h ↦
  Setoid.trans (Setoid.symm (e.left_inv x₁)) (Setoid.trans (e.invFun.map_rel h) (e.left_inv x₂))

/-- The forward map of a Bishop isomorphism is surjective. -/
theorem isSurjective_toFun (e : BishopEquiv X Y) : e.toFun.IsSurjective :=
  fun y ↦ ⟨e.invFun y, e.right_inv y⟩

/-- The inverse map of a Bishop isomorphism is an embedding. -/
theorem isEmbedding_invFun (e : BishopEquiv X Y) : e.invFun.IsEmbedding :=
  e.symm.isEmbedding_toFun

/-- The inverse map of a Bishop isomorphism is surjective. -/
theorem isSurjective_invFun (e : BishopEquiv X Y) : e.invFun.IsSurjective :=
  e.symm.isSurjective_toFun

end BishopEquiv

namespace BishopSet

/-- Propositional equivalence of `X` and `Y` asserting the existence of a `BishopEquiv X Y`. -/
@[expose] def Equiv (X : BishopSet.{u}) (Y : BishopSet.{v}) : Prop := Nonempty (BishopEquiv X Y)

/-- Definitional unfolding of `BishopSet.Equiv`. -/
lemma equiv_def (X : BishopSet.{u}) (Y : BishopSet.{v}) :
    X.Equiv Y = Nonempty (BishopEquiv X Y) := rfl

/-- Characterization of `BishopSet.Equiv`. -/
lemma equiv_iff (X : BishopSet.{u}) (Y : BishopSet.{v}) :
    X.Equiv Y ↔ Nonempty (BishopEquiv X Y) := Iff.rfl

/-- Every Bishop set is equivalent to itself. -/
theorem equiv_refl (X : BishopSet.{u}) : X.Equiv X := ⟨BishopEquiv.refl X⟩

/-- Symmetry of `BishopSet.Equiv`. -/
theorem equiv_symm {X : BishopSet.{u}} {Y : BishopSet.{v}} (h : X.Equiv Y) : Y.Equiv X :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `BishopSet.Equiv`. -/
theorem equiv_trans {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}}
    (h₁ : X.Equiv Y) (h₂ : Y.Equiv Z) : X.Equiv Z :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

end BishopSet

end BishopSetTheory

/-! ### Bishop Subsets and Subset Equivalence -/

/-- A *Bishop subset* of `X` consists of a Bishop set `carrier` and an embedding
`emb : BishopFun carrier X`. -/
structure BishopSubset.{v, u} (X : BishopSet.{u}) where
  /-- The carrier Bishop set of the subset. -/
  carrier : BishopSet.{v}
  /-- The embedding Bishop function into the ambient Bishop set `X`. -/
  emb : BishopFun carrier X
  /-- Witness that `emb` reflects Bishop equality. -/
  isEmbedding_emb : emb.IsEmbedding

section BishopSubsetTheory

universe u v w t

namespace BishopSubset

/-- View `X.extSubset P` as a `BishopSubset` of `X` via `BishopFun.extSubtypeVal X P`. -/
@[expose] def ofExtSubset (X : BishopSet.{u}) (P : X → Prop) : BishopSubset.{u, u} X :=
  ⟨X.extSubset P, BishopFun.extSubtypeVal X P, BishopFun.isEmbedding_extSubtypeVal X P⟩

/-- The carrier of `BishopSubset.ofExtSubset X P` is `X.extSubset P`. -/
@[simp] lemma ofExtSubset_carrier (X : BishopSet.{u}) (P : X → Prop) :
    (ofExtSubset X P).carrier = X.extSubset P := rfl

/-- The embedding of `BishopSubset.ofExtSubset X P` is `BishopFun.extSubtypeVal X P`. -/
@[simp] lemma ofExtSubset_emb (X : BishopSet.{u}) (P : X → Prop) :
    (ofExtSubset X P).emb = BishopFun.extSubtypeVal X P := rfl

/-- Subset inclusion `A ⊆ B` between Bishop subsets of `X`: existence of a Bishop function
`f : BishopFun A.carrier B.carrier` commuting with the embeddings into `X`. -/
@[expose] def SubsetInclusion {X : BishopSet.{u}}
    (A : BishopSubset.{v, u} X) (B : BishopSubset.{w, u} X) : Prop :=
  ∃ f : BishopFun A.carrier B.carrier, ∀ a : A.carrier, B.emb (f a) ≈ A.emb a

/-- Definitional unfolding of `BishopSubset.SubsetInclusion`. -/
lemma subsetInclusion_def {X : BishopSet.{u}}
    (A : BishopSubset.{v, u} X) (B : BishopSubset.{w, u} X) :
    SubsetInclusion A B =
      ∃ f : BishopFun A.carrier B.carrier, ∀ a : A.carrier, B.emb (f a) ≈ A.emb a := rfl

/-- Characterization of `BishopSubset.SubsetInclusion`. -/
lemma subsetInclusion_iff {X : BishopSet.{u}}
    (A : BishopSubset.{v, u} X) (B : BishopSubset.{w, u} X) :
    SubsetInclusion A B ↔
      ∃ f : BishopFun A.carrier B.carrier, ∀ a : A.carrier, B.emb (f a) ≈ A.emb a := Iff.rfl

/-- Reflexivity of `BishopSubset.SubsetInclusion`. -/
theorem subsetInclusion_refl {X : BishopSet.{u}} (A : BishopSubset.{v, u} X) :
    A.SubsetInclusion A :=
  ⟨BishopFun.id A.carrier, fun a ↦ Setoid.refl (A.emb a)⟩

/-- Transitivity of `BishopSubset.SubsetInclusion`. -/
theorem subsetInclusion_trans {X : BishopSet.{u}}
    {A : BishopSubset.{v, u} X} {B : BishopSubset.{w, u} X} {C : BishopSubset.{t, u} X}
    (hAB : A.SubsetInclusion B) (hBC : B.SubsetInclusion C) : A.SubsetInclusion C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨g.comp f, fun a ↦ Setoid.trans (hg (f a)) (hf a)⟩

/-- Mutual subset inclusion (equality of subsets in the powerset of `X`). -/
@[expose] def SubsetEquiv {X : BishopSet.{u}}
    (A : BishopSubset.{v, u} X) (B : BishopSubset.{w, u} X) : Prop :=
  A.SubsetInclusion B ∧ B.SubsetInclusion A

/-- Definitional unfolding of `BishopSubset.SubsetEquiv`. -/
lemma subsetEquiv_def {X : BishopSet.{u}}
    (A : BishopSubset.{v, u} X) (B : BishopSubset.{w, u} X) :
    SubsetEquiv A B = (A.SubsetInclusion B ∧ B.SubsetInclusion A) := rfl

/-- Characterization of `BishopSubset.SubsetEquiv`. -/
lemma subsetEquiv_iff {X : BishopSet.{u}}
    (A : BishopSubset.{v, u} X) (B : BishopSubset.{w, u} X) :
    SubsetEquiv A B ↔ A.SubsetInclusion B ∧ B.SubsetInclusion A := Iff.rfl

/-- Reflexivity of `BishopSubset.SubsetEquiv`. -/
theorem subsetEquiv_refl {X : BishopSet.{u}} (A : BishopSubset.{v, u} X) :
    A.SubsetEquiv A := ⟨subsetInclusion_refl A, subsetInclusion_refl A⟩

/-- Symmetry of `BishopSubset.SubsetEquiv`. -/
theorem subsetEquiv_symm {X : BishopSet.{u}}
    {A : BishopSubset.{v, u} X} {B : BishopSubset.{w, u} X}
    (h : A.SubsetEquiv B) : B.SubsetEquiv A := ⟨h.2, h.1⟩

/-- Transitivity of `BishopSubset.SubsetEquiv`. -/
theorem subsetEquiv_trans {X : BishopSet.{u}}
    {A : BishopSubset.{v, u} X} {B : BishopSubset.{w, u} X} {C : BishopSubset.{t, u} X}
    (hAB : A.SubsetEquiv B) (hBC : B.SubsetEquiv C) : A.SubsetEquiv C :=
  ⟨subsetInclusion_trans hAB.1 hBC.1, subsetInclusion_trans hBC.2 hAB.2⟩

/-- Any Bishop function witnessing `A ⊆ B` between Bishop subsets of `X` is an embedding. -/
theorem isEmbedding_of_subsetMap {X : BishopSet.{u}}
    {A : BishopSubset.{v, u} X} {B : BishopSubset.{w, u} X}
    {f : BishopFun A.carrier B.carrier} (hf : ∀ a : A.carrier, B.emb (f a) ≈ A.emb a) :
    f.IsEmbedding := fun a₁ a₂ hfa ↦
  A.isEmbedding_emb (Setoid.trans (Setoid.symm (hf a₁)) (Setoid.trans (B.emb.map_rel hfa) (hf a₂)))

/-- Any two Bishop functions witnessing `A ⊆ B` between Bishop subsets of `X` are pointwise
Bishop-equivalent. -/
theorem subsetMap_unique {X : BishopSet.{u}}
    {A : BishopSubset.{v, u} X} {B : BishopSubset.{w, u} X}
    {f f' : BishopFun A.carrier B.carrier}
    (hf : ∀ a : A.carrier, B.emb (f a) ≈ A.emb a)
    (hf' : ∀ a : A.carrier, B.emb (f' a) ≈ A.emb a) : f ≈ f' :=
  fun a ↦ B.isEmbedding_emb (Setoid.trans (hf a) (Setoid.symm (hf' a)))

/-- Mutually witnessing subset inclusions `f : A ⊆ B` and `g : B ⊆ A` induce a Bishop
isomorphism between the carriers `A.carrier` and `B.carrier`. -/
@[expose] def equivOfWitnesses {X : BishopSet.{u}}
    {A : BishopSubset.{v, u} X} {B : BishopSubset.{w, u} X}
    (f : BishopFun A.carrier B.carrier) (hf : ∀ a : A.carrier, B.emb (f a) ≈ A.emb a)
    (g : BishopFun B.carrier A.carrier) (hg : ∀ b : B.carrier, A.emb (g b) ≈ B.emb b) :
    BishopEquiv A.carrier B.carrier where
  toFun := f
  invFun := g
  left_inv a := A.isEmbedding_emb (Setoid.trans (hg (f a)) (hf a))
  right_inv b := B.isEmbedding_emb (Setoid.trans (hf (g b)) (hg b))

/-- Equivalent Bishop subsets of `X` have equivalent carrier Bishop sets. -/
theorem equiv_of_subsetEquiv {X : BishopSet.{u}}
    {A : BishopSubset.{v, u} X} {B : BishopSubset.{w, u} X}
    (h : A.SubsetEquiv B) : BishopSet.Equiv A.carrier B.carrier := by
  obtain ⟨f, hf⟩ := h.1
  obtain ⟨g, hg⟩ := h.2
  exact ⟨equivOfWitnesses f hf g hg⟩

end BishopSubset

end BishopSubsetTheory

/-! ### Concrete Non-Degenerate Setoid and Function Witnesses -/

/-- Non-discrete Bishop set on `ℤ` where `a ≈ b` holds if and only if `a % 2 = b % 2`. -/
@[expose] def BishopSet.intModTwo : BishopSet.{0} :=
  ⟨ℤ, ⟨fun a b ↦ a % 2 = b % 2, ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩⟩

/-- Equivalence in `BishopSet.intModTwo` coincides with congruence modulo `2` on `ℤ`. -/
@[simp] lemma BishopSet.intModTwo_equiv_iff {a b : BishopSet.intModTwo} :
    a ≈ b ↔ Int.emod a 2 = Int.emod b 2 := Iff.rfl

/-- Positive witness in `BishopSet.intModTwo`: `0` and `2` are Bishop-equivalent despite being
unequal integers. -/
theorem BishopSet.intModTwo_zero_equiv_two :
    @HasEquiv.Equiv BishopSet.intModTwo _ (0 : ℤ) (2 : ℤ) := by
  change Int.emod 0 2 = Int.emod 2 2
  decide

/-- Negative witness in `BishopSet.intModTwo`: `0` and `1` are not Bishop-equivalent. -/
theorem BishopSet.not_intModTwo_zero_equiv_one :
    ¬ @HasEquiv.Equiv BishopSet.intModTwo _ (0 : ℤ) (1 : ℤ) := by
  change ¬ (Int.emod 0 2 = Int.emod 1 2)
  decide

/-- Non-constant real-valued Bishop function on `BishopSet.intModTwo` sending an integer `z` to
`((Int.emod z 2 : ℤ) : ℝ)`. -/
@[expose] def BishopFun.intModTwoParity : BishopFun BishopSet.intModTwo BishopSet.real :=
  ⟨fun z ↦ ((Int.emod z 2 : ℤ) : ℝ), fun _ _ h ↦ congrArg (Int.cast : ℤ → ℝ) h⟩

/-- Evaluation of `BishopFun.intModTwoParity`. -/
@[simp] lemma BishopFun.intModTwoParity_apply (z : BishopSet.intModTwo) :
    BishopFun.intModTwoParity z = ((Int.emod z 2 : ℤ) : ℝ) := rfl

/-- `BishopFun.intModTwoParity` is non-constant, separating `0` and `1`. -/
theorem BishopFun.intModTwoParity_not_const :
    BishopFun.intModTwoParity (0 : ℤ) ≠ BishopFun.intModTwoParity (1 : ℤ) := by
  intro h
  have h01 : ((Int.emod 0 2 : ℤ) : ℝ) = ((Int.emod 1 2 : ℤ) : ℝ) := h
  have he0 : Int.emod 0 2 = 0 := by decide
  have he1 : Int.emod 1 2 = 1 := by decide
  rw [he0, he1] at h01
  norm_num at h01

/-- The raw coercion `ℤ → ℝ` does not respect `BishopSet.intModTwo`'s equivalence relation,
witnessing that `BishopFun` genuinely enforces extensionality. -/
theorem BishopSet.intCast_not_respects_intModTwo :
    ¬ (∀ ⦃x y : BishopSet.intModTwo⦄, x ≈ y → (Int.cast x : ℝ) = (Int.cast y : ℝ)) := by
  intro h
  have heq : ((0 : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := h BishopSet.intModTwo_zero_equiv_two
  norm_num at heq

end PaperLib.Topology
