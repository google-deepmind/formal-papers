module

public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Category of Nonempty Finite Surjections and Surjection Quotient Posets

This module develops the category of nonempty finite sets and surjective maps alongside the
complete lattice of surjection quotients of a set, its finite-partition duality, principal ideal
and filter cofinality, and the categorical equivalence between the opposite under-category of
surjections out of a nonempty finite set and its surjection quotient poset.

## Main declarations

- `CategoryTheory.FinSetSurj`, `CategoryTheory.FinSetSurj.Skeleton`: the category of nonempty
  finite sets and surjective maps, together with its skeletal small model and essential smallness
  across universes.
- `CategoryTheory.SurjectionQuotient`: the complete lattice of equivalence classes of surjections
  out of $I$ ordered by factorization ($q_2 \le q_1$ when $I \twoheadrightarrow q_2$ factors
  through $I \twoheadrightarrow q_1$), with canonical order isomorphisms to `OrderDual` of `Setoid`
  and `Finpartition`.
- `CategoryTheory.SurjectionQuotient.infRetractFunctor`,
  `CategoryTheory.SurjectionQuotient.supRetractFunctor`,
  `CategoryTheory.SurjectionQuotient.principalIdealAdjunction`,
  `CategoryTheory.SurjectionQuotient.principalFilterAdjunction`: infimum and supremum retractions
  onto principal ideals and filters with `Functor.Final` and `Functor.Initial` instances.
- `CategoryTheory.FinSetSurj.underProjFunctor`, `CategoryTheory.FinSetSurj.underSectionFunctor`,
  `CategoryTheory.FinSetSurj.underOpEquivalence`: the categorical equivalence
  $(\mathrm{Under}\,I)^{\mathrm{op}} \simeq Q(I)$ together with `CategoryTheory.Functor.Final`
  and `CategoryTheory.Functor.Initial` instances and the Bell number $|Q(\mathrm{Fin}\,3)| = 5$.
-/

@[expose] public section

namespace CategoryTheory

section FinSetSurjCategory

universe w u

/-- The category of nonempty finite sets, whose morphisms are surjective maps. -/
def FinSetSurj : Type (u + 1) :=
  {I : Type u // Nonempty I ∧ Finite I}

/-- Definitional unfolding of `FinSetSurj` as the subtype of nonempty finite types. -/
lemma finSetSurj_def : FinSetSurj.{u} = {I : Type u // Nonempty I ∧ Finite I} := rfl

namespace FinSetSurj

/-- Coercion from an object of `FinSetSurj` to its underlying carrier type. -/
instance instCoeSort : CoeSort FinSetSurj.{u} (Type u) := ⟨Subtype.val⟩

/-- Every object of `FinSetSurj` has a nonempty underlying type. -/
instance instNonemptyCarrier (I : FinSetSurj.{u}) : Nonempty I := I.property.1

/-- Every object of `FinSetSurj` has a finite underlying type. -/
instance instFiniteCarrier (I : FinSetSurj.{u}) : Finite I := I.property.2

/-- Bundles a nonempty finite type $I$ as an object of `FinSetSurj`. -/
abbrev of (I : Type u) [Nonempty I] [Finite I] : FinSetSurj.{u} := ⟨I, ‹_›, ‹_›⟩

/-- The distinguished one-point nonempty finite set in `FinSetSurj`. -/
abbrev pt : FinSetSurj.{u} := of PUnit.{u + 1}

/-- `FinSetSurj` is inhabited by the one-point nonempty finite set `FinSetSurj.pt`. -/
instance instInhabited : Inhabited FinSetSurj.{u} := ⟨pt⟩

/-- Category structure on `FinSetSurj` whose morphisms $I \longrightarrow J$ are surjective maps
$I \to J$. -/
instance instLargeCategory : LargeCategory FinSetSurj.{u} where
  Hom I J := {f : I → J // Function.Surjective f}
  id _ := ⟨id, Function.surjective_id⟩
  comp f g := ⟨g.val ∘ f.val, g.property.comp f.property⟩

/-- Function coercion and extensionality interface for morphisms in `FinSetSurj`. -/
instance instDFunLikeHom (I J : FinSetSurj.{u}) : DFunLike (I ⟶ J) I (fun _ ↦ J) where
  coe f := f.val
  coe_injective := fun _ _ h ↦ Subtype.ext h

/-- Constructs a morphism in `FinSetSurj` from a map $f : I \to J$ and a proof of surjectivity. -/
def homMk {I J : FinSetSurj.{u}} (f : I → J) (hf : Function.Surjective f) : I ⟶ J := ⟨f, hf⟩

/-- Definitional unfolding of `FinSetSurj.homMk`. -/
lemma homMk_def {I J : FinSetSurj.{u}} (f : I → J) (hf : Function.Surjective f) :
    homMk f hf = ⟨f, hf⟩ := rfl

/-- Every morphism in `FinSetSurj` is surjective as a function on underlying types. -/
theorem surjective {I J : FinSetSurj.{u}} (f : I ⟶ J) : Function.Surjective f := f.property

/-- Two morphisms in `FinSetSurj` are equal if they agree pointwise on all elements of the
domain. -/
@[ext]
lemma hom_ext {I J : FinSetSurj.{u}} {f g : I ⟶ J} (h : ∀ i : I, f i = g i) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `FinSetSurj.homMk f hf` at `i : I` is `f i`. -/
@[simp, grind =]
lemma homMk_apply {I J : FinSetSurj.{u}} (f : I → J) (hf : Function.Surjective f) (i : I) :
    homMk f hf i = f i := rfl

/-- Evaluation of the identity morphism `𝟙 I` in `FinSetSurj` at `i : I` is `i`. -/
@[simp, grind =]
lemma id_apply (I : FinSetSurj.{u}) (i : I) : (𝟙 I : I ⟶ I) i = i := rfl

/-- Evaluation of a composite morphism `f ≫ g` in `FinSetSurj` at `i : I` is `g (f i)`. -/
@[simp, grind =]
lemma comp_apply {I J K : FinSetSurj.{u}} (f : I ⟶ J) (g : J ⟶ K) (i : I) :
    (f ≫ g) i = g (f i) := rfl

/-- Every morphism in `FinSetSurj` is a categorical epimorphism by surjectivity. -/
instance instEpiHom {I J : FinSetSurj.{u}} (f : I ⟶ J) : Epi f where
  left_cancellation _ _ hgh := by
    ext j
    obtain ⟨i, rfl⟩ := surjective f j
    exact DFunLike.congr_fun hgh i

/-- Equivalence between bijections $I \simeq J$ of underlying sets and isomorphisms $I \cong J$ in
`FinSetSurj`. -/
@[simps]
def equivEquivIso {I J : FinSetSurj.{u}} : (I ≃ J) ≃ (I ≅ J) where
  toFun e :=
    { hom := homMk e e.surjective
      inv := homMk e.symm e.symm.surjective
      hom_inv_id := by ext i; exact e.symm_apply_apply i
      inv_hom_id := by ext j; exact e.apply_symm_apply j }
  invFun i :=
    { toFun := i.hom
      invFun := i.inv
      left_inv := fun x ↦ DFunLike.congr_fun i.hom_inv_id x
      right_inv := fun y ↦ DFunLike.congr_fun i.inv_hom_id y }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- A morphism in `FinSetSurj` is an isomorphism if and only if its underlying map is bijective. -/
theorem isIso_iff_bijective {I J : FinSetSurj.{u}} (f : I ⟶ J) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ (equivEquivIso.symm (asIso f)).bijective, fun hf ↦ ?_⟩
  let e := Equiv.ofBijective f hf
  exact ⟨homMk e.symm e.symm.surjective,
    by ext i; exact e.symm_apply_apply i,
    by ext j; exact e.apply_symm_apply j⟩

/-- The canonical surjection from any nonempty finite set $I$ to `FinSetSurj.pt`. -/
def toPt (I : FinSetSurj.{u}) : I ⟶ pt :=
  homMk (Function.const I PUnit.unit)
    (fun u ↦ by obtain ⟨i⟩ := I.property.1; cases u; exact ⟨i, rfl⟩)

/-- Definitional unfolding of `FinSetSurj.toPt`. -/
lemma toPt_def (I : FinSetSurj.{u}) :
    toPt I = homMk (Function.const I PUnit.unit)
      (fun u ↦ by obtain ⟨i⟩ := I.property.1; cases u; exact ⟨i, rfl⟩) := rfl

/-- Evaluation of `FinSetSurj.toPt I` at `i : I` is `PUnit.unit`. -/
@[simp, grind =]
lemma toPt_apply (I : FinSetSurj.{u}) (i : I) : toPt I i = PUnit.unit := rfl

/-- Every object $I$ of `FinSetSurj` admits a unique morphism to `FinSetSurj.pt`. -/
instance instUniqueHomPt (I : FinSetSurj.{u}) : Unique (I ⟶ pt) where
  default := toPt I
  uniq _ := by ext

/-- The one-point nonempty finite set `FinSetSurj.pt` is terminal in `FinSetSurj`. -/
def isTerminalPt : Limits.IsTerminal pt.{u} := Limits.IsTerminal.ofUnique pt

/-- Definitional unfolding of `FinSetSurj.isTerminalPt`. -/
lemma isTerminalPt_def : isTerminalPt.{u} = Limits.IsTerminal.ofUnique pt := rfl

/-- Disjoint union $I_1 \sqcup I_2$ of two objects in `FinSetSurj`. -/
abbrev coprod (I₁ I₂ : FinSetSurj.{u}) : FinSetSurj.{u} :=
  ⟨I₁ ⊕ I₂, I₁.property.1.map Sum.inl, by
    have := Fintype.ofFinite I₁
    have := Fintype.ofFinite I₂
    exact Finite.of_fintype (I₁ ⊕ I₂)⟩

/-- Disjoint union $f_1 \sqcup f_2$ of two surjective maps in `FinSetSurj`. -/
def coprodMap {I₁ I₂ J₁ J₂ : FinSetSurj.{u}} (f₁ : I₁ ⟶ J₁) (f₂ : I₂ ⟶ J₂) :
    coprod I₁ I₂ ⟶ coprod J₁ J₂ :=
  homMk (Sum.map f₁ f₂) ((surjective f₁).sumMap (surjective f₂))

/-- Definitional unfolding of `FinSetSurj.coprodMap`. -/
lemma coprodMap_def {I₁ I₂ J₁ J₂ : FinSetSurj.{u}} (f₁ : I₁ ⟶ J₁) (f₂ : I₂ ⟶ J₂) :
    coprodMap f₁ f₂ = homMk (Sum.map f₁ f₂) ((surjective f₁).sumMap (surjective f₂)) := rfl

/-- Evaluation of `FinSetSurj.coprodMap f₁ f₂` on a left summand `Sum.inl i₁`. -/
@[simp, grind =]
lemma coprodMap_inl {I₁ I₂ J₁ J₂ : FinSetSurj.{u}} (f₁ : I₁ ⟶ J₁) (f₂ : I₂ ⟶ J₂) (i₁ : I₁) :
    coprodMap f₁ f₂ (Sum.inl i₁) = Sum.inl (f₁ i₁) := rfl

/-- Evaluation of `FinSetSurj.coprodMap f₁ f₂` on a right summand `Sum.inr i₂`. -/
@[simp, grind =]
lemma coprodMap_inr {I₁ I₂ J₁ J₂ : FinSetSurj.{u}} (f₁ : I₁ ⟶ J₁) (f₂ : I₂ ⟶ J₂) (i₂ : I₂) :
    coprodMap f₁ f₂ (Sum.inr i₂) = Sum.inr (f₂ i₂) := rfl

/-- Standard small skeletal model of `FinSetSurj`, whose $n$-th object represents the nonempty
finite set `Fin` of size $n + 1$. -/
def Skeleton : Type w := ULift.{w} ℕ

/-- Definitional unfolding of `FinSetSurj.Skeleton` as `ULift ℕ`. -/
lemma skeleton_def : Skeleton.{w} = ULift.{w} ℕ := rfl

namespace Skeleton

/-- Small category structure on `FinSetSurj.Skeleton` whose morphisms from $a$ to $b$ are
universe-lifted surjections $\mathrm{Fin}(a + 1) \to \mathrm{Fin}(b + 1)$. -/
instance instSmallCategory : SmallCategory Skeleton.{w} where
  Hom a b := ULift.{w} {f : Fin (a.down + 1) → Fin (b.down + 1) // Function.Surjective f}
  id _ := ULift.up ⟨id, Function.surjective_id⟩
  comp f g := ULift.up ⟨g.down.val ∘ f.down.val, g.down.property.comp f.down.property⟩

/-- `FinSetSurj.Skeleton` is skeletal: isomorphic objects have equal cardinalities and hence are
equal. -/
theorem is_skeletal : Skeletal Skeleton.{w} := by
  intro a b ⟨iso⟩
  apply ULift.ext
  have hbij : Function.Bijective iso.hom.down.val := by
    refine ⟨fun x y hxy ↦ ?_, iso.hom.down.property⟩
    have hinv := congrArg (fun k : a ⟶ a ↦ k.down.val) iso.hom_inv_id
    have hx := congrFun hinv x
    have hy := congrFun hinv y
    dsimp [CategoryStruct.comp, CategoryStruct.id] at hx hy
    rw [← hx, ← hy, hxy]
  have heq : a.down + 1 = b.down + 1 :=
    Fin.equiv_iff_eq.mp ⟨Equiv.ofBijective iso.hom.down.val hbij⟩
  omega

/-- Canonical fully faithful inclusion functor from `FinSetSurj.Skeleton` into `FinSetSurj`. -/
def incl : Skeleton.{w} ⥤ FinSetSurj.{u} where
  obj a := of (ULift.{u} (Fin (a.down + 1)))
  map f := homMk (ULift.up ∘ f.down.val ∘ ULift.down)
    (Equiv.ulift.symm.surjective.comp (f.down.property.comp Equiv.ulift.surjective))

/-- Object action of `FinSetSurj.Skeleton.incl` sends `a` to `of (ULift (Fin (a.down + 1)))`. -/
lemma incl_obj (a : Skeleton.{w}) :
    (incl.{w, u}).obj a = of (ULift.{u} (Fin (a.down + 1))) := rfl

/-- Evaluation of the morphism action of `FinSetSurj.Skeleton.incl` at `ULift.up x`. -/
@[simp, grind =]
lemma incl_map_apply {a b : Skeleton.{w}} (f : a ⟶ b) (x : Fin (a.down + 1)) :
    (incl.{w, u}).map f (ULift.up x) = ULift.up (f.down.val x) := rfl

/-- `FinSetSurj.Skeleton.incl` is full on surjective morphisms. -/
instance instFullIncl : (incl.{w, u}).Full where
  map_surjective g :=
    ⟨ULift.up ⟨ULift.down ∘ g ∘ ULift.up,
        Equiv.ulift.surjective.comp ((surjective g).comp Equiv.ulift.symm.surjective)⟩,
      by ext ⟨x⟩; rfl⟩

/-- `FinSetSurj.Skeleton.incl` is faithful. -/
instance instFaithfulIncl : (incl.{w, u}).Faithful where
  map_injective h := by
    apply ULift.ext; apply Subtype.ext; funext x
    exact congrArg ULift.down (DFunLike.congr_fun h (ULift.up x))

/-- `FinSetSurj.Skeleton.incl` is essentially surjective because every nonempty finite set $I$
bijects with $\mathrm{Fin}((|I| - 1) + 1)$. -/
noncomputable instance instEssSurjIncl : (incl.{w, u}).EssSurj where
  mem_essImage I := by
    cases nonempty_fintype I
    have hpos : 0 < Fintype.card I := Fintype.card_pos
    let n : ℕ := Fintype.card I - 1
    let e : ULift.{u} (Fin (n + 1)) ≃ I :=
      Equiv.ulift.trans ((finCongr (Nat.sub_add_cancel hpos)).trans (Fintype.equivFin I).symm)
    exact ⟨ULift.up n, ⟨equivEquivIso e⟩⟩

/-- `FinSetSurj.Skeleton.incl` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceIncl : (incl.{w, u}).IsEquivalence where

/-- Categorical equivalence between the small skeleton `FinSetSurj.Skeleton` and `FinSetSurj`. -/
noncomputable def equivalence : Skeleton.{w} ≌ FinSetSurj.{u} :=
  (incl.{w, u}).asEquivalence

/-- Definitional unfolding of `FinSetSurj.Skeleton.equivalence` as `incl.asEquivalence`. -/
lemma equivalence_def : equivalence.{w, u} = (incl.{w, u}).asEquivalence := rfl

end Skeleton

/-- `FinSetSurj` is essentially small in every universe via `FinSetSurj.Skeleton`. -/
instance instEssentiallySmall : EssentiallySmall.{w} FinSetSurj.{u} :=
  EssentiallySmall.mk' (Skeleton.equivalence.{w, u}).symm

end FinSetSurj

end FinSetSurjCategory

section SurjectionQuotientPoset

universe u

/-- Poset $Q(I)$ of isomorphism classes of surjective quotients of $I$, modeled as the order dual
of partitions of $I$ so that $q_2 \le q_1$ holds precisely when $I \twoheadrightarrow q_2$ factors
through $I \twoheadrightarrow q_1$ (coarser partition with fewer blocks). -/
def SurjectionQuotient (I : Type u) : Type u :=
  (Setoid.Partitions I)ᵒᵈ

/-- Definitional unfolding of `SurjectionQuotient` as `(Setoid.Partitions I)ᵒᵈ`. -/
lemma surjectionQuotient_def (I : Type u) :
    SurjectionQuotient I = (Setoid.Partitions I)ᵒᵈ := rfl

namespace SurjectionQuotient

variable {I : Type u}

/-- Complete lattice structure on `SurjectionQuotient`, with top element corresponding to the
identity surjection $I \twoheadrightarrow I$ and bottom element corresponding to the indiscrete
quotient $I \twoheadrightarrow *$. -/
instance instCompleteLattice : CompleteLattice (SurjectionQuotient I) :=
  inferInstanceAs (CompleteLattice (Setoid.Partitions I)ᵒᵈ)

/-- `SurjectionQuotient` is inhabited by its top element (the identity quotient). -/
instance instInhabited : Inhabited (SurjectionQuotient I) := ⟨⊤⟩

/-- Canonical order isomorphism between `SurjectionQuotient` and the `OrderDual` of `Setoid` on
$I$. -/
def orderIsoSetoidDual (I : Type u) : SurjectionQuotient I ≃o (Setoid I)ᵒᵈ :=
  (Setoid.Partition.orderIso I).dual.symm

/-- Definitional unfolding of `SurjectionQuotient.orderIsoSetoidDual`. -/
lemma orderIsoSetoidDual_def (I : Type u) :
    orderIsoSetoidDual I = (Setoid.Partition.orderIso I).dual.symm := rfl

/-- Categorical equivalence between `SurjectionQuotient` and the `Opposite` category of `Setoid`
on $I$. -/
def equivalenceSetoidOp (I : Type u) : SurjectionQuotient I ≌ (Setoid I)ᵒᵖ :=
  (orderIsoSetoidDual I).equivalence.trans (CategoryTheory.orderDualEquivalence (Setoid I))

/-- Definitional unfolding of `SurjectionQuotient.equivalenceSetoidOp`. -/
lemma equivalenceSetoidOp_def (I : Type u) :
    equivalenceSetoidOp I =
      (orderIsoSetoidDual I).equivalence.trans (CategoryTheory.orderDualEquivalence (Setoid I)) :=
  rfl

/-- Underlying kernel `Setoid` on $I$ associated to a surjection class in `SurjectionQuotient`. -/
@[instance_reducible]
def toSetoid (q : SurjectionQuotient I) : Setoid I :=
  OrderDual.ofDual (orderIsoSetoidDual I q)

/-- Definitional unfolding of `SurjectionQuotient.toSetoid`. -/
lemma toSetoid_def (q : SurjectionQuotient I) :
    q.toSetoid = OrderDual.ofDual (orderIsoSetoidDual I q) := rfl

/-- Constructs an element of `SurjectionQuotient` on $I$ from an equivalence relation in
`Setoid`. -/
def ofSetoid (r : Setoid I) : SurjectionQuotient I :=
  (orderIsoSetoidDual I).symm (OrderDual.toDual r)

/-- Definitional unfolding of `SurjectionQuotient.ofSetoid`. -/
lemma ofSetoid_def (r : Setoid I) :
    ofSetoid r = (orderIsoSetoidDual I).symm (OrderDual.toDual r) := rfl

/-- Evaluation of `SurjectionQuotient.orderIsoSetoidDual I` at `q` is `OrderDual.toDual q.toSetoid`.
-/
@[simp, grind =]
lemma orderIsoSetoidDual_apply (q : SurjectionQuotient I) :
    orderIsoSetoidDual I q = OrderDual.toDual q.toSetoid := rfl

/-- Evaluation of `(SurjectionQuotient.orderIsoSetoidDual I).symm` at `OrderDual.toDual r` is
`ofSetoid r`. -/
@[simp, grind =]
lemma orderIsoSetoidDual_symm_apply (r : Setoid I) :
    (orderIsoSetoidDual I).symm (OrderDual.toDual r) = ofSetoid r := rfl

/-- Recovering the underlying `Setoid` of `SurjectionQuotient.ofSetoid r` yields `r`. -/
@[simp, grind =]
lemma toSetoid_ofSetoid (r : Setoid I) : (ofSetoid r).toSetoid = r :=
  congrArg OrderDual.ofDual ((orderIsoSetoidDual I).apply_symm_apply (OrderDual.toDual r))

/-- Constructing a `SurjectionQuotient` from `q.toSetoid` recovers `q`. -/
@[simp]
lemma ofSetoid_toSetoid (q : SurjectionQuotient I) : ofSetoid q.toSetoid = q :=
  (orderIsoSetoidDual I).symm_apply_apply q

/-- Two elements of `SurjectionQuotient I` are equal if their underlying setoids agree. -/
@[ext]
lemma ext {q₁ q₂ : SurjectionQuotient I} (h : q₁.toSetoid = q₂.toSetoid) : q₁ = q₂ := by
  rw [← ofSetoid_toSetoid q₁, ← ofSetoid_toSetoid q₂, h]

/-- Variance characterization: $q_2 \le q_1$ in `SurjectionQuotient` if and only if
`SurjectionQuotient.toSetoid` satisfies $q_1 \le q_2$ in `Setoid` (every fiber of $q_1$ is
contained in a fiber of $q_2$). -/
theorem le_iff_toSetoid_le {q₁ q₂ : SurjectionQuotient I} :
    q₂ ≤ q₁ ↔ q₁.toSetoid ≤ q₂.toSetoid :=
  (orderIsoSetoidDual I).map_rel_iff.symm

/-- The underlying setoid of `⊤ : SurjectionQuotient I` is `⊥` (discrete equality). -/
@[simp, grind =]
lemma toSetoid_top : (⊤ : SurjectionQuotient I).toSetoid = ⊥ :=
  congrArg OrderDual.ofDual (map_top (orderIsoSetoidDual I))

/-- Two elements of `I` are related in `(⊤ : SurjectionQuotient I).toSetoid` iff they are equal. -/
@[simp]
lemma toSetoid_top_rel (i₁ i₂ : I) : (⊤ : SurjectionQuotient I).toSetoid i₁ i₂ ↔ i₁ = i₂ := by
  rw [toSetoid_top]; rfl

/-- The underlying setoid of `⊥ : SurjectionQuotient I` is `⊤` (the indiscrete relation). -/
@[simp, grind =]
lemma toSetoid_bot : (⊥ : SurjectionQuotient I).toSetoid = ⊤ :=
  congrArg OrderDual.ofDual (map_bot (orderIsoSetoidDual I))

/-- Every pair of elements of `I` is related in `(⊥ : SurjectionQuotient I).toSetoid`. -/
@[simp]
lemma toSetoid_bot_rel (i₁ i₂ : I) : (⊥ : SurjectionQuotient I).toSetoid i₁ i₂ ↔ True := by
  rw [toSetoid_bot]; rfl

/-- The underlying setoid of `q₁ ⊓ q₂` is `q₁.toSetoid ⊔ q₂.toSetoid`. -/
@[simp, grind =]
lemma toSetoid_inf (q₁ q₂ : SurjectionQuotient I) :
    (q₁ ⊓ q₂).toSetoid = q₁.toSetoid ⊔ q₂.toSetoid :=
  congrArg OrderDual.ofDual (map_inf (orderIsoSetoidDual I) q₁ q₂)

/-- The underlying setoid of `q₁ ⊔ q₂` is `q₁.toSetoid ⊓ q₂.toSetoid`. -/
@[simp, grind =]
lemma toSetoid_sup (q₁ q₂ : SurjectionQuotient I) :
    (q₁ ⊔ q₂).toSetoid = q₁.toSetoid ⊓ q₂.toSetoid :=
  congrArg OrderDual.ofDual (map_sup (orderIsoSetoidDual I) q₁ q₂)

/-- Canonical `Quotient` carrier type representing a surjection class in `SurjectionQuotient`. -/
def Carrier (q : SurjectionQuotient I) : Type u := Quotient q.toSetoid

/-- Definitional unfolding of `SurjectionQuotient.Carrier` as `Quotient q.toSetoid`. -/
lemma carrier_def (q : SurjectionQuotient I) : q.Carrier = Quotient q.toSetoid := rfl

/-- `SurjectionQuotient.Carrier` is nonempty whenever the underlying set $I$ is nonempty. -/
instance instNonemptyCarrier [Nonempty I] (q : SurjectionQuotient I) : Nonempty q.Carrier :=
  let ⟨i⟩ := ‹Nonempty I›
  ⟨Quotient.mk q.toSetoid i⟩

/-- `SurjectionQuotient.Carrier` is finite whenever the underlying set $I$ is finite. -/
instance instFiniteCarrier [Finite I] (q : SurjectionQuotient I) : Finite q.Carrier :=
  Quotient.finite q.toSetoid

/-- The carrier of $\bot \in Q(I)$ is a subsingleton. -/
instance instSubsingletonCarrierBot : Subsingleton (⊥ : SurjectionQuotient I).Carrier :=
  Quotient.subsingleton_iff.mpr toSetoid_bot

/-- Canonical surjective projection onto `SurjectionQuotient.Carrier` representing an element of
`SurjectionQuotient`. -/
def proj (q : SurjectionQuotient I) : I → q.Carrier := Quotient.mk q.toSetoid

/-- Definitional unfolding of `SurjectionQuotient.proj` as `Quotient.mk q.toSetoid`. -/
lemma proj_def (q : SurjectionQuotient I) : q.proj = Quotient.mk q.toSetoid := rfl

/-- `SurjectionQuotient.proj` is surjective for every class in `SurjectionQuotient`. -/
theorem surjective_proj (q : SurjectionQuotient I) : Function.Surjective q.proj :=
  Quotient.mk_surjective

/-- Two elements have the same image under `q.proj` if and only if they are related by
`q.toSetoid`. -/
lemma proj_eq_iff {q : SurjectionQuotient I} {i₁ i₂ : I} :
    q.proj i₁ = q.proj i₂ ↔ q.toSetoid i₁ i₂ := Quotient.eq

/-- Element of `SurjectionQuotient` induced by the fiber kernel `Setoid.ker` of a map
$\phi : I \to J$. -/
def ofMap {J : Type*} (ϕ : I → J) : SurjectionQuotient I := ofSetoid (Setoid.ker ϕ)

/-- Definitional unfolding of `SurjectionQuotient.ofMap` as `ofSetoid (Setoid.ker ϕ)`. -/
lemma ofMap_def {J : Type*} (ϕ : I → J) : ofMap ϕ = ofSetoid (Setoid.ker ϕ) := rfl

/-- The underlying setoid of `SurjectionQuotient.ofMap ϕ` is `Setoid.ker ϕ`. -/
@[simp, grind =]
lemma toSetoid_ofMap {J : Type*} (ϕ : I → J) : (ofMap ϕ).toSetoid = Setoid.ker ϕ :=
  toSetoid_ofSetoid (Setoid.ker ϕ)

/-- Two elements `i₁, i₂ : I` are related in `(ofMap ϕ).toSetoid` iff `ϕ i₁ = ϕ i₂`. -/
@[simp]
lemma toSetoid_ofMap_rel {J : Type*} (ϕ : I → J) (i₁ i₂ : I) :
    (ofMap ϕ).toSetoid i₁ i₂ ↔ ϕ i₁ = ϕ i₂ := by
  rw [toSetoid_ofMap]; rfl

/-- Taking `SurjectionQuotient.ofMap` of the canonical projection `q.proj` recovers `q`. -/
@[simp, grind =]
lemma ofMap_proj (q : SurjectionQuotient I) : ofMap q.proj = q := by
  apply SurjectionQuotient.ext; ext i₁ i₂; rw [toSetoid_ofMap_rel, proj_eq_iff]

/-- The surjection quotient induced by `id : I → I` is `⊤`. -/
@[simp, grind =]
lemma ofMap_id : ofMap (id : I → I) = ⊤ := by
  apply SurjectionQuotient.ext; ext i₁ i₂; simp

/-- The surjection quotient induced by any constant map `Function.const I j` is `⊥`. -/
@[simp]
lemma ofMap_const {J : Type*} (j : J) : ofMap (Function.const I j) = ⊥ := by
  apply SurjectionQuotient.ext; ext i₁ i₂; simp

/-- `SurjectionQuotient.ofMap ϕ = ⊤` if and only if `ϕ` is injective. -/
lemma ofMap_eq_top_iff {J : Type*} (ϕ : I → J) : ofMap ϕ = ⊤ ↔ Function.Injective ϕ := by
  rw [SurjectionQuotient.ext_iff, toSetoid_ofMap, toSetoid_top, Setoid.ker_eq_bot_iff]

/-- `ofMap ϕ₂ ≤ ofMap ϕ₁` if and only if equal images under `ϕ₁` imply equal images under `ϕ₂`. -/
lemma ofMap_le_ofMap_iff_imp {J₁ J₂ : Type*} (ϕ₁ : I → J₁) (ϕ₂ : I → J₂) :
    ofMap ϕ₂ ≤ ofMap ϕ₁ ↔ ∀ i₁ i₂ : I, ϕ₁ i₁ = ϕ₁ i₂ → ϕ₂ i₁ = ϕ₂ i₂ := by
  rw [le_iff_toSetoid_le, toSetoid_ofMap, toSetoid_ofMap, Setoid.le_def]; rfl

/-- Factorization characterization of the partial order on `SurjectionQuotient`: for a surjection
$\phi_1 : I \to J_1$, `SurjectionQuotient.ofMap` satisfies $[\phi_2] \le [\phi_1]$ if and only if
$\phi_2$ factors through $\phi_1$ as $\phi_2 = \alpha \circ \phi_1$. -/
theorem ofMap_le_ofMap_iff_exists_comp {J₁ J₂ : Type*} {ϕ₁ : I → J₁}
    (hϕ₁ : Function.Surjective ϕ₁) (ϕ₂ : I → J₂) :
    ofMap ϕ₂ ≤ ofMap ϕ₁ ↔ ∃ α : J₁ → J₂, α ∘ ϕ₁ = ϕ₂ := by
  rw [ofMap_le_ofMap_iff_imp]
  refine ⟨fun h ↦ ⟨fun j₁ ↦ ϕ₂ (Function.surjInv hϕ₁ j₁),
    funext fun i ↦ h _ _ (Function.surjInv_eq hϕ₁ (ϕ₁ i))⟩, ?_⟩
  rintro ⟨α, rfl⟩ _ _ h
  exact congrArg α h

/-- For surjective maps $\phi_1 : I \to J_1$ and $\phi_2 : I \to J_2$,
`SurjectionQuotient.ofMap` satisfies $[\phi_2] \le [\phi_1]$ if and only if there exists a unique
surjective map $\alpha : J_1 \to J_2$ with $\alpha \circ \phi_1 = \phi_2$. -/
theorem ofMap_le_ofMap_iff_existsUnique_surjective_comp {J₁ J₂ : Type*} {ϕ₁ : I → J₁}
    (hϕ₁ : Function.Surjective ϕ₁) {ϕ₂ : I → J₂} (hϕ₂ : Function.Surjective ϕ₂) :
    ofMap ϕ₂ ≤ ofMap ϕ₁ ↔ ∃! α : J₁ → J₂, Function.Surjective α ∧ α ∘ ϕ₁ = ϕ₂ := by
  rw [ofMap_le_ofMap_iff_exists_comp hϕ₁ ϕ₂]
  refine ⟨?_, fun ⟨α, ⟨_, hα⟩, _⟩ ↦ ⟨α, hα⟩⟩
  rintro ⟨α, hα⟩
  refine ⟨α, ⟨Function.Surjective.of_comp (hα.symm ▸ hϕ₂), hα⟩, fun α' ⟨_, hα'⟩ ↦ ?_⟩
  ext j₁
  obtain ⟨i, rfl⟩ := hϕ₁ j₁
  exact (congrFun hα' i).trans (congrFun hα i).symm

/-- Two surjections $\phi_1 : I \to J_1$ and $\phi_2 : I \to J_2$ define the same class under
`SurjectionQuotient.ofMap` if and only if there is an `Equiv` $e : J_1 \simeq J_2$ satisfying
$e \circ \phi_1 = \phi_2$. -/
theorem ofMap_eq_ofMap_iff_exists_equiv {J₁ J₂ : Type*} {ϕ₁ : I → J₁}
    (hϕ₁ : Function.Surjective ϕ₁) {ϕ₂ : I → J₂} (hϕ₂ : Function.Surjective ϕ₂) :
    ofMap ϕ₁ = ofMap ϕ₂ ↔ ∃ e : J₁ ≃ J₂, (e : J₁ → J₂) ∘ ϕ₁ = ϕ₂ := by
  rw [le_antisymm_iff, ofMap_le_ofMap_iff_exists_comp hϕ₂ ϕ₁,
    ofMap_le_ofMap_iff_exists_comp hϕ₁ ϕ₂]
  constructor
  · rintro ⟨⟨β, hβ⟩, ⟨α, hα⟩⟩
    refine ⟨{
      toFun := α
      invFun := β
      left_inv := fun j₁ ↦ by
        obtain ⟨i, rfl⟩ := hϕ₁ j₁
        exact (congrFun (congrArg (β ∘ ·) hα) i).trans (congrFun hβ i)
      right_inv := fun j₂ ↦ by
        obtain ⟨i, rfl⟩ := hϕ₂ j₂
        exact (congrFun (congrArg (α ∘ ·) hβ) i).trans (congrFun hα i) }, hα⟩
  · rintro ⟨e, rfl⟩
    exact ⟨⟨e.symm, by ext i; exact e.symm_apply_apply (ϕ₁ i)⟩, ⟨e, rfl⟩⟩

/-- Canonical transition surjection between `SurjectionQuotient.Carrier` types induced by
$q_2 \le q_1$ in `SurjectionQuotient`. -/
def factorMap {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) : q₁.Carrier → q₂.Carrier :=
  Setoid.map_of_le (le_iff_toSetoid_le.mp h)

/-- Definitional unfolding of `SurjectionQuotient.factorMap` via `Setoid.map_of_le`. -/
lemma factorMap_def {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    factorMap h = Setoid.map_of_le (le_iff_toSetoid_le.mp h) := rfl

/-- Evaluating `SurjectionQuotient.factorMap h` at `q₁.proj i` yields `q₂.proj i`. -/
@[simp, grind =]
lemma factorMap_proj {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) (i : I) :
    factorMap h (q₁.proj i) = q₂.proj i := rfl

/-- Composing `SurjectionQuotient.factorMap h` with `q₁.proj` equals `q₂.proj`. -/
lemma factorMap_comp_proj {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    factorMap h ∘ q₁.proj = q₂.proj := rfl

/-- The canonical transition map `SurjectionQuotient.factorMap` induced by $q_2 \le q_1$ is
surjective. -/
theorem surjective_factorMap {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    Function.Surjective (factorMap h) :=
  Function.Surjective.of_comp (by rw [factorMap_comp_proj]; exact q₂.surjective_proj)

/-- The transition map `SurjectionQuotient.factorMap (le_refl q)` is the identity. -/
@[simp]
lemma factorMap_refl (q : SurjectionQuotient I) : factorMap (le_refl q) = id := by
  ext ⟨i⟩; rfl

/-- Transition maps `SurjectionQuotient.factorMap` respect transitivity of the order. -/
lemma factorMap_trans {q₁ q₂ q₃ : SurjectionQuotient I} (h₁₂ : q₂ ≤ q₁) (h₂₃ : q₃ ≤ q₂) :
    factorMap (h₂₃.trans h₁₂) = factorMap h₂₃ ∘ factorMap h₁₂ := by
  ext ⟨i⟩; rfl

/-- Number of blocks (`Nat.card` of `SurjectionQuotient.Carrier`) of a class in
`SurjectionQuotient`. -/
noncomputable def card (q : SurjectionQuotient I) : ℕ := Nat.card q.Carrier

/-- Definitional unfolding of `SurjectionQuotient.card` as `Nat.card q.Carrier`. -/
lemma card_def (q : SurjectionQuotient I) : q.card = Nat.card q.Carrier := rfl

/-- Coarser surjection quotients have fewer blocks: $q_2 \le q_1$ implies monotonicity of
`SurjectionQuotient.card` when $I$ is finite. -/
theorem card_mono [Finite I] {q₁ q₂ : SurjectionQuotient I} (h : q₂ ≤ q₁) :
    q₂.card ≤ q₁.card :=
  Nat.card_le_card_of_surjective (factorMap h) (surjective_factorMap h)

/-- Canonical bijection between the carrier of $\top \in Q(I)$ and $I$. -/
def topCarrierEquiv (I : Type u) : (⊤ : SurjectionQuotient I).Carrier ≃ I :=
  (Quotient.congrRight fun a₁ a₂ ↦ toSetoid_top_rel a₁ a₂).trans Setoid.quotientBotEquiv

/-- Evaluating `SurjectionQuotient.topCarrierEquiv I` on `(⊤ : SurjectionQuotient I).proj i`
returns `i`. -/
@[simp, grind =]
lemma topCarrierEquiv_proj (i : I) :
    topCarrierEquiv I ((⊤ : SurjectionQuotient I).proj i) = i := rfl

/-- Evaluating `(SurjectionQuotient.topCarrierEquiv I).symm` at `i` returns
`(⊤ : SurjectionQuotient I).proj i`. -/
@[simp, grind =]
lemma topCarrierEquiv_symm_apply (i : I) :
    (topCarrierEquiv I).symm i = (⊤ : SurjectionQuotient I).proj i := rfl

/-- The top element of `SurjectionQuotient` on $I$ has block count `Nat.card` equal to $|I|$. -/
@[simp, grind =]
theorem card_top : (⊤ : SurjectionQuotient I).card = Nat.card I :=
  Nat.card_congr (topCarrierEquiv I)

/-- For any nonempty set $I$, the bottom element of `SurjectionQuotient` on $I$ has block count
$1$. -/
@[simp, grind =]
theorem card_bot [Nonempty I] : (⊥ : SurjectionQuotient I).card = 1 := by
  rw [card_def]
  let e : (⊥ : SurjectionQuotient I).Carrier ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ (⊥ : SurjectionQuotient I).proj (Classical.arbitrary I)
      left_inv := fun x ↦ Subsingleton.elim _ x
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (by simp)

/-- For any map $\phi : I \to J$, the block count of `SurjectionQuotient.ofMap` at $\phi$ equals
`Nat.card` of `Set.range` of $\phi$. -/
theorem card_ofMap_eq_natCard_range {J : Type*} (ϕ : I → J) :
    (ofMap ϕ).card = Nat.card (Set.range ϕ) := by
  rw [card_def, carrier_def]
  let e : Quotient (ofMap ϕ).toSetoid ≃ Set.range ϕ :=
    (Quotient.congrRight fun a₁ a₂ ↦ toSetoid_ofMap_rel ϕ a₁ a₂).trans
      (Setoid.quotientKerEquivRange ϕ)
  exact Nat.card_congr e

/-- Every surjection quotient of a nonempty finite set $I$ has strictly positive block count. -/
lemma card_pos [Nonempty I] [Finite I] (q : SurjectionQuotient I) : 0 < q.card :=
  Nat.card_pos

end SurjectionQuotient

end SurjectionQuotientPoset

section FinpartitionBridge

universe u

namespace SurjectionQuotient

variable {I : Type u}

/-- One finite partition of `Finset.univ` refines another if and only if the kernel setoid of its
`Finpartition.part` map is finer. -/
lemma finpartition_le_iff_ker_part_le [Fintype I] [DecidableEq I]
    {P₁ P₂ : Finpartition (Finset.univ : Finset I)} :
    P₁ ≤ P₂ ↔ Setoid.ker P₁.part ≤ Setoid.ker P₂.part := by
  constructor
  · intro h a b hab
    obtain ⟨c, hc, hsub⟩ := h (P₁.part_mem.mpr (Finset.mem_univ a))
    have hac : a ∈ c := hsub (P₁.mem_part (Finset.mem_univ a))
    have hbc : b ∈ c := hsub (hab ▸ P₁.mem_part (Finset.mem_univ b))
    exact (P₂.part_eq_of_mem hc hac).trans (P₂.part_eq_of_mem hc hbc).symm
  · intro h t ht
    obtain ⟨a, ha⟩ := P₁.nonempty_of_mem_parts ht
    have hpa : P₁.part a = t := P₁.part_eq_of_mem ht ha
    refine ⟨P₂.part a, P₂.part_mem.mpr (Finset.mem_univ a), fun b hb ↦ ?_⟩
    have h2 : P₂.part b = P₂.part a := h ((P₁.part_eq_of_mem ht hb).trans hpa.symm)
    exact h2 ▸ P₂.mem_part (Finset.mem_univ b)

/-- Maps an equivalence relation in `Setoid` on a finite decidable type $I$ to its `Finpartition`
of `Finset.univ`. -/
noncomputable def setoidToFinpartition [Fintype I] [DecidableEq I] (r : Setoid I) :
    Finpartition (Finset.univ : Finset I) := by
  classical exact Finpartition.ofSetoid r

/-- The kernel setoid of `(setoidToFinpartition r).part` recovers `r`. -/
lemma ker_part_setoidToFinpartition [Fintype I] [DecidableEq I] (r : Setoid I) :
    Setoid.ker (setoidToFinpartition r).part = r := by
  classical
  dsimp [setoidToFinpartition]
  ext a b
  rw [Setoid.ker_def,
    ← (Finpartition.ofSetoid r).mem_part_iff_part_eq_part (Finset.mem_univ a) (Finset.mem_univ b),
    Finpartition.mem_part_ofSetoid_iff_rel, Setoid.comm']

/-- Equivalence between `Setoid` on $I$ and `Finpartition` of `Finset.univ` for finite decidable
$I$. -/
@[simps]
noncomputable def setoidEquivFinpartition (I : Type u) [Fintype I] [DecidableEq I] :
    Setoid I ≃ Finpartition (Finset.univ : Finset I) where
  toFun := setoidToFinpartition
  invFun P := Setoid.ker P.part
  left_inv := ker_part_setoidToFinpartition
  right_inv P := le_antisymm
    ((finpartition_le_iff_ker_part_le.mpr (by rw [ker_part_setoidToFinpartition])))
    ((finpartition_le_iff_ker_part_le.mpr (by rw [ker_part_setoidToFinpartition])))

/-- Canonical `OrderIso` between `Setoid` on $I$ and `Finpartition` of `Finset.univ` for finite
decidable $I$. -/
noncomputable def setoidOrderIsoFinpartition (I : Type u) [Fintype I] [DecidableEq I] :
    Setoid I ≃o Finpartition (Finset.univ : Finset I) where
  toEquiv := setoidEquivFinpartition I
  map_rel_iff' {r₁ r₂} := by
    rw [setoidEquivFinpartition_apply, setoidEquivFinpartition_apply,
      finpartition_le_iff_ker_part_le, ker_part_setoidToFinpartition,
      ker_part_setoidToFinpartition]

/-- Evaluation of `SurjectionQuotient.setoidOrderIsoFinpartition I` at `r` is
`setoidToFinpartition r`. -/
@[simp]
lemma setoidOrderIsoFinpartition_apply [Fintype I] [DecidableEq I] (r : Setoid I) :
    setoidOrderIsoFinpartition I r = setoidToFinpartition r := rfl

/-- Evaluation of `(SurjectionQuotient.setoidOrderIsoFinpartition I).symm` at `P` is
`Setoid.ker P.part`. -/
@[simp]
lemma setoidOrderIsoFinpartition_symm_apply [Fintype I] [DecidableEq I]
    (P : Finpartition (Finset.univ : Finset I)) :
    (setoidOrderIsoFinpartition I).symm P = Setoid.ker P.part := rfl

/-- Canonical `OrderIso` between `SurjectionQuotient` and the `OrderDual` of `Finpartition` of
`Finset.univ` on a finite decidable type $I$. -/
noncomputable def orderIsoFinpartitionDual (I : Type u) [Fintype I] [DecidableEq I] :
    SurjectionQuotient I ≃o (Finpartition (Finset.univ : Finset I))ᵒᵈ :=
  (orderIsoSetoidDual I).trans (setoidOrderIsoFinpartition I).dual

/-- Definitional unfolding of `SurjectionQuotient.orderIsoFinpartitionDual`. -/
lemma orderIsoFinpartitionDual_def (I : Type u) [Fintype I] [DecidableEq I] :
    orderIsoFinpartitionDual I =
      (orderIsoSetoidDual I).trans (setoidOrderIsoFinpartition I).dual := rfl

/-- Evaluation of `(SurjectionQuotient.orderIsoFinpartitionDual I).symm` at `OrderDual.toDual P`
is `ofSetoid (Setoid.ker P.part)`. -/
@[simp]
lemma orderIsoFinpartitionDual_symm_apply [Fintype I] [DecidableEq I]
    (P : Finpartition (Finset.univ : Finset I)) :
    (orderIsoFinpartitionDual I).symm (OrderDual.toDual P) = ofSetoid (Setoid.ker P.part) := rfl

/-- `DecidableEq` instance on `SurjectionQuotient` for finite decidable types $I$. -/
noncomputable instance instDecidableEq [Fintype I] [DecidableEq I] :
    DecidableEq (SurjectionQuotient I) :=
  (orderIsoFinpartitionDual I).toEquiv.decidableEq

/-- `Fintype` instance on `SurjectionQuotient` when $I$ is finite with decidable equality. -/
noncomputable instance instFintype [Fintype I] [DecidableEq I] :
    Fintype (SurjectionQuotient I) :=
  Fintype.ofEquiv (Finpartition (Finset.univ : Finset I))ᵒᵈ
    (orderIsoFinpartitionDual I).symm.toEquiv

/-- `SurjectionQuotient` on $I$ is finite whenever $I$ is finite. -/
instance instFinite [Finite I] : Finite (SurjectionQuotient I) := by
  classical cases nonempty_fintype I; infer_instance

/-- For finite $I$, `SurjectionQuotient.card` agrees with the number of parts of the
corresponding `Finpartition` of `Finset.univ`. -/
theorem card_eq_finpartition_parts_card [Fintype I] [DecidableEq I] (q : SurjectionQuotient I) :
    q.card = (OrderDual.ofDual (orderIsoFinpartitionDual I q)).parts.card := by
  let P : Finpartition (Finset.univ : Finset I) :=
    OrderDual.ofDual (orderIsoFinpartitionDual I q)
  have hsymm : (orderIsoFinpartitionDual I).symm (OrderDual.toDual P) = q :=
    (orderIsoFinpartitionDual I).symm_apply_apply q
  have hker : Setoid.ker P.part = q.toSetoid := by
    rw [orderIsoFinpartitionDual_symm_apply] at hsymm
    exact (toSetoid_ofSetoid (Setoid.ker P.part)).symm.trans (congrArg toSetoid hsymm)
  have hrange : Set.range P.part = (P.parts : Set (Finset I)) := by
    ext t
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ P.part_mem.mpr (Finset.mem_univ a),
      fun ht ↦ let ⟨a, ha⟩ := P.nonempty_of_mem_parts ht; ⟨a, P.part_eq_of_mem ht ha⟩⟩
  let e₁ : q.Carrier ≃ Quotient (Setoid.ker P.part) :=
    Quotient.congrRight fun a₁ a₂ ↦ by rw [hker]
  let e₂ : Quotient (Setoid.ker P.part) ≃ Set.range P.part := Setoid.quotientKerEquivRange P.part
  let e₃ : Set.range P.part ≃ P.parts := Set.equivOfEq hrange
  calc
    q.card = Nat.card P.parts := Nat.card_congr (e₁.trans (e₂.trans e₃))
    _ = Fintype.card P.parts := Nat.card_eq_fintype_card
    _ = P.parts.card := Fintype.card_coe P.parts

end SurjectionQuotient

end FinpartitionBridge

section RetractCofinality

universe u

namespace SurjectionQuotient

variable {I : Type u}

/-- `GaloisConnection` between inclusion of the principal ideal `{q // q ≤ q₀}` and the infimum
retraction `q ↦ q ⊓ q₀` on `SurjectionQuotient I`. -/
lemma gc_principalIdeal (q₀ : SurjectionQuotient I) :
    GaloisConnection (Subtype.val : {q : SurjectionQuotient I // q ≤ q₀} → SurjectionQuotient I)
      (fun q ↦ ⟨q ⊓ q₀, inf_le_right⟩) :=
  fun x _ ↦ ⟨fun h ↦ Subtype.mk_le_mk.mpr (le_inf h x.property),
    fun h ↦ (Subtype.mk_le_mk.mp h).trans inf_le_left⟩

/-- Inclusion functor from the principal ideal $\{q \mid q \le q_0\}$ into `SurjectionQuotient`. -/
def principalIdealIncl (q₀ : SurjectionQuotient I) :
    {q : SurjectionQuotient I // q ≤ q₀} ⥤ SurjectionQuotient I :=
  (gc_principalIdeal q₀).monotone_l.functor

/-- Definitional unfolding of `SurjectionQuotient.principalIdealIncl`. -/
lemma principalIdealIncl_def (q₀ : SurjectionQuotient I) :
    principalIdealIncl q₀ = (gc_principalIdeal q₀).monotone_l.functor := rfl

/-- Object action of `SurjectionQuotient.principalIdealIncl q₀` sends `x` to `x.1`. -/
@[simp, grind =]
lemma principalIdealIncl_obj (q₀ : SurjectionQuotient I)
    (x : {q : SurjectionQuotient I // q ≤ q₀}) :
    (principalIdealIncl q₀).obj x = x.val := rfl

/-- Infimum retraction $q \mapsto q \sqcap q_0$ from `SurjectionQuotient` onto the principal
ideal $\{q \mid q \le q_0\}$, modeling pushout of surjections along $q_0$. -/
def infRetractFunctor (q₀ : SurjectionQuotient I) :
    SurjectionQuotient I ⥤ {q : SurjectionQuotient I // q ≤ q₀} :=
  (gc_principalIdeal q₀).monotone_u.functor

/-- Definitional unfolding of `SurjectionQuotient.infRetractFunctor`. -/
lemma infRetractFunctor_def (q₀ : SurjectionQuotient I) :
    infRetractFunctor q₀ = (gc_principalIdeal q₀).monotone_u.functor := rfl

/-- Object action of `SurjectionQuotient.infRetractFunctor q₀` sends `q` to `⟨q ⊓ q₀, _⟩`. -/
@[simp, grind =]
lemma infRetractFunctor_obj (q₀ q : SurjectionQuotient I) :
    (infRetractFunctor q₀).obj q = ⟨q ⊓ q₀, inf_le_right⟩ := rfl

/-- `SurjectionQuotient.principalIdealIncl` is left adjoint to
`SurjectionQuotient.infRetractFunctor`. -/
def principalIdealAdjunction (q₀ : SurjectionQuotient I) :
    principalIdealIncl q₀ ⊣ infRetractFunctor q₀ :=
  GaloisConnection.adjunction (gc_principalIdeal q₀)

/-- Definitional unfolding of `SurjectionQuotient.principalIdealAdjunction`. -/
lemma principalIdealAdjunction_def (q₀ : SurjectionQuotient I) :
    principalIdealAdjunction q₀ = GaloisConnection.adjunction (gc_principalIdeal q₀) := rfl

/-- `SurjectionQuotient.infRetractFunctor` satisfies `CategoryTheory.Functor.Final` as a right
adjoint. -/
instance instFinalInfRetractFunctor (q₀ : SurjectionQuotient I) :
    Functor.Final (infRetractFunctor q₀) :=
  Functor.final_of_adjunction (principalIdealAdjunction q₀)

/-- `GaloisConnection` between the supremum retraction `q ↦ q ⊔ q₀` and inclusion of the principal
filter `{q // q₀ ≤ q}` on `SurjectionQuotient I`. -/
lemma gc_principalFilter (q₀ : SurjectionQuotient I) :
    GaloisConnection
      (fun q : SurjectionQuotient I ↦ (⟨q ⊔ q₀, le_sup_right⟩ : {q // q₀ ≤ q}))
      Subtype.val :=
  fun _ y ↦ ⟨fun h ↦ le_sup_left.trans (Subtype.mk_le_mk.mp h),
    fun h ↦ Subtype.mk_le_mk.mpr (sup_le h y.property)⟩

/-- Supremum retraction $q \mapsto q \sqcup q_0$ from `SurjectionQuotient` onto the principal
filter $\{q \mid q_0 \le q\}$. -/
def supRetractFunctor (q₀ : SurjectionQuotient I) :
    SurjectionQuotient I ⥤ {q : SurjectionQuotient I // q₀ ≤ q} :=
  (gc_principalFilter q₀).monotone_l.functor

/-- Definitional unfolding of `SurjectionQuotient.supRetractFunctor`. -/
lemma supRetractFunctor_def (q₀ : SurjectionQuotient I) :
    supRetractFunctor q₀ = (gc_principalFilter q₀).monotone_l.functor := rfl

/-- Object action of `SurjectionQuotient.supRetractFunctor q₀` sends `q` to `⟨q ⊔ q₀, _⟩`. -/
@[simp, grind =]
lemma supRetractFunctor_obj (q₀ q : SurjectionQuotient I) :
    (supRetractFunctor q₀).obj q = ⟨q ⊔ q₀, le_sup_right⟩ := rfl

/-- Inclusion functor from the principal filter $\{q \mid q_0 \le q\}$ into `SurjectionQuotient`. -/
def principalFilterIncl (q₀ : SurjectionQuotient I) :
    {q : SurjectionQuotient I // q₀ ≤ q} ⥤ SurjectionQuotient I :=
  (gc_principalFilter q₀).monotone_u.functor

/-- Definitional unfolding of `SurjectionQuotient.principalFilterIncl`. -/
lemma principalFilterIncl_def (q₀ : SurjectionQuotient I) :
    principalFilterIncl q₀ = (gc_principalFilter q₀).monotone_u.functor := rfl

/-- Object action of `SurjectionQuotient.principalFilterIncl q₀` sends `y` to `y.1`. -/
@[simp, grind =]
lemma principalFilterIncl_obj (q₀ : SurjectionQuotient I)
    (y : {q : SurjectionQuotient I // q₀ ≤ q}) :
    (principalFilterIncl q₀).obj y = y.val := rfl

/-- `SurjectionQuotient.supRetractFunctor` is left adjoint to
`SurjectionQuotient.principalFilterIncl`. -/
def principalFilterAdjunction (q₀ : SurjectionQuotient I) :
    supRetractFunctor q₀ ⊣ principalFilterIncl q₀ :=
  GaloisConnection.adjunction (gc_principalFilter q₀)

/-- Definitional unfolding of `SurjectionQuotient.principalFilterAdjunction`. -/
lemma principalFilterAdjunction_def (q₀ : SurjectionQuotient I) :
    principalFilterAdjunction q₀ = GaloisConnection.adjunction (gc_principalFilter q₀) := rfl

/-- `SurjectionQuotient.supRetractFunctor` satisfies `CategoryTheory.Functor.Initial` as a left
adjoint. -/
instance instInitialSupRetractFunctor (q₀ : SurjectionQuotient I) :
    Functor.Initial (supRetractFunctor q₀) :=
  Functor.initial_of_adjunction (principalFilterAdjunction q₀)

end SurjectionQuotient

end RetractCofinality

section UnderCategoryEquivalence

open Opposite

universe w u

namespace FinSetSurj

variable (I : FinSetSurj.{u})

/-- Every hom-set in `CategoryTheory.Under` over $I$ in `FinSetSurj` is a `Subsingleton` because
morphisms out of $I$ are surjective epimorphisms. -/
instance instSubsingletonHomUnder (p₁ p₂ : Under I) : Subsingleton (p₁ ⟶ p₂) where
  allEq f g := by
    ext j
    have hw : p₁.hom ≫ f.right = p₁.hom ≫ g.right := (Under.w f).trans (Under.w g).symm
    exact DFunLike.congr_fun ((cancel_epi p₁.hom).mp hw) j

/-- `CategoryTheory.Under` over $I$ in `FinSetSurj` satisfies `Quiver.IsThin`. -/
instance instIsThinUnder : Quiver.IsThin (Under I) := fun _ _ ↦ inferInstance

/-- Existence of a morphism $p_1 \longrightarrow p_2$ in `CategoryTheory.Under` over $I$ is
equivalent to $[p_2] \le [p_1]$ in `SurjectionQuotient`. -/
theorem nonempty_hom_under_iff {I : FinSetSurj.{u}} (p₁ p₂ : Under I) :
    Nonempty (p₁ ⟶ p₂) ↔
      SurjectionQuotient.ofMap p₂.hom ≤ SurjectionQuotient.ofMap p₁.hom := by
  rw [SurjectionQuotient.ofMap_le_ofMap_iff_exists_comp (surjective p₁.hom) p₂.hom]
  refine ⟨fun ⟨f⟩ ↦ ⟨f.right, funext fun i ↦ DFunLike.congr_fun (Under.w f) i⟩, ?_⟩
  rintro ⟨α, hα⟩
  have hsurj : Function.Surjective α := Function.Surjective.of_comp (hα.symm ▸ surjective p₂.hom)
  exact ⟨Under.homMk (homMk α hsurj) (by ext i; exact congrFun hα i)⟩

/-- Canonical object in `CategoryTheory.Under` over $I$ representing a class in
`SurjectionQuotient`. -/
def underCarrierObj (q : SurjectionQuotient I) : Under I :=
  Under.mk (homMk (I := I) (J := of q.Carrier) q.proj q.surjective_proj)

/-- Definitional unfolding of `FinSetSurj.underCarrierObj`. -/
lemma underCarrierObj_def (q : SurjectionQuotient I) :
    underCarrierObj I q =
      Under.mk (homMk (I := I) (J := of q.Carrier) q.proj q.surjective_proj) := rfl

/-- Canonical projection functor $\xi : (\mathrm{Under}\,I)^{\mathrm{op}} \to Q(I)$ sending a
surjection $p : I \twoheadrightarrow J$ to its fiber equivalence class. -/
def underProjFunctor : (Under I)ᵒᵖ ⥤ SurjectionQuotient I where
  obj p := SurjectionQuotient.ofMap p.unop.hom
  map {p₂ p₁} f := homOfLE ((nonempty_hom_under_iff p₁.unop p₂.unop).mp ⟨f.unop⟩)

/-- Canonical section functor $\beta : Q(I) \to (\mathrm{Under}\,I)^{\mathrm{op}}$ sending an
equivalence class $q \in Q(I)$ to the quotient surjection
$I \twoheadrightarrow q.\mathrm{Carrier}$. -/
def underSectionFunctor : SurjectionQuotient I ⥤ (Under I)ᵒᵖ where
  obj q := op (underCarrierObj I q)
  map {q₂ q₁} f :=
    (Under.homMk (U := underCarrierObj I q₁) (V := underCarrierObj I q₂)
      (homMk (I := of q₁.Carrier) (J := of q₂.Carrier)
        (q₁.factorMap (leOfHom f)) (q₁.surjective_factorMap (leOfHom f)))
      (by ext i; rfl)).op
  map_id _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  map_comp _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Object action of `FinSetSurj.underProjFunctor I` sends `p` to
`SurjectionQuotient.ofMap p.unop.hom`. -/
@[simp, grind =]
lemma underProjFunctor_obj (p : (Under I)ᵒᵖ) :
    (underProjFunctor I).obj p = SurjectionQuotient.ofMap p.unop.hom := rfl

/-- Object action of `FinSetSurj.underSectionFunctor I` sends `q` to
`op (underCarrierObj I q)`. -/
@[simp, grind =]
lemma underSectionFunctor_obj (q : SurjectionQuotient I) :
    (underSectionFunctor I).obj q = op (underCarrierObj I q) := rfl

/-- Natural isomorphism $\mathrm{id} \cong \xi \ggg \beta$ on $(\mathrm{Under}\,I)^{\mathrm{op}}$,
constructed via `Setoid.quotientKerEquivOfSurjective` on each surjection out of $I$. -/
noncomputable def underUnitIso :
    𝟭 (Under I)ᵒᵖ ≅ underProjFunctor I ⋙ underSectionFunctor I :=
  NatIso.ofComponents
    (fun p ↦ by
      let q : SurjectionQuotient I := (underProjFunctor I).obj p
      have hq : q.toSetoid = Setoid.ker p.unop.hom :=
        SurjectionQuotient.toSetoid_ofMap p.unop.hom
      let e₀ : Quotient (Setoid.ker p.unop.hom) ≃ p.unop.right :=
        Setoid.quotientKerEquivOfSurjective p.unop.hom (surjective p.unop.hom)
      let e : q.Carrier ≃ p.unop.right :=
        (Quotient.congrRight fun a₁ a₂ ↦ by rw [hq]).trans e₀
      have hiso : underCarrierObj I q ≅ p.unop :=
        Under.isoMk (equivEquivIso (I := of q.Carrier) (J := p.unop.right) e) (by ext i; rfl)
      exact hiso.op)
    (fun _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Natural isomorphism $\beta \ggg \xi \cong \mathrm{id}$ on `SurjectionQuotient`. -/
def underCounitIso :
    underSectionFunctor I ⋙ underProjFunctor I ≅ 𝟭 (SurjectionQuotient I) :=
  NatIso.ofComponents
    (fun q ↦ eqToIso ((Functor.comp_obj _ _ _).trans (SurjectionQuotient.ofMap_proj q)))
    (fun _ ↦ Subsingleton.elim _ _)

/-- Canonical equivalence of categories $(\mathrm{Under}\,I)^{\mathrm{op}} \simeq Q(I)$ between
the opposite of `CategoryTheory.Under` over $I$ and `SurjectionQuotient`. -/
noncomputable def underOpEquivalence : (Under I)ᵒᵖ ≌ SurjectionQuotient I where
  functor := underProjFunctor I
  inverse := underSectionFunctor I
  unitIso := underUnitIso I
  counitIso := underCounitIso I
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The forward functor of `FinSetSurj.underOpEquivalence I` is `underProjFunctor I`. -/
@[simp]
lemma underOpEquivalence_functor : (underOpEquivalence I).functor = underProjFunctor I := rfl

/-- The inverse functor of `FinSetSurj.underOpEquivalence I` is `underSectionFunctor I`. -/
@[simp]
lemma underOpEquivalence_inverse : (underOpEquivalence I).inverse = underSectionFunctor I := rfl

/-- `FinSetSurj.underProjFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceUnderProjFunctor :
    (underProjFunctor I).IsEquivalence := (underOpEquivalence I).isEquivalence_functor

/-- `FinSetSurj.underSectionFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceUnderSectionFunctor :
    (underSectionFunctor I).IsEquivalence := (underOpEquivalence I).isEquivalence_inverse

/-- `FinSetSurj.underProjFunctor` satisfies `CategoryTheory.Functor.Final`. -/
instance instFinalUnderProjFunctor : Functor.Final (underProjFunctor I) :=
  Functor.final_of_adjunction (underOpEquivalence I).symm.toAdjunction

/-- `FinSetSurj.underProjFunctor` satisfies `CategoryTheory.Functor.Initial`. -/
instance instInitialUnderProjFunctor : Functor.Initial (underProjFunctor I) :=
  Functor.initial_of_adjunction (underOpEquivalence I).toAdjunction

/-- `FinSetSurj.underSectionFunctor` satisfies `CategoryTheory.Functor.Final`. -/
instance instFinalUnderSectionFunctor : Functor.Final (underSectionFunctor I) :=
  Functor.final_of_adjunction (underOpEquivalence I).toAdjunction

/-- `FinSetSurj.underSectionFunctor` satisfies `CategoryTheory.Functor.Initial`. -/
instance instInitialUnderSectionFunctor : Functor.Initial (underSectionFunctor I) :=
  Functor.initial_of_adjunction (underOpEquivalence I).symm.toAdjunction

/-- Covariant equivalence $\mathrm{Under}\,I \simeq Q(I)^{\mathrm{op}}$ dual to
`FinSetSurj.underOpEquivalence`. -/
noncomputable def underEquivalence : Under I ≌ (SurjectionQuotient I)ᵒᵖ :=
  (opOpEquivalence (Under I)).symm.trans (underOpEquivalence I).op

/-- Definitional unfolding of `FinSetSurj.underEquivalence`. -/
lemma underEquivalence_def :
    underEquivalence I = (opOpEquivalence (Under I)).symm.trans (underOpEquivalence I).op := rfl

/-- `CategoryTheory.Under` over $I$ in `FinSetSurj` is essentially small in every universe
because `SurjectionQuotient` is a finite thin poset. -/
instance instEssentiallySmallUnder : EssentiallySmall.{w} (Under I) := by
  classical
  cases nonempty_fintype (SurjectionQuotient I)
  have hsmall : Small.{w} (SurjectionQuotient I) :=
    ⟨ULift.{w} (Fin (Fintype.card (SurjectionQuotient I))),
      ⟨(Fintype.equivFin (SurjectionQuotient I)).trans Equiv.ulift.symm⟩⟩
  have hEss : EssentiallySmall.{w} (SurjectionQuotient I) :=
    essentiallySmall_of_small_of_locallySmall (SurjectionQuotient I)
  exact (essentiallySmall_congr (underEquivalence I)).mpr inferInstance

end FinSetSurj

end UnderCategoryEquivalence

section ThirdBellNumberWitnesses

/-- Two-block surjection $\mathrm{Fin}\,3 \twoheadrightarrow \mathrm{Fin}\,2$ merging indices $0$
and $1$ while keeping $2$ separate. -/
def fin3TwoBlockMap : Fin 3 → Fin 2 := ![0, 0, 1]

/-- Definitional unfolding of `fin3TwoBlockMap`. -/
lemma fin3TwoBlockMap_def : fin3TwoBlockMap = (![0, 0, 1] : Fin 3 → Fin 2) := rfl

/-- Value of `fin3TwoBlockMap` at `0 : Fin 3`. -/
@[simp, grind =]
lemma fin3TwoBlockMap_zero : fin3TwoBlockMap 0 = 0 := rfl

/-- Value of `fin3TwoBlockMap` at `1 : Fin 3`. -/
@[simp, grind =]
lemma fin3TwoBlockMap_one : fin3TwoBlockMap 1 = 0 := rfl

/-- Value of `fin3TwoBlockMap` at `2 : Fin 3`. -/
@[simp, grind =]
lemma fin3TwoBlockMap_two : fin3TwoBlockMap 2 = 1 := rfl

/-- The two-block map `fin3TwoBlockMap` from $\mathrm{Fin}\,3$ to $\mathrm{Fin}\,2$ is
surjective. -/
theorem surjective_fin3TwoBlockMap : Function.Surjective fin3TwoBlockMap := by
  intro j; fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-- Two-block surjection class in `SurjectionQuotient` on $\mathrm{Fin}\,3$ merging $\{0, 1\}$. -/
def fin3TwoBlockQuotient : SurjectionQuotient (Fin 3) :=
  SurjectionQuotient.ofMap fin3TwoBlockMap

/-- Definitional unfolding of `fin3TwoBlockQuotient`. -/
lemma fin3TwoBlockQuotient_def :
    fin3TwoBlockQuotient = SurjectionQuotient.ofMap fin3TwoBlockMap := rfl

/-- Two-block surjection class in `SurjectionQuotient` on $\mathrm{Fin}\,3$ merging $\{0, 2\}$. -/
def fin3TwoBlockQuotient₀₂ : SurjectionQuotient (Fin 3) :=
  SurjectionQuotient.ofMap (![0, 1, 0] : Fin 3 → Fin 2)

/-- Definitional unfolding of `fin3TwoBlockQuotient₀₂`. -/
lemma fin3TwoBlockQuotient₀₂_def :
    fin3TwoBlockQuotient₀₂ = SurjectionQuotient.ofMap (![0, 1, 0] : Fin 3 → Fin 2) := rfl

/-- Two-block surjection class in `SurjectionQuotient` on $\mathrm{Fin}\,3$ merging $\{1, 2\}$. -/
def fin3TwoBlockQuotient₁₂ : SurjectionQuotient (Fin 3) :=
  SurjectionQuotient.ofMap (![1, 0, 0] : Fin 3 → Fin 2)

/-- Definitional unfolding of `fin3TwoBlockQuotient₁₂`. -/
lemma fin3TwoBlockQuotient₁₂_def :
    fin3TwoBlockQuotient₁₂ = SurjectionQuotient.ofMap (![1, 0, 0] : Fin 3 → Fin 2) := rfl

/-- Equivalence relation characterization for `fin3TwoBlockQuotient.toSetoid`. -/
@[simp, grind =]
lemma toSetoid_fin3TwoBlockQuotient_rel (i j : Fin 3) :
    fin3TwoBlockQuotient.toSetoid i j ↔ fin3TwoBlockMap i = fin3TwoBlockMap j :=
  SurjectionQuotient.toSetoid_ofMap_rel fin3TwoBlockMap i j

/-- Equivalence relation characterization for `fin3TwoBlockQuotient₀₂.toSetoid`. -/
@[simp, grind =]
lemma toSetoid_fin3TwoBlockQuotient₀₂_rel (i j : Fin 3) :
    fin3TwoBlockQuotient₀₂.toSetoid i j ↔
      (![0, 1, 0] : Fin 3 → Fin 2) i = (![0, 1, 0] : Fin 3 → Fin 2) j :=
  SurjectionQuotient.toSetoid_ofMap_rel (![0, 1, 0] : Fin 3 → Fin 2) i j

/-- Equivalence relation characterization for `fin3TwoBlockQuotient₁₂.toSetoid`. -/
@[simp, grind =]
lemma toSetoid_fin3TwoBlockQuotient₁₂_rel (i j : Fin 3) :
    fin3TwoBlockQuotient₁₂.toSetoid i j ↔
      (![1, 0, 0] : Fin 3 → Fin 2) i = (![1, 0, 0] : Fin 3 → Fin 2) j :=
  SurjectionQuotient.toSetoid_ofMap_rel (![1, 0, 0] : Fin 3 → Fin 2) i j

/-- Strict inequality $\bot < [\![0, 0, 1]\!]$ for `fin3TwoBlockQuotient` in
`SurjectionQuotient` on $\mathrm{Fin}\,3$. -/
theorem bot_lt_fin3TwoBlockQuotient :
    (⊥ : SurjectionQuotient (Fin 3)) < fin3TwoBlockQuotient := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hrel := SurjectionQuotient.ext_iff.mp h.symm
  have h02 : fin3TwoBlockQuotient.toSetoid 0 2 ↔
      (⊥ : SurjectionQuotient (Fin 3)).toSetoid 0 2 := by rw [hrel]
  simp at h02

/-- Strict inequality $[\![0, 0, 1]\!] < \top$ for `fin3TwoBlockQuotient` in
`SurjectionQuotient` on $\mathrm{Fin}\,3$. -/
theorem fin3TwoBlockQuotient_lt_top :
    fin3TwoBlockQuotient < (⊤ : SurjectionQuotient (Fin 3)) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hrel := SurjectionQuotient.ext_iff.mp h
  have h01 : fin3TwoBlockQuotient.toSetoid 0 1 ↔
      (⊤ : SurjectionQuotient (Fin 3)).toSetoid 0 1 := by rw [hrel]
  simp at h01

private lemma surjectionQuotient_fin_three_eq_of_offDiag
    {q₁ q₂ : SurjectionQuotient (Fin 3)}
    (h01 : q₁.toSetoid 0 1 ↔ q₂.toSetoid 0 1)
    (h02 : q₁.toSetoid 0 2 ↔ q₂.toSetoid 0 2)
    (h12 : q₁.toSetoid 1 2 ↔ q₂.toSetoid 1 2) : q₁ = q₂ := by
  apply SurjectionQuotient.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact iff_of_true (q₁.toSetoid.refl' 0) (q₂.toSetoid.refl' 0)
  · exact h01
  · exact h02
  · exact ⟨fun h ↦ q₂.toSetoid.symm' (h01.mp (q₁.toSetoid.symm' h)),
      fun h ↦ q₁.toSetoid.symm' (h01.mpr (q₂.toSetoid.symm' h))⟩
  · exact iff_of_true (q₁.toSetoid.refl' 1) (q₂.toSetoid.refl' 1)
  · exact h12
  · exact ⟨fun h ↦ q₂.toSetoid.symm' (h02.mp (q₁.toSetoid.symm' h)),
      fun h ↦ q₁.toSetoid.symm' (h02.mpr (q₂.toSetoid.symm' h))⟩
  · exact ⟨fun h ↦ q₂.toSetoid.symm' (h12.mp (q₁.toSetoid.symm' h)),
      fun h ↦ q₁.toSetoid.symm' (h12.mpr (q₂.toSetoid.symm' h))⟩
  · exact iff_of_true (q₁.toSetoid.refl' 2) (q₂.toSetoid.refl' 2)

/-- Exhaustive classification of the five elements of `SurjectionQuotient (Fin 3)`. -/
lemma mem_five_quotients_fin_three (q : SurjectionQuotient (Fin 3)) :
    q = ⊤ ∨ q = fin3TwoBlockQuotient ∨ q = fin3TwoBlockQuotient₀₂ ∨
      q = fin3TwoBlockQuotient₁₂ ∨ q = ⊥ := by
  classical
  by_cases h01 : q.toSetoid 0 1 <;> by_cases h02 : q.toSetoid 0 2 <;>
    by_cases h12 : q.toSetoid 1 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (surjectionQuotient_fin_three_eq_of_offDiag
      (by simp [h01]) (by simp [h02]) (by simp [h12])))))
  · exact absurd (q.toSetoid.trans' (q.toSetoid.symm' h01) h02) h12
  · exact absurd (q.toSetoid.trans' h01 h12) h02
  · exact Or.inr (Or.inl (surjectionQuotient_fin_three_eq_of_offDiag
      (by simp [h01]) (by simp [h02]) (by simp [h12])))
  · exact absurd (q.toSetoid.trans' h02 (q.toSetoid.symm' h12)) h01
  · exact Or.inr (Or.inr (Or.inl (surjectionQuotient_fin_three_eq_of_offDiag
      (by simp [h01]) (by simp [h02]) (by simp [h12]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (surjectionQuotient_fin_three_eq_of_offDiag
      (by simp [h01]) (by simp [h02]) (by simp [h12])))))
  · exact Or.inl (surjectionQuotient_fin_three_eq_of_offDiag
      (by simp [h01]) (by simp [h02]) (by simp [h12]))

/-- The poset `SurjectionQuotient` on $\mathrm{Fin}\,3$ has `Fintype.card` equal to $B_3 = 5$
(the third Bell number). -/
theorem card_surjectionQuotient_fin_three :
    Fintype.card (SurjectionQuotient (Fin 3)) = 5 := by
  classical
  have ne_rel : ∀ {q₁ q₂ : SurjectionQuotient (Fin 3)} (i j : Fin 3),
      (q₁.toSetoid i j ∧ ¬ q₂.toSetoid i j) → q₁ ≠ q₂ := by
    rintro q₁ q₂ i j ⟨h₁, h₂⟩ rfl; exact h₂ h₁
  have h12 : (⊤ : SurjectionQuotient (Fin 3)) ≠ fin3TwoBlockQuotient :=
    (ne_rel 0 1 ⟨by simp, by simp⟩).symm
  have h13 : (⊤ : SurjectionQuotient (Fin 3)) ≠ fin3TwoBlockQuotient₀₂ :=
    (ne_rel 0 2 ⟨by simp, by simp⟩).symm
  have h14 : (⊤ : SurjectionQuotient (Fin 3)) ≠ fin3TwoBlockQuotient₁₂ :=
    (ne_rel 1 2 ⟨by simp, by simp⟩).symm
  have h15 : (⊤ : SurjectionQuotient (Fin 3)) ≠ ⊥ :=
    (ne_rel 0 1 ⟨by simp, by simp⟩).symm
  have h23 : fin3TwoBlockQuotient ≠ fin3TwoBlockQuotient₀₂ := ne_rel 0 1 ⟨by simp, by simp⟩
  have h24 : fin3TwoBlockQuotient ≠ fin3TwoBlockQuotient₁₂ := ne_rel 0 1 ⟨by simp, by simp⟩
  have h25 : fin3TwoBlockQuotient ≠ ⊥ := (ne_rel 0 2 ⟨by simp, by simp⟩).symm
  have h34 : fin3TwoBlockQuotient₀₂ ≠ fin3TwoBlockQuotient₁₂ := ne_rel 0 2 ⟨by simp, by simp⟩
  have h35 : fin3TwoBlockQuotient₀₂ ≠ ⊥ := (ne_rel 0 1 ⟨by simp, by simp⟩).symm
  have h45 : fin3TwoBlockQuotient₁₂ ≠ ⊥ := (ne_rel 0 1 ⟨by simp, by simp⟩).symm
  have huniv : (Finset.univ : Finset (SurjectionQuotient (Fin 3))) =
      {⊤, fin3TwoBlockQuotient, fin3TwoBlockQuotient₀₂, fin3TwoBlockQuotient₁₂, ⊥} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact mem_five_quotients_fin_three q
  rw [← Finset.card_univ, huniv]
  simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

end ThirdBellNumberWitnesses

end CategoryTheory
