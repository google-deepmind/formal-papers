/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.TopologicalGroup.ProLieGroup.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Topological Groups and the Category of Abelian Pro-Lie Groups

This module constructs the concrete categories of topological groups (`PaperLib.TopGrpCat`) and
abelian pro-Lie groups (`PaperLib.AbProLieGrpCat`), together with continuous product homomorphisms,
coordinate embeddings, forgetful functors, isomorphisms, and arbitrary Cartesian products:

1. **Continuous product homomorphisms (`PaperLib.ContinuousMonoidHom.pi`,
   `PaperLib.ContinuousMonoidHom.mulSingle`)**: universal product lifts $P \to \prod_i G_i$ and
   coordinate embeddings $G_j \to \prod_i G_i$ (defined without `[DecidableEq]` assumptions),
   compatible with `ContinuousMonoidHom.proj`.
2. **Concrete category `PaperLib.TopGrpCat`**: realized cleanly without `Prop` fields on
   structures via the underlying object-and-topology category `PaperLib.TopPreGrpCat` and
   `ObjectProperty.FullSubcategory` for `IsTopologicalGroup`, equipped with
   `ConcreteCategory (· →ₜ* ·)`, isomorphisms from `ContinuousMulEquiv`, forgetful functors to
   `GrpCat` and `TopCat`, and morphism helpers for arbitrary full subcategories
   `P.FullSubcategory` (`P : ObjectProperty PaperLib.TopGrpCat`).
3. **Full subcategory `PaperLib.AbProLieGrpCat`**: abelian pro-Lie groups (`IsMulCommutative` and
   `PaperLib.TopologicalGroup.IsProLieGroup`), closed under arbitrary Cartesian products
   `PaperLib.AbProLieGrpCat.piObj`, categorical product cones `PaperLib.AbProLieGrpCat.piFan`, and
   natural coordinate embeddings `PaperLib.AbProLieGrpCat.piEmbedding`, verified on concrete
   inhabitants (`Circle`, `Multiplicative ℝ`, `TopologicalGroup.CantorGroup`, and `ℕ → Circle`).

## Main definitions

- `PaperLib.ContinuousMonoidHom.pi`, `PaperLib.ContinuousMonoidHom.mulSingle`: universal product
  lifts and coordinate embeddings for continuous monoid homomorphisms.
- `PaperLib.TopPreGrpCat`, `PaperLib.TopPreGrpCat.isTopologicalGroupProp`, `PaperLib.TopGrpCat`,
  `PaperLib.TopGrpCat.of`, `PaperLib.TopGrpCat.toContinuousMonoidHom`,
  `PaperLib.TopGrpCat.homMk`, `PaperLib.TopGrpCat.ofHom`,
  `PaperLib.TopGrpCat.fullSubcategoryToHom`, `PaperLib.TopGrpCat.fullSubcategoryOfHom`: the
  concrete category of topological groups and full-subcategory morphism API.
- `PaperLib.ContinuousMulEquiv.toTopGrpCatIso`,
  `PaperLib.CategoryTheory.Iso.toContinuousMulEquiv`: equivalence between topological group
  isomorphisms and categorical isomorphisms in `PaperLib.TopGrpCat`.
- `PaperLib.TopGrpCat.isAbelianProLieProp`, `PaperLib.AbProLieGrpCat`,
  `PaperLib.AbProLieGrpCat.of`, `PaperLib.AbProLieGrpCat.piObj`,
  `PaperLib.AbProLieGrpCat.piProj`, `PaperLib.AbProLieGrpCat.piLift`,
  `PaperLib.AbProLieGrpCat.piEmbedding`, `PaperLib.AbProLieGrpCat.piFan`,
  `PaperLib.AbProLieGrpCat.piFanIsLimit`, `PaperLib.ContinuousMulEquiv.toAbProLieGrpCatIso`: the
  full subcategory of abelian pro-Lie groups and its categorical products.
- `PaperLib.AbProLieGrpCat.circle`, `PaperLib.AbProLieGrpCat.multiplicativeReal`,
  `PaperLib.AbProLieGrpCat.cantorGroup`, `PaperLib.AbProLieGrpCat.natCircle`: concrete inhabitants
  of `PaperLib.AbProLieGrpCat`.

## Main results

- `PaperLib.ContinuousMonoidHom.proj_comp_pi`, `PaperLib.ContinuousMonoidHom.pi_unique`,
  `PaperLib.ContinuousMonoidHom.proj_comp_mulSingle_same`,
  `PaperLib.ContinuousMonoidHom.proj_comp_mulSingle_of_ne`: universal property of product
  homomorphisms and projection identities for coordinate embeddings.
- `PaperLib.TopGrpCat.hom_ext`, `PaperLib.TopGrpCat.instHasForget₂GrpCat`,
  `PaperLib.TopGrpCat.instHasForget₂TopCat`, `PaperLib.toContinuousMulEquiv_toTopGrpCatIso`,
  `PaperLib.toTopGrpCatIso_toContinuousMulEquiv`: extensionality, forgetful functors, and
  round-trip isomorphism identities in `PaperLib.TopGrpCat`.
- `PaperLib.AbProLieGrpCat.piLift_comp_piProj`, `PaperLib.AbProLieGrpCat.piLift_unique`,
  `PaperLib.AbProLieGrpCat.piEmbedding_comp_piProj_same`,
  `PaperLib.AbProLieGrpCat.piEmbedding_comp_piProj_of_ne`,
  `PaperLib.AbProLieGrpCat.instHasProduct`,
  `PaperLib.AbProLieGrpCat.natCircle_not_isFiniteDimRealLieGroup`: existence of arbitrary
  categorical products in `PaperLib.AbProLieGrpCat` and separation from finite-dimensional real
  Lie groups.

## References

- K. H. Hofmann and S. A. Morris, *The Lie Theory of Connected Pro-Lie Groups*, European
  Mathematical Society, 2007, doi:10.4171/032, ISBN 978-3-03719-032-6.
- K. H. Hofmann and S. A. Morris, *Projective Limits of Finite-Dimensional Lie Groups*, Proc.
  London Math. Soc. (3) **87** (2003), 647–676, doi:10.1112/s0024611503014254.
- A. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis Press,
  2008, doi:10.2991/978-94-91216-35-0, ISBN 978-94-91216-35-0.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966.
* Wolfgang Herfort, Karl H. Hofmann, Francesco G. Russo, *A short note on coproducts of abelian
  pro-Lie groups*, arXiv:2304.11544 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits TopologicalSpace

universe v u

namespace PaperLib

section PiAndSingle

namespace ContinuousMonoidHom

/-- Universal product homomorphism $P \to \prod_i G_i$ assembled from coordinate continuous
homomorphisms $f_i : P \to G_i$. -/
def pi {ι P : Type*} [Monoid P] [TopologicalSpace P] {G : ι → Type*} [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] (f : ∀ i, P →ₜ* G i) : P →ₜ* (∀ i, G i) where
  toMonoidHom := MonoidHom.pi fun i ↦ (f i).toMonoidHom
  continuous_toFun := continuous_pi fun i ↦ (f i).continuous_toFun

/-- Definitional characterization of `PaperLib.ContinuousMonoidHom.pi`. -/
lemma pi_def {ι P : Type*} [Monoid P] [TopologicalSpace P] {G : ι → Type*} [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] (f : ∀ i, P →ₜ* G i) (x : P) :
    pi f x = fun i ↦ f i x := by
  rfl

@[simp, grind =]
theorem pi_apply {ι P : Type*} [Monoid P] [TopologicalSpace P] {G : ι → Type*} [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] (f : ∀ i, P →ₜ* G i) (x : P) (i : ι) :
    pi f x i = f i x := by
  rfl

@[simp]
theorem proj_comp_pi {ι P : Type*} [Monoid P] [TopologicalSpace P] {G : ι → Type*}
    [∀ i, Monoid (G i)] [∀ i, TopologicalSpace (G i)] (f : ∀ i, P →ₜ* G i) (i : ι) :
    (_root_.ContinuousMonoidHom.proj (A := G) i).comp (pi f) = f i :=
  _root_.ContinuousMonoidHom.ext fun x ↦ _root_.ContinuousMonoidHom.proj_apply i (pi f x)

/-- Uniqueness of the product homomorphism `PaperLib.ContinuousMonoidHom.pi`. -/
theorem pi_unique {ι P : Type*} [Monoid P] [TopologicalSpace P] {G : ι → Type*}
    [∀ i, Monoid (G i)] [∀ i, TopologicalSpace (G i)] {f : ∀ i, P →ₜ* G i}
    {g : P →ₜ* (∀ i, G i)}
    (hg : ∀ i, (_root_.ContinuousMonoidHom.proj (A := G) i).comp g = f i) :
    g = pi f :=
  _root_.ContinuousMonoidHom.ext fun x ↦ funext fun i ↦ by
    simpa [_root_.ContinuousMonoidHom.proj_apply] using congrFun (congrArg DFunLike.coe (hg i)) x

/-- Natural continuous coordinate embedding $\tau_j : G_j \to \prod_{i \in J} G_i$ inserting an
element at coordinate `j` and `1` elsewhere. -/
noncomputable def mulSingle {ι : Type*} (G : ι → Type*) [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] (j : ι) : G j →ₜ* (∀ i, G i) := by
  classical
  refine
    { toFun := fun a k ↦ if h : k = j then h ▸ a else 1
      map_one' := funext fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      map_mul' := fun a b ↦ funext fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      continuous_toFun := continuous_pi fun k ↦ ?_ }
  by_cases hk : k = j
  · subst hk
    exact continuous_id.congr fun a ↦ by simp
  · exact (continuous_const (y := (1 : G k))).congr fun a ↦ by simp [hk]

/-- Definitional formula for `PaperLib.ContinuousMonoidHom.mulSingle`. -/
lemma mulSingle_def {ι : Type*} (G : ι → Type*) [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] (j : ι) (a : G j) (k : ι) :
    mulSingle G j a k = @dite _ (k = j) (Classical.propDecidable _) (fun h ↦ h ▸ a) fun _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem mulSingle_apply_same {ι : Type*} (G : ι → Type*) [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] (j : ι) (a : G j) :
    mulSingle G j a j = a := by
  rw [mulSingle_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp, grind =]
theorem mulSingle_apply_of_ne {ι : Type*} (G : ι → Type*) [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] {j k : ι} (hk : k ≠ j) (a : G j) :
    mulSingle G j a k = 1 := by
  rw [mulSingle_def]
  split_ifs with h
  · exact absurd h hk
  · rfl

@[simp]
theorem proj_comp_mulSingle_same {ι : Type*} (G : ι → Type*) [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] (j : ι) :
    (_root_.ContinuousMonoidHom.proj (A := G) j).comp (mulSingle G j) =
      _root_.ContinuousMonoidHom.id (G j) :=
  _root_.ContinuousMonoidHom.ext fun a ↦ by simp

@[simp]
theorem proj_comp_mulSingle_of_ne {ι : Type*} (G : ι → Type*) [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] {j k : ι} (hk : k ≠ j) :
    (_root_.ContinuousMonoidHom.proj (A := G) k).comp (mulSingle G j) = 1 :=
  _root_.ContinuousMonoidHom.ext fun a ↦ by simp [hk]

end ContinuousMonoidHom

end PiAndSingle

section TopGrpCategory

/-- Pre-category of groups equipped with a topology and continuous group homomorphisms, storing only
data-carrying structures (`Group`, `TopologicalSpace`) so `PaperLib.TopGrpCat` arises via
`ObjectProperty.FullSubcategory`. -/
structure TopPreGrpCat : Type (u + 1) where
  /-- Bundle a group equipped with a topology as an object of `PaperLib.TopPreGrpCat`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- Group structure on `carrier`. -/
  [instGroup : Group carrier]
  /-- Topology on `carrier`. -/
  [instTopologicalSpace : TopologicalSpace carrier]

namespace TopPreGrpCat

attribute [instance] instGroup instTopologicalSpace

/-- Coercion from an object of `PaperLib.TopPreGrpCat` to its underlying type. -/
instance instCoeSort : CoeSort TopPreGrpCat.{u} (Type u) :=
  ⟨TopPreGrpCat.carrier⟩

attribute [coe] TopPreGrpCat.carrier

/-- Morphisms in `PaperLib.TopPreGrpCat`, wrapping `ContinuousMonoidHom`. -/
@[ext]
structure Hom (A B : TopPreGrpCat.{u}) : Type u where
  /-- Construct a morphism in `PaperLib.TopPreGrpCat` from a `ContinuousMonoidHom`. -/
  mk ::
  /-- The underlying continuous monoid homomorphism. -/
  hom' : A →ₜ* B

/-- Category instance on `PaperLib.TopPreGrpCat`. -/
instance instCategory : Category TopPreGrpCat.{u} where
  Hom := Hom
  id A := ⟨_root_.ContinuousMonoidHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `PaperLib.TopPreGrpCat` via `ContinuousMonoidHom`. -/
instance instConcreteCategory : ConcreteCategory TopPreGrpCat.{u} (· →ₜ* ·) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- Compatibility property picking out genuine topological groups (`IsTopologicalGroup`) inside
`PaperLib.TopPreGrpCat`. -/
@[expose]
def isTopologicalGroupProp : ObjectProperty TopPreGrpCat.{u} :=
  fun G ↦ IsTopologicalGroup G

end TopPreGrpCat

/-- The category of topological groups and continuous group homomorphisms, realized as the full
subcategory of `PaperLib.TopPreGrpCat` where group multiplication and inversion are continuous. -/
abbrev TopGrpCat : Type (u + 1) :=
  TopPreGrpCat.isTopologicalGroupProp.FullSubcategory

namespace TopGrpCat

/-- Underlying carrier type of an object of `PaperLib.TopGrpCat`. -/
@[expose, reducible]
def carrier (G : TopGrpCat.{u}) : Type u :=
  G.obj.carrier

attribute [coe] carrier

/-- Coercion from an object of `PaperLib.TopGrpCat` to its underlying type. -/
instance instCoeSort : CoeSort TopGrpCat.{u} (Type u) :=
  ⟨carrier⟩

/-- Group structure on an object of `PaperLib.TopGrpCat`. -/
instance instGroup (G : TopGrpCat.{u}) : Group G :=
  G.obj.instGroup

/-- Topological space structure on an object of `PaperLib.TopGrpCat`. -/
instance instTopologicalSpace (G : TopGrpCat.{u}) : TopologicalSpace G :=
  G.obj.instTopologicalSpace

/-- Continuity of group operations on an object of `PaperLib.TopGrpCat`. -/
instance instIsTopologicalGroup (G : TopGrpCat.{u}) : IsTopologicalGroup G :=
  G.property

/-- Bundle a topological group as an object of `PaperLib.TopGrpCat`. -/
@[expose]
def of (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : TopGrpCat.{u} :=
  ⟨TopPreGrpCat.of G, ‹IsTopologicalGroup G›⟩

/-- Definitional characterization of `PaperLib.TopGrpCat.of`. -/
lemma of_def (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    of G = ⟨TopPreGrpCat.of G, ‹IsTopologicalGroup G›⟩ := by
  rfl

theorem coe_of (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (of G : Type u) = G := by
  rfl

/-- Default inhabitant `PaperLib.TopGrpCat.of PUnit` in `PaperLib.TopGrpCat`. -/
instance instInhabited : Inhabited TopGrpCat.{u} :=
  ⟨of PUnit.{u + 1}⟩

/-- Extract the underlying `ContinuousMonoidHom` of a morphism in `PaperLib.TopGrpCat`. -/
def toContinuousMonoidHom {A B : TopGrpCat.{u}} (f : A ⟶ B) : A →ₜ* B :=
  f.hom.hom'

/-- Package a `ContinuousMonoidHom` between arbitrary objects of `PaperLib.TopGrpCat` as a
morphism. -/
def homMk {A B : TopGrpCat.{u}} (f : A →ₜ* B) : A ⟶ B :=
  ObjectProperty.homMk (TopPreGrpCat.Hom.mk f)

/-- Package a `ContinuousMonoidHom` between bundled objects `PaperLib.TopGrpCat.of` as a
morphism. -/
def ofHom {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (f : A →ₜ* B) : of A ⟶ of B :=
  homMk f

/-- Two morphisms in `PaperLib.TopGrpCat` agree iff their underlying continuous homomorphisms
agree. -/
@[ext]
theorem hom_ext {A B : TopGrpCat.{u}} {f g : A ⟶ B}
    (h : toContinuousMonoidHom f = toContinuousMonoidHom g) : f = g :=
  ObjectProperty.hom_ext _ (TopPreGrpCat.Hom.ext h)

@[simp, grind =]
theorem toContinuousMonoidHom_id (A : TopGrpCat.{u}) :
    toContinuousMonoidHom (𝟙 A) = _root_.ContinuousMonoidHom.id A := by
  rfl

@[simp, grind =]
theorem toContinuousMonoidHom_comp {A B C : TopGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    toContinuousMonoidHom (f ≫ g) = (toContinuousMonoidHom g).comp (toContinuousMonoidHom f) := by
  rfl

@[simp, grind =]
theorem toContinuousMonoidHom_homMk {A B : TopGrpCat.{u}} (f : A →ₜ* B) :
    toContinuousMonoidHom (homMk f) = f := by
  rfl

@[simp, grind =]
theorem homMk_toContinuousMonoidHom {A B : TopGrpCat.{u}} (f : A ⟶ B) :
    homMk (toContinuousMonoidHom f) = f := by
  rfl

@[simp, grind =]
theorem toContinuousMonoidHom_ofHom {A B : Type u} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (f : A →ₜ* B) :
    toContinuousMonoidHom (ofHom f) = f := by
  rfl

@[simp, grind =]
theorem ofHom_id (A : Type u) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] :
    ofHom (_root_.ContinuousMonoidHom.id A) = 𝟙 (of A) := by
  rfl

@[simp, grind =]
theorem ofHom_comp {A B C : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] (f : A →ₜ* B) (g : B →ₜ* C) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := by
  rfl

@[simp]
theorem coe_id {A : TopGrpCat.{u}} : ((𝟙 A : A ⟶ A) : A → A) = id := by
  rfl

@[simp]
theorem coe_comp {A B C : TopGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ((f ≫ g : A ⟶ C) : A → C) = g ∘ f := by
  rfl

@[simp]
theorem homMk_apply {A B : TopGrpCat.{u}} (f : A →ₜ* B) (a : A) :
    (homMk f) a = f a := by
  rfl

@[simp]
theorem toContinuousMonoidHom_apply {A B : TopGrpCat.{u}} (f : A ⟶ B) (a : A) :
    (toContinuousMonoidHom f) a = f a := by
  rfl

@[simp]
theorem ofHom_apply {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (f : A →ₜ* B) (a : A) :
    (ofHom f) a = f a := by
  rfl

/-- Forgetful functor `PaperLib.TopGrpCat ⥤ GrpCat` discarding the topology. -/
instance instHasForget₂GrpCat : HasForget₂ TopGrpCat.{u} GrpCat.{u} where
  forget₂ :=
    { obj A := GrpCat.of A
      map f := GrpCat.ofHom (toContinuousMonoidHom f).toMonoidHom }

/-- Forgetful functor `PaperLib.TopGrpCat ⥤ TopCat` discarding the group structure. -/
instance instHasForget₂TopCat : HasForget₂ TopGrpCat.{u} TopCat.{u} where
  forget₂ :=
    { obj A := TopCat.of A
      map f := TopCat.ofHom (toContinuousMonoidHom f).toContinuousMap }

section FullSubcategoryHelpers

variable {P : ObjectProperty TopGrpCat.{u}}

/-- Extract the underlying `ContinuousMonoidHom` of a morphism in `P.FullSubcategory` for any
property `P : ObjectProperty PaperLib.TopGrpCat`. -/
def fullSubcategoryToHom {A B : P.FullSubcategory} (f : A ⟶ B) : A.obj →ₜ* B.obj :=
  toContinuousMonoidHom f.hom

/-- Package a `ContinuousMonoidHom` between `A.obj` and `B.obj` as a morphism in
`P.FullSubcategory` for any property `P : ObjectProperty PaperLib.TopGrpCat`. -/
def fullSubcategoryOfHom {A B : P.FullSubcategory} (f : A.obj →ₜ* B.obj) : A ⟶ B :=
  ObjectProperty.homMk (homMk f)

/-- Extensionality for morphisms in any full subcategory of `PaperLib.TopGrpCat`. -/
@[ext]
theorem fullSubcategory_hom_ext {A B : P.FullSubcategory} {f g : A ⟶ B}
    (h : fullSubcategoryToHom f = fullSubcategoryToHom g) : f = g :=
  ObjectProperty.hom_ext _ (hom_ext h)

@[simp, grind =]
theorem fullSubcategoryToHom_id (A : P.FullSubcategory) :
    fullSubcategoryToHom (𝟙 A) = _root_.ContinuousMonoidHom.id A.obj := by
  rfl

@[simp, grind =]
theorem fullSubcategoryToHom_comp {A B C : P.FullSubcategory} (f : A ⟶ B) (g : B ⟶ C) :
    fullSubcategoryToHom (f ≫ g) =
      (fullSubcategoryToHom g).comp (fullSubcategoryToHom f) := by
  rfl

@[simp, grind =]
theorem fullSubcategoryToHom_ofHom {A B : P.FullSubcategory} (f : A.obj →ₜ* B.obj) :
    fullSubcategoryToHom (fullSubcategoryOfHom (P := P) f) = f := by
  rfl

@[simp, grind =]
theorem fullSubcategoryOfHom_toHom {A B : P.FullSubcategory} (f : A ⟶ B) :
    fullSubcategoryOfHom (fullSubcategoryToHom f) = f := by
  rfl

end FullSubcategoryHelpers

end TopGrpCat

section TopGrpIso

variable {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- Build an isomorphism in `PaperLib.TopGrpCat` from a `ContinuousMulEquiv`. -/
def ContinuousMulEquiv.toTopGrpCatIso (e : A ≃ₜ* B) :
    TopGrpCat.of A ≅ TopGrpCat.of B where
  hom := TopGrpCat.ofHom e.toContinuousMonoidHom
  inv := TopGrpCat.ofHom e.symm.toContinuousMonoidHom
  hom_inv_id := TopGrpCat.hom_ext <| _root_.ContinuousMonoidHom.ext e.symm_apply_apply
  inv_hom_id := TopGrpCat.hom_ext <| _root_.ContinuousMonoidHom.ext e.apply_symm_apply

@[simp]
theorem ContinuousMulEquiv.toTopGrpCatIso_hom (e : A ≃ₜ* B) :
    (ContinuousMulEquiv.toTopGrpCatIso e).hom = TopGrpCat.ofHom e.toContinuousMonoidHom := by
  rfl

@[simp]
theorem ContinuousMulEquiv.toTopGrpCatIso_inv (e : A ≃ₜ* B) :
    (ContinuousMulEquiv.toTopGrpCatIso e).inv = TopGrpCat.ofHom e.symm.toContinuousMonoidHom := by
  rfl

end TopGrpIso

/-- Extract a `ContinuousMulEquiv` from an isomorphism in `PaperLib.TopGrpCat`. -/
def CategoryTheory.Iso.toContinuousMulEquiv {A B : TopGrpCat.{u}} (i : A ≅ B) :
    A ≃ₜ* B where
  toFun := TopGrpCat.toContinuousMonoidHom i.hom
  invFun := TopGrpCat.toContinuousMonoidHom i.inv
  left_inv a := DFunLike.congr_fun (congrArg TopGrpCat.toContinuousMonoidHom i.hom_inv_id) a
  right_inv b := DFunLike.congr_fun (congrArg TopGrpCat.toContinuousMonoidHom i.inv_hom_id) b
  map_mul' := (TopGrpCat.toContinuousMonoidHom i.hom).map_mul
  continuous_toFun := (TopGrpCat.toContinuousMonoidHom i.hom).continuous_toFun
  continuous_invFun := (TopGrpCat.toContinuousMonoidHom i.inv).continuous_toFun

@[simp]
theorem CategoryTheory.Iso.toContinuousMulEquiv_apply {A B : TopGrpCat.{u}} (i : A ≅ B) (a : A) :
    CategoryTheory.Iso.toContinuousMulEquiv i a = i.hom a := by
  rfl

@[simp]
theorem CategoryTheory.Iso.toContinuousMulEquiv_symm_apply {A B : TopGrpCat.{u}} (i : A ≅ B)
    (b : B) :
    (CategoryTheory.Iso.toContinuousMulEquiv i).symm b = i.inv b := by
  rfl

@[simp]
theorem toContinuousMulEquiv_toTopGrpCatIso {A B : Type u} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (e : A ≃ₜ* B) :
    CategoryTheory.Iso.toContinuousMulEquiv (ContinuousMulEquiv.toTopGrpCatIso e) = e :=
  _root_.ContinuousMulEquiv.ext fun _ ↦ rfl

@[simp]
theorem toTopGrpCatIso_toContinuousMulEquiv {A B : TopGrpCat.{u}} (i : A ≅ B) :
    ContinuousMulEquiv.toTopGrpCatIso (CategoryTheory.Iso.toContinuousMulEquiv i) = i :=
  _root_.CategoryTheory.Iso.ext <| TopGrpCat.hom_ext <| _root_.ContinuousMonoidHom.ext fun _ ↦ rfl

end TopGrpCategory

section AbelianProLieCategory

namespace TopGrpCat

/-- The object property of `PaperLib.TopGrpCat` selecting commutative pro-Lie topological
groups. -/
@[expose]
def isAbelianProLieProp : ObjectProperty TopGrpCat.{u} :=
  fun G ↦ IsMulCommutative G ∧ TopologicalGroup.IsProLieGroup G

/-- Characterization of `PaperLib.TopGrpCat.isAbelianProLieProp`. -/
theorem isAbelianProLieProp_iff (G : TopGrpCat.{u}) :
    isAbelianProLieProp G ↔ IsMulCommutative G ∧ TopologicalGroup.IsProLieGroup G := by
  exact Iff.rfl

end TopGrpCat

/-- The category of abelian pro-Lie groups and continuous group homomorphisms, realized as the full
subcategory of `PaperLib.TopGrpCat` defined by `PaperLib.TopGrpCat.isAbelianProLieProp`. -/
abbrev AbProLieGrpCat : Type (u + 1) :=
  TopGrpCat.isAbelianProLieProp.FullSubcategory

namespace AbProLieGrpCat

/-- Underlying carrier type of an object of `PaperLib.AbProLieGrpCat`. -/
@[expose, reducible]
def carrier (G : AbProLieGrpCat.{u}) : Type u :=
  G.obj.obj.carrier

attribute [coe] carrier

/-- Coercion from an object of `PaperLib.AbProLieGrpCat` to its underlying type. -/
instance instCoeSort : CoeSort AbProLieGrpCat.{u} (Type u) :=
  ⟨carrier⟩

/-- Group structure on an object of `PaperLib.AbProLieGrpCat`. -/
instance instGroup (G : AbProLieGrpCat.{u}) : Group G :=
  G.obj.obj.instGroup

/-- Topological space structure on an object of `PaperLib.AbProLieGrpCat`. -/
instance instTopologicalSpace (G : AbProLieGrpCat.{u}) : TopologicalSpace G :=
  G.obj.obj.instTopologicalSpace

/-- Continuity of group operations on an object of `PaperLib.AbProLieGrpCat`. -/
instance instIsTopologicalGroup (G : AbProLieGrpCat.{u}) : IsTopologicalGroup G :=
  G.obj.property

/-- Commutativity instance on an object of `PaperLib.AbProLieGrpCat`. -/
instance instIsMulCommutative (G : AbProLieGrpCat.{u}) : IsMulCommutative G :=
  G.property.1

/-- Every object of `PaperLib.AbProLieGrpCat` satisfies
`PaperLib.TopologicalGroup.IsProLieGroup`. -/
theorem isProLieGroup (G : AbProLieGrpCat.{u}) : TopologicalGroup.IsProLieGroup G :=
  G.property.2

/-- Bundle a commutative pro-Lie topological group as an object of `PaperLib.AbProLieGrpCat`. -/
@[expose]
def of (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsMulCommutative G] (hG : TopologicalGroup.IsProLieGroup G) : AbProLieGrpCat.{u} :=
  ⟨TopGrpCat.of G, ⟨‹IsMulCommutative G›, hG⟩⟩

/-- Definitional characterization of `PaperLib.AbProLieGrpCat.of`. -/
lemma of_def (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsMulCommutative G] (hG : TopologicalGroup.IsProLieGroup G) :
    of G hG = ⟨TopGrpCat.of G, ⟨‹IsMulCommutative G›, hG⟩⟩ := by
  rfl

theorem coe_of (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsMulCommutative G] (hG : TopologicalGroup.IsProLieGroup G) :
    (of G hG : Type u) = G := by
  rfl

/-- Default object `PaperLib.AbProLieGrpCat.of PUnit` in `PaperLib.AbProLieGrpCat`. -/
instance instInhabited : Inhabited AbProLieGrpCat.{u} :=
  ⟨of PUnit.{u + 1} (TopologicalGroup.isProLieGroup_of_discreteTopology PUnit.{u + 1})⟩

/-- Extract the underlying `ContinuousMonoidHom` of a morphism in `PaperLib.AbProLieGrpCat`. -/
def toContinuousMonoidHom {A B : AbProLieGrpCat.{u}} (f : A ⟶ B) : A →ₜ* B :=
  TopGrpCat.toContinuousMonoidHom f.hom

/-- Package a `ContinuousMonoidHom` between arbitrary objects of `PaperLib.AbProLieGrpCat` as a
morphism. -/
def homMk {A B : AbProLieGrpCat.{u}} (f : A →ₜ* B) : A ⟶ B :=
  ObjectProperty.homMk (TopGrpCat.homMk f)

/-- Package a `ContinuousMonoidHom` between `PaperLib.AbProLieGrpCat.of` objects as a morphism in
`PaperLib.AbProLieGrpCat`. -/
def ofHom {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [IsMulCommutative A] {hA : TopologicalGroup.IsProLieGroup A}
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [IsMulCommutative B]
    {hB : TopologicalGroup.IsProLieGroup B} (f : A →ₜ* B) :
    of A hA ⟶ of B hB :=
  homMk f

/-- Two morphisms in `PaperLib.AbProLieGrpCat` are equal iff their underlying continuous
homomorphisms agree. -/
@[ext]
theorem hom_ext {A B : AbProLieGrpCat.{u}} {f g : A ⟶ B}
    (h : toContinuousMonoidHom f = toContinuousMonoidHom g) : f = g :=
  TopGrpCat.fullSubcategory_hom_ext h

@[simp, grind =]
theorem toContinuousMonoidHom_id (A : AbProLieGrpCat.{u}) :
    toContinuousMonoidHom (𝟙 A) = _root_.ContinuousMonoidHom.id A := by
  rfl

@[simp, grind =]
theorem toContinuousMonoidHom_comp {A B C : AbProLieGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    toContinuousMonoidHom (f ≫ g) = (toContinuousMonoidHom g).comp (toContinuousMonoidHom f) := by
  rfl

@[simp, grind =]
theorem toContinuousMonoidHom_homMk {A B : AbProLieGrpCat.{u}} (f : A →ₜ* B) :
    toContinuousMonoidHom (homMk f) = f := by
  rfl

@[simp, grind =]
theorem homMk_toContinuousMonoidHom {A B : AbProLieGrpCat.{u}} (f : A ⟶ B) :
    homMk (toContinuousMonoidHom f) = f := by
  rfl

@[simp, grind =]
theorem toContinuousMonoidHom_ofHom {A B : Type u} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [IsMulCommutative A] {hA : TopologicalGroup.IsProLieGroup A}
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [IsMulCommutative B]
    {hB : TopologicalGroup.IsProLieGroup B} (f : A →ₜ* B) :
    toContinuousMonoidHom (ofHom (hA := hA) (hB := hB) f) = f := by
  rfl

@[simp, grind =]
theorem ofHom_id (A : Type u) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [IsMulCommutative A] (hA : TopologicalGroup.IsProLieGroup A) :
    ofHom (hA := hA) (hB := hA) (_root_.ContinuousMonoidHom.id A) = 𝟙 (of A hA) := by
  rfl

theorem ofHom_comp {A B C : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [IsMulCommutative A] {hA : TopologicalGroup.IsProLieGroup A}
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [IsMulCommutative B]
    {hB : TopologicalGroup.IsProLieGroup B} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [IsMulCommutative C] {hC : TopologicalGroup.IsProLieGroup C}
    (f : A →ₜ* B) (g : B →ₜ* C) :
    ofHom (hA := hA) (hB := hC) (g.comp f) =
      ofHom (hA := hA) (hB := hB) f ≫ ofHom (hA := hB) (hB := hC) g := by
  rfl

@[simp]
theorem coe_id {A : AbProLieGrpCat.{u}} : ((𝟙 A : A ⟶ A) : A → A) = id := by
  rfl

@[simp]
theorem coe_comp {A B C : AbProLieGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ((f ≫ g : A ⟶ C) : A → C) = g ∘ f := by
  rfl

@[simp]
theorem homMk_apply {A B : AbProLieGrpCat.{u}} (f : A →ₜ* B) (a : A) :
    (homMk f) a = f a := by
  rfl

@[simp]
theorem toContinuousMonoidHom_apply {A B : AbProLieGrpCat.{u}} (f : A ⟶ B) (a : A) :
    (toContinuousMonoidHom f) a = f a := by
  rfl

@[simp]
theorem ofHom_apply {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [IsMulCommutative A] {hA : TopologicalGroup.IsProLieGroup A}
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [IsMulCommutative B]
    {hB : TopologicalGroup.IsProLieGroup B} (f : A →ₜ* B) (a : A) :
    (ofHom (hA := hA) (hB := hB) f) a = f a := by
  rfl

section Products

/-- The Cartesian product $\prod_{j \in J} A_j$ of a family of abelian pro-Lie groups as an object
of `PaperLib.AbProLieGrpCat`. -/
@[expose]
def piObj {J : Type v} (A : J → AbProLieGrpCat.{max u v}) : AbProLieGrpCat.{max u v} :=
  of (∀ j, A j)
    (TopologicalGroup.IsProLieGroup.pi (fun j ↦ A j) fun j ↦ (A j).isProLieGroup)

theorem coe_piObj {J : Type v} (A : J → AbProLieGrpCat.{max u v}) :
    (piObj A : Type (max u v)) = ∀ j, A j := by
  rfl

/-- Canonical continuous coordinate projection $\prod_{k \in J} A_k \to A_j$ in
`PaperLib.AbProLieGrpCat`. -/
def piProj {J : Type v} (A : J → AbProLieGrpCat.{max u v}) (j : J) : piObj A ⟶ A j :=
  homMk (_root_.ContinuousMonoidHom.proj (A := fun k ↦ A k) j)

@[simp, grind =]
theorem piProj_apply {J : Type v} (A : J → AbProLieGrpCat.{max u v}) (j : J)
    (x : piObj A) :
    piProj A j x = x j :=
  _root_.ContinuousMonoidHom.proj_apply (A := fun k ↦ A k) j x

/-- Universal lift into the Cartesian product $\prod_{j \in J} A_j$ in
`PaperLib.AbProLieGrpCat`. -/
def piLift {J : Type v} {A : J → AbProLieGrpCat.{max u v}} {P : AbProLieGrpCat.{max u v}}
    (f : ∀ j, P ⟶ A j) : P ⟶ piObj A :=
  homMk (ContinuousMonoidHom.pi fun j ↦ toContinuousMonoidHom (f j))

@[simp, grind =]
theorem piLift_apply {J : Type v} {A : J → AbProLieGrpCat.{max u v}} {P : AbProLieGrpCat.{max u v}}
    (f : ∀ j, P ⟶ A j) (x : P) (j : J) :
    (piLift f x) j = f j x := by
  rfl

@[simp]
theorem piLift_comp_piProj {J : Type v} {A : J → AbProLieGrpCat.{max u v}}
    {P : AbProLieGrpCat.{max u v}} (f : ∀ j, P ⟶ A j) (j : J) :
    piLift f ≫ piProj A j = f j :=
  hom_ext <| _root_.ContinuousMonoidHom.ext fun x ↦ by
    change piProj A j (piLift f x) = f j x
    rw [piProj_apply, piLift_apply]

/-- Uniqueness of morphisms into the Cartesian product `PaperLib.AbProLieGrpCat.piObj`. -/
theorem piLift_unique {J : Type v} {A : J → AbProLieGrpCat.{max u v}}
    {P : AbProLieGrpCat.{max u v}} {f : ∀ j, P ⟶ A j} {g : P ⟶ piObj A}
    (hg : ∀ j, g ≫ piProj A j = f j) :
    g = piLift f :=
  hom_ext <| _root_.ContinuousMonoidHom.ext fun x ↦ funext fun j ↦ by
    have hj := congrArg (fun h ↦ h x) (hg j)
    change piProj A j (g x) = f j x at hj
    rw [piProj_apply] at hj
    exact hj

/-- Natural continuous coordinate embedding $\tau_j : A_j \to \prod_{k \in J} A_k$ in
`PaperLib.AbProLieGrpCat`. -/
noncomputable def piEmbedding {J : Type v} (A : J → AbProLieGrpCat.{max u v}) (j : J) :
    A j ⟶ piObj A :=
  homMk (ContinuousMonoidHom.mulSingle (fun k ↦ A k) j)

@[simp, grind =]
theorem piEmbedding_apply_same {J : Type v} (A : J → AbProLieGrpCat.{max u v}) (j : J)
    (a : A j) :
    (piEmbedding A j a) j = a :=
  ContinuousMonoidHom.mulSingle_apply_same (fun k ↦ A k) j a

@[simp, grind =]
theorem piEmbedding_apply_of_ne {J : Type v} (A : J → AbProLieGrpCat.{max u v}) {j k : J}
    (hk : k ≠ j) (a : A j) :
    (piEmbedding A j a) k = 1 :=
  ContinuousMonoidHom.mulSingle_apply_of_ne (fun m ↦ A m) hk a

@[simp]
theorem piEmbedding_comp_piProj_same {J : Type v} (A : J → AbProLieGrpCat.{max u v}) (j : J) :
    piEmbedding A j ≫ piProj A j = 𝟙 (A j) :=
  hom_ext <| ContinuousMonoidHom.proj_comp_mulSingle_same (fun k ↦ A k) j

@[simp]
theorem piEmbedding_comp_piProj_of_ne {J : Type v} (A : J → AbProLieGrpCat.{max u v}) {j k : J}
    (hk : k ≠ j) :
    piEmbedding A j ≫ piProj A k = homMk (1 : A j →ₜ* A k) :=
  hom_ext <| ContinuousMonoidHom.proj_comp_mulSingle_of_ne (fun m ↦ A m) hk

/-- Explicit product cone for `A : J → PaperLib.AbProLieGrpCat` on the Cartesian product
`PaperLib.AbProLieGrpCat.piObj A`. -/
def piFan {J : Type v} (A : J → AbProLieGrpCat.{max u v}) : Fan A :=
  Fan.mk (piObj A) (piProj A)

/-- The Cartesian product `PaperLib.AbProLieGrpCat.piObj A` equipped with coordinate projections
`PaperLib.AbProLieGrpCat.piProj A` is a categorical product in `PaperLib.AbProLieGrpCat`. -/
def piFanIsLimit {J : Type v} (A : J → AbProLieGrpCat.{max u v}) : IsLimit (piFan A) where
  lift s := piLift fun j ↦ s.π.app ⟨j⟩
  fac s j := piLift_comp_piProj (fun k ↦ s.π.app ⟨k⟩) j.as
  uniq _ _ hm := piLift_unique fun j ↦ hm ⟨j⟩

/-- Any family of abelian pro-Lie groups admits a categorical product in
`PaperLib.AbProLieGrpCat`. -/
instance instHasProduct {J : Type v} (A : J → AbProLieGrpCat.{max u v}) : HasProduct A :=
  HasLimit.mk ⟨piFan A, piFanIsLimit A⟩

end Products

section Witnesses

/-- Concrete inhabitant of `PaperLib.AbProLieGrpCat`: the circle group `Circle`. -/
@[expose]
noncomputable def circle : AbProLieGrpCat.{0} :=
  of Circle TopologicalGroup.isProLieGroup_circle

/-- Concrete inhabitant of `PaperLib.AbProLieGrpCat`: the real line `Multiplicative ℝ`. -/
noncomputable def multiplicativeReal : AbProLieGrpCat.{0} :=
  of (Multiplicative ℝ) TopologicalGroup.isProLieGroup_multiplicative_real

/-- Concrete inhabitant of `PaperLib.AbProLieGrpCat`: the compact non-Lie Cantor group
`TopologicalGroup.CantorGroup`. -/
noncomputable def cantorGroup : AbProLieGrpCat.{0} :=
  of _root_.TopologicalGroup.CantorGroup TopologicalGroup.isProLieGroup_cantorGroup

/-- Concrete infinite-dimensional non-Lie inhabitant `ℕ → Circle` realized as a Cartesian product
in `PaperLib.AbProLieGrpCat`. -/
@[expose]
noncomputable def natCircle : AbProLieGrpCat.{0} :=
  piObj fun _ : ℕ ↦ circle

/-- The Cartesian product `ℕ → Circle` in `PaperLib.AbProLieGrpCat` is not a finite-dimensional
real Lie group. -/
theorem natCircle_not_isFiniteDimRealLieGroup :
    ¬ _root_.TopologicalGroup.IsFiniteDimRealLieGroup natCircle :=
  TopologicalGroup.not_isFiniteDimRealLieGroup_nat_circle

end Witnesses

end AbProLieGrpCat

section AbProLieIso

variable {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [IsMulCommutative A]
  {hA : TopologicalGroup.IsProLieGroup A} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [IsMulCommutative B] {hB : TopologicalGroup.IsProLieGroup B}

/-- Build an isomorphism in `PaperLib.AbProLieGrpCat` from a `ContinuousMulEquiv`. -/
def ContinuousMulEquiv.toAbProLieGrpCatIso (e : A ≃ₜ* B) :
    AbProLieGrpCat.of A hA ≅ AbProLieGrpCat.of B hB where
  hom := AbProLieGrpCat.ofHom e.toContinuousMonoidHom
  inv := AbProLieGrpCat.ofHom e.symm.toContinuousMonoidHom
  hom_inv_id := AbProLieGrpCat.hom_ext <| _root_.ContinuousMonoidHom.ext e.symm_apply_apply
  inv_hom_id := AbProLieGrpCat.hom_ext <| _root_.ContinuousMonoidHom.ext e.apply_symm_apply

@[simp]
theorem ContinuousMulEquiv.toAbProLieGrpCatIso_hom (e : A ≃ₜ* B) :
    (ContinuousMulEquiv.toAbProLieGrpCatIso (hA := hA) (hB := hB) e).hom =
      AbProLieGrpCat.ofHom (hA := hA) (hB := hB) e.toContinuousMonoidHom := by
  rfl

@[simp]
theorem ContinuousMulEquiv.toAbProLieGrpCatIso_inv (e : A ≃ₜ* B) :
    (ContinuousMulEquiv.toAbProLieGrpCatIso (hA := hA) (hB := hB) e).inv =
      AbProLieGrpCat.ofHom (hA := hB) (hB := hA) e.symm.toContinuousMonoidHom := by
  rfl

end AbProLieIso

end AbelianProLieCategory

end PaperLib
