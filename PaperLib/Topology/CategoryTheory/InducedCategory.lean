module

public import PaperLib.Topology.CategoryTheory.Basic
public import TauCeti.Topology.CategoryTheory.Groupoid.Examples

import PaperLib.Topology.Constructions.FiberProduct
import PaperLib.Topology.Maps.Proper

/-!
# Induced Pullback Topological Categories and Structure Base Change

Given a category `D` whose total arrow type `Quiver.Total D` carries a topology and a map
`f : X → D` from a topological space `X`, pulling back hom types along `f` produces Mathlib's
induced category `InducedCategory D f`. This module equips `InducedCategory D f` with its canonical
object and fiber-product total-arrow topologies and develops the base-change theory for structure
maps, topological/proper/étale category inheritance, and unit-groupoid specializations (with
kernel-pair and Čech cover groupoids developed in
`PaperLib.Topology.CategoryTheory.CechGroupoid`):

1. **Object and fiber-product arrow topologies**: `InducedCategory D f` inherits the topology of `X`
   on objects (`CategoryTheory.InducedCategory.objectHomeomorph`) and the subspace topology of
   `(X × X) ×_{D × D} Quiver.Total D` on total arrows
   (`CategoryTheory.InducedCategory.totalHomeomorph`), giving unconditional continuity of source,
   target, and `(inducedFunctor f).toPrefunctor.mapTotal`, `T2Space` and `SecondCountableTopology`
   inheritance, and universal lifting (`CategoryTheory.InducedCategory.liftFunctor`,
   `CategoryTheory.InducedCategory.isTopologicallyContinuous_iff`,
   `CategoryTheory.InducedCategory.isTopologicallyContinuous_liftFunctor`).
2. **Structure inheritance, separation-free proper base change, and étale base change**: without
   assuming continuity of `f`, composition and groupoid inversion on `InducedCategory D f` are
   continuous whenever they are on `D` (`CategoryTheory.InducedCategory.continuous_comp`,
   `CategoryTheory.InducedCategory.continuous_inverse`). For continuous `f`, unit sections are
   continuous (`CategoryTheory.InducedCategory.continuous_unit`), topological categories and
   topological groupoids pull back
   (`CategoryTheory.InducedCategory.isTopologicalCategory_of_continuous`,
   `CategoryTheory.InducedCategory.isTopologicalGroupoid_of_continuous`), properness of
   `(left, right)` pulls back without separation axioms
   (`CategoryTheory.InducedCategory.isProperMap_source_target`,
   `CategoryTheory.InducedCategory.isProperCategory_of_continuous`), and local homeomorphicity of
   source or target pulls back along local homeomorphisms via a two-stage fiber-product
   factorization (`CategoryTheory.InducedCategory.isLocalHomeomorph_source`,
   `CategoryTheory.InducedCategory.isLocalHomeomorph_target`,
   `CategoryTheory.InducedCategory.isEtaleCategory_of_isLocalHomeomorph`).
3. **Unit-groupoid structure and sharpness counterexample**: establishes étale, Hausdorff-proper,
   and coarse-space homeomorphism properties for `TauCeti.UnitGroupoid` (`Discrete B`), together
   with a `[Nontrivial]` sharpness counterexample showing that discontinuous base maps break unit
   continuity on `InducedCategory`.

## Main declarations

* `CategoryTheory.InducedCategory.instTopologicalSpace`,
  `CategoryTheory.InducedCategory.objectHomeomorph`,
  `CategoryTheory.InducedCategory.instTopologicalSpaceTotal`,
  `CategoryTheory.InducedCategory.totalEquiv`, `CategoryTheory.InducedCategory.totalHomeomorph`,
  `CategoryTheory.InducedCategory.isEmbedding_total`,
  `CategoryTheory.InducedCategory.continuous_total_iff`,
  `CategoryTheory.InducedCategory.liftFunctor`,
  `CategoryTheory.InducedCategory.isTopologicallyContinuous_iff`,
  `CategoryTheory.InducedCategory.isTopologicallyContinuous_liftFunctor`.
* `CategoryTheory.InducedCategory.continuous_comp`,
  `CategoryTheory.InducedCategory.continuous_inverse`,
  `CategoryTheory.InducedCategory.continuous_unit`,
  `CategoryTheory.InducedCategory.isTopologicalCategory_of_continuous`,
  `CategoryTheory.InducedCategory.instIsTopologicalCategoryContinuousMap`,
  `CategoryTheory.InducedCategory.isTopologicalGroupoid_of_continuous`,
  `CategoryTheory.InducedCategory.instIsTopologicalGroupoidContinuousMap`,
  `CategoryTheory.InducedCategory.isProperMap_source_target`,
  `CategoryTheory.InducedCategory.isProperCategory_of_continuous`,
  `CategoryTheory.InducedCategory.isLocalHomeomorph_source`,
  `CategoryTheory.InducedCategory.isLocalHomeomorph_target`,
  `CategoryTheory.InducedCategory.isEtaleCategory_of_isLocalHomeomorph`.
* `TauCeti.UnitGroupoid.instIsEtaleCategory`, `TauCeti.UnitGroupoid.instIsProperCategory`,
  `TauCeti.UnitGroupoid.isomorphismClassesHomeomorph`,
  `CategoryTheory.InducedCategory.not_isTopologicalGroupoid_discreteReal`.
-/

public section

open CategoryTheory Function Function.Pullback Set Topology

namespace CategoryTheory.InducedCategory

/-! ### Algebraic helpers and functor lifting into `InducedCategory` -/

section Algebraic

variable {C X D : Type*} [Category C] [Category D]

@[simp, grind =]
theorem inv_hom [IsGroupoid D] {f : X → D} {x y : InducedCategory D f} (φ : x ⟶ y) :
    (inv φ).hom = inv φ.hom :=
  (inducedFunctor f).map_inv φ

/-- Universal lift of a functor `H : C ⥤ D` along `f : X → D` given an object lift `g : C → X`
satisfying `f (g c) = H.obj c` for all `c : C`. -/
@[expose, implicit_reducible]
def liftFunctor (f : X → D) (H : C ⥤ D) (g : C → X) (hg : ∀ c, f (g c) = H.obj c) :
    C ⥤ InducedCategory D f where
  obj := g
  map {x y} φ := InducedCategory.homMk (eqToHom (hg x) ≫ H.map φ ≫ eqToHom (hg y).symm)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- Explicit construction of `CategoryTheory.InducedCategory.liftFunctor`. -/
theorem liftFunctor_def (f : X → D) (H : C ⥤ D) (g : C → X) (hg : ∀ c, f (g c) = H.obj c) :
    liftFunctor f H g hg =
      { obj := g
        map := fun {x y} φ ↦
          InducedCategory.homMk (eqToHom (hg x) ≫ H.map φ ≫ eqToHom (hg y).symm)
        map_id := fun _ ↦ by ext; simp
        map_comp := fun _ _ ↦ by ext; simp } := by rfl

@[simp, grind =]
theorem liftFunctor_obj (f : X → D) (H : C ⥤ D) (g : C → X) (hg : ∀ c, f (g c) = H.obj c)
    (c : C) : ((liftFunctor f H g hg).obj c : X) = g c := by rfl

@[simp, grind =]
theorem liftFunctor_map_hom (f : X → D) (H : C ⥤ D) (g : C → X) (hg : ∀ c, f (g c) = H.obj c)
    {x y : C} (φ : x ⟶ y) :
    ((liftFunctor f H g hg).map φ).hom = eqToHom (hg x) ≫ H.map φ ≫ eqToHom (hg y).symm := by rfl

/-- Composing `liftFunctor f H g hg` with `inducedFunctor f` recovers `H` strictly. -/
@[simp, grind =]
theorem liftFunctor_comp_inducedFunctor (f : X → D) (H : C ⥤ D) (g : C → X)
    (hg : ∀ c, f (g c) = H.obj c) : liftFunctor f H g hg ⋙ inducedFunctor f = H :=
  Functor.ext hg fun _ _ _ ↦ by simp

/-- Uniqueness of `liftFunctor`: any functor `G : C ⥤ InducedCategory D f` with object map `g` and
composite `G ⋙ inducedFunctor f = H` equals `liftFunctor f H g hg`. -/
theorem liftFunctor_unique {f : X → D} {H : C ⥤ D} {g : C → X} (hg : ∀ c, f (g c) = H.obj c)
    {G : C ⥤ InducedCategory D f} (hobj : ∀ c, (G.obj c : X) = g c)
    (hcomp : G ⋙ inducedFunctor f = H) : G = liftFunctor f H g hg := by
  have heq {u v : InducedCategory D f} (h : u = v) :
      (eqToHom h).hom = eqToHom (congrArg f h) := by subst h; rfl
  have hobj' (c : C) : G.obj c = (liftFunctor f H g hg).obj c := hobj c
  refine Functor.ext hobj' fun x y φ ↦ ?_
  ext
  have hmap := Functor.congr_hom hcomp.symm φ
  simp only [Functor.comp_obj, inducedFunctor_obj, Functor.comp_map, inducedFunctor_map] at hmap
  simp [hmap, heq]

/-- Canonical equivalence identifying `Quiver.Total (InducedCategory D f)` with the set-theoretic
fiber product `(Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right))`. -/
@[expose]
def totalEquiv (f : X → D) :
    Quiver.Total (InducedCategory D f) ≃
      (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right)) where
  toFun a := ⟨(((a.left : X), (a.right : X)), ⟨f a.left, f a.right, a.hom.hom⟩), rfl⟩
  invFun q :=
    ⟨q.val.1.1, q.val.1.2,
      InducedCategory.homMk (F := f) (X := q.val.1.1) (Y := q.val.1.2)
        (Quiver.homOfEq q.val.2.hom (congrArg _root_.Prod.fst q.property).symm
          (congrArg _root_.Prod.snd q.property).symm)⟩
  left_inv := by rintro ⟨_, _, _⟩; rfl
  right_inv q := Subtype.ext <| Prod.ext (Prod.eta q.val.1) <|
    Quiver.Total.mk_homOfEq q.val.2 (congrArg _root_.Prod.fst q.property).symm
      (congrArg _root_.Prod.snd q.property).symm

@[simp, grind =]
theorem totalEquiv_apply (f : X → D) (a : Quiver.Total (InducedCategory D f)) :
    totalEquiv f a =
      ⟨(((a.left : X), (a.right : X)), ⟨f a.left, f a.right, a.hom.hom⟩), rfl⟩ := by rfl

@[simp, grind =]
theorem totalEquiv_symm_apply (f : X → D)
    (q : (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right))) :
    (totalEquiv f).symm q =
      ⟨q.val.1.1, q.val.1.2,
        InducedCategory.homMk (F := f) (X := q.val.1.1) (Y := q.val.1.2)
          (Quiver.homOfEq q.val.2.hom (congrArg _root_.Prod.fst q.property).symm
            (congrArg _root_.Prod.snd q.property).symm)⟩ := by rfl

end Algebraic

/-! ### Object and fiber-product total-arrow topologies -/

section Objects

variable {X D : Type*} [TopologicalSpace X]

/-- Objects of `InducedCategory D f` carry the topology of `X`. -/
instance instTopologicalSpace (f : X → D) : TopologicalSpace (InducedCategory D f) :=
  ‹TopologicalSpace X›

/-- Canonical identity homeomorphism `InducedCategory D f ≃ₜ X` on objects. -/
def objectHomeomorph (f : X → D) : InducedCategory D f ≃ₜ X := Homeomorph.refl X

/-- Explicit construction of `CategoryTheory.InducedCategory.objectHomeomorph`. -/
theorem objectHomeomorph_def (f : X → D) :
    objectHomeomorph f = (Homeomorph.refl X : InducedCategory D f ≃ₜ X) := by rfl

@[simp, grind =]
theorem objectHomeomorph_apply (f : X → D) (x : InducedCategory D f) :
    objectHomeomorph f x = (x : X) := by rfl

@[simp, grind =]
theorem objectHomeomorph_symm_apply (f : X → D) (x : X) :
    (objectHomeomorph f).symm x = (x : InducedCategory D f) := by rfl

/-- Objects of `InducedCategory D f` are Hausdorff whenever `X` is Hausdorff. -/
instance instT2Space [T2Space X] (f : X → D) : T2Space (InducedCategory D f) :=
  (objectHomeomorph f).symm.t2Space

/-- Objects of `InducedCategory D f` are second countable whenever `X` is second countable. -/
instance instSecondCountableTopology [SecondCountableTopology X] (f : X → D) :
    SecondCountableTopology (InducedCategory D f) :=
  (objectHomeomorph f).isInducing.secondCountableTopology

end Objects

section TotalArrows

variable {X D : Type*} [Category D] [TopologicalSpace X] [TopologicalSpace (Quiver.Total D)]

/-- Total arrows of `InducedCategory D f` carry the topology induced from `(X × X) × Quiver.Total D`
by source, target, and projected ambient total arrow. -/
instance instTopologicalSpaceTotal (f : X → D) :
    TopologicalSpace (Quiver.Total (InducedCategory D f)) :=
  TopologicalSpace.induced
    (fun a : Quiver.Total (InducedCategory D f) ↦
      (((a.left : X), (a.right : X)), (⟨f a.left, f a.right, a.hom.hom⟩ : Quiver.Total D)))
    inferInstance

/-- Sending a total arrow of `InducedCategory D f` to its endpoint pair in `X × X` and its image
arrow in `Quiver.Total D` is a topological embedding. -/
theorem isEmbedding_total (f : X → D) :
    IsEmbedding (fun a : Quiver.Total (InducedCategory D f) ↦
      (((a.left : X), (a.right : X)), (⟨f a.left, f a.right, a.hom.hom⟩ : Quiver.Total D))) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨x, y, φ⟩ ⟨x', y', φ'⟩ h
  simp only [Prod.mk.injEq, Quiver.Total.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, -, -, hφ⟩ := h
  cases InducedCategory.hom_ext (eq_of_heq hφ)
  rfl

/-- Canonical homeomorphism identifying `Quiver.Total (InducedCategory D f)` with the topological
fiber product `(Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right))`. -/
def totalHomeomorph (f : X → D) :
    Quiver.Total (InducedCategory D f) ≃ₜ
      (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right)) where
  toEquiv := totalEquiv f
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr <|
    continuous_subtypeVal.congr fun q ↦ Prod.ext (Prod.eta q.val.1).symm <|
      (Quiver.Total.mk_homOfEq q.val.2 (congrArg _root_.Prod.fst q.property).symm
        (congrArg _root_.Prod.snd q.property).symm).symm

/-- Explicit underlying equivalence of `CategoryTheory.InducedCategory.totalHomeomorph`. -/
theorem totalHomeomorph_def (f : X → D) : (totalHomeomorph f).toEquiv = totalEquiv f := by rfl

@[simp, grind =]
theorem totalHomeomorph_apply (f : X → D) (a : Quiver.Total (InducedCategory D f)) :
    totalHomeomorph f a =
      ⟨(((a.left : X), (a.right : X)), ⟨f a.left, f a.right, a.hom.hom⟩), rfl⟩ := by rfl

@[simp, grind =]
theorem totalHomeomorph_symm_apply (f : X → D)
    (q : (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right))) :
    (totalHomeomorph f).symm q =
      ⟨q.val.1.1, q.val.1.2,
        InducedCategory.homMk (F := f) (X := q.val.1.1) (Y := q.val.1.2)
          (Quiver.homOfEq q.val.2.hom (congrArg _root_.Prod.fst q.property).symm
            (congrArg _root_.Prod.snd q.property).symm)⟩ := by rfl

/-- First fiber-product projection of `totalHomeomorph f a` recovers `(a.left, a.right)`. -/
theorem fst_totalHomeomorph_apply (f : X → D) (a : Quiver.Total (InducedCategory D f)) :
    (totalHomeomorph f a).fst = ((a.left : X), (a.right : X)) := by rfl

/-- Second fiber-product projection of `totalHomeomorph f a` recovers `⟨f a.left, f a.right, _⟩`. -/
theorem snd_totalHomeomorph_apply (f : X → D) (a : Quiver.Total (InducedCategory D f)) :
    (totalHomeomorph f a).snd = ⟨f a.left, f a.right, a.hom.hom⟩ := by rfl

/-- Universal continuity property of `Quiver.Total (InducedCategory D f)`: a map `φ` from a
topological space `Z` is continuous if and only if its source, target, and projected ambient arrow
maps are continuous. -/
theorem continuous_total_iff {Z : Type*} [TopologicalSpace Z] {f : X → D}
    {φ : Z → Quiver.Total (InducedCategory D f)} :
    Continuous φ ↔
      Continuous (fun z ↦ (φ z).left) ∧
        Continuous (fun z ↦ (φ z).right) ∧
        Continuous ((inducedFunctor f).toPrefunctor.mapTotal ∘ φ) := by
  rw [(isEmbedding_total f).continuous_iff, continuous_prodMk, continuous_prodMk]
  exact and_assoc

/-- Source `Quiver.Total (InducedCategory D f) → InducedCategory D f` is unconditionally
continuous. -/
@[fun_prop]
theorem continuous_source {f : X → D} :
    Continuous (Quiver.Total.left : Quiver.Total (InducedCategory D f) → InducedCategory D f) :=
  (continuous_total_iff.mp continuous_id).1

/-- Target `Quiver.Total (InducedCategory D f) → InducedCategory D f` is unconditionally
continuous. -/
@[fun_prop]
theorem continuous_target {f : X → D} :
    Continuous (Quiver.Total.right : Quiver.Total (InducedCategory D f) → InducedCategory D f) :=
  (continuous_total_iff.mp continuous_id).2.1

/-- The canonical inclusion `inducedFunctor f : InducedCategory D f ⥤ D` is unconditionally
continuous on total arrows. -/
@[fun_prop]
theorem continuous_mapTotal_inducedFunctor (f : X → D) :
    Continuous (inducedFunctor f).toPrefunctor.mapTotal :=
  (continuous_total_iff.mp continuous_id).2.2

/-- When `f : X → D` is continuous, `inducedFunctor f : InducedCategory D f ⥤ D` is topologically
continuous on both objects and total arrows. -/
theorem isTopologicallyContinuous_inducedFunctor [TopologicalSpace D] {f : X → D}
    (hf : Continuous f) : (inducedFunctor f).IsTopologicallyContinuous :=
  ⟨hf, continuous_mapTotal_inducedFunctor f⟩

/-- Total arrows of `InducedCategory D f` are Hausdorff whenever `X` and `Quiver.Total D` are
Hausdorff. -/
instance instT2SpaceTotal [T2Space X] [T2Space (Quiver.Total D)] (f : X → D) :
    T2Space (Quiver.Total (InducedCategory D f)) :=
  (isEmbedding_total f).t2Space

/-- Total arrows of `InducedCategory D f` are second countable whenever `X` and `Quiver.Total D`
are second countable. -/
instance instSecondCountableTopologyTotal [SecondCountableTopology X]
    [SecondCountableTopology (Quiver.Total D)] (f : X → D) :
    SecondCountableTopology (Quiver.Total (InducedCategory D f)) :=
  (isEmbedding_total f).isInducing.secondCountableTopology

end TotalArrows

section ContinuousLift

variable {C X D : Type*} [Category C] [Category D] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace X] [TopologicalSpace (Quiver.Total D)]

/-- For a category `C` with continuous source and target, a functor `G : C ⥤ InducedCategory D f` is
topologically continuous if and only if its object map `C → X` and the projected total-arrow map
`(G ⋙ inducedFunctor f).toPrefunctor.mapTotal` are continuous. -/
theorem isTopologicallyContinuous_iff {f : X → D} (G : C ⥤ InducedCategory D f)
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) :
    G.IsTopologicallyContinuous ↔
      Continuous (G.obj : C → X) ∧
        Continuous (G ⋙ inducedFunctor f).toPrefunctor.mapTotal := by
  refine ⟨fun ⟨hobj, hmap⟩ ↦ ⟨hobj, (continuous_mapTotal_inducedFunctor f).comp hmap⟩, ?_⟩
  rintro ⟨hobj, hmap⟩
  exact ⟨hobj, continuous_total_iff.mpr ⟨hobj.comp hs, hobj.comp ht, hmap⟩⟩

/-- If `C` has continuous source and target, `g : C → X` is continuous, and `H : C ⥤ D` is
continuous on total arrows, then `liftFunctor f H g hg` is topologically continuous (requiring no
topology on the object type `D`). -/
theorem isTopologicallyContinuous_liftFunctor_of_mapTotal {f : X → D} {H : C ⥤ D} {g : C → X}
    (hg : ∀ c, f (g c) = H.obj c)
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (hg_cont : Continuous g) (hH : Continuous H.toPrefunctor.mapTotal) :
    (liftFunctor f H g hg).IsTopologicallyContinuous := by
  rw [isTopologicallyContinuous_iff _ hs ht, liftFunctor_comp_inducedFunctor]
  exact ⟨hg_cont, hH⟩

/-- Universal topological lifting: if `C` has continuous source and target, `H : C ⥤ D` is
topologically continuous, and `g : C → X` is a continuous object lift with `f ∘ g = H.obj`, then
`liftFunctor f H g hg` is topologically continuous. -/
theorem isTopologicallyContinuous_liftFunctor [TopologicalSpace D] {f : X → D} {H : C ⥤ D}
    {g : C → X} (hg : ∀ c, f (g c) = H.obj c)
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (hg_cont : Continuous g) (hH : H.IsTopologicallyContinuous) :
    (liftFunctor f H g hg).IsTopologicallyContinuous :=
  isTopologicallyContinuous_liftFunctor_of_mapTotal hg hs ht hg_cont hH.continuous_mapTotal

end ContinuousLift

/-! ### Inheritance of structure maps, `IsTopologicalGroupoid`, properness, and étaleness -/

section StructureMaps

variable {X D : Type*} [Category D] [TopologicalSpace X] [TopologicalSpace (Quiver.Total D)]

/-- Without any continuity assumption on `f`, composition of composable total arrows in
`InducedCategory D f` is continuous whenever composition in `D` is continuous. -/
theorem continuous_comp {f : X → D}
    (hc : Continuous fun p : {p : Quiver.Total D × Quiver.Total D // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property) :
    Continuous fun p :
        {p : Quiver.Total (InducedCategory D f) × Quiver.Total (InducedCategory D f) //
          p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property := by
  let I := (inducedFunctor f).toPrefunctor.mapTotal
  let g :
      {p : Quiver.Total (InducedCategory D f) × Quiver.Total (InducedCategory D f) //
          p.1.right = p.2.left} →
        {q : Quiver.Total D × Quiver.Total D // q.1.right = q.2.left} :=
    fun p ↦ ⟨(I p.val.1, I p.val.2), congrArg f p.property⟩
  have hg : Continuous g :=
    (((continuous_mapTotal_inducedFunctor f).comp (_root_.continuous_fst.comp
      continuous_subtypeVal)).prodMk
      ((continuous_mapTotal_inducedFunctor f).comp (_root_.continuous_snd.comp
        continuous_subtypeVal))).subtype_mk _
  refine continuous_total_iff.mpr
    ⟨(continuous_source.comp (_root_.continuous_fst.comp continuous_subtypeVal)).congr
        fun p ↦ (Quiver.Total.comp_left p.val.1 p.val.2 p.property).symm,
      (continuous_target.comp (_root_.continuous_snd.comp continuous_subtypeVal)).congr
        fun p ↦ (Quiver.Total.comp_right p.val.1 p.val.2 p.property).symm, ?_⟩
  refine (hc.comp hg).congr ?_
  rintro ⟨⟨⟨x, y, φ⟩, ⟨y', z, ψ⟩⟩, h⟩
  dsimp only at h
  subst h
  change (I ⟨x, y, φ⟩).comp (I ⟨y, z, ψ⟩) rfl = I (Quiver.Total.comp ⟨x, y, φ⟩ ⟨y, z, ψ⟩ rfl)
  rw [Quiver.Total.mk_comp_mk]
  exact Quiver.Total.mk_comp_mk φ.hom ψ.hom

/-- Without any continuity assumption on `f`, arrow inversion in `InducedCategory D f` is continuous
whenever `D` is a groupoid with continuous inversion. -/
theorem continuous_inverse [IsGroupoid D] {f : X → D}
    (hi : Continuous fun b : Quiver.Total D ↦ (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total D)) :
    Continuous fun a : Quiver.Total (InducedCategory D f) ↦
      (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (InducedCategory D f)) := by
  refine continuous_total_iff.mpr ⟨continuous_target, continuous_source, ?_⟩
  exact (hi.comp (continuous_mapTotal_inducedFunctor f)).congr fun a ↦
    congrArg (Quiver.Total.mk (f a.right) (f a.left)) (inv_hom a.hom).symm

variable [TopologicalSpace D]

/-- When `f : X → D` is continuous and `D` has continuous unit arrows, `InducedCategory D f` has
continuous unit arrows. -/
theorem continuous_unit {f : X → D} (hf : Continuous f)
    (hu : Continuous fun d : D ↦ (⟨d, d, 𝟙 d⟩ : Quiver.Total D)) :
    Continuous fun x : InducedCategory D f ↦
      (⟨x, x, 𝟙 x⟩ : Quiver.Total (InducedCategory D f)) :=
  continuous_total_iff.mpr ⟨continuous_id, continuous_id, hu.comp hf⟩

/-- Pulling back a topological groupoid `D` along any continuous map `f : X → D` produces a
topological groupoid on `InducedCategory D f`. -/
theorem isTopologicalGroupoid_of_continuous [IsGroupoid D] [TauCeti.IsTopologicalGroupoid D]
    {f : X → D} (hf : Continuous f) :
    TauCeti.IsTopologicalGroupoid (InducedCategory D f) where
  continuous_source := continuous_source
  continuous_target := continuous_target
  continuous_unit := continuous_unit hf TauCeti.IsTopologicalGroupoid.continuous_unit
  continuous_inverse := continuous_inverse TauCeti.IsTopologicalGroupoid.continuous_inverse
  continuous_comp := continuous_comp TauCeti.IsTopologicalGroupoid.continuous_comp

/-- Automatic topological groupoid instance on `InducedCategory D φ` for a bundled continuous map
`φ : C(X, D)`. -/
instance instIsTopologicalGroupoidContinuousMap [IsGroupoid D] [TauCeti.IsTopologicalGroupoid D]
    (φ : C(X, D)) : TauCeti.IsTopologicalGroupoid (InducedCategory D φ) :=
  isTopologicalGroupoid_of_continuous φ.continuous

/-- Separation-free proper base change: if `f : X → D` is continuous and `(left, right)` is proper
on `Quiver.Total D`, then `(left, right)` is proper on `Quiver.Total (InducedCategory D f)` with no
Hausdorff assumptions on `X`, `D`, or `Quiver.Total D`. -/
theorem isProperMap_source_target {f : X → D} (hf : Continuous f)
    (hp : IsProperMap fun b : Quiver.Total D ↦ (b.left, b.right)) :
    IsProperMap fun a : Quiver.Total (InducedCategory D f) ↦ (a.left, a.right) := by
  have hcomp :
      (fun a : Quiver.Total (InducedCategory D f) ↦ (a.left, a.right)) =
        ⇑((objectHomeomorph f).symm.prodCongr (objectHomeomorph f).symm) ∘
          (fun q : (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right)) ↦ q.val.1) ∘
          ⇑(totalHomeomorph f) := by funext a; simp
  rw [hcomp]
  exact ((objectHomeomorph f).symm.prodCongr (objectHomeomorph f).symm).isProperMap.comp
    ((hp.fiberProd_fst (hf.prodMap hf)).comp (totalHomeomorph f).isProperMap)

/-- Two-stage fiber-product local-homeomorphism helper for `(X × X) ×_{B × B} A → X`. -/
private lemma isLocalHomeomorph_fst_of_cospan {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : X → B} {s t : A → B} (hf : IsLocalHomeomorph f)
    (hs : IsLocalHomeomorph s) (ht : Continuous t) :
    IsLocalHomeomorph
      (fun r : (Prod.map f f).Pullback (fun b : A ↦ (s b, t b)) ↦ r.val.1.1) := by
  let P := s.Pullback f
  let τ : P → B := fun p ↦ t p.fst
  have hτ : Continuous τ := ht.comp Function.Pullback.continuous_fst
  let e : (Prod.map f f).Pullback (fun b : A ↦ (s b, t b)) ≃ₜ f.Pullback τ :=
    { toFun := fun r ↦
        ⟨(r.val.1.2, ⟨(r.val.2, r.val.1.1), (congrArg _root_.Prod.fst r.property).symm⟩),
          congrArg _root_.Prod.snd r.property⟩
      invFun := fun q ↦ ⟨((q.val.2.val.2, q.val.1), q.val.2.val.1), Prod.ext q.val.2.property.symm
          q.property⟩
      left_inv := fun r ↦ Function.Pullback.ext (Prod.eta r.val.1) rfl
      right_inv := fun _ ↦ Function.Pullback.ext rfl (Function.Pullback.ext rfl rfl)
      continuous_toFun :=
        ((_root_.continuous_snd.comp (_root_.continuous_fst.comp continuous_subtypeVal)).prodMk
          (((_root_.continuous_snd.comp continuous_subtypeVal).prodMk
            (_root_.continuous_fst.comp
              (_root_.continuous_fst.comp continuous_subtypeVal))).subtype_mk _)).subtype_mk _
      continuous_invFun :=
        ((((_root_.continuous_snd.comp
            (continuous_subtypeVal.comp
              (_root_.continuous_snd.comp continuous_subtypeVal))).prodMk
            (_root_.continuous_fst.comp continuous_subtypeVal)).prodMk
          (_root_.continuous_fst.comp
            (continuous_subtypeVal.comp
              (_root_.continuous_snd.comp continuous_subtypeVal)))).subtype_mk _) }
  exact (hs.pullback_snd hf.continuous).comp ((hf.pullback_snd hτ).comp e.isLocalHomeomorph)

/-- Étale base change for the source map: if `f : X → D` and
`Quiver.Total.left : Quiver.Total D → D` are local homeomorphisms and
`Quiver.Total.right : Quiver.Total D → D` is continuous, then `Quiver.Total.left` on
`InducedCategory D f` is a local homeomorphism. -/
theorem isLocalHomeomorph_source {f : X → D} (hf : IsLocalHomeomorph f)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total D → D))
    (ht : Continuous (Quiver.Total.right : Quiver.Total D → D)) :
    IsLocalHomeomorph
      (Quiver.Total.left : Quiver.Total (InducedCategory D f) → InducedCategory D f) := by
  have hcomp :
      (Quiver.Total.left : Quiver.Total (InducedCategory D f) → InducedCategory D f) =
        ⇑(objectHomeomorph f).symm ∘
          (fun r : (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right)) ↦
            r.val.1.1) ∘ ⇑(totalHomeomorph f) := by funext a; simp
  rw [hcomp]
  exact (objectHomeomorph f).symm.isLocalHomeomorph.comp
    ((isLocalHomeomorph_fst_of_cospan hf hs ht).comp (totalHomeomorph f).isLocalHomeomorph)

/-- Étale base change for the target map: if `f : X → D` and
`Quiver.Total.right : Quiver.Total D → D` are local homeomorphisms and
`Quiver.Total.left : Quiver.Total D → D` is continuous, then `Quiver.Total.right` on
`InducedCategory D f` is a local homeomorphism. -/
theorem isLocalHomeomorph_target {f : X → D} (hf : IsLocalHomeomorph f)
    (hs : Continuous (Quiver.Total.left : Quiver.Total D → D))
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total D → D)) :
    IsLocalHomeomorph
      (Quiver.Total.right : Quiver.Total (InducedCategory D f) → InducedCategory D f) := by
  let swap :
      (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.left, b.right)) ≃ₜ
        (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.right, b.left)) :=
    { toFun := fun r ↦
        ⟨(r.val.1.swap, r.val.2),
          Prod.ext (congrArg _root_.Prod.snd r.property) (congrArg _root_.Prod.fst r.property)⟩
      invFun := fun r ↦
        ⟨(r.val.1.swap, r.val.2),
          Prod.ext (congrArg _root_.Prod.snd r.property) (congrArg _root_.Prod.fst r.property)⟩
      left_inv := fun r ↦ Function.Pullback.ext (Prod.swap_swap r.val.1) rfl
      right_inv := fun r ↦ Function.Pullback.ext (Prod.swap_swap r.val.1) rfl
      continuous_toFun :=
        ((continuous_swap.comp (_root_.continuous_fst.comp continuous_subtypeVal)).prodMk
          (_root_.continuous_snd.comp continuous_subtypeVal)).subtype_mk _
      continuous_invFun :=
        ((continuous_swap.comp (_root_.continuous_fst.comp continuous_subtypeVal)).prodMk
          (_root_.continuous_snd.comp continuous_subtypeVal)).subtype_mk _ }
  have hcomp :
      (Quiver.Total.right : Quiver.Total (InducedCategory D f) → InducedCategory D f) =
        ⇑(objectHomeomorph f).symm ∘
          (fun r : (Prod.map f f).Pullback (fun b : Quiver.Total D ↦ (b.right, b.left)) ↦
            r.val.1.1) ∘ ⇑swap ∘ ⇑(totalHomeomorph f) := by funext a; simp [swap]
  rw [hcomp]
  exact (objectHomeomorph f).symm.isLocalHomeomorph.comp
    ((isLocalHomeomorph_fst_of_cospan hf ht hs).comp
      (swap.isLocalHomeomorph.comp (totalHomeomorph f).isLocalHomeomorph))

/-- Pulling back a topological category `D` along any continuous map `f : X → D` yields a
topological category `InducedCategory D f`. -/
theorem isTopologicalCategory_of_continuous [IsTopologicalCategory D] {f : X → D}
    (hf : Continuous f) : IsTopologicalCategory (InducedCategory D f) where
  continuous_source := continuous_source
  continuous_target := continuous_target
  continuous_unit := continuous_unit hf IsTopologicalCategory.continuous_unit
  continuous_comp := continuous_comp IsTopologicalCategory.continuous_comp

/-- Bundled continuous-map specialization: for `f : C(X, D)` into a topological category `D`,
`InducedCategory D f` is automatically a topological category. -/
instance instIsTopologicalCategoryContinuousMap [IsTopologicalCategory D] (f : C(X, D)) :
    IsTopologicalCategory (InducedCategory D f) :=
  isTopologicalCategory_of_continuous f.continuous

/-- Separation-free proper-category base change: pulling back a proper category `D` along any
continuous map `f : X → D` yields a proper category `InducedCategory D f`. -/
theorem isProperCategory_of_continuous [IsProperCategory D] {f : X → D} (hf : Continuous f) :
    IsProperCategory (InducedCategory D f) :=
  ⟨isProperMap_source_target hf IsProperCategory.isProperMap_source_target⟩

/-- Étale-category base change: pulling back an étale category `D` along a local homeomorphism
`f : X → D` yields an étale category `InducedCategory D f`. -/
theorem isEtaleCategory_of_isLocalHomeomorph [IsEtaleCategory D] {f : X → D}
    (hf : IsLocalHomeomorph f) : IsEtaleCategory (InducedCategory D f) :=
  ⟨isLocalHomeomorph_source hf IsEtaleCategory.isLocalHomeomorph_source
      IsEtaleCategory.isLocalHomeomorph_target.continuous,
    isLocalHomeomorph_target hf IsEtaleCategory.isLocalHomeomorph_source.continuous
      IsEtaleCategory.isLocalHomeomorph_target⟩

end StructureMaps

end CategoryTheory.InducedCategory

/-! ### Unit-groupoid étaleness, Hausdorff properness, and coarse homeomorphism -/

namespace TauCeti.UnitGroupoid

variable (B : Type*) [TopologicalSpace B]

/-- The unit groupoid `Discrete B` is an étale category. -/
instance instIsEtaleCategory : IsEtaleCategory (Discrete B) :=
  ⟨isLocalHomeomorph_source B, isLocalHomeomorph_target B⟩

/-- When `B` is Hausdorff, the unit groupoid `Discrete B` is a proper category. -/
instance instIsProperCategory [T2Space B] : IsProperCategory (Discrete B) :=
  ⟨isProperMap_source_target B⟩

/-- Canonical homeomorphism `Quotient (isIsomorphicSetoid (Discrete B)) ≃ₜ B` identifying the coarse
space of the unit groupoid with `B`. -/
def isomorphismClassesHomeomorph :
    Quotient (isIsomorphicSetoid (Discrete B)) ≃ₜ B where
  toFun := Quotient.lift Discrete.as fun _ _ ⟨e⟩ ↦ Discrete.eq_of_hom e.hom
  invFun b := Quotient.mk _ (Discrete.mk b)
  left_inv q := by induction q using Quotient.inductionOn with | h x => cases x; rfl
  right_inv _ := rfl
  continuous_toFun :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      ((objectHomeomorph B).continuous.congr fun x ↦ objectHomeomorph_apply B x)
  continuous_invFun :=
    continuous_quotient_mk'.comp
      ((objectHomeomorph B).symm.continuous.congr fun b ↦ objectHomeomorph_symm_apply B b)

@[simp, grind =]
theorem isomorphismClassesHomeomorph_apply_mk (x : Discrete B) :
    isomorphismClassesHomeomorph B (Quotient.mk _ x) = x.as := by rfl

@[simp, grind =]
theorem isomorphismClassesHomeomorph_symm_apply (b : B) :
    (isomorphismClassesHomeomorph B).symm b = Quotient.mk _ (Discrete.mk b) := by rfl

end TauCeti.UnitGroupoid

namespace CategoryTheory

namespace InducedCategory

/-- Sharpness counterexample on `ℝ`: pulling back the discrete-topology unit groupoid
`Discrete (WithTopology ℝ ⊥)` along the discontinuous identity map from Euclidean `ℝ` preserves
continuity of source, target, composition, and inversion, yet has discontinuous unit section. -/
theorem not_continuous_unit_discreteReal :
    ¬ Continuous (fun x :
        InducedCategory (Discrete (WithTopology ℝ (⊥ : TopologicalSpace ℝ)))
          (fun r : ℝ ↦ Discrete.mk (WithTopology.toTopology (⊥ : TopologicalSpace ℝ) r)) ↦
      (⟨x, x, 𝟙 x⟩ : Quiver.Total _)) := by
  intro hu
  let W := WithTopology ℝ (⊥ : TopologicalSpace ℝ)
  let f : ℝ → Discrete W :=
    fun r ↦ Discrete.mk (WithTopology.toTopology (⊥ : TopologicalSpace ℝ) r)
  have hcont : Continuous (WithTopology.toTopology (⊥ : TopologicalSpace ℝ) : ℝ → W) :=
    ((TauCeti.UnitGroupoid.arrowHomeomorph W).continuous.comp
      ((continuous_mapTotal_inducedFunctor f).comp hu)).congr fun r ↦
      TauCeti.UnitGroupoid.arrowHomeomorph_apply W _
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := by
    convert (isOpen_discrete
      ({WithTopology.toTopology (⊥ : TopologicalSpace ℝ) (0 : ℝ)} : Set W)).preimage hcont using 1
    ext x
    simp
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- Consequently, `InducedCategory` along a discontinuous map from Euclidean `ℝ` to
`Discrete (WithTopology ℝ ⊥)` is not a topological groupoid. -/
theorem not_isTopologicalGroupoid_discreteReal :
    ¬ TauCeti.IsTopologicalGroupoid
        (InducedCategory (Discrete (WithTopology ℝ (⊥ : TopologicalSpace ℝ)))
          (fun r : ℝ ↦ Discrete.mk (WithTopology.toTopology (⊥ : TopologicalSpace ℝ) r))) :=
  fun h ↦ not_continuous_unit_discreteReal h.continuous_unit

/-- Non-tautology witness: there exist a nontrivial space `X`, a nontrivial topological groupoid
`D`, and a map `f : X → D` for which `InducedCategory D f` has continuous source, target,
composition, and inversion yet fails `TauCeti.IsTopologicalGroupoid`. -/
theorem exists_not_isTopologicalGroupoid_nontrivial :
    ∃ (X D : Type) (_ : SmallCategory D) (_ : IsGroupoid D) (_ : TopologicalSpace X)
      (_ : TopologicalSpace D) (_ : TopologicalSpace (Quiver.Total D))
      (_ : Nontrivial X) (_ : Nontrivial D) (_ : TauCeti.IsTopologicalGroupoid D)
      (f : X → D),
      Continuous (Quiver.Total.left : Quiver.Total (InducedCategory D f) → InducedCategory D f) ∧
        Continuous (Quiver.Total.right : Quiver.Total (InducedCategory D f) → InducedCategory D f) ∧
        ¬ TauCeti.IsTopologicalGroupoid (InducedCategory D f) := by
  let W := WithTopology ℝ (⊥ : TopologicalSpace ℝ)
  have hntD : Nontrivial (Discrete W) :=
    ⟨Discrete.mk (WithTopology.toTopology (⊥ : TopologicalSpace ℝ) 0),
      Discrete.mk (WithTopology.toTopology (⊥ : TopologicalSpace ℝ) 1),
      fun h ↦
        zero_ne_one
          (WithTopology.toTopology_injective (⊥ : TopologicalSpace ℝ) (Discrete.ext_iff.mp h))⟩
  exact ⟨ℝ, Discrete W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hntD, inferInstance,
    fun r ↦ Discrete.mk (WithTopology.toTopology (⊥ : TopologicalSpace ℝ) r),
    continuous_source, continuous_target, not_isTopologicalGroupoid_discreteReal⟩

end InducedCategory

end CategoryTheory
